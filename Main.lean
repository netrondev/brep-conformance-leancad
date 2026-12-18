/-
brep-conformance's line protocol over leancad: one JSON request a line on stdin, one reply a line
on stdout. Each request is answered by leancad's own call for it, or refused as `unsupported`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import LeanKernel
import Api
open Lean LeanKernel Solid

/-- The leancad commit this adapter is built and pinned against. -/
def leancadRev : String := "2659bc8"

/-! ### Refusals -/

/-- A refusal: its kind (`unsupported`, `invalid`, `failed`) and reason. -/
abbrev M := ExceptT (String × String) IO

def unsupported {α : Type} (why : String) : M α := throw ("unsupported", why)
def invalid {α : Type} (why : String) : M α := throw ("invalid", why)

/-- leancad's answer, its refusal with leancad's own kind. -/
def api {α : Type} (r : Api.Out α) : M α :=
  match r with
  | .ok a => pure a
  | .error e => throw (e.kind, e.why)

def kernel {α : Type} (r : Res α) : M α := api (Api.lift r)

/-! ### Reading a request -/

def field (j : Json) (k : String) : M Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => invalid s!"no field `{k}`"

/-- A number exactly as written: the decimal the request holds. -/
def rat (j : Json) : M Rat :=
  match j with
  | .num n => pure ((n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat))
  | _ => invalid s!"a number was wanted, not {j.compress}"

def arr (j : Json) : M (Array Json) :=
  match j with
  | .arr a => pure a
  | _ => invalid s!"a list was wanted, not {j.compress}"

def num (j : Json) (k : String) : M Rat := do rat (← field j k)

def rats (j : Json) : M (List Rat) := do (← arr j).toList.mapM rat

def r3 (j : Json) : M (Rat × Rat × Rat) := do
  match ← rats j with
  | [x, y, z] => pure (x, y, z)
  | _ => invalid "a point of three numbers was wanted"

def p3 (j : Json) : M P3 := do
  let (x, y, z) ← r3 j
  return vec x y z

def p2 (j : Json) : M P2 := do
  match ← rats j with
  | [x, y] => pure (Surd.ofRat x, Surd.ofRat y)
  | _ => invalid "a point of two numbers was wanted"

def handle (j : Json) : M Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => invalid s!"a handle was wanted, not {j.compress}"

/-! ### The session -/

structure Session where
  solids : IO.Ref (Std.HashMap Nat Solid)
  boundaries : IO.Ref (Std.HashMap Nat (Res Brep))
  reports : IO.Ref (Std.HashMap Nat (Res Report))
  next : IO.Ref Nat

def Session.get (st : Session) (j : Json) : M Solid := do
  let h ← handle j
  match (← st.solids.get).get? h with
  | some s => return s
  | none => invalid s!"no solid {h}"

def Session.put (st : Session) (s : Solid) : M String := do
  let n ← st.next.modifyGet fun n => (n + 1, n + 1)
  st.solids.modify (·.insert n s)
  return toString n

/-- The solid's measures, by leancad's boundary (`Brep.make`, as its STEP writer makes it)
and its measure: kept, as volume and area each ask for them. -/
def Session.boundary (st : Session) (j : Json) : M (Res Brep) := do
  let h ← handle j
  match (← st.boundaries.get).get? h with
  | some b => pure b
  | none =>
    let s ← st.get j
    let b := Brep.make s
    st.boundaries.modify (·.insert h b)
    pure b

def Session.report (st : Session) (j : Json) : M Report := do
  let h ← handle j
  let r ← match (← st.reports.get).get? h with
    | some r => pure r
    | none =>
      let b ← st.boundary j
      let r := (do (← b).measure : Res Report)
      st.reports.modify (·.insert h r)
      pure r
  kernel r

/-! ### Replies -/

/-- A number as JSON, to 18 significant digits. -/
def numJson (q : Rat) : String :=
  if q == 0 then "0.0" else
  let neg := q < 0
  let a := if neg then -q else q
  let e : Int := (Float.log10 a.float).floor.toInt64.toInt
  let k : Int := 17 - e
  let x : Rat := if k ≥ 0 then a * ((10 ^ k.toNat : Nat) : Rat) else a / ((10 ^ (-k).toNat : Nat) : Rat)
  let m : Nat := (x + 1 / 2).floor.toNat
  s!"{if neg then "-" else ""}{m}e{-k}"

def valJson (v : Val) : String := let i := v.enclose; numJson ((i.lo + i.hi) / 2)

def strJson (s : String) : String := (Json.str s).compress

def names : List String :=
  ["box", "cylinder", "sphere", "torus", "cone", "extrude", "revolve",
   "union", "intersection", "difference", "union_all", "difference_all", "transform",
   "fillet", "chamfer", "chamfer_two", "chamfer_distances",
   "offset", "offset_faces", "delete_faces", "move_faces", "shell", "draft",
   "volume", "area", "classify", "check", "write_step"]

def hello : String :=
  "{\"name\":\"leancad\",\"version\":" ++ strJson s!"0.1.0 ({leancadRev})" ++
  ",\"tolerance\":" ++ toString Api.tenEps ++ ",\"configuration\":\"\",\"protocol\":\"1.1.0\",\"supports\":[" ++
  ",".intercalate (names.map strJson) ++ "]}"

def frameOf (r : Json) : M Api.Frame := do
  let f ← field r "frame"
  return ⟨← r3 (← field f "origin"), ← r3 (← field f "x"), ← r3 (← field f "y"), ← r3 (← field f "z")⟩

def pair (j : Json) : M (Rat × Rat) := do
  match ← rats j with
  | [x, y] => pure (x, y)
  | _ => invalid "a point of two numbers was wanted"

def segOf (j : Json) : M Api.Seg := do
  if let .ok l := j.getObjVal? "line" then
    match (← arr l).toList with
    | [a, b] => return .line (← pair a) (← pair b)
    | _ => invalid "a line of two points was wanted"
  if let .ok a := j.getObjVal? "arc" then
    return .arc (← pair (← field a "center")) (← num a "radius") (← num a "start") (← num a "sweep")
  match j with
  | .obj kv => return .other ((kv.toArray.map (·.1)).toList.headD "?")
  | _ => invalid "a segment was wanted"

def profileOf (j : Json) : M (List Api.Loop) := do
  (← arr j).toList.mapM fun l => do (← arr l).toList.mapM segOf

def motionOf (j : Json) : M Api.Place := do api (Api.motion (← (← arr j).toList.mapM rats))

def run (st : Session) (r : Json) : M String := do
  let cmd ← match r.getObjVal? "cmd" with
    | .ok (.str c) => pure c
    | _ => invalid "no command"
  let solid := fun (k : String) => do st.get (← field r k)
  let points := fun (k : String) => do (← arr (← field r k)).toList.mapM p3
  let made := fun (x : Api.Out Solid) => do st.put (← api x)
  match cmd with
  | "hello" => return hello
  | "reset" =>
    st.solids.set {}
    st.boundaries.set {}
    st.reports.set {}
    return "null"
  | "box" =>
    let (a, b, c) ← r3 (← field r "size")
    made (Api.box (← frameOf r) a b c)
  | "cylinder" => made (Api.cylinder (← frameOf r) (← num r "radius") (← num r "height"))
  | "sphere" => made (Api.sphere (← frameOf r) (← num r "radius"))
  | "torus" => made (Api.torus (← frameOf r) (← num r "major") (← num r "minor"))
  | "cone" => made (Api.cone (← frameOf r) (← num r "bottom") (← num r "top") (← num r "height"))
  | "extrude" => made (Api.extrude (← frameOf r) (← profileOf (← field r "profile")) (← num r "height"))
  | "revolve" => made (Api.revolve (← frameOf r) (← profileOf (← field r "profile")) (← num r "angle"))
  | "union" => st.put ((← solid "a") ∪ (← solid "b"))
  | "intersection" => st.put ((← solid "a") ∩ (← solid "b"))
  | "difference" => st.put ((← solid "a") \ (← solid "b"))
  | "union_all" => st.put (unions (← (← arr (← field r "solids")).toList.mapM st.get))
  | "difference_all" => st.put (cuts (← solid "target") (← (← arr (← field r "tools")).toList.mapM st.get))
  | "transform" => made (Api.put (← solid "s") (← motionOf (← field r "matrix")))
  | "fillet" => made (Api.fillet (← solid "s") (← points "edges") (← num r "radius"))
  | "chamfer" => made (Api.chamfer (← solid "s") (← points "edges") (← num r "distance"))
  | "chamfer_two" =>
    made (Api.chamferTwo (← solid "s") (← p3 (← field r "edge")) (← p3 (← field r "face")) (← num r "d1") (← num r "d2"))
  | "chamfer_distances" => made (Api.chamferDistances (← solid "s") (← points "edges") (← rats (← field r "distances")))
  | "offset" => made (Api.offset (← solid "s") (← num r "distance"))
  | "offset_faces" => made (Api.offsetFaces (← solid "s") (← points "faces") (← num r "distance"))
  | "delete_faces" => made (Api.deleteFaces (← solid "s") (← points "faces"))
  | "move_faces" => made (Api.moveFaces (← solid "s") (← points "faces") (← motionOf (← field r "matrix")))
  | "shell" => made (Api.shell (← solid "s") (← points "open") (← num r "thickness"))
  | "draft" =>
    made (Api.draft (← solid "s") (← points "faces") (← p3 (← field r "origin")) (← r3 (← field r "pull")) (← num r "angle"))
  | "volume" => return valJson (← st.report (← field r "s")).volume
  | "area" =>
    match (← st.report (← field r "s")).area with
    | some a => return valJson a
    | none => throw ("failed", "leancad gives no area for this solid")
  | "check" => return "[" ++ ",".intercalate ((Api.check (← kernel (← st.boundary (← field r "s")))).map strJson) ++ "]"
  | "classify" =>
    let s ← solid "s"
    let b ← kernel (← st.boundary (← field r "s"))
    return "[" ++ ",".intercalate ((Api.classify s b (← points "points")).map strJson) ++ "]"
  | "write_step" => return strJson (← kernel ((← solid "s").step "leancad"))
  | c => unsupported s!"`{c}`: leancad has no call for it"

def reply (st : Session) (line : String) : IO String := do
  match Json.parse line with
  | .error e => return "{\"err\":" ++ strJson s!"not JSON: {e}" ++ ",\"kind\":\"invalid\"}"
  | .ok r =>
    match ← (run st r).run with
    | .ok v => return "{\"ok\":" ++ v ++ "}"
    | .error (kind, why) => return "{\"err\":" ++ strJson why ++ ",\"kind\":" ++ strJson kind ++ "}"

/-- With `LEANCAD_ADAPTER_LOG` set, each request (cut to 300 characters) and its time in ms is
added to that file, the request before it is answered. -/
partial def loop (st : Session) (input output : IO.FS.Stream) (log : Option IO.FS.Handle) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  if line.all Char.isWhitespace then loop st input output log else
  if let some h := log then h.putStr s!"> {(line.take 300).toString.trimAsciiEnd}\n"; h.flush
  let t0 ← IO.monoNanosNow
  let out ← reply st line
  if let some h := log then
    h.putStr s!"< {((← IO.monoNanosNow) - t0).toFloat / 1e6} ms {(out.take 200).toString}\n"; h.flush
  output.putStrLn out
  output.flush
  loop st input output log

def main : IO UInt32 := do
  let st : Session := ⟨← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef 0⟩
  let log ← match ← IO.getEnv "LEANCAD_ADAPTER_LOG" with
    | some path => some <$> IO.FS.Handle.mk path .append
    | none => pure none
  loop st (← IO.getStdin) (← IO.getStdout) log
  return 0
