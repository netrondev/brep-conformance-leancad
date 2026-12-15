/-
brep-conformance's line protocol over leancad: one JSON request a line on stdin, one reply a line
on stdout. Each request is answered by leancad's own call for it, or refused as `unsupported`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import LeanKernel
open Lean LeanKernel Solid

/-- The leancad commit this adapter is built and pinned against. -/
def leancadRev : String := "73e9caf"

/-! ### Refusals -/

/-- A refusal: its kind (`unsupported`, `invalid`, `failed`) and reason. -/
abbrev M := ExceptT (String × String) IO

def unsupported {α : Type} (why : String) : M α := throw ("unsupported", why)
def invalid {α : Type} (why : String) : M α := throw ("invalid", why)

/-- leancad's own answer. Its errors are reasons only, of no kind, so each is `failed`. -/
def kernel {α : Type} (r : Res α) : M α :=
  match r with
  | .ok a => pure a
  | .error why => throw ("failed", why)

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

/-! ### Frames and motions

leancad places a solid by a frame whose axes are exactly square to each other and of one length
(`Solid.placed`). A frame or motion whose decimals are that is passed as it is. One that is so
only to rounding, as a turned frame written in doubles is, is passed as the rational rotation
nearest it on a grid of 2⁻⁴⁴: a unit quaternion's parts rounded to that grid. -/

def grid : Float := 17592186044416.0  -- 2⁴⁴

def dotR (a b : Rat × Rat × Rat) : Rat := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def toP3 (a : Rat × Rat × Rat) : P3 := vec a.1 a.2.1 a.2.2

/-- Whether three columns are square to each other and of one length, exactly. -/
def square (x y z : Rat × Rat × Rat) : Bool :=
  let l := dotR x x
  dotR y y == l && dotR z z == l && dotR x y == 0 && dotR y z == 0 && dotR z x == 0

/-- The rotation nearest a matrix that is one to rounding (given by its columns), as a rational
one: by its quaternion rounded to the grid. -/
def rationalRotation (x y z : Float × Float × Float) : (Rat × Rat × Rat) × (Rat × Rat × Rat) × (Rat × Rat × Rat) :=
  -- m r c: row r, column c.
  let m00 := x.1; let m10 := x.2.1; let m20 := x.2.2
  let m01 := y.1; let m11 := y.2.1; let m21 := y.2.2
  let m02 := z.1; let m12 := z.2.1; let m22 := z.2.2
  let tr := m00 + m11 + m22
  let (w, a, b, c) : Float × Float × Float × Float :=
    if tr > 0 then
      let s := (tr + 1).sqrt * 2
      (s / 4, (m21 - m12) / s, (m02 - m20) / s, (m10 - m01) / s)
    else if m00 > m11 && m00 > m22 then
      let s := (1 + m00 - m11 - m22).sqrt * 2
      ((m21 - m12) / s, s / 4, (m01 + m10) / s, (m02 + m20) / s)
    else if m11 > m22 then
      let s := (1 + m11 - m00 - m22).sqrt * 2
      ((m02 - m20) / s, (m01 + m10) / s, s / 4, (m12 + m21) / s)
    else
      let s := (1 + m22 - m00 - m11).sqrt * 2
      ((m10 - m01) / s, (m02 + m20) / s, (m12 + m21) / s, s / 4)
  let int := fun (v : Float) => (floatRat (v * grid).round).floor
  let (w, a, b, c) := (int w, int a, int b, int c)
  let n : Rat := (w * w + a * a + b * b + c * c : Int)
  let q := fun (v : Int) => (v : Rat) / n
  let r00 := q (w * w + a * a - b * b - c * c); let r01 := q (2 * (a * b - w * c)); let r02 := q (2 * (a * c + w * b))
  let r10 := q (2 * (a * b + w * c)); let r11 := q (w * w - a * a + b * b - c * c); let r12 := q (2 * (b * c - w * a))
  let r20 := q (2 * (a * c - w * b)); let r21 := q (2 * (b * c + w * a)); let r22 := q (w * w - a * a - b * b + c * c)
  ((r00, r10, r20), (r01, r11, r21), (r02, r12, r22))

def fl (a : Rat × Rat × Rat) : Float × Float × Float := (a.1.float, a.2.1.float, a.2.2.float)
def neg3 (a : Rat × Rat × Rat) : Rat × Rat × Rat := (-a.1, -a.2.1, -a.2.2)
def scale3 (k : Rat) (a : Rat × Rat × Rat) : Rat × Rat × Rat := (k * a.1, k * a.2.1, k * a.2.2)
def scaleF (k : Float) (a : Float × Float × Float) : Float × Float × Float := (k * a.1, k * a.2.1, k * a.2.2)
def lenF (a : Float × Float × Float) : Float := (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2).sqrt
def detF (x y z : Float × Float × Float) : Float :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) - y.1 * (x.2.1 * z.2.2 - x.2.2 * z.2.1) + z.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1)

/-- Exactly square columns for a similarity given to rounding: as given where they are exactly
square, else the nearest rational rotation (or mirror), times the scale (`scaled`: the simplest
rational within 10⁻¹⁴ of it; else 1, for a frame). -/
def squared (x y z : Rat × Rat × Rat) (scaled : Bool) : P3 × P3 × P3 :=
  if square x y z then (toP3 x, toP3 y, toP3 z) else
  let (fx, fy, fz) := (fl x, fl y, fl z)
  let c := (lenF fx + lenF fy + lenF fz) / 3
  let mirror := detF fx fy fz < 0
  let k := (if mirror then -1 else 1) / c
  let (i, j, l) := rationalRotation (scaleF k fx) (scaleF k fy) (scaleF k fz)
  let s : Rat := if scaled then simplest 60 (floatRat (c * (1 - 1e-14))) (floatRat (c * (1 + 1e-14))) else 1
  let s := if mirror then -s else s
  (toP3 (scale3 s i), toP3 (scale3 s j), toP3 (scale3 s l))

/-- A frame: its origin and its axes as leancad places by. -/
def frameOf (j : Json) : M (P3 × P3 × P3 × P3) := do
  let f ← field j "frame"
  let o ← p3 (← field f "origin")
  let (i, j', k) := squared (← r3 (← field f "x")) (← r3 (← field f "y")) (← r3 (← field f "z")) false
  return (o, i, j', k)

/-- A `Number[3][4]`, `[M | t]`: the columns of `M` and `t`. -/
def matrixOf (j : Json) : M ((Rat × Rat × Rat) × (Rat × Rat × Rat) × (Rat × Rat × Rat) × (Rat × Rat × Rat)) := do
  match ← (← arr j).toList.mapM rats with
  | [[a, b, c, t], [d, e, f, u], [g, h, i, v]] => return ((a, d, g), (b, e, h), (c, f, i), (t, u, v))
  | _ => invalid "a matrix of three rows of four was wanted"

/-- A motion as leancad places by. -/
def motionOf (j : Json) : M (P3 × P3 × P3 × P3) := do
  let (x, y, z, t) ← matrixOf j
  let (i, j', k) := squared x y z true
  return (toP3 t, i, j', k)

def place (s : Solid) (f : P3 × P3 × P3 × P3) : M Solid := kernel (s.placed f.1 f.2.1 f.2.2.1 f.2.2.2)

/-! ### Profiles -/

/-- The full turn as the double nearest it, which is how a whole turn is written. -/
def fullTurn : Rat := 6283185307179586 / 1000000000000000

inductive Seg where
  | line (a b : P2)
  | arc (c : P2) (r start sweep : Rat)
deriving Inhabited

def segOf (j : Json) : M Seg := do
  if let .ok l := j.getObjVal? "line" then
    match (← arr l).toList with
    | [a, b] => return .line (← p2 a) (← p2 b)
    | _ => invalid "a line of two points was wanted"
  if let .ok a := j.getObjVal? "arc" then
    return .arc (← p2 (← field a "center")) (← num a "radius") (← num a "start") (← num a "sweep")
  for k in ["conic", "gn", "spline"] do
    if (j.getObjVal? k).isOk then unsupported s!"a `{k}` segment: leancad's outlines are of lines and circular arcs"
  unsupported s!"a segment leancad has no curve for: {j.compress}"

/-- Radians as the degrees leancad's `degrees` takes: the simplest rational within 10⁻¹¹° of them,
so that a quarter turn written in doubles is 90. -/
def degOf (a : Rat) : Rat :=
  let d := 180 * (a.float / 3.141592653589793)
  if d.abs < 1e-11 then 0 else
  let q := simplest 60 (floatRat (d.abs - 1e-11)) (floatRat (d.abs + 1e-11))
  if d < 0 then -q else q

/-- The point of an arc at an angle, by its own centre and radius: on its circle exactly. -/
def arcPoint (c : P2) (r angle : Rat) : P2 :=
  let (co, si) := degrees (degOf angle)
  (c.1 + Surd.ofRat r * co, c.2 + Surd.ofRat r * si)

/-- A profile as leancad draws an outline: where it starts, and its legs. A corner at an arc is
where the arc's own numbers put it; between two lines it is their point. A whole circle is its
two halves. -/
def outline (j : Json) : M (P2 × List Leg) := do
  let loops ← arr j
  let some first := loops[0]? | invalid "a profile with no loop"
  if loops.size > 1 then unsupported "a profile with holes: leancad's extrusion and revolution take one outline"
  let segs ← (← arr first).toList.mapM segOf
  match segs with
  | [] => invalid "a loop with no segment"
  | [.arc c r start sweep] =>
    if sweep.abs < fullTurn then invalid "a loop of one arc that does not close"
    let p := arcPoint c r start
    let q : P2 := (c.1 + c.1 - p.1, c.2 + c.2 - p.2)
    return (p, [.arc c (sweep > 0) q, .arc c (sweep > 0) p])
  | _ =>
    let n := segs.length
    let arr' := segs.toArray
    let startOf := fun (i : Nat) => match arr'[i]! with
      | .arc c r start _ => arcPoint c r start
      | .line a _ => match arr'[(i + n - 1) % n]! with
        | .arc c r start sweep => arcPoint c r (start + sweep)
        | .line .. => a
    let legs := (List.range n).map fun i =>
      let e := startOf ((i + 1) % n)
      match arr'[i]! with
      | .line .. => Leg.to e
      | .arc c _ _ sweep => Leg.arc c (sweep > 0) e
    return (startOf 0, legs)

/-! ### Naming edges and faces by points

An edge is named by a point within `10·ε` of it: the nearest such edge of the solid's boundary,
by the distance from the point to the kernel's own curve of the edge, between its ends. leancad
picks edges by a test on a point of each (`corners'`): the point it asks of the edge named is
that edge's own. A face is named likewise by the surface it lies on, which is how leancad's
edits pick faces. -/

def tenEps : Float := 1e-6

def sub3 (a b : F3) : F3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- The least distance from `q` to a path over `[a, b]`: sampled, then narrowed about the best. -/
def nearestOn (f : Float → F3) (q : F3) (a b : Float) : Float := Id.run do
  let n := 400
  let d := fun (t : Float) => F3.len (sub3 (f t) q)
  let mut best := 0
  let mut bd := d a
  for i in [1:n+1] do
    let t := a + (b - a) * i.toFloat / n.toFloat
    let v := d t
    if v < bd then best := i; bd := v
  let step := (b - a) / n.toFloat
  let mut lo := max a (a + step * (best.toFloat - 1))
  let mut hi := min b (a + step * (best.toFloat + 1))
  for _ in [0:80] do
    let m1 := lo + (hi - lo) / 3
    let m2 := hi - (hi - lo) / 3
    if d m1 < d m2 then hi := m2 else lo := m1
  return min bd (d ((lo + hi) / 2))

def twoPi : Float := 6.283185307179586

def angleOf (c s : Surd) : Float := Float.atan2 (Surd.float s) (Surd.float c)

/-- How far a point is from an edge, between its ends. -/
def edgeDistance (e : Edge) (q : F3) : Float :=
  match e.curve, e.ends with
  | .line p v, ends =>
    let (p, v) := (P3.float p, P3.float v)
    let (a, b) : Float × Float := match ends with
      | some (.t x, .t y) => (Surd.float x, Surd.float y)
      | _ => (-1e300, 1e300)
    let t := (V3.dot (sub3 q p) v) / V3.dot v v
    let t := max a (min b t)
    F3.len (sub3 (p + V3.smul t v) q)
  | .circle c _ u w _, ends | .ellipse c u w, ends =>
    let (c, u, w) := (P3.float c, P3.float u, P3.float w)
    let f := fun (t : Float) => c + V3.smul t.cos u + V3.smul t.sin w
    let (a, b) := match ends with
      | some (.turn x y, .turn x' y') =>
        let a := angleOf x y
        let b := angleOf x' y'
        (a, if b ≤ a then b + twoPi else b)
      | _ => (0, twoPi)
    nearestOn f q a b
  | .traced g, some (.t x, .t y) =>
    let (a, b) := (Surd.float x, Surd.float y)
    nearestOn (fun t => (g.at_ t).1) q (min a b) (max a b)
  | .traced g, _ =>
    let n := g.knots.length
    nearestOn (fun t => (g.at_ t).1) q 0 (if n = 0 then 1 else (n - 1).toFloat)

/-- The point of an edge at which leancad's `corners'` asks whether it is picked. -/
def edgePoint (e : Edge) : P3 :=
  let at_ : Curve.At := match e.curve, e.ends with
    | .line .., some (.t x, .t y) => .t ((x + y) * Surd.ofRat (1 / 2))
    | .line .., _ => .t 0
    | _, some (.turn x y, .turn x' y') => ((LeanKernel.between (x, y) (x', y')).map fun ((c, s) : Surd × Surd) => Curve.At.turn c s).getD (.turn x y)
    | _, some (x, _) => x
    | _, none => .turn 1 0
  e.curve.point at_

def fq (p : P3) : F3 := P3.float p

/-- The edges the points name, as the points leancad asks of them. -/
def namedEdges (b : Brep) (points : List P3) : M (List P3) :=
  points.mapM fun p => do
    let q := fq p
    let near := b.edges.filterMap fun e => let d := edgeDistance e q; if d ≤ tenEps then some (e, d) else none
    match near.foldl (fun (acc : Option (Edge × Float)) x => match acc with
        | some y => if x.2 < y.2 then some x else some y
        | none => some x) none with
    | some (e, _) => return edgePoint e
    | none => invalid s!"no edge passes within 1e-6 of {p}"

/-- How far a point is from a surface. -/
def surfDistance (s : Surf) (q : F3) : Float :=
  let axial := fun (c a : P3) =>
    let w := sub3 q (fq c)
    let a := F3.unit (fq a)
    let h := V3.dot w a
    (h, F3.len (sub3 w (V3.smul h a)), w)
  match s with
  | .plane n d => (V3.dot (fq n) q - Surd.float d).abs / F3.len (fq n)
  | .sphere c r2 => (F3.len (sub3 q (fq c)) - (Surd.float r2).sqrt).abs
  | .cyl c a r2 => let (_, ρ, _) := axial c a; (ρ - (Surd.float r2).sqrt).abs
  | .cone c a k2 =>
    let (h, ρ, w) := axial c a
    let k := (Surd.float k2).sqrt
    if h < 0 then F3.len w else (ρ - k * h).abs / (1 + k * k).sqrt
  | .torus c a R r =>
    let (h, ρ, _) := axial c a
    let R := Surd.float R
    (((ρ - R) * (ρ - R) + h * h).sqrt - (Surd.float r).abs).abs
  | s =>
    -- (Any other: its polynomial over its rate, to first order.)
    let f := fun (p : F3) => (s.poly p : Float)
    let h := 1e-6
    let g : F3 := ⟨(f ⟨q.x + h, q.y, q.z⟩ - f ⟨q.x - h, q.y, q.z⟩) / (2 * h),
      (f ⟨q.x, q.y + h, q.z⟩ - f ⟨q.x, q.y - h, q.z⟩) / (2 * h), (f ⟨q.x, q.y, q.z + h⟩ - f ⟨q.x, q.y, q.z - h⟩) / (2 * h)⟩
    (f q).abs / F3.len g

/-- The surfaces of the faces the points name, each with whether its face looks out of it. -/
def namedFaces (b : Brep) (points : List P3) : M (List (Surf × Bool)) := do
  let faces := (b.edges.flatMap fun e => e.uses.map fun u => (u.surf, u.out)) ++ b.whole
  let faces := faces.foldl (fun acc f => if acc.any (·.1 == f.1) then acc else acc ++ [f]) []
  points.mapM fun p => do
    let q := fq p
    let near := faces.filterMap fun (i, out) => do
      let s ← b.surfs[i]?
      if surfDistance s q ≤ tenEps then some (s, out) else none
    match near with
    | [one] => return one
    | [] => invalid s!"no face passes within 1e-6 of {p}"
    | _ => unsupported s!"{p} lies on {near.length} faces: leancad names a face by its surface, and the adapter does not choose"

def onAny (l : List Surf) (s : Surf) : Bool := l.any fun t => (t.same s).isSome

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

/-- The solid's measures, by leancad's boundary (`Solid.boundary`, as its STEP writer makes it)
and its measure: kept, as volume and area each ask for them. -/
def Session.boundary (st : Session) (j : Json) : M (Res Brep) := do
  let h ← handle j
  match (← st.boundaries.get).get? h with
  | some b => pure b
  | none =>
    let s ← st.get j
    let b := s.boundary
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

def configuration : String :=
  "No leancad setting is changed. leancad places solids only by frames that are exactly square: a frame, motion " ++
  "or draft pull whose decimals are square only to rounding is passed as the nearest rational rotation (a unit " ++
  "quaternion on a grid of 2^-44) or rational unit vector; a radian angle goes to leancad's `degrees`."

def hello : String :=
  "{\"name\":\"leancad\",\"version\":" ++ strJson s!"0.1.0 ({leancadRev})" ++ ",\"tolerance\":1e-6,\"configuration\":" ++
  strJson configuration ++ ",\"protocol\":\"1.1.0\",\"supports\":[" ++ ",".intercalate (names.map strJson) ++ "]}"

/-! ### Requests -/

def o3 : P3 := vec 0 0 0

/-- A rational unit vector at a direction given to rounding: itself where it is one exactly, else
by its stereographic place rounded to the grid. -/
def unitOf (v : Rat × Rat × Rat) : P3 :=
  if dotR v v == 1 then toP3 v else
  let (x, y, z) := fl v
  let l := lenF (x, y, z)
  let (x, y, z) := (x / l, y / l, z / l)
  let down := z < 0
  let k := 1 + z.abs
  let g := fun (t : Float) => (floatRat (t / k * grid).round) / floatRat grid
  let (a, b) := (g x, g y)
  let n := 1 + a * a + b * b
  let w := (1 - a * a - b * b) / n
  vec (2 * a / n) (2 * b / n) (if down then -w else w)

def run (st : Session) (r : Json) : M String := do
  let cmd ← match r.getObjVal? "cmd" with
    | .ok (.str c) => pure c
    | _ => invalid "no command"
  let solid := fun (k : String) => do st.get (← field r k)
  let points := fun (k : String) => do (← arr (← field r k)).toList.mapM p3
  match cmd with
  | "hello" => return hello
  | "reset" =>
    st.solids.set {}
    st.boundaries.set {}
    st.reports.set {}
    return "null"
  | "box" =>
    let (a, b, c) ← r3 (← field r "size")
    st.put (← place (block o3 (vec a b c)) (← frameOf r))
  | "cylinder" =>
    st.put (← place (Solid.cylinder o3 (vec 0 0 (← num r "height")) (← num r "radius")) (← frameOf r))
  | "sphere" => st.put (← place (ball o3 (← num r "radius")) (← frameOf r))
  | "torus" => st.put (← place (ring o3 (vec 0 0 1) (← num r "major") (← num r "minor")) (← frameOf r))
  | "cone" =>
    let (lo, hi, h) := (← num r "bottom", ← num r "top", ← num r "height")
    -- (leancad's frustum narrows from its first end; of equal radii it is its cylinder.)
    let s := if lo > hi then frustum o3 (vec 0 0 h) lo hi
      else if hi > lo then frustum (vec 0 0 h) o3 hi lo
      else Solid.cylinder o3 (vec 0 0 h) lo
    st.put (← place s (← frameOf r))
  | "extrude" =>
    let (p, legs) ← outline (← field r "profile")
    st.put (← place (extrudePath p legs 0 (← num r "height")) (← frameOf r))
  | "revolve" =>
    let angle ← num r "angle"
    if angle < fullTurn then unsupported "a revolution short of a whole turn: leancad turns an outline whole"
    let (p, legs) ← outline (← field r "profile")
    st.put (← place (← kernel (revolvePath p legs)) (← frameOf r))
  | "union" => st.put ((← solid "a") ∪ (← solid "b"))
  | "intersection" => st.put ((← solid "a") ∩ (← solid "b"))
  | "difference" => st.put ((← solid "a") \ (← solid "b"))
  | "union_all" => st.put (unions (← (← arr (← field r "solids")).toList.mapM st.get))
  | "difference_all" => st.put (cuts (← solid "target") (← (← arr (← field r "tools")).toList.mapM st.get))
  | "transform" => st.put (← place (← solid "s") (← motionOf (← field r "matrix")))
  | "fillet" =>
    let s ← solid "s"
    let picked ← namedEdges (← kernel (Brep.make s)) (← points "edges")
    st.put (← kernel (s.filleted (fun p => picked.any (· == p)) (← num r "radius")))
  | "chamfer" =>
    let s ← solid "s"
    let d ← num r "distance"
    let picked ← namedEdges (← kernel (Brep.make s)) (← points "edges")
    st.put (← kernel (s.bevelled (fun p => picked.any (· == p)) (fun _ => false) (.two d d)))
  | "chamfer_distances" =>
    let s ← solid "s"
    let ds ← rats (← field r "distances")
    let some d := ds.head? | invalid "no distance"
    if ds.any (· != d) then unsupported "unequal distances in one call: leancad bevels the edges of one call by one distance"
    let picked ← namedEdges (← kernel (Brep.make s)) (← points "edges")
    st.put (← kernel (s.bevelled (fun p => picked.any (· == p)) (fun _ => false) (.two d d)))
  | "chamfer_two" =>
    let s ← solid "s"
    let b ← kernel (Brep.make s)
    let picked ← namedEdges b [← p3 (← field r "edge")]
    let face ← namedFaces b [← p3 (← field r "face")]
    let first := face.map (·.1)
    st.put (← kernel (s.bevelled (fun p => picked.any (· == p)) (onAny first) (.two (← num r "d1") (← num r "d2"))))
  | "offset" => st.put (← kernel ((← solid "s").grown (← num r "distance")))
  | "offset_faces" =>
    let s ← solid "s"
    let d ← num r "distance"
    let named ← namedFaces (← kernel (Brep.make s)) (← points "faces")
    st.put (← kernel (s.edited fun t => match named.find? fun (f, _) => (f.same t).isSome with
      | some (_, out) => Solid.Surf.out t (if out then d else -d)
      | none => .ok (some t)))
  | "delete_faces" =>
    let s ← solid "s"
    let named := (← namedFaces (← kernel (Brep.make s)) (← points "faces")).map (·.1)
    st.put (← kernel (s.edited fun t => .ok (if onAny named t then none else some t)))
  | "move_faces" =>
    let s ← solid "s"
    let f ← motionOf (← field r "matrix")
    let named := (← namedFaces (← kernel (Brep.make s)) (← points "faces")).map (·.1)
    st.put (← kernel (s.edited fun t => do
      if !onAny named t then return some t
      match ← (Solid.prim [(t, false)] none).placed f.1 f.2.1 f.2.2.1 f.2.2.2 with
      | .prim [(t, _)] _ => return some t
      | _ => throw "a surface moved"))
  | "shell" =>
    let s ← solid "s"
    let named := (← namedFaces (← kernel (Brep.make s)) (← points "open")).map (·.1)
    st.put (← kernel (s.shell (← num r "thickness") (onAny named)))
  | "draft" =>
    let s ← solid "s"
    let named := (← namedFaces (← kernel (Brep.make s)) (← points "faces")).map (·.1)
    let pull := unitOf (← r3 (← field r "pull"))
    let level := pull.dot (← p3 (← field r "origin"))
    let (c, sn) := degrees (degOf (← num r "angle"))
    st.put (← kernel (s.drafted (onAny named) pull level c sn))
  | "volume" => return valJson (← st.report (← field r "s")).volume
  | "area" =>
    match (← st.report (← field r "s")).area with
    | some a => return valJson a
    | none => throw ("failed", "leancad gives no area for this solid")
  | "check" =>
    let b ← kernel (← st.boundary (← field r "s"))
    return if b.closed then "[]" else "[" ++ strJson "an edge without a face on each side" ++ "]"
  | "classify" =>
    let s ← solid "s"
    let l ← points "points"
    return "[" ++ ",".intercalate (l.map fun p => if s.holds p then "\"in\"" else "\"out\"") ++ "]"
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
