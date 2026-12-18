/-
The functions of brep-conformance's API (its `doc/api.md`), each as calls of leancad: solids made
in frames from numbers as they are written, edges and faces named by points, and refusals that say
whether leancad lacks the function, the input is at fault, or it could not be carried out. This is
the adapter's part: what reads the protocol's decimals and points belongs here, not in the kernel.
-/
import LeanKernel.Edit
namespace LeanKernel.Api
open LeanKernel Solid

/-! ### Refusals -/

inductive Refusal where
  /-- leancad has not built this: not the function, or not for arguments of this sort. -/
  | unsupported (why : String)
  /-- The input describes no solid, or names what is not there. -/
  | invalid (why : String)
  /-- A fair request that leancad could not carry out. -/
  | failed (why : String)

def Refusal.kind : Refusal → String
  | .unsupported _ => "unsupported" | .invalid _ => "invalid" | .failed _ => "failed"

def Refusal.why : Refusal → String
  | .unsupported w | .invalid w | .failed w => w

abbrev Out := Except Refusal

def unsupported {α : Type} (why : String) : Out α := .error (.unsupported why)
def invalid {α : Type} (why : String) : Out α := .error (.invalid why)

/-- What leancad's own functions say, a reason with no kind: failed. -/
def lift {α : Type} (r : Res α) : Out α :=
  match r with
  | .ok a => .ok a
  | .error why => .error (.failed why)

/-! ### Frames and motions

A frame or motion is given in numbers as written, which for a turned one are square only to
rounding. Placing (`Solid.placed`) wants axes exactly square and of one length. Where they are,
they are used as they are; else the nearest rational rotation is used: the unit quaternion's
parts rounded to a grid of 2⁻⁴⁴, about 6·10⁻¹⁴. -/

abbrev R3 := Rat × Rat × Rat

def grid : Float := 17592186044416.0  -- 2⁴⁴

def dotR (a b : R3) : Rat := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def toP3 (a : R3) : P3 := vec a.1 a.2.1 a.2.2
def fl (a : R3) : Float × Float × Float := (a.1.float, a.2.1.float, a.2.2.float)
def scale3 (k : Rat) (a : R3) : R3 := (k * a.1, k * a.2.1, k * a.2.2)
def scaleF (k : Float) (a : Float × Float × Float) : Float × Float × Float := (k * a.1, k * a.2.1, k * a.2.2)
def lenF (a : Float × Float × Float) : Float := (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2).sqrt
def detF (x y z : Float × Float × Float) : Float :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) - y.1 * (x.2.1 * z.2.2 - x.2.2 * z.2.1) + z.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1)

/-- Whether three columns are square to each other and of one length, exactly. -/
def square (x y z : R3) : Bool :=
  let l := dotR x x
  dotR y y == l && dotR z z == l && dotR x y == 0 && dotR y z == 0 && dotR z x == 0

/-- The rational rotation nearest a matrix that is one to rounding, given by its columns. -/
def rationalRotation (x y z : Float × Float × Float) : R3 × R3 × R3 :=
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
  ((q (w * w + a * a - b * b - c * c), q (2 * (a * b + w * c)), q (2 * (a * c - w * b))),
   (q (2 * (a * b - w * c)), q (w * w - a * a + b * b - c * c), q (2 * (b * c + w * a))),
   (q (2 * (a * c + w * b)), q (2 * (b * c - w * a)), q (w * w - a * a - b * b + c * c)))

/-- Exactly square axes for a similarity given by columns square to rounding: themselves where
they are exactly so, else the nearest rational rotation or mirror, times the scale (where `scaled`,
the simplest rational within 10⁻¹⁴ of it; else 1). -/
def squared (x y z : R3) (scaled : Bool) : P3 × P3 × P3 :=
  if square x y z then (toP3 x, toP3 y, toP3 z) else
  let (fx, fy, fz) := (fl x, fl y, fl z)
  let c := (lenF fx + lenF fy + lenF fz) / 3
  let mirror := detF fx fy fz < 0
  let k := (if mirror then -1 else 1) / c
  let (i, j, l) := rationalRotation (scaleF k fx) (scaleF k fy) (scaleF k fz)
  let s : Rat := if scaled then simplest 60 (floatRat (c * (1 - 1e-14))) (floatRat (c * (1 + 1e-14))) else 1
  let s := if mirror then -s else s
  (toP3 (scale3 s i), toP3 (scale3 s j), toP3 (scale3 s l))

/-- A frame: right-handed orthonormal axes at an origin. -/
structure Frame where
  origin : R3
  x : R3
  y : R3
  z : R3

/-- A place to put a solid: `p ↦ o + p.x i + p.y j + p.z k`. -/
structure Place where
  o : P3
  i : P3
  j : P3
  k : P3

def Frame.place (f : Frame) : Place :=
  let (i, j, k) := squared f.x f.y f.z false
  ⟨toP3 f.origin, i, j, k⟩

/-- The motion `p ↦ M p + t` of a `[M | t]` given by its rows, `M` a similarity. -/
def motion (rows : List (List Rat)) : Out Place := do
  match rows with
  | [[a, b, c, t], [d, e, f, u], [g, h, i, v]] =>
    let (x, y, z) := squared (a, d, g) (b, e, h) (c, f, i) true
    return ⟨vec t u v, x, y, z⟩
  | _ => invalid "a matrix of three rows of four"

def put (s : Solid) (p : Place) : Out Solid := lift (s.placed p.o p.i p.j p.k)

/-! ### Angles -/

/-- Radians as the degrees `degrees` takes: the simplest rational within 10⁻¹¹° of them, so that
a quarter turn written in doubles is 90. -/
def degOf (a : Rat) : Rat :=
  let d := 180 * (a.float / 3.141592653589793)
  if d.abs < 1e-11 then 0 else
  let q := simplest 60 (floatRat (d.abs - 1e-11)) (floatRat (d.abs + 1e-11))
  if d < 0 then -q else q

/-- The full turn as the double nearest it, which is how a whole turn is written. -/
def fullTurn : Rat := 6283185307179586 / 1000000000000000

/-! ### Primitives -/

def o3 : P3 := vec 0 0 0

def box (f : Frame) (a b c : Rat) : Out Solid := do
  if a ≤ 0 || b ≤ 0 || c ≤ 0 then invalid "a box's sides must be above zero"
  put (block o3 (vec a b c)) f.place

def cylinder (f : Frame) (r h : Rat) : Out Solid := do
  if r ≤ 0 || h ≤ 0 then invalid "a cylinder's radius and height must be above zero"
  put (Solid.cylinder o3 (vec 0 0 h) r) f.place

def sphere (f : Frame) (r : Rat) : Out Solid := do
  if r ≤ 0 then invalid "a ball's radius must be above zero"
  put (ball o3 r) f.place

def torus (f : Frame) (major minor : Rat) : Out Solid := do
  if minor ≤ 0 then invalid "a ring's tube must be wider than nothing"
  if minor > major then invalid "a ring's tube wider than its ring crosses its axis"
  put (ring o3 (vec 0 0 1) major minor) f.place

def cone (f : Frame) (bottom top h : Rat) : Out Solid := do
  if h ≤ 0 then invalid "a cone's height must be above zero"
  if bottom < 0 || top < 0 then invalid "a cone's radii must not be below zero"
  if bottom = 0 && top = 0 then invalid "a cone with no radius at either end"
  let s := if bottom > top then frustum o3 (vec 0 0 h) bottom top
    else if top > bottom then frustum (vec 0 0 h) o3 top bottom
    else Solid.cylinder o3 (vec 0 0 h) bottom
  put s f.place

/-! ### Profiles -/

inductive Seg where
  | line (a b : Rat × Rat)
  | arc (c : Rat × Rat) (r start sweep : Rat)
  /-- A segment leancad has no curve for, by its name. -/
  | other (kind : String)
deriving Inhabited

abbrev Loop := List Seg

def p2 (a : Rat × Rat) : P2 := (Surd.ofRat a.1, Surd.ofRat a.2)

/-- The point of an arc at an angle, by its own centre and radius: on its circle exactly. -/
def arcPoint (c : Rat × Rat) (r angle : Rat) : P2 :=
  let (co, si) := degrees (degOf angle)
  (Surd.ofRat c.1 + Surd.ofRat r * co, Surd.ofRat c.2 + Surd.ofRat r * si)

/-- `10·ε` (10⁻⁶ mm), the linear tolerance the adapter declares in `hello`: points nearer than it
are one. A point names an edge or face within it, and a loop's arc centre is read where its lines
put it within it. -/
def tenEps : Float := 1e-6

/-- The points where the circles about `c` and `c'` of radii `r` and `r'` cross. -/
def crossings (c c' : Rat × Rat) (r r' : Rat) : List P2 := Id.run do
  let D := (c'.1 - c.1, c'.2 - c.2)
  let d2 := D.1 * D.1 + D.2 * D.2
  if d2 == 0 then return []
  -- The crossings lie at `a` along the line of centres and `±h` square to it, as fractions of its length.
  let a := (r * r - r' * r' + d2) / (2 * d2)
  let some h := (Surd.ofRat (r * r / d2 - a * a)).root? | return []
  let at_ := fun (h : Surd) => (Surd.ofRat (c.1 + a * D.1) - h * Surd.ofRat D.2, Surd.ofRat (c.2 + a * D.2) + h * Surd.ofRat D.1)
  return [at_ h, at_ (-h)]

/-- Of the points where the circles about `c` and `c'` of radii `r` and `r'` cross, the one within `tenEps` of
`near`, if there is one. -/
def crossing (c c' : Rat × Rat) (r r' : Rat) (near : P2) : Option P2 :=
  (crossings c c' r r').find? fun x =>
    F3.len ⟨Surd.float x.1 - Surd.float near.1, Surd.float x.2 - Surd.float near.2, 0⟩ ≤ tenEps

/-- A loop as an outline: where it starts and its legs. A corner at an arc is where the arc's own
numbers put it, or where its circle crosses the circle of an arc before it, if that is within
`tenEps`; one between two lines is their point. An arc that runs smoothly, to within `tenEps`,
into the segments on both sides of it, lines or arcs, touches them exactly: each line beside it
runs along an exact direction near its own, and the arc's centre is where the segments beside it,
moved in or out by its radius, cross, if that is within `tenEps` of its written centre. Of two
such arcs side by side, the smaller moves. A whole circle is its two halves. -/
def outline (l : Loop) : Out (P2 × List Leg) := do
  for s in l do
    if let .other k := s then unsupported s!"a `{k}` segment: leancad's outlines are of lines and circular arcs"
  match l with
  | [] => invalid "a loop with no segment"
  | [.arc c r start sweep] =>
    if sweep.abs < fullTurn then invalid "a loop of one arc that does not close"
    let p := arcPoint c r start
    let q : P2 := (Surd.ofRat (2 * c.1) - p.1, Surd.ofRat (2 * c.2) - p.2)
    -- (Round either way it is the same disc.)
    return (p, [.arc (p2 c) true q, .arc (p2 c) true p])
  | _ =>
    let n := l.length
    let a := l.toArray
    let own := fun (i : Nat) => match a[i]!, a[(i + n - 1) % n]! with
      | .arc c r start _, .arc c' r' _ _ =>
        let p := arcPoint c r start
        (crossing c' c r' r p).getD p
      | .arc c r start _, _ => arcPoint c r start
      | .line p _, .arc c r start sweep => arcPoint c r (start + sweep)
      | .line p _, _ => p2 p
      | .other _, _ => (0, 0)
    let prev := fun (i : Nat) => (i + n - 1) % n
    let next := fun (i : Nat) => (i + 1) % n
    let far := fun (x : P2) (y : Rat × Rat) =>
      F3.len ⟨Surd.float x.1 - y.1.float, Surd.float x.2 - y.2.float, 0⟩
    -- Each arc's centre and its radius signed by its turn: its centre lies that far to the left of
    -- its way.
    let circle := fun (i : Nat) => match a[i]! with
      | .arc c r _ sweep => some (c, if sweep > 0 then r else -r)
      | _ => none
    -- Whether the segments `i` and the one after it run on into each other smoothly, to within
    -- `tenEps`: where a line touches an arc, its distance from the arc's centre is the radius, and
    -- where two arcs touch, their centres are as far apart as their radii differ.
    let smooth := fun (i : Nat) => match a[i]!, a[next i]! with
      | .line p q, .arc c r _ sweep | .arc c r _ sweep, .line p q =>
        let d := (q.1 - p.1, q.2 - p.2)
        let off := (d.1 * (c.2 - p.2) - d.2 * (c.1 - p.1)).float / (d.1 * d.1 + d.2 * d.2).float.sqrt
        (off - (if sweep > 0 then r else -r).float).abs ≤ tenEps
      | .arc c r _ sweep, .arc c' r' _ sweep' =>
        let (ρ, ρ') := (if sweep > 0 then r else -r, if sweep' > 0 then r' else -r')
        ρ != ρ' && ((far (p2 c) c') - (ρ - ρ').float.abs).abs ≤ tenEps
      | _, _ => false
    -- An arc that runs smoothly into both segments beside it takes its centre from them, unless an
    -- arc beside it that does the same is smaller.
    let both := fun (i : Nat) => (a[i]! matches .arc ..) && smooth (prev i) && smooth i
    let radius := fun (i : Nat) => match a[i]! with | .arc _ r _ _ => r | _ => 0
    let solved := fun (i : Nat) => both i && [prev i, next i].all fun k => !both k || radius i < radius k
    -- Each line's exact direction, as its normal to the left, through the end of it that no solved
    -- arc moves, and where it lies along that normal.
    let lineOf := fun (i : Nat) => match a[i]! with
      | .line p q =>
        let ν := degrees (degOf (floatRat (Float.atan2 (q.1 - p.1).float (p.2 - q.2).float)))
        let at_ := if solved (prev i) && !solved (next i) then own (next i) else own i
        some (ν, ν.1 * at_.1 + ν.2 * at_.2)
      | _ => none
    -- The centres that a solved arc may have: where the segments beside it, moved in or out by its
    -- radius, cross. Of them, the one within `tenEps` of its written centre.
    let centre := fun (j : Nat) => do
      let (c, ρ) ← circle j
      let found : List P2 := match lineOf (prev j), lineOf (next j), circle (prev j), circle (next j) with
        | some (u, h), some (v, k), _, _ =>
          let det := u.1 * v.2 - u.2 * v.1
          if det.isZero then [] else
            [(((h + ρ) * v.2 - (k + ρ) * u.2) / det, (u.1 * (k + ρ) - v.1 * (h + ρ)) / det)]
        | some (ν, h), none, _, some (o, σ) | none, some (ν, h), some (o, σ), _ =>
          -- On the line `ν · x = h + ρ`, the points as far from `o` as `σ - ρ`.
          let g := h + Surd.ofRat ρ
          let w := (Surd.ofRat o.1 - g * ν.1, Surd.ofRat o.2 - g * ν.2)
          let t := ν.1 * w.2 - ν.2 * w.1
          match (t * t - (w.1 * w.1 + w.2 * w.2) + Surd.ofRat ((σ - ρ) * (σ - ρ))).root? with
          | some e => [t + e, t - e].map fun t => (g * ν.1 - t * ν.2, g * ν.2 + t * ν.1)
          | none => []
        | none, none, some (o, σ), some (o', σ') => crossings o o' (σ - ρ).abs (σ' - ρ).abs
        | _, _, _, _ => []
      found.find? (far · c ≤ tenEps)
    -- Where each segment starts, and the centre of each arc.
    let centres : List (Option P2) := (List.range n).map fun i => if solved i then centre i else none
    let centreOf := fun (i : Nat) => match centres[i]!, circle i with
      | some o, some (_, ρ) => some (o, ρ)
      | none, some (c, ρ) => some (p2 c, ρ)
      | _, none => none
    let startOf := fun (j : Nat) =>
      let i := prev j
      match centres[i]!, centres[j]!, a[i]!, a[j]! with
      -- Where a line touches a solved arc: the foot of its centre.
      | some o, _, _, .line .. | _, some o, .line .., _ =>
        let k := if (a[i]! matches .line ..) then i else j
        let ρ := Surd.ofRat ((circle (if k == i then j else i)).map (·.2) |>.getD 0)
        match lineOf k with
        | some (ν, _) => (o.1 - ρ * ν.1, o.2 - ρ * ν.2)
        | none => own j
      -- Where two arcs touch, one of them solved: on the line of their centres.
      | some _, _, .arc .., .arc .. | _, some _, .arc .., .arc .. =>
        match centreOf i, centreOf j with
        | some (o, ρ), some (o', ρ') =>
          let k := Surd.ofRat (ρ / (ρ - ρ'))
          (o.1 - k * (o.1 - o'.1), o.2 - k * (o.2 - o'.2))
        | _, _ => own j
      | _, _, _, _ => own j
    let legs := (List.range n).map fun i =>
      let e := startOf ((i + 1) % n)
      match a[i]!, centreOf i with
      | .arc _ _ _ sweep, some (o, _) => Leg.arc o (sweep > 0) e
      | _, _ => Leg.to e
    return (startOf 0, legs)

/-- The outline and holes of a profile, each as a solid made by `make`: the outline less its
holes. -/
def profiled (profile : List Loop) (make : P2 → List Leg → Out Solid) : Out Solid := do
  match profile with
  | [] => invalid "a profile with no loop"
  | outer :: holes =>
    let (p, legs) ← outline outer
    let body ← make p legs
    let cut ← holes.mapM fun h => do let (p, legs) ← outline h; make p legs
    return cuts body cut

def extrude (f : Frame) (profile : List Loop) (h : Rat) : Out Solid := do
  if h ≤ 0 then invalid "an extrusion's height must be above zero"
  put (← profiled profile fun p legs => pure (extrudePath p legs 0 h)) f.place

/-- What lies from `+x` round to the angle (cosine and sine) about the z axis, any part of a turn. -/
def wedge (c s : Surd) : Solid :=
  let from_ := prim [(.plane (vec 0 (-1) 0) 0, false)] none
  let to := prim [(.plane (vec (-s) c 0) 0, false)] none
  if s.sign ≥ 0 then from_ ∩ to else from_ ∪ to

/-- Whether a loop reaches across the axis it is turned about, `x < 0`: at a corner, or where an
arc passes the way of `-x`. -/
def acrossAxis (l : Loop) : Bool :=
  l.any fun
    | .line a b => a.1 < 0 || b.1 < 0
    | .arc c r start sweep =>
      let (a, b) := (start.float, (start + sweep).float)
      let (lo, hi) := (min a b, max a b)
      let pi := 3.141592653589793
      -- (The turns at which it points along -x, from lo to hi.)
      let k := ((lo - pi) / (2 * pi)).ceil
      let passes := pi + 2 * pi * k ≤ hi
      (passes && c.1 < r) || (arcPoint c r start).1.sign < 0 || (arcPoint c r (start + sweep)).1.sign < 0
    | .other _ => false

def revolve (f : Frame) (profile : List Loop) (angle : Rat) : Out Solid := do
  if angle ≤ 0 then invalid "a revolution's angle must be above zero"
  if profile.any acrossAxis then invalid "a profile that crosses the axis it is turned about"
  let whole ← profiled profile fun p legs => lift (revolvePath p legs)
  let s := if angle ≥ fullTurn then whole else
    let (c, s) := degrees (degOf angle)
    whole ∩ wedge c s
  put s f.place

/-! ### Naming edges and faces by points

A point names the edge or face of a solid's boundary within `10·ε` (10⁻⁶ mm) of it: by the
distance from the point to the edge's curve between its ends, or to the face's surface. -/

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

/-- How far a point is from an edge, between its ends. -/
def edgeDistance (e : Edge) (q : F3) : Float :=
  match e.curve, e.ends with
  | .line p v, ends =>
    let (p, v) := (P3.float p, P3.float v)
    let (a, b) : Float × Float := match ends with
      | some (.t x, .t y) => (Surd.float x, Surd.float y)
      | _ => (-1e300, 1e300)
    let t := max a (min b ((V3.dot (sub3 q p) v) / V3.dot v v))
    F3.len (sub3 (p + V3.smul t v) q)
  | .circle c _ u w _, ends | .ellipse c u w, ends =>
    let (c, u, w) := (P3.float c, P3.float u, P3.float w)
    let f := fun (t : Float) => c + V3.smul t.cos u + V3.smul t.sin w
    let (a, b) := match ends with
      | some (.turn x y, .turn x' y') =>
        let a := Float.atan2 (Surd.float y) (Surd.float x)
        let b := Float.atan2 (Surd.float y') (Surd.float x')
        (a, if b ≤ a then b + twoPi else b)
      | _ => (0, twoPi)
    nearestOn f q a b
  | .bow c u w back, ends =>
    let (c, u, w) := (P3.float c, P3.float u, P3.float w)
    let f := fun (t : Float) => c + V3.smul t u + V3.smul (if back then 1 / t else t * t) w
    match ends with
    | some (.t x, .t y) => let (a, b) := (Surd.float x, Surd.float y); nearestOn f q (min a b) (max a b)
    | _ => F3.len (sub3 c q)
  | .traced g, some (.t x, .t y) =>
    let (a, b) := (Surd.float x, Surd.float y)
    nearestOn (fun t => (g.at_ t).1) q (min a b) (max a b)
  | .traced g, _ =>
    let n := g.knots.length
    nearestOn (fun t => (g.at_ t).1) q 0 (if n = 0 then 1 else (n - 1).toFloat)
  | .cube c v w k, some (.t x, .t y) =>
    let (c, v, w, k) := (P3.float c, P3.float v, P3.float w, Surd.float k)
    let (a, b) := (Surd.float x, Surd.float y)
    nearestOn (fun t => c + V3.smul (t * t) v + V3.smul (t * (t * t + k)) w) q (min a b) (max a b)
  | g@(.beside ..), ends =>
    let f := fun (t : Float) => P3.float (g.point (.turn (Surd.ofRat (floatRat t.cos)) (Surd.ofRat (floatRat t.sin))))
    let (a, b) := match ends with
      | some (.turn x y, .turn x' y') =>
        let a := Float.atan2 (Surd.float y) (Surd.float x)
        let b := Float.atan2 (Surd.float y') (Surd.float x')
        (a, if b ≤ a then b + twoPi else b)
      | _ => (0, twoPi)
    nearestOn f q a b
  | .crossed _ _ al, some (x, y) =>
    match al.floatPiece x y with
    | some on => nearestOn on q 0 1
    | none => 1e300
  | g, ends => match ends with
    | some (x, y) => min (F3.len (sub3 (P3.float (g.point x)) q)) (F3.len (sub3 (P3.float (g.point y)) q))
    | none => 1e300

/-- The edge of a boundary a point names: the nearest within `10·ε`. -/
def edgeAt (b : Brep) (p : P3) : Out Edge := do
  let q := P3.float p
  let near := b.edges.filterMap fun e => let d := edgeDistance e q; if d ≤ tenEps then some (e, d) else none
  match near.foldl (fun (acc : Option (Edge × Float)) x => match acc with
      | some y => if x.2 < y.2 then some x else some y
      | none => some x) none with
  | some (e, _) => return e
  | none => invalid s!"no edge passes within 1e-6 of {p}"

/-- The test `corners'` takes for the edges some points name. -/
def edgesAt (b : Brep) (points : List P3) : Out (P3 → Bool) := do
  let marks ← points.mapM fun p => do return (← edgeAt b p).mark
  return fun p => marks.any (· == p)

/-- How far a point is from a surface. -/
def surfDistance (s : Surf) (q : F3) : Float :=
  let axial := fun (c a : P3) =>
    let w := sub3 q (P3.float c)
    let a := F3.unit (P3.float a)
    let h := V3.dot w a
    (h, F3.len (sub3 w (V3.smul h a)), w)
  match s with
  | .plane n d => (V3.dot (P3.float n) q - Surd.float d).abs / F3.len (P3.float n)
  | .sphere c r2 => (F3.len (sub3 q (P3.float c)) - (Surd.float r2).sqrt).abs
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

/-- The surfaces of a boundary's faces, each with whether its face looks out of it. -/
def faceSurfaces (b : Brep) : List (Surf × Bool) :=
  let faces := (b.edges.flatMap fun e => e.uses.map fun u => (u.surf, u.out)) ++ b.whole
  let faces := faces.foldl (fun acc f => if acc.any (·.1 == f.1) then acc else acc ++ [f]) []
  faces.filterMap fun (i, out) => (b.surfs[i]?).map (·, out)

/-- The face a point names, as its surface and whether it looks out of it. A point within `10·ε`
of more than one, as on an edge, is not taken. -/
def faceAt (b : Brep) (p : P3) : Out (Surf × Bool) := do
  let q := P3.float p
  match (faceSurfaces b).filter fun (s, _) => surfDistance s q ≤ tenEps with
  | [one] => return one
  | [] => invalid s!"no face passes within 1e-6 of {p}"
  | l => unsupported s!"{p} lies on {l.length} faces, and leancad names a face by its surface"

def facesAt (b : Brep) (points : List P3) : Out (List (Surf × Bool)) := points.mapM (faceAt b)

def onAny (l : List (Surf × Bool)) (s : Surf) : Bool := l.any fun (t, _) => (t.same s).isSome

/-! ### Blends -/

/-- The cosine of `chain_angle` as the API sets it by default, 5° (doc/api.md, "a blend runs along the whole chain of
its edge"), to a double's precision. A kink this near the limit may stop the chain or not, as the API allows. -/
def chainCos : Rat := 9961946980917455 / 10000000000000000

def fillet (s : Solid) (edges : List P3) (r : Rat) : Out Solid := do
  if r ≤ 0 then invalid "a fillet's radius must be above zero"
  let pick ← edgesAt (← lift (Brep.make s)) edges
  lift (s.filleted pick r chainCos)

def chamfer (s : Solid) (edges : List P3) (d : Rat) : Out Solid := do
  if d ≤ 0 then invalid "a chamfer's distance must be above zero"
  let pick ← edgesAt (← lift (Brep.make s)) edges
  lift (s.bevelled pick (fun _ => false) (.two d d))

def chamferTwo (s : Solid) (edge face : P3) (d1 d2 : Rat) : Out Solid := do
  if d1 ≤ 0 || d2 ≤ 0 then invalid "a chamfer's distances must be above zero"
  let b ← lift (Brep.make s)
  let pick ← edgesAt b [edge]
  let first ← faceAt b face
  lift (s.bevelled pick (onAny [first]) (.two d1 d2))

def chamferDistances (s : Solid) (edges : List P3) (ds : List Rat) : Out Solid := do
  if edges.length != ds.length then invalid "one distance for each point"
  if ds.any (· ≤ 0) then invalid "a chamfer's distance must be above zero"
  let b ← lift (Brep.make s)
  let l ← (edges.zip ds).mapM fun (p, d) => do return ((Bevel.two d d), ← edgesAt b [p])
  lift (s.bevelledEach l (fun _ => false))

/-! ### Changing a solid -/

def offset (s : Solid) (d : Rat) : Out Solid := do
  if d ≤ 0 then invalid "an offset's distance must be above zero"
  lift (s.grown d)

def offsetFaces (s : Solid) (faces : List P3) (d : Rat) : Out Solid := do
  let named ← facesAt (← lift (Brep.make s)) faces
  lift (s.edited fun t => match named.find? fun (f, _) => (f.same t).isSome with
    | some (_, out) => Solid.Surf.out t (if out then d else -d)
    | none => .ok (some t))

def deleteFaces (s : Solid) (faces : List P3) : Out Solid := do
  let named ← facesAt (← lift (Brep.make s)) faces
  lift (s.edited fun t => .ok (if onAny named t then none else some t))

def moveFaces (s : Solid) (faces : List P3) (m : Place) : Out Solid := do
  let named ← facesAt (← lift (Brep.make s)) faces
  lift (s.edited fun t => do
    if !onAny named t then return some t
    match ← (Solid.prim [(t, false)] none).placed m.o m.i m.j m.k with
    | .prim [(t, _)] _ => return some t
    | _ => throw "a surface moved")

def shell (s : Solid) (openFaces : List P3) (t : Rat) : Out Solid := do
  if t ≤ 0 then invalid "a shell's thickness must be above zero"
  let named ← facesAt (← lift (Brep.make s)) openFaces
  lift (s.shell t (onAny named))

/-- A rational unit vector at a direction given to rounding: itself where it is one exactly, else
by its stereographic place rounded to the grid. -/
def unitOf (v : R3) : P3 :=
  if dotR v v == 1 then toP3 v else
  let (x, y, z) := fl v
  let l := lenF (x, y, z)
  let (x, y, z) := (x / l, y / l, z / l)
  let k := 1 + z.abs
  let g := fun (t : Float) => (floatRat (t / k * grid).round) / floatRat grid
  let (a, b) := (g x, g y)
  let n := 1 + a * a + b * b
  let w := (1 - a * a - b * b) / n
  vec (2 * a / n) (2 * b / n) (if z < 0 then -w else w)

def draft (s : Solid) (faces : List P3) (origin : P3) (pull : R3) (angle : Rat) : Out Solid := do
  if angle ≤ 0 || angle ≥ fullTurn / 4 then invalid "a draft's angle must lie between 0 and a quarter turn"
  let named ← facesAt (← lift (Brep.make s)) faces
  let pull := unitOf pull
  let (c, sn) := degrees (degOf angle)
  lift (s.drafted (onAny named) pull (pull.dot origin) c sn)

/-! ### Queries -/

/-- The measures of a solid's boundary, as its STEP file has it. -/
def measure (b : Brep) : Out Report := lift b.measure

/-- Where each point lies: `in` and `out` by the recipe itself, `on` within `ε` of a face. -/
def classify (s : Solid) (b : Brep) (points : List P3) : List String :=
  let faces := faceSurfaces b
  points.map fun p =>
    let q := P3.float p
    let inside := s.holds p
    if inside && faces.any fun (f, _) => surfDistance f q ≤ 1e-7 then
      -- (On a face's surface within the solid's closure: on its boundary if just beside it is out.)
      "on"
    else if inside then "in" else "out"

/-- What leancad's checker finds wrong with a boundary. -/
def check (b : Brep) : List String :=
  if b.closed then [] else ["an edge without a face on each side"]

end LeanKernel.Api
