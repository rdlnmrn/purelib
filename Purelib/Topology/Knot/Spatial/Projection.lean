module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Decomposition
public import Purelib.Data.Fin.Bijection.Iteration
public import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rotations.Basic
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Diagram.Reidemeister
public import Purelib.Topology.Knot.Invariants.Jones
public import Purelib.Topology.Knot.Spatial.BraidClosure
public import Purelib.Topology.Knot.Spatial.Polygon
public import Purelib.Topology.Knot.Spatial.RationalGeometry
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Generic rational projection from embedded 3D spatial links to `LinkDiagram`

Defines right-handed rational viewing axes `RationalProjectionAxis` (including square-root-free
rational Gram–Schmidt orthogonal frame construction from any nonzero viewing vector), exact
`2 × 2` rational Cramer's rule crossing detection, a decidable regular-projection predicate
`isRegularProjection`, and the executable functor `projectToDiagram : SpatialLink → LinkDiagram`.

Proves exact `SO(3, ℚ)` invariance `projectToDiagram (applyRotationLink R L) (rotateAxis R ax) =
projectToDiagram L ax`, exact 2D Cramer intersection soundness, and lift of diagrammatic
Reidemeister invariants (`Jones.jones`, `LinkDiagram.componentCount`) to 3D rational links.
-/

namespace Purelib.Topology.Knot.Spatial.Projection

open Purelib.Data.Fin.Bijection
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rotations
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Spatial.BraidClosure
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.RationalGeometry

public section

set_option genInjectivity false

/-! ## Rational viewing axes and 2D screen projection -/

/-- A right-handed rational viewing frame `(axisU, axisV, view)` in `ℚ³` (no unit-length
normalization required; `orient3 0 axisU axisV view > 0`). -/
structure RationalProjectionAxis where
  /-- Horizontal screen-plane basis vector in `ℚ³`. -/ axisU : Point3
  /-- Vertical screen-plane basis vector in `ℚ³`. -/ axisV : Point3
  /-- Rational viewing direction (height axis) in `ℚ³`. -/ view : Point3
  /-- Right-handedness certificate `orient3 0 axisU axisV view > 0`. -/
  rightHanded : (0 : Rational) < orient3 (Point3.ofInt 0 0 0) axisU axisV view

/-- Standard `z`-axis projection `(eX, eY, eZ)`. -/
@[expose] def axisZ : RationalProjectionAxis where
  axisU := Point3.eX
  axisV := Point3.eY
  view := Point3.eZ
  rightHanded := by decide

/-- Standard `x`-axis projection `(eY, eZ, eX)`. -/
@[expose] def axisX : RationalProjectionAxis where
  axisU := Point3.eY
  axisV := Point3.eZ
  view := Point3.eX
  rightHanded := by decide

/-- Standard `y`-axis projection `(eZ, eX, eY)`. -/
@[expose] def axisY : RationalProjectionAxis where
  axisU := Point3.eZ
  axisV := Point3.eX
  view := Point3.eY
  rightHanded := by decide

/-- Oblique rational viewing axis `((1, 0, 0), (0, 3, 2), (0, -2, 3))` resolving `spatialClosure`
return arcs cleanly. -/
@[expose] def obliqueBraidAxis : RationalProjectionAxis where
  axisU := Point3.ofInt 1 0 0
  axisV := Point3.ofInt 0 3 2
  view := Point3.ofInt 0 (-2) 3
  rightHanded := by decide

/-- Second oblique rational viewing axis `((1, 0, 0), (0, 5, 3), (0, -3, 5))`. -/
@[expose] def obliqueBraidAxis2 : RationalProjectionAxis where
  axisU := Point3.ofInt 1 0 0
  axisV := Point3.ofInt 0 5 3
  view := Point3.ofInt 0 (-3) 5
  rightHanded := by decide

/-- Rotate a `RationalProjectionAxis` by any `R ∈ SO(3, ℚ)`. -/
@[expose] def rotateAxis (R : Basic.Rotation Rational) (ax : RationalProjectionAxis) :
    RationalProjectionAxis where
  axisU := applyRotation R ax.axisU
  axisV := applyRotation R ax.axisV
  view := applyRotation R ax.view
  rightHanded := by
    have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
    have h0 : applyRotation R (Point3.ofInt 0 0 0) = Point3.ofInt 0 0 0 := by
      apply Point3.ext
      · unfold applyRotation ofVec3 toVec3 Point3.ofInt
          Purelib.LinearAlgebra.Coordinates3.Matrix3.rowMul
        dsimp only; rw [hZ0]; ring1
      · unfold applyRotation ofVec3 toVec3 Point3.ofInt
          Purelib.LinearAlgebra.Coordinates3.Matrix3.rowMul
        dsimp only; rw [hZ0]; ring1
      · unfold applyRotation ofVec3 toVec3 Point3.ofInt
          Purelib.LinearAlgebra.Coordinates3.Matrix3.rowMul
        dsimp only; rw [hZ0]; ring1
    rw [← h0, applyRotation_orient3]
    exact ax.rightHanded

/-- Square-root-free rational Gram–Schmidt frame from any nonzero viewing vector `v ∈ ℚ³`:
picks a non-collinear coordinate axis `e`, sets `u = v × e` and `w = v × u` (so `(u, w, v)` is
orthogonal and right-handed with `orient3 0 u w v = Q(v) · Q(u) > 0`). -/
@[expose] def axisFromView (view : Point3) (hNe : view ≠ Point3.ofInt 0 0 0) :
    RationalProjectionAxis :=
  let cand : Point3 :=
    if cross view Point3.eX ≠ Point3.ofInt 0 0 0 then Point3.eX else Point3.eY
  let u : Point3 := cross view cand
  let v : Point3 := cross view u
  { axisU := u
    axisV := v
    view := view
    rightHanded := by
      have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
      have hDot : Point3.dot view u = 0 := by
        dsimp only [u]
        unfold Point3.dot cross
        dsimp only; ring1
      have hDet : orient3 (Point3.ofInt 0 0 0) u v view = quadrance view * quadrance u := by
        have hGen : orient3 (Point3.ofInt 0 0 0) u v view =
            quadrance view * quadrance u - Point3.dot view u * Point3.dot view u := by
          dsimp only [v]
          unfold orient3 quadrance Point3.dot Point3.sub Point3.ofInt cross
          dsimp only; rw [hZ0]; ring1
        rw [hGen, hDot]; ring1
      rw [hDet]
      have huNe : u ≠ Point3.ofInt 0 0 0 := by
        dsimp only [u, cand]
        cases decEq (cross view Point3.eX) (Point3.ofInt 0 0 0) with
        | isFalse hX => rw [ite_eq_left hX]; exact hX
        | isTrue hX =>
            rw [ite_eq_right (fun h => h hX)]
            intro hY
            apply hNe
            have hZ1 : Cast.fromInt 1 = (1 : Rational) := by decide
            have hy : view.y = 0 := by
              have h := congrArg Point3.z hX
              unfold cross Point3.eX Point3.ofInt at h
              dsimp only at h; rw [hZ0, hZ1] at h
              have h1 : view.y = -(view.x * 0 - view.y * 1) := by ring1
              rw [h1, h]; ring1
            have hz : view.z = 0 := by
              have h := congrArg Point3.y hX
              unfold cross Point3.eX Point3.ofInt at h
              dsimp only at h; rw [hZ0, hZ1] at h
              have h1 : view.z = view.z * 1 - view.x * 0 := by ring1
              rw [h1, h]
            have hx : view.x = 0 := by
              have h := congrArg Point3.z hY
              unfold cross Point3.eY Point3.ofInt at h
              dsimp only at h; rw [hZ0, hZ1] at h
              have h1 : view.x = view.x * 1 - view.y * 0 := by ring1
              rw [h1, h]
            exact Point3.ext (hx.trans hZ0.symm) (hy.trans hZ0.symm) (hz.trans hZ0.symm)
      have hqv : 0 < quadrance view := quadrance_pos_of_ne_zero hNe
      have hqu : 0 < quadrance u := quadrance_pos_of_ne_zero huNe
      have hLe := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hqu.1 hqv.1
      have hz : quadrance view * 0 = 0 := by ring1
      rw [hz] at hLe
      have hqvNe : quadrance view ≠ 0 := fun h => hqv.2 (h ▸ Order.Basic.le_refl (0 : Rational))
      have hquNe : quadrance u ≠ 0 := fun h => hqu.2 (h ▸ Order.Basic.le_refl (0 : Rational))
      exact ⟨hLe, fun hGe => mul_ne_zero_direct hqvNe hquNe (Order.Basic.le_antisymm _ _ hGe hLe)⟩ }

/-- The rational Gram–Schmidt frame `axisFromView view hNe` is mutually orthogonal:
`u · v = 0`, `u · view = 0`, and `v · view = 0`. -/
theorem axisFromView_orthogonal (view : Point3) (hNe : view ≠ Point3.ofInt 0 0 0) :
    let ax := axisFromView view hNe
    Point3.dot ax.axisU ax.axisV = 0 ∧
    Point3.dot ax.axisU ax.view = 0 ∧
    Point3.dot ax.axisV ax.view = 0 := by
  dsimp only [axisFromView]
  refine ⟨?_, ?_, ?_⟩
  · unfold Point3.dot cross; ring1
  · unfold Point3.dot cross; ring1
  · unfold Point3.dot cross; ring1

/-- Project a 3D rational point to 2D rational screen coordinates `(axisU · p, axisV · p)`. -/
@[expose] def project2D (ax : RationalProjectionAxis) (p : Point3) : Rational × Rational :=
  (Point3.dot ax.axisU p, Point3.dot ax.axisV p)

/-- Rational height `view · p` along the viewing axis. -/
@[expose] def height (ax : RationalProjectionAxis) (p : Point3) : Rational :=
  Point3.dot ax.view p

/-- `project2D` is invariant under simultaneous `SO(3, ℚ)` rotation of point and viewing axis. -/
theorem project2D_rotation (R : Basic.Rotation Rational) (ax : RationalProjectionAxis) (p : Point3) :
    project2D (rotateAxis R ax) (applyRotation R p) = project2D ax p := by
  unfold project2D rotateAxis
  rw [applyRotation_dot, applyRotation_dot]

/-- `height` is invariant under simultaneous `SO(3, ℚ)` rotation of point and viewing axis. -/
theorem height_rotation (R : Basic.Rotation Rational) (ax : RationalProjectionAxis) (p : Point3) :
    height (rotateAxis R ax) (applyRotation R p) = height ax p :=
  applyRotation_dot R ax.view p

/-! ## Exact 2D rational Cramer's rule crossing solver -/

/-- 2D cross product (determinant) `u₁ v₂ - u₂ v₁`. -/
@[expose] def cross2D (u v : Rational × Rational) : Rational :=
  u.1 * v.2 - u.2 * v.1

/-- 2D coordinatewise subtraction. -/
@[expose] def sub2D (a b : Rational × Rational) : Rational × Rational :=
  (a.1 - b.1, a.2 - b.2)

/-- 2D dot product. -/
@[expose] def dot2D (u v : Rational × Rational) : Rational :=
  u.1 * v.1 + u.2 * v.2

/-- Exact 2D Cramer's rule soundness: if `det = cross2D d₁ d₂ ≠ 0`, then
`s = cross2D (p₂ - p₁) d₂ / det` and `t = cross2D (p₂ - p₁) d₁ / det` satisfy
`p₁ + s · d₁ = p₂ + t · d₂`. -/
theorem cramer2D_hit (p₁ d₁ p₂ d₂ : Rational × Rational) (hDet : cross2D d₁ d₂ ≠ 0) :
    let dp := sub2D p₂ p₁
    let s := cross2D dp d₂ / cross2D d₁ d₂
    let t := cross2D dp d₁ / cross2D d₁ d₂
    (p₁.1 + s * d₁.1 = p₂.1 + t * d₂.1) ∧ (p₁.2 + s * d₁.2 = p₂.2 + t * d₂.2) := by
  set det := cross2D d₁ d₂
  set dp := sub2D p₂ p₁
  constructor
  · apply mul_right_cancel_of_ne hDet
    have hL : (p₁.1 + cross2D dp d₂ / det * d₁.1) * det =
        p₁.1 * det + (cross2D dp d₂ / det * det) * d₁.1 := by ring1
    have hR : (p₂.1 + cross2D dp d₁ / det * d₂.1) * det =
        p₂.1 * det + (cross2D dp d₁ / det * det) * d₂.1 := by ring1
    rw [hL, hR, div_mul_cancel_of_ne _ _ hDet, div_mul_cancel_of_ne _ _ hDet]
    dsimp only [det, dp]; unfold cross2D sub2D; ring1
  · apply mul_right_cancel_of_ne hDet
    have hL : (p₁.2 + cross2D dp d₂ / det * d₁.2) * det =
        p₁.2 * det + (cross2D dp d₂ / det * det) * d₁.2 := by ring1
    have hR : (p₂.2 + cross2D dp d₁ / det * d₂.2) * det =
        p₂.2 * det + (cross2D dp d₁ / det * det) * d₂.2 := by ring1
    rw [hL, hR, div_mul_cancel_of_ne _ _ hDet, div_mul_cancel_of_ne _ _ hDet]
    dsimp only [det, dp]; unfold cross2D sub2D; ring1

/-- Exact 2D Cramer's rule uniqueness: when `cross2D d₁ d₂ ≠ 0`, any solution `(s', t')` of
`p₁ + s' · d₁ = p₂ + t' · d₂` equals the Cramer solution `(s, t)`. -/
theorem cramer2D_unique (p₁ d₁ p₂ d₂ : Rational × Rational) (hDet : cross2D d₁ d₂ ≠ 0)
    (s' t' : Rational)
    (hx : p₁.1 + s' * d₁.1 = p₂.1 + t' * d₂.1)
    (hy : p₁.2 + s' * d₁.2 = p₂.2 + t' * d₂.2) :
    s' = cross2D (sub2D p₂ p₁) d₂ / cross2D d₁ d₂ ∧
    t' = cross2D (sub2D p₂ p₁) d₁ / cross2D d₁ d₂ := by
  set det := cross2D d₁ d₂
  constructor
  · apply mul_right_cancel_of_ne hDet
    rw [div_mul_cancel_of_ne _ _ hDet]
    have h1 : (p₁.1 + s' * d₁.1) * d₂.2 - (p₁.2 + s' * d₁.2) * d₂.1 =
        (p₂.1 + t' * d₂.1) * d₂.2 - (p₂.2 + t' * d₂.2) * d₂.1 := by rw [hx, hy]
    have hL : s' * det = ((p₁.1 + s' * d₁.1) * d₂.2 - (p₁.2 + s' * d₁.2) * d₂.1) -
        (p₁.1 * d₂.2 - p₁.2 * d₂.1) := by dsimp only [det]; unfold cross2D; ring1
    have hR : ((p₂.1 + t' * d₂.1) * d₂.2 - (p₂.2 + t' * d₂.2) * d₂.1) -
        (p₁.1 * d₂.2 - p₁.2 * d₂.1) = cross2D (sub2D p₂ p₁) d₂ := by
      unfold cross2D sub2D; ring1
    rw [hL, h1, hR]
  · apply mul_right_cancel_of_ne hDet
    rw [div_mul_cancel_of_ne _ _ hDet]
    have h1 : (p₁.1 + s' * d₁.1) * d₁.2 - (p₁.2 + s' * d₁.2) * d₁.1 =
        (p₂.1 + t' * d₂.1) * d₁.2 - (p₂.2 + t' * d₂.2) * d₁.1 := by rw [hx, hy]
    have hL : t' * det = ((p₁.1 * d₁.2 - p₁.2 * d₁.1) -
        ((p₂.1 + t' * d₂.1) * d₁.2 - (p₂.2 + t' * d₂.2) * d₁.1)) +
        cross2D (sub2D p₂ p₁) d₁ := by dsimp only [det]; unfold cross2D sub2D; ring1
    have hR : (p₁.1 * d₁.2 - p₁.2 * d₁.1) -
        ((p₁.1 + s' * d₁.1) * d₁.2 - (p₁.2 + s' * d₁.2) * d₁.1) = 0 := by ring1
    rw [hL, ← h1, hR]; ring1

/-- A detected transverse 2D crossing between two directed edges of a spatial link. -/
structure CrossingEvent where
  /-- Component and edge index of the first edge. -/ edge1 : Nat × Nat
  /-- Component and edge index of the second edge. -/ edge2 : Nat × Nat
  /-- Rational parameter `s ∈ (0, 1)` along `edge1`. -/ s : Rational
  /-- Rational parameter `t ∈ (0, 1)` along `edge2`. -/ t : Rational
  /-- `true` when `edge1` passes strictly OVER `edge2`. -/ overIsFirst : Bool
  /-- Oriented crossing sign (`+1` or `-1`). -/ sign : CrossingSign
deriving DecidableEq

/-- Fast 2D bounding-box disjointness check for two closed segments `[p1, q1]` and `[p2, q2]`. -/
@[expose] def bboxesDisjoint2D (p1 q1 p2 q2 : Rational × Rational) : Bool :=
  let maxX1 := if p1.1 ≤ q1.1 then q1.1 else p1.1
  let minX1 := if p1.1 ≤ q1.1 then p1.1 else q1.1
  let maxX2 := if p2.1 ≤ q2.1 then q2.1 else p2.1
  let minX2 := if p2.1 ≤ q2.1 then p2.1 else q2.1
  if decide (maxX1 < minX2) || decide (maxX2 < minX1) then true
  else
    let maxY1 := if p1.2 ≤ q1.2 then q1.2 else p1.2
    let minY1 := if p1.2 ≤ q1.2 then p1.2 else q1.2
    let maxY2 := if p2.2 ≤ q2.2 then q2.2 else p2.2
    let minY2 := if p2.2 ≤ q2.2 then p2.2 else q2.2
    decide (maxY1 < minY2) || decide (maxY2 < minY1)

/-- Detect whether two directed 3D segments have a proper transverse crossing in the 2D projection
with strictly distinct rational heights (using a bounding-box and division-free fast filter). -/
@[expose] def detectEdgeCrossing (ax : RationalProjectionAxis) (id1 id2 : Nat × Nat)
    (seg1 seg2 : Segment3) : Option CrossingEvent :=
  let p1 := project2D ax seg1.start
  let q1 := project2D ax seg1.finish
  let p2 := project2D ax seg2.start
  let q2 := project2D ax seg2.finish
  if bboxesDisjoint2D p1 q1 p2 q2 then none
  else
    let d1 := sub2D q1 p1
    let d2 := sub2D q2 p2
    let det := cross2D d1 d2
    if det = 0 then none
    else
      let dp := sub2D p2 p1
      let n1 := cross2D dp d2
      let n2 := cross2D dp d1
      let inOpen : Bool :=
        if 0 < det then
          decide (0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det)
        else
          decide (det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)
      if inOpen then
        let s := n1 / det
        let t := n2 / det
        let h1 := height ax (seg1.atParam s)
        let h2 := height ax (seg2.atParam t)
        if h1 = h2 then none
        else
          let overIsFirst := decide (h2 < h1)
          let dOver := if overIsFirst then d1 else d2
          let dUnder := if overIsFirst then d2 else d1
          let sign :=
            if cross2D dOver dUnder < 0 then CrossingSign.positive else CrossingSign.negative
          some ⟨id1, id2, s, t, overIsFirst, sign⟩
      else none

/-- Exact `SO(3, ℚ)` invariance of `detectEdgeCrossing`. -/
theorem detectEdgeCrossing_rotation (R : Basic.Rotation Rational) (ax : RationalProjectionAxis)
    (id1 id2 : Nat × Nat) (seg1 seg2 : Segment3) :
    detectEdgeCrossing (rotateAxis R ax) id1 id2
        (applyRotationSegment R seg1) (applyRotationSegment R seg2) =
      detectEdgeCrossing ax id1 id2 seg1 seg2 := by
  unfold detectEdgeCrossing applyRotationSegment
  dsimp only
  rw [project2D_rotation R ax seg1.start, project2D_rotation R ax seg1.finish,
      project2D_rotation R ax seg2.start, project2D_rotation R ax seg2.finish]
  have h1 : ∀ s : Rational, height (rotateAxis R ax)
      (Segment3.atParam ⟨applyRotation R seg1.start, applyRotation R seg1.finish⟩ s) =
      height ax (seg1.atParam s) := by
    intro s
    have hAt : Segment3.atParam ⟨applyRotation R seg1.start, applyRotation R seg1.finish⟩ s =
        applyRotation R (seg1.atParam s) := (applyRotation_atParam R seg1 s).symm
    rw [hAt, height_rotation]
  have h2 : ∀ t : Rational, height (rotateAxis R ax)
      (Segment3.atParam ⟨applyRotation R seg2.start, applyRotation R seg2.finish⟩ t) =
      height ax (seg2.atParam t) := by
    intro t
    have hAt : Segment3.atParam ⟨applyRotation R seg2.start, applyRotation R seg2.finish⟩ t =
        applyRotation R (seg2.atParam t) := (applyRotation_atParam R seg2 t).symm
    rw [hAt, height_rotation]
  rw [h1, h2]

private theorem pr_div_pos_of_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Order.Field.div_pos_direct ha hb

private theorem pr_neg_pos {a : Rational} (ha : a < 0) : (0 : Rational) < -a := by
  have h := Order.Arithmetic.add_lt_add_right_direct ha (-a)
  have hL : a + -a = 0 := by ring1
  have hR : (0 : Rational) + -a = -a := by ring1
  rw [hL, hR] at h; exact h

private theorem pr_sub_pos {a b : Rational} (h : a < b) : (0 : Rational) < b - a :=
  Order.Arithmetic.sub_pos_direct h

private theorem pr_lt_of_sub_pos {a b : Rational} (h : (0 : Rational) < b - a) : a < b :=
  Order.Arithmetic.lt_of_sub_pos_direct h

private theorem pr_div_in_open_unit {n d : Rational} (hd : d ≠ 0)
    (hBounds : (0 < d ∧ 0 < n ∧ n < d) ∨ (d < 0 ∧ d < n ∧ n < 0)) :
    (0 : Rational) < n / d ∧ n / d < 1 := by
  rcases hBounds with ⟨hdPos, hn0, hnd⟩ | ⟨hdNeg, hdn, hn0⟩
  · refine ⟨pr_div_pos_of_pos hn0 hdPos, ?_⟩
    have h1m : 1 - n / d = (d - n) / d := by
      apply mul_right_cancel_of_ne hd
      have hL : (1 - n / d) * d = d - n / d * d := by ring1
      rw [hL, div_mul_cancel_of_ne _ _ hd, div_mul_cancel_of_ne _ _ hd]
    exact pr_lt_of_sub_pos (h1m ▸ pr_div_pos_of_pos (pr_sub_pos hnd) hdPos)
  · have hNegD : (0 : Rational) < -d := pr_neg_pos hdNeg
    have hNegDNe : -d ≠ 0 := fun h => hNegD.2 (h ▸ Order.Basic.le_refl (0 : Rational))
    have hFlip : n / d = (-n) / (-d) := by
      apply mul_right_cancel_of_ne hNegDNe
      rw [div_mul_cancel_of_ne _ _ hNegDNe]
      have h1 : n / d * (-d) = -(n / d * d) := by ring1
      rw [h1, div_mul_cancel_of_ne _ _ hd]
    rw [hFlip]
    refine ⟨pr_div_pos_of_pos (pr_neg_pos hn0) hNegD, ?_⟩
    have h1m : 1 - (-n) / (-d) = (n - d) / (-d) := by
      apply mul_right_cancel_of_ne hNegDNe
      have hL : (1 - (-n) / (-d)) * (-d) = (-d) - (-n) / (-d) * (-d) := by ring1
      rw [hL, div_mul_cancel_of_ne _ _ hNegDNe, div_mul_cancel_of_ne _ _ hNegDNe]; ring1
    exact pr_lt_of_sub_pos (h1m ▸ pr_div_pos_of_pos (pr_sub_pos hdn) hNegD)

/-- **Soundness of `detectEdgeCrossing`**: whenever `detectEdgeCrossing` returns `some ev`,
`ev` records exact interior parameters `0 < ev.s, ev.t < 1` where the two 3D segments project
to the identical 2D screen point with strictly distinct heights, and `ev.overIsFirst = true`
iff `seg1` passes strictly above `seg2`. -/
theorem detectEdgeCrossing_sound {ax : RationalProjectionAxis} {id1 id2 : Nat × Nat}
    {seg1 seg2 : Segment3} {ev : CrossingEvent}
    (hSome : detectEdgeCrossing ax id1 id2 seg1 seg2 = some ev) :
    ev.edge1 = id1 ∧ ev.edge2 = id2 ∧
    (0 : Rational) < ev.s ∧ ev.s < 1 ∧ (0 : Rational) < ev.t ∧ ev.t < 1 ∧
    project2D ax (seg1.atParam ev.s) = project2D ax (seg2.atParam ev.t) ∧
    height ax (seg1.atParam ev.s) ≠ height ax (seg2.atParam ev.t) ∧
    (ev.overIsFirst = true ↔ height ax (seg2.atParam ev.t) < height ax (seg1.atParam ev.s)) := by
  unfold detectEdgeCrossing at hSome
  dsimp only at hSome
  set p1 := project2D ax seg1.start
  set q1 := project2D ax seg1.finish
  set p2 := project2D ax seg2.start
  set q2 := project2D ax seg2.finish
  cases hBB : bboxesDisjoint2D p1 q1 p2 q2 with
  | true => rw [hBB] at hSome; cases hSome
  | false =>
      rw [hBB] at hSome
      set d1 := sub2D q1 p1
      set d2 := sub2D q2 p2
      set det := cross2D d1 d2
      cases decEq det 0 with
      | isTrue hDet0 => rw [ite_eq_left hDet0] at hSome; cases hSome
      | isFalse hDetNe =>
          rw [ite_eq_right hDetNe] at hSome
          set dp := sub2D p2 p1
          set n1 := cross2D dp d2
          set n2 := cross2D dp d1
          set inOpen : Bool :=
            if 0 < det then decide (0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det)
            else decide (det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)
          cases hIn : inOpen with
          | false => rw [hIn] at hSome; cases hSome
          | true =>
              rw [hIn] at hSome
              set s := n1 / det
              set t := n2 / det
              set h1 := height ax (seg1.atParam s)
              set h2 := height ax (seg2.atParam t)
              cases decEq h1 h2 with
              | isTrue hEqH => rw [ite_eq_left hEqH] at hSome; cases hSome
              | isFalse hNeH =>
                  rw [ite_eq_right hNeH] at hSome
                  injection hSome with hEv
                  subst hEv
                  have hBounds : (0 < s ∧ s < 1) ∧ (0 < t ∧ t < 1) := by
                    have hIn' : (if 0 < det then decide (0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det)
                        else decide (det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)) = true := hIn
                    by_cases hDetPos : 0 < det
                    · rw [ite_eq_left hDetPos] at hIn'
                      have ⟨hn1a, hn1b, hn2a, hn2b⟩ := of_decide_eq_true hIn'
                      exact ⟨pr_div_in_open_unit hDetNe (Or.inl ⟨hDetPos, hn1a, hn1b⟩),
                             pr_div_in_open_unit hDetNe (Or.inl ⟨hDetPos, hn2a, hn2b⟩)⟩
                    · rw [ite_eq_right hDetPos] at hIn'
                      have hDetNeg : det < 0 := by
                        cases Order.Basic.le_total (0 : Rational) det with
                        | inl hLe =>
                            exact False.elim (hDetPos ⟨hLe, fun hGe =>
                              hDetNe (Order.Basic.le_antisymm _ _ hGe hLe)⟩)
                        | inr hLe =>
                            exact ⟨hLe, fun hGe => hDetNe (Order.Basic.le_antisymm _ _ hLe hGe)⟩
                      have ⟨hn1a, hn1b, hn2a, hn2b⟩ := of_decide_eq_true hIn'
                      exact ⟨pr_div_in_open_unit hDetNe (Or.inr ⟨hDetNeg, hn1a, hn1b⟩),
                             pr_div_in_open_unit hDetNe (Or.inr ⟨hDetNeg, hn2a, hn2b⟩)⟩
                  have hHit := cramer2D_hit p1 d1 p2 d2 hDetNe
                  have hProjLin : ∀ (seg : Segment3) (u : Rational),
                      project2D ax (seg.atParam u) =
                        ((project2D ax seg.start).1 +
                           u * (sub2D (project2D ax seg.finish) (project2D ax seg.start)).1,
                         (project2D ax seg.start).2 +
                           u * (sub2D (project2D ax seg.finish) (project2D ax seg.start)).2) := by
                    intro seg u
                    apply Prod.ext <;>
                      (unfold project2D sub2D Segment3.atParam Point3.dot Point3.add Point3.scale Point3.sub; ring1)
                  refine ⟨rfl, rfl, hBounds.1.1, hBounds.1.2, hBounds.2.1, hBounds.2.2, ?_, hNeH, ?_⟩
                  · rw [hProjLin seg1 s, hProjLin seg2 t]
                    exact Prod.ext hHit.1 hHit.2
                  · exact ⟨of_decide_eq_true, decide_eq_true⟩

/-! ## Edge enumeration, crossing collection, and regular-projection check -/

/-- Enumerate directed edges of a single polygonal loop as `((compIdx, edgeIdx), seg)`. -/
@[expose] def loopEdgesIndexed (compIdx : Nat) (loop : PolygonalLoop) :
    List ((Nat × Nat) × Segment3) :=
  let n := loop.edgeCount
  let rec go : Nat → List ((Nat × Nat) × Segment3)
    | 0 => []
    | k + 1 =>
        let rest := go k
        if h : k < n then
          rest ++ [((compIdx, k), loop.edge ⟨k, h⟩)]
        else rest
  go n

/-- Enumerate all directed edges across all components of a `SpatialLink`. -/
@[expose] def linkEdgesIndexed (link : SpatialLink) : List ((Nat × Nat) × Segment3) :=
  let rec go (c : Nat) : List PolygonalLoop → List ((Nat × Nat) × Segment3)
    | [] => []
    | loop :: rest => loopEdgesIndexed c loop ++ go (c + 1) rest
  go 0 link.components

/-- Collect all proper `CrossingEvent`s of `(id1, s1)` against a list of later edges. -/
@[expose] def collectCrossingsAgainst (ax : RationalProjectionAxis)
    (id1 : Nat × Nat) (s1 : Segment3) : List ((Nat × Nat) × Segment3) → List CrossingEvent
  | [] => []
  | (id2, s2) :: rest =>
      match detectEdgeCrossing ax id1 id2 s1 s2 with
      | none => collectCrossingsAgainst ax id1 s1 rest
      | some ev => ev :: collectCrossingsAgainst ax id1 s1 rest

/-- Collect all proper pairwise `CrossingEvent`s over an indexed list of directed edges. -/
@[expose] def collectCrossingsAux (ax : RationalProjectionAxis) :
    List ((Nat × Nat) × Segment3) → List CrossingEvent
  | [] => []
  | (id1, s1) :: rest =>
      collectCrossingsAgainst ax id1 s1 rest ++ collectCrossingsAux ax rest

/-- All transverse crossings of a spatial link along `ax`. -/
@[expose] def collectCrossings (link : SpatialLink) (ax : RationalProjectionAxis) :
    List CrossingEvent :=
  collectCrossingsAux ax (linkEdgesIndexed link)

/-- Check whether 2D point `v` lies on closed 2D segment `[p, q]`. -/
@[expose] def pointOnSeg2D (v p q : Rational × Rational) : Bool :=
  let d := sub2D q p
  let dv := sub2D v p
  let c := cross2D dv d
  let dp := dot2D dv d
  let dq := dot2D d d
  decide (c = 0 ∧ 0 ≤ dp ∧ dp ≤ dq)

/-- Check whether two ordered pairs of edge indices are adjacent on the same loop. -/
@[expose] def edgesAdjacent (link : SpatialLink) (id1 id2 : Nat × Nat) : Bool :=
  if id1.1 ≠ id2.1 then false
  else
    match link.components[id1.1]? with
    | none => false
    | some loop =>
        let n := loop.edgeCount
        decide (id1.2 = id2.2 ∨ (id1.2 + 1) % n = id2.2 ∨ (id2.2 + 1) % n = id1.2)

/-- Decidable regular-projection predicate for a rational spatial link along `ax`:
every edge projects non-degenerately, no vertex projects onto any non-incident edge, no two
crossing segments have equal height, and no two crossings on the same edge share the same
parameter `s` (no triple points). -/
@[expose] def isRegularProjection (link : SpatialLink) (ax : RationalProjectionAxis) : Bool :=
  let edges := linkEdgesIndexed link
  let nondegEdges := edges.all (fun (_, s) =>
    let d := sub2D (project2D ax s.finish) (project2D ax s.start)
    decide (d.1 ≠ 0 ∨ d.2 ≠ 0))
  let pairOk : List ((Nat × Nat) × Segment3) → Bool :=
    let rec go : List ((Nat × Nat) × Segment3) → Bool
      | [] => true
      | (id1, s1) :: rest =>
          let p1 := project2D ax s1.start
          let q1 := project2D ax s1.finish
          let okHere := rest.all (fun (id2, s2) =>
            if edgesAdjacent link id1 id2 then true
            else
              let p2 := project2D ax s2.start
              let q2 := project2D ax s2.finish
              if bboxesDisjoint2D p1 q1 p2 q2 then true
              else if pointOnSeg2D p1 p2 q2 || pointOnSeg2D q1 p2 q2 ||
                 pointOnSeg2D p2 p1 q1 || pointOnSeg2D q2 p1 q1 then false
              else
                let d1 := sub2D q1 p1
                let d2 := sub2D q2 p2
                let det := cross2D d1 d2
                if det = 0 then true
                else
                  let dp := sub2D p2 p1
                  let n1 := cross2D dp d2
                  let n2 := cross2D dp d1
                  let inOpen : Bool :=
                    if 0 < det then
                      decide (0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det)
                    else
                      decide (det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)
                  if inOpen then
                    let s := n1 / det
                    let t := n2 / det
                    decide (height ax (s1.atParam s) ≠ height ax (s2.atParam t))
                  else true)
          okHere && go rest
    go
  let evs := collectCrossingsAux ax edges
  let visits : List ((Nat × Nat) × Rational) :=
    evs.flatMap (fun ev => [(ev.edge1, ev.s), (ev.edge2, ev.t)])
  let noTriple : List ((Nat × Nat) × Rational) → Bool :=
    let rec checkNoTriple : List ((Nat × Nat) × Rational) → Bool
      | [] => true
      | x :: xs => xs.all (fun y => decide (x ≠ y)) && checkNoTriple xs
    checkNoTriple
  nondegEdges && pairOk edges && noTriple visits

/-! ## Executable `projectToDiagram : SpatialLink → LinkDiagram` -/

/-- A crossing-port visit along a component: `(edgeIdx, param, portIdx)`. -/
structure PortVisit where
  /-- Edge index along the component loop. -/ edgeIdx : Nat
  /-- Rational parameter `t ∈ (0, 1)` along the edge. -/ param : Rational
  /-- Crossing port index (`2 * k` over, `2 * k + 1` under). -/ port : Nat
deriving DecidableEq

/-- Lexicographic strict ordering of `PortVisit` along a component loop. -/
@[expose] def portVisitLt (a b : PortVisit) : Bool :=
  if a.edgeIdx < b.edgeIdx then true
  else if b.edgeIdx < a.edgeIdx then false
  else decide (a.param < b.param)

/-- Insert a `PortVisit` into a sorted list. -/
@[expose] def insertPortVisit (v : PortVisit) : List PortVisit → List PortVisit
  | [] => [v]
  | hd :: tl => if portVisitLt v hd then v :: hd :: tl else hd :: insertPortVisit v tl

/-- Insertion sort for `PortVisit` lists. -/
@[expose] def sortPortVisits : List PortVisit → List PortVisit
  | [] => []
  | hd :: tl => insertPortVisit hd (sortPortVisits tl)

/-- Collect all port visits on component `compIdx` from an indexed crossing list. -/
@[expose] def componentVisits (compIdx : Nat) (crossings : List CrossingEvent) : List PortVisit :=
  let rec go (k : Nat) : List CrossingEvent → List PortVisit
    | [] => []
    | ev :: rest =>
        let overEdge := if ev.overIsFirst then ev.edge1 else ev.edge2
        let overParam := if ev.overIsFirst then ev.s else ev.t
        let underEdge := if ev.overIsFirst then ev.edge2 else ev.edge1
        let underParam := if ev.overIsFirst then ev.t else ev.s
        let v1 := if overEdge.1 = compIdx then [⟨overEdge.2, overParam, 2 * k⟩] else []
        let v2 := if underEdge.1 = compIdx then [⟨underEdge.2, underParam, 2 * k + 1⟩] else []
        v1 ++ v2 ++ go (k + 1) rest
  sortPortVisits (go 0 crossings)

/-- Follow one step forward inside a cyclic port list `cyc`. -/
@[expose] def cycleNext (cyc : List Nat) (p : Nat) : Option Nat :=
  match cyc with
  | [] => none
  | first :: _ =>
      let rec go : List Nat → Option Nat
        | [] => none
        | [last] => if last = p then some first else none
        | a :: b :: rest => if a = p then some b else go (b :: rest)
      go cyc

/-- Follow one step backward inside a cyclic port list `cyc`. -/
@[expose] def cyclePrev (cyc : List Nat) (p : Nat) : Option Nat :=
  match cyc with
  | [] => none
  | first :: rest =>
      let last := rest.foldl (fun _ x => x) first
      let rec go (prev : Nat) : List Nat → Option Nat
        | [] => none
        | a :: tl => if a = p then some prev else go a tl
      go last cyc

/-- Look up the cyclic successor of `p` across a list of disjoint cycles. -/
@[expose] def cyclesForward (cycles : List (List Nat)) (p : Nat) : Nat :=
  match cycles with
  | [] => p
  | c :: cs =>
      match cycleNext c p with
      | some q => q
      | none => cyclesForward cs p

/-- Look up the cyclic predecessor of `p` across a list of disjoint cycles. -/
@[expose] def cyclesBackward (cycles : List (List Nat)) (p : Nat) : Nat :=
  match cycles with
  | [] => p
  | c :: cs =>
      match cyclePrev c p with
      | some q => q
      | none => cyclesBackward cs p

/-- Structural zero-axiom boolean check that `p x = true` for all `x : Fin n` with `x.val < k`. -/
@[expose] def checkFinPrefix {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && checkFinPrefix p k (Nat.le_of_succ_le hk)

private theorem checkFinPrefix_sound {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), checkFinPrefix p k hk = true →
      ∀ (x : Fin n), x.val < k → p x = true
  | 0, _, _, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | k + 1, hk, hCheck, x, hx => by
      change (p ⟨k, hk⟩ && checkFinPrefix p k (Nat.le_of_succ_le hk)) = true at hCheck
      cases hPk : p ⟨k, hk⟩ with
      | false => rw [hPk] at hCheck; exact False.elim (Bool.noConfusion hCheck)
      | true =>
          rw [hPk] at hCheck
          cases decEq x.val k with
          | isTrue hEq =>
              have hFin : x = ⟨k, hk⟩ := Fin.ext hEq
              rw [hFin]; exact hPk
          | isFalse hNe =>
              exact checkFinPrefix_sound p k (Nat.le_of_succ_le hk) hCheck x (by omega0)

/-- Build a certified `Purelib.Data.Fin.Bijection n n` from two maps `f, g : Fin n → Fin n` by
structurally checking mutual invertibility over `Fin n` (falling back to the identity bijection
if the check fails). -/
@[expose] def bijectionOfChecked (n : Nat) (f g : Fin n → Fin n) :
    Purelib.Data.Fin.Bijection n n :=
  let checkL : Fin n → Bool := fun x => decide (g (f x) = x)
  let checkR : Fin n → Bool := fun y => decide (f (g y) = y)
  if hL : checkFinPrefix checkL n (Nat.le_refl n) = true then
    if hR : checkFinPrefix checkR n (Nat.le_refl n) = true then
      { forward := f
        backward := g
        backward_forward := fun x => by
          have hb := checkFinPrefix_sound checkL n (Nat.le_refl n) hL x x.isLt
          exact of_decide_eq_true hb
        forward_backward := fun y => by
          have hb := checkFinPrefix_sound checkR n (Nat.le_refl n) hR y y.isLt
          exact of_decide_eq_true hb }
    else
      { forward := fun x => x
        backward := fun x => x
        backward_forward := fun _ => rfl
        forward_backward := fun _ => rfl }
  else
    { forward := fun x => x
      backward := fun x => x
      backward_forward := fun _ => rfl
      forward_backward := fun _ => rfl }

/-- Construct the cyclic port lists for every component of `link`. -/
@[expose] def componentCycles (compCount : Nat) (crossings : List CrossingEvent) :
    List (List Nat) :=
  let rec go (c : Nat) : Nat → List (List Nat)
    | 0 => []
    | rem + 1 => (componentVisits c crossings).map PortVisit.port :: go (c + 1) rem
  go 0 compCount

/-- Count empty (crossing-free) components in `cycles`. -/
@[expose] def countEmptyCycles : List (List Nat) → Nat
  | [] => 0
  | [] :: rest => countEmptyCycles rest + 1
  | (_ :: _) :: rest => countEmptyCycles rest

/-- Build a `LinkDiagram` directly from a component count and crossing-event list. -/
@[expose] def diagramOfCrossings (compCount : Nat) (crossings : List CrossingEvent) : LinkDiagram :=
  let m := crossings.length
  let cycles := componentCycles compCount crossings
  let triv := countEmptyCycles cycles
  let signs : Fin m → CrossingSign := fun i => (crossings[i.val]'i.isLt).sign
  let fwd : Fin (2 * m) → Fin (2 * m) := fun x =>
    let y := cyclesForward cycles x.val
    if hy : y < 2 * m then ⟨y, hy⟩ else x
  let bwd : Fin (2 * m) → Fin (2 * m) := fun y =>
    let x := cyclesBackward cycles y.val
    if hx : x < 2 * m then ⟨x, hx⟩ else y
  { crossings := m
    trivialCircles := triv
    signs := signs
    glue := bijectionOfChecked (2 * m) fwd bwd }

/-- Executable projection functor sending a rational 3D `SpatialLink` and a right-handed
`RationalProjectionAxis` to an oriented planar `LinkDiagram`. -/
@[expose] def projectToDiagram (link : SpatialLink) (ax : RationalProjectionAxis) : LinkDiagram :=
  diagramOfCrossings link.componentCount (collectCrossings link ax)

/-! ## `SO(3, ℚ)` rotation invariance of `projectToDiagram` and lifted invariants -/

private theorem loopEdgesIndexed_go_rotation (R : Basic.Rotation Rational) (compIdx : Nat)
    (loop : PolygonalLoop) (hLen : (applyRotationLoop R loop).edgeCount = loop.edgeCount) :
    ∀ k : Nat,
      loopEdgesIndexed.go compIdx (applyRotationLoop R loop) k =
        (loopEdgesIndexed.go compIdx loop k).map (fun (id, s) => (id, applyRotationSegment R s)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k' ih =>
      change (if h : k' < (applyRotationLoop R loop).edgeCount then
          loopEdgesIndexed.go compIdx (applyRotationLoop R loop) k' ++
            [((compIdx, k'), (applyRotationLoop R loop).edge ⟨k', h⟩)]
        else loopEdgesIndexed.go compIdx (applyRotationLoop R loop) k') =
        (if h : k' < loop.edgeCount then
          loopEdgesIndexed.go compIdx loop k' ++ [((compIdx, k'), loop.edge ⟨k', h⟩)]
        else loopEdgesIndexed.go compIdx loop k').map
          (fun (id, s) => (id, applyRotationSegment R s))
      rw [ih]
      cases Nat.decLt k' loop.edgeCount with
      | isTrue hk =>
          have hk' : k' < (applyRotationLoop R loop).edgeCount := hLen.symm ▸ hk
          rw [dite_eq_left hk', dite_eq_left hk]
          have hMapAppend : ∀ {α β : Type} (f : α → β) (xs ys : List α),
              (xs ++ ys).map f = xs.map f ++ ys.map f := by
            intro α β f xs ys
            induction xs with
            | nil => rfl
            | cons hd tl ihA => exact congrArg (List.cons (f hd)) ihA
          rw [hMapAppend]
          congr 1
          change [((compIdx, k'), (applyRotationLoop R loop).edge ⟨k', hk'⟩)] =
            [((compIdx, k'), applyRotationSegment R (loop.edge ⟨k', hk⟩))]
          congr 1; congr 1
          have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b)
              (ha : a < (xs.map (applyRotation R)).length) (hb : b < xs.length),
              (xs.map (applyRotation R))[a]'ha = applyRotation R (xs[b]'hb) := by
            intro xs a b hab ha hb
            subst hab
            induction xs generalizing a with
            | nil => exact False.elim (Nat.not_lt_zero _ hb)
            | cons _ tl ihL =>
                cases a with
                | zero => rfl
                | succ a' => exact ihL a' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
          apply Segment3.ext
          · exact hGet loop.vertices k' k' rfl hk' hk
          · have hMod : (k' + 1) % (applyRotationLoop R loop).edgeCount = (k' + 1) % loop.edgeCount :=
              congrArg (fun m => (k' + 1) % m) hLen
            exact hGet loop.vertices _ _ hMod _ _
      | isFalse hNot =>
          have hNot' : ¬ (k' < (applyRotationLoop R loop).edgeCount) := hLen.symm ▸ hNot
          rw [dite_eq_right hNot', dite_eq_right hNot]

private theorem list_length_map_pr {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length :=
  Purelib.Data.List.Map.length_map f xs

private theorem linkEdgesIndexed_go_rotation (R : Basic.Rotation Rational) :
    ∀ (c : Nat) (loops : List PolygonalLoop),
      linkEdgesIndexed.go c (loops.map (applyRotationLoop R)) =
        (linkEdgesIndexed.go c loops).map (fun (id, s) => (id, applyRotationSegment R s)) := by
  intro c loops
  induction loops generalizing c with
  | nil => rfl
  | cons hd tl ih =>
      change loopEdgesIndexed c (applyRotationLoop R hd) ++
          linkEdgesIndexed.go (c + 1) (tl.map (applyRotationLoop R)) =
        (loopEdgesIndexed c hd ++ linkEdgesIndexed.go (c + 1) tl).map
          (fun (id, s) => (id, applyRotationSegment R s))
      have hMapAppend : ∀ {α β : Type} (f : α → β) (xs ys : List α),
          (xs ++ ys).map f = xs.map f ++ ys.map f := by
        intro α β f xs ys
        induction xs with
        | nil => rfl
        | cons x xs ihA => exact congrArg (List.cons (f x)) ihA
      rw [hMapAppend, ih (c + 1)]
      congr 1
      unfold loopEdgesIndexed
      have hLen : (applyRotationLoop R hd).edgeCount = hd.edgeCount := list_length_map_pr _ _
      rw [hLen]
      exact loopEdgesIndexed_go_rotation R c hd hLen hd.edgeCount

private theorem collectCrossingsAgainst_cons (ax : RationalProjectionAxis)
    (id1 : Nat × Nat) (s1 : Segment3) (id2 : Nat × Nat) (s2 : Segment3)
    (rest : List ((Nat × Nat) × Segment3)) :
    collectCrossingsAgainst ax id1 s1 ((id2, s2) :: rest) =
      match detectEdgeCrossing ax id1 id2 s1 s2 with
      | none => collectCrossingsAgainst ax id1 s1 rest
      | some ev => ev :: collectCrossingsAgainst ax id1 s1 rest := rfl

private theorem collectCrossingsAgainst_rotation (R : Basic.Rotation Rational)
    (ax : RationalProjectionAxis) (id1 : Nat × Nat) (s1 : Segment3) :
    ∀ edges : List ((Nat × Nat) × Segment3),
      collectCrossingsAgainst (rotateAxis R ax) id1 (applyRotationSegment R s1)
          (edges.map (fun (id, s) => (id, applyRotationSegment R s))) =
        collectCrossingsAgainst ax id1 s1 edges
  | [] => rfl
  | (id2, s2) :: rest => by
      have hMap : ((id2, s2) :: rest).map (fun (id, s) => (id, applyRotationSegment R s)) =
          (id2, applyRotationSegment R s2) ::
            rest.map (fun (id, s) => (id, applyRotationSegment R s)) := rfl
      rw [hMap, collectCrossingsAgainst_cons, collectCrossingsAgainst_cons,
          detectEdgeCrossing_rotation R ax id1 id2 s1 s2,
          collectCrossingsAgainst_rotation R ax id1 s1 rest]

private theorem collectCrossingsAux_rotation (R : Basic.Rotation Rational)
    (ax : RationalProjectionAxis) :
    ∀ edges : List ((Nat × Nat) × Segment3),
      collectCrossingsAux (rotateAxis R ax)
          (edges.map (fun (id, s) => (id, applyRotationSegment R s))) =
        collectCrossingsAux ax edges
  | [] => rfl
  | (id1, s1) :: tl => by
      change collectCrossingsAgainst (rotateAxis R ax) id1 (applyRotationSegment R s1)
          (tl.map (fun (id, s) => (id, applyRotationSegment R s))) ++
        collectCrossingsAux (rotateAxis R ax)
          (tl.map (fun (id, s) => (id, applyRotationSegment R s))) =
        collectCrossingsAgainst ax id1 s1 tl ++ collectCrossingsAux ax tl
      rw [collectCrossingsAgainst_rotation R ax id1 s1 tl,
          collectCrossingsAux_rotation R ax tl]

/-- `collectCrossings` is strictly invariant under simultaneous `SO(3, ℚ)` rotation of the
spatial link and viewing axis. -/
theorem collectCrossings_rotation (R : Basic.Rotation Rational) (link : SpatialLink)
    (ax : RationalProjectionAxis) :
    collectCrossings (applyRotationLink R link) (rotateAxis R ax) = collectCrossings link ax := by
  unfold collectCrossings linkEdgesIndexed applyRotationLink
  rw [linkEdgesIndexed_go_rotation R 0 link.components]
  exact collectCrossingsAux_rotation R ax _

private theorem list_getElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat), (xs.map f)[k]? = (xs[k]?).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, k + 1 => list_getElem?_map f tl k

private theorem edgesAdjacent_rotation (R : Basic.Rotation Rational) (link : SpatialLink)
    (id1 id2 : Nat × Nat) :
    edgesAdjacent (applyRotationLink R link) id1 id2 = edgesAdjacent link id1 id2 := by
  unfold edgesAdjacent applyRotationLink
  cases decEq id1.1 id2.1 with
  | isFalse hNe => rw [ite_eq_left hNe, ite_eq_left hNe]
  | isTrue hEq =>
      have hNotNe : ¬ (id1.1 ≠ id2.1) := fun h => h hEq
      rw [ite_eq_right hNotNe, ite_eq_right hNotNe, list_getElem?_map]
      cases link.components[id1.1]? with
      | none => rfl
      | some loop =>
          dsimp only [Option.map]
          have hLen : (applyRotationLoop R loop).edgeCount = loop.edgeCount :=
            list_length_map_pr _ _
          rw [hLen]

private theorem list_all_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).all p = xs.all (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      change (p (f hd) && (tl.map f).all p) = (p (f hd) && tl.all (fun x => p (f x)))
      rw [ih]

private theorem list_all_congr {α : Type} {p q : α → Bool} (xs : List α)
    (hEq : ∀ x, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      change (p hd && tl.all p) = (q hd && tl.all q)
      rw [hEq hd, ih]

/-- **Exact `SO(3, ℚ)` invariance of regular-projection certification**: rotating a spatial
link and its viewing axis by any `R ∈ SO(3, ℚ)` leaves `isRegularProjection` unchanged. -/
theorem isRegularProjection_rotation (R : Basic.Rotation Rational) (link : SpatialLink)
    (ax : RationalProjectionAxis) :
    isRegularProjection (applyRotationLink R link) (rotateAxis R ax) =
      isRegularProjection link ax := by
  unfold isRegularProjection
  have hEdges : linkEdgesIndexed (applyRotationLink R link) =
      (linkEdgesIndexed link).map (fun (id, s) => (id, applyRotationSegment R s)) :=
    linkEdgesIndexed_go_rotation R 0 link.components
  rw [hEdges]
  have hNondeg :
      ((linkEdgesIndexed link).map (fun (id, s) => (id, applyRotationSegment R s))).all
        (fun (_, s) =>
          let d := sub2D (project2D (rotateAxis R ax) s.finish)
            (project2D (rotateAxis R ax) s.start)
          decide (d.1 ≠ 0 ∨ d.2 ≠ 0)) =
      (linkEdgesIndexed link).all
        (fun (_, s) =>
          let d := sub2D (project2D ax s.finish) (project2D ax s.start)
          decide (d.1 ≠ 0 ∨ d.2 ≠ 0)) := by
    rw [list_all_map]
    apply list_all_congr
    intro ⟨_, s⟩
    change (let d := sub2D (project2D (rotateAxis R ax) (applyRotation R s.finish))
              (project2D (rotateAxis R ax) (applyRotation R s.start))
            decide (d.1 ≠ 0 ∨ d.2 ≠ 0)) = _
    rw [project2D_rotation, project2D_rotation]
  have hPair : ∀ es : List ((Nat × Nat) × Segment3),
      isRegularProjection.go (applyRotationLink R link) (rotateAxis R ax)
        (es.map (fun (id, s) => (id, applyRotationSegment R s))) =
      isRegularProjection.go link ax es := by
    intro es
    induction es with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨id1, s1⟩
        change ((tl.map (fun (id, s) => (id, applyRotationSegment R s))).all _ &&
            isRegularProjection.go (applyRotationLink R link) (rotateAxis R ax)
              (tl.map (fun (id, s) => (id, applyRotationSegment R s)))) =
          (tl.all _ && isRegularProjection.go link ax tl)
        rw [ih, list_all_map]
        congr 1
        apply list_all_congr
        intro ⟨id2, s2⟩
        dsimp only
        rw [edgesAdjacent_rotation R link id1 id2]
        unfold applyRotationSegment
        dsimp only
        rw [project2D_rotation, project2D_rotation, project2D_rotation, project2D_rotation]
        have h1 : ∀ u : Rational, height (rotateAxis R ax)
            (Segment3.atParam ⟨applyRotation R s1.start, applyRotation R s1.finish⟩ u) =
            height ax (s1.atParam u) := by
          intro u
          have hAt : Segment3.atParam ⟨applyRotation R s1.start, applyRotation R s1.finish⟩ u =
              applyRotation R (s1.atParam u) := (applyRotation_atParam R s1 u).symm
          rw [hAt, height_rotation]
        have h2 : ∀ u : Rational, height (rotateAxis R ax)
            (Segment3.atParam ⟨applyRotation R s2.start, applyRotation R s2.finish⟩ u) =
            height ax (s2.atParam u) := by
          intro u
          have hAt : Segment3.atParam ⟨applyRotation R s2.start, applyRotation R s2.finish⟩ u =
              applyRotation R (s2.atParam u) := (applyRotation_atParam R s2 u).symm
          rw [hAt, height_rotation]
        rw [h1, h2]
  have hEvs : collectCrossingsAux (rotateAxis R ax)
      ((linkEdgesIndexed link).map (fun (id, s) => (id, applyRotationSegment R s))) =
      collectCrossingsAux ax (linkEdgesIndexed link) :=
    collectCrossingsAux_rotation R ax (linkEdgesIndexed link)
  dsimp only
  rw [hNondeg, hPair, hEvs]

/-- **Exact `SO(3, ℚ)` invariance of rational projection**: rotating a spatial link and its
viewing axis by any `R ∈ SO(3, ℚ)` produces the **literally identical** `LinkDiagram`. -/
theorem projectToDiagram_rotation (R : Basic.Rotation Rational) (link : SpatialLink)
    (ax : RationalProjectionAxis) :
    projectToDiagram (applyRotationLink R link) (rotateAxis R ax) = projectToDiagram link ax := by
  unfold projectToDiagram
  have hC := collectCrossings_rotation R link ax
  have hComp : (applyRotationLink R link).componentCount = link.componentCount :=
    list_length_map_pr _ _
  rw [hComp, hC]

/-- Rotating a spatial link and its viewing axis by any `R ∈ SO(3, ℚ)` preserves the projected
Jones polynomial identically. -/
theorem jones_projectToDiagram_rotation (R : Basic.Rotation Rational) (link : SpatialLink)
    (ax : RationalProjectionAxis) :
    jones (projectToDiagram (applyRotationLink R link) (rotateAxis R ax)) =
      jones (projectToDiagram link ax) :=
  congrArg jones (projectToDiagram_rotation R link ax)

/-- Any Reidemeister equivalence between projected diagrams of two rational 3D links preserves
both the Jones polynomial and component count. -/
theorem jones_of_projected_reidemeister {L₁ L₂ : SpatialLink}
    {ax₁ ax₂ : RationalProjectionAxis}
    (hEq : Diagram.Reidemeister.Equivalent (projectToDiagram L₁ ax₁) (projectToDiagram L₂ ax₂)) :
    jones (projectToDiagram L₁ ax₁) = jones (projectToDiagram L₂ ax₂) ∧
      (projectToDiagram L₁ ax₁).componentCount = (projectToDiagram L₂ ax₂).componentCount :=
  ⟨jones_equivalent hEq, hEq.componentCount_eq⟩

/-! ## Planar-closing spatial braid realization (exact `axisZ` projection) -/

/-- Planar-closing spatial braid pass: runs through the braid slabs at `z ∈ {-1, 0, +1}`,
then closes in the `x-y` plane at `y = -(2 + exitLane), z = 0` so that standard `axisZ`
projection has **exact** crossing count `closure.word.length` with zero extraneous return-arc
crossings. -/
@[expose] def planarStrandVertex (closure : Braid.Closure) (strand : Fin closure.strands)
    (step : Nat) : Point3 :=
  let exitLane := closure.permutation.forward strand
  let xEnd : Int := 1 + 4 * (closure.word.length : Int)
  let yRet : Int := -(2 + (exitLane.val : Int))
  if step = 0 then
    Point3.ofInt 0 (strand.val : Int) 0
  else if step ≤ 3 * closure.word.length then
    strandVertex closure strand step
  else if step = 3 * closure.word.length + 1 then
    Point3.ofInt xEnd (exitLane.val : Int) 0
  else if step = 3 * closure.word.length + 2 then
    Point3.ofInt (xEnd + 2 + (exitLane.val : Int)) (exitLane.val : Int) 0
  else if step = 3 * closure.word.length + 3 then
    Point3.ofInt (xEnd + 2 + (exitLane.val : Int)) yRet 0
  else if step = 3 * closure.word.length + 4 then
    Point3.ofInt (-(2 + (exitLane.val : Int))) yRet 0
  else
    Point3.ofInt (-(2 + (exitLane.val : Int))) (exitLane.val : Int) 0

/-- Closed planar-closing rational polygonal loop realizing one permutation cycle of `closure`. -/
@[expose] def planarCycleLoop (closure : Braid.Closure) (comp : Component closure.permutation) :
    PolygonalLoop :=
  let M := stepsPerStrand closure.word
  let k := comp.orbit.length
  { vertices := List.ofFn fun idx : Fin (k * M) =>
      let pass := idx.val / M
      let step := idx.val % M
      let strand := iterateForward closure.permutation pass comp.start
      planarStrandVertex closure strand step
    lengthGeThree := by
      rw [Purelib.Data.List.OfFn.Basic.length_ofFn]
      have hk : 1 ≤ k := comp.orbit.positive
      have hM : 6 ≤ M := by change 6 ≤ 3 * closure.word.length + 6; omega0
      have h1 : 1 * M ≤ k * M := Nat.mul_le_mul_right M hk
      rw [Nat.one_mul] at h1
      omega0 }

/-- Planar-closing rational spatial link realizing `closure` in `ℚ³` with exact `axisZ`
projection matching `ofBraidClosure closure`. -/
@[expose] def planarSpatialClosure (closure : Braid.Closure) : SpatialLink where
  components :=
    (Purelib.Topology.Knot.Closure.Orbits.decomposition closure).components.map
      (planarCycleLoop closure)

/-- The planar-closing spatial braid realization has the exact same component count as
`Orbits.componentCount closure`. -/
theorem planarSpatialClosure_componentCount (closure : Braid.Closure) :
    (planarSpatialClosure closure).componentCount =
      Purelib.Topology.Knot.Closure.Orbits.componentCount closure := by
  unfold planarSpatialClosure SpatialLink.componentCount
    Purelib.Topology.Knot.Closure.Orbits.componentCount
  exact list_length_map_pr _ _

end

end Purelib.Topology.Knot.Spatial.Projection
