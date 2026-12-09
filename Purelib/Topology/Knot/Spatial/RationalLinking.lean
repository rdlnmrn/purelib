module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Nat.Remainder
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rotations.Basic
public import Purelib.Topology.Knot.Spatial.DeltaMove
public import Purelib.Topology.Knot.Spatial.Polygon
public import Purelib.Topology.Knot.Spatial.RationalGeometry
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely rational 3D cone linking number and discrete tetrahedron Stokes theorem

Replaces Gauss's solid-angle linking integral with the exact signed intersection count
`coneLinkingNumber apex L₁ L₂ : Int` of edges of `L₂` piercing the rational cone triangles
`△(apex, P_i, P_{i+1})` over `L₁`, computed purely from signs of `orient3` determinants in `ℚ`.

Proves the **exact discrete 3D tetrahedron Stokes coboundary theorem**
`tetrahedron_pierce_coboundary`:
```
pierce(seg, △ABC) - pierce(seg, △ABD) + pierce(seg, △ACD) - pierce(seg, △BCD)
  = inTetrahedron(A, B, C, D, seg.finish) - inTetrahedron(A, B, C, D, seg.start)
```
purely algebraically over `ℚ` (via Sylvester/Plücker determinant identities and 1D crossing-time
ordering — zero real analysis or topology), yielding immediate constructive proofs of:
- `coneLinkingNumber_rotation`: exact `SO(3, ℚ)` invariance,
- `coneLinkingNumber_apex_indep`: independence of the generic rational apex `O ∈ ℚ³`,
- `coneLinkingNumber_delta_inv`: invariance under rational `Δ`-moves avoiding `L₂`, and
- `coneLinkingNumber_reverse_left` / `coneLinkingNumber_reverse_right`: orientation reversal.
-/

namespace Purelib.Topology.Knot.Spatial.RationalLinking

open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rotations
open Purelib.Topology.Knot.Spatial.DeltaMove
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.RationalGeometry

public section

set_option genInjectivity false

/-! ## Constructive rational order helpers -/

private theorem rat_lt_trans {a b c : Rational} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨Order.Basic.le_trans _ _ _ h1.1 h2.1, fun hca => h1.2 (Order.Basic.le_trans _ _ _ h2.1 hca)⟩

private theorem rat_lt_irrefl {a : Rational} (h : a < a) : False :=
  h.2 (Order.Basic.le_refl a)

private theorem rat_lt_asymm {a b : Rational} (h1 : a < b) (h2 : b < a) : False :=
  h1.2 h2.1

private theorem rat_neg_pos {a : Rational} (ha : a < 0) : 0 < -a := by
  have h := Order.Arithmetic.add_lt_add_right_direct ha (-a)
  have hL : a + -a = 0 := by ring1
  have hR : 0 + -a = -a := by ring1
  rw [hL, hR] at h; exact h

private theorem rat_neg_neg {a : Rational} (ha : 0 < a) : -a < 0 := by
  have h := Order.Arithmetic.add_lt_add_right_direct ha (-a)
  have hL : 0 + -a = -a := by ring1
  have hR : a + -a = 0 := by ring1
  rw [hL, hR] at h; exact h

private theorem rat_sub_pos {a b : Rational} (h : a < b) : 0 < b - a :=
  Order.Arithmetic.sub_pos_direct h

private theorem rat_lt_of_sub_pos {a b : Rational} (h : 0 < b - a) : a < b :=
  Order.Arithmetic.lt_of_sub_pos_direct h

private theorem rat_add_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := Order.Arithmetic.add_lt_add_right_direct ha b
  have hL : 0 + b = b := by ring1
  rw [hL] at h1
  exact rat_lt_trans hb h1

private theorem rat_mul_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Order.Arithmetic.mul_pos_direct ha hb

private theorem rat_mul_neg_of_pos_neg {a b : Rational} (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  Order.Arithmetic.mul_neg_of_pos_of_neg_direct ha hb

private theorem rat_mul_pos_of_neg_neg {a b : Rational} (ha : a < 0) (hb : b < 0) : 0 < a * b :=
  Order.Arithmetic.mul_pos_of_neg_of_neg_direct ha hb

private theorem rat_pos_of_neg_neg {a : Rational} (h : -a < 0) : 0 < a := by
  have h1 := rat_neg_pos h
  have he : -(-a) = a := by ring1
  rw [he] at h1; exact h1

private theorem rat_neg_of_neg_pos {a : Rational} (h : 0 < -a) : a < 0 := by
  have h1 := rat_neg_neg h
  have he : -(-a) = a := by ring1
  rw [he] at h1; exact h1

private theorem rat_neg_ne_zero {x : Rational} (hne : x ≠ 0) : -x ≠ 0 := by
  intro h; apply hne
  have he : -(-x) = x := by ring1
  rw [← he, h]; ring1

private theorem rat_trichotomy (a : Rational) : a < 0 ∨ a = 0 ∨ 0 < a := by
  cases Int.decLt a.num 0 with
  | isTrue h =>
      left
      refine (Order.Basic.lt_iff_cross a 0).mpr ?_
      have h0n : (0 : Rational).num = 0 := rfl
      have h0d : (0 : Rational).den = 1 := rfl
      rw [h0n, h0d]
      omega0
  | isFalse hGe =>
      cases Int.decLt 0 a.num with
      | isTrue hPos =>
          right; right
          refine (Order.Basic.lt_iff_cross 0 a).mpr ?_
          have h0n : (0 : Rational).num = 0 := rfl
          have h0d : (0 : Rational).den = 1 := rfl
          rw [h0n, h0d]
          omega0
      | isFalse hLe =>
          right; left
          have hNum : a.num = 0 := by omega0
          have hLe1 : a ≤ 0 := by
            change a.num * ((0 : Rational).den : Int) ≤ (0 : Rational).num * (a.den : Int)
            have h0n : (0 : Rational).num = 0 := rfl
            have h0d : (0 : Rational).den = 1 := rfl
            rw [hNum, h0n, h0d]; omega0
          have hLe2 : 0 ≤ a := by
            change (0 : Rational).num * (a.den : Int) ≤ a.num * ((0 : Rational).den : Int)
            have h0n : (0 : Rational).num = 0 := rfl
            have h0d : (0 : Rational).den = 1 := rfl
            rw [hNum, h0n, h0d]; omega0
          exact Order.Basic.le_antisymm a 0 hLe1 hLe2

private theorem rat_pos_or_neg_of_ne {a : Rational} (hne : a ≠ 0) : 0 < a ∨ a < 0 := by
  rcases rat_trichotomy a with hNeg | hEq | hPos
  · exact Or.inr hNeg
  · exact False.elim (hne hEq)
  · exact Or.inl hPos

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Order.Field.div_pos_direct ha hb

private theorem rat_pos_of_mul_pos_left {a b : Rational} (ha : 0 < a) (hab : 0 < a * b) : 0 < b :=
  Order.Arithmetic.pos_of_mul_pos_right_direct hab ha.1

private theorem rat_neg_of_mul_neg_left {a b : Rational} (ha : 0 < a) (hab : a * b < 0) : b < 0 := by
  have h1 : 0 < a * (-b) := by
    have h := rat_neg_pos hab
    have he : -(a * b) = a * (-b) := by ring1
    rw [he] at h; exact h
  exact rat_neg_of_neg_pos (rat_pos_of_mul_pos_left ha h1)

/-! ## Discrete 3D tetrahedron Stokes coboundary theorem -/

/-- Oriented tetrahedron indicator: `+1` if `x` lies strictly inside positively-oriented
tetrahedron `(a, b, c, d)`, `-1` if strictly inside negatively-oriented `(a, b, c, d)`, else `0`. -/
@[expose] def inTetrahedron (a b c d x : Point3) : Int :=
  let f0 := orient3 a b c x
  let f1 := -orient3 a b d x
  let f2 := orient3 a c d x
  let f3 := -orient3 b c d x
  if 0 < f0 ∧ 0 < f1 ∧ 0 < f2 ∧ 0 < f3 then 1
  else if f0 < 0 ∧ f1 < 0 ∧ f2 < 0 ∧ f3 < 0 then -1
  else 0

set_option genInjectivity false in
/-- A point `x` avoids all four face planes of tetrahedron `(a, b, c, d)`. -/
structure PointTetFacesGeneric (a b c d x : Point3) : Prop where
  /-- `x` avoids face `ABC`. -/
  faceABC : orient3 a b c x ≠ 0
  /-- `x` avoids face `ABD`. -/
  faceABD : orient3 a b d x ≠ 0
  /-- `x` avoids face `ACD`. -/
  faceACD : orient3 a c d x ≠ 0
  /-- `x` avoids face `BCD`. -/
  faceBCD : orient3 b c d x ≠ 0

set_option genInjectivity false in
/-- The line of segment `seg` avoids all six edges of tetrahedron `(a, b, c, d)`. -/
structure SegmentTetEdgesGeneric (a b c d : Point3) (seg : Segment3) : Prop where
  /-- Segment line avoids edge `AB`. -/
  eAB : orient3 seg.start seg.finish a b ≠ 0
  /-- Segment line avoids edge `AC`. -/
  eAC : orient3 seg.start seg.finish a c ≠ 0
  /-- Segment line avoids edge `AD`. -/
  eAD : orient3 seg.start seg.finish a d ≠ 0
  /-- Segment line avoids edge `BC`. -/
  eBC : orient3 seg.start seg.finish b c ≠ 0
  /-- Segment line avoids edge `BD`. -/
  eBD : orient3 seg.start seg.finish b d ≠ 0
  /-- Segment line avoids edge `CD`. -/
  eCD : orient3 seg.start seg.finish c d ≠ 0

set_option genInjectivity false in
/-- Generic position of a segment `seg` relative to a non-degenerate tetrahedron `(a, b, c, d)`:
non-zero volume, endpoints avoid all 4 face planes, and the segment line avoids all 6 edges. -/
structure SegmentTetGeneric (a b c d : Point3) (seg : Segment3) : Prop where
  /-- Tetrahedron has nonzero signed volume. -/
  volNe : orient3 a b c d ≠ 0
  /-- `seg.start` avoids all four face planes of `(a, b, c, d)`. -/
  startFaces : PointTetFacesGeneric a b c d seg.start
  /-- `seg.finish` avoids all four face planes of `(a, b, c, d)`. -/
  finishFaces : PointTetFacesGeneric a b c d seg.finish
  /-- Segment line avoids all six edges of `(a, b, c, d)`. -/
  edges : SegmentTetEdgesGeneric a b c d seg

namespace SegmentTetGeneric

/-- `seg.start` avoids face `ABC`. -/
theorem p0Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 a b c seg.start ≠ 0 := h.startFaces.faceABC

/-- `seg.start` avoids face `ABD`. -/
theorem p1Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 a b d seg.start ≠ 0 := h.startFaces.faceABD

/-- `seg.start` avoids face `ACD`. -/
theorem p2Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 a c d seg.start ≠ 0 := h.startFaces.faceACD

/-- `seg.start` avoids face `BCD`. -/
theorem p3Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 b c d seg.start ≠ 0 := h.startFaces.faceBCD

/-- `seg.finish` avoids face `ABC`. -/
theorem q0Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 a b c seg.finish ≠ 0 := h.finishFaces.faceABC

/-- `seg.finish` avoids face `ABD`. -/
theorem q1Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 a b d seg.finish ≠ 0 := h.finishFaces.faceABD

/-- `seg.finish` avoids face `ACD`. -/
theorem q2Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 a c d seg.finish ≠ 0 := h.finishFaces.faceACD

/-- `seg.finish` avoids face `BCD`. -/
theorem q3Ne {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 b c d seg.finish ≠ 0 := h.finishFaces.faceBCD

/-- Segment line avoids edge `AB`. -/
theorem eAB {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 seg.start seg.finish a b ≠ 0 := h.edges.eAB

/-- Segment line avoids edge `AC`. -/
theorem eAC {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 seg.start seg.finish a c ≠ 0 := h.edges.eAC

/-- Segment line avoids edge `AD`. -/
theorem eAD {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 seg.start seg.finish a d ≠ 0 := h.edges.eAD

/-- Segment line avoids edge `BC`. -/
theorem eBC {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 seg.start seg.finish b c ≠ 0 := h.edges.eBC

/-- Segment line avoids edge `BD`. -/
theorem eBD {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 seg.start seg.finish b d ≠ 0 := h.edges.eBD

/-- Segment line avoids edge `CD`. -/
theorem eCD {a b c d : Point3} {seg : Segment3} (h : SegmentTetGeneric a b c d seg) :
    orient3 seg.start seg.finish c d ≠ 0 := h.edges.eCD

end SegmentTetGeneric

/-- Four-face Plücker sum identity for any tetrahedron `(a, b, c, d)` and point `x`. -/
theorem orient3_tetrahedron_sum (a b c d x : Point3) :
    orient3 a b c x - orient3 a b d x + orient3 a c d x - orient3 b c d x =
      orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem orient3_eq_cross_dot (a b c d : Point3) :
    orient3 a b c d = Point3.dot (cross (Point3.sub b a) (Point3.sub c a)) (Point3.sub d a) := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem dot_det2_eq_cross_dot (n1 n2 u v : Point3) :
    Point3.dot n1 v * (-Point3.dot n2 u) - Point3.dot n1 u * (-Point3.dot n2 v) =
      Point3.dot (cross n1 n2) (cross u v) := by
  unfold Point3.dot cross; ring1

private theorem cross_cross_shared_dot (u v w r : Point3) :
    Point3.dot (cross (cross u v) (cross u w)) r =
      Point3.dot u (cross v w) * Point3.dot u r := by
  unfold Point3.dot cross; ring1

private theorem orient3_pqab_eq (a b p q : Point3) :
    orient3 p q a b = Point3.dot (Point3.sub b a) (cross (Point3.sub p a) (Point3.sub q a)) := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem plucker_01 (a b c d p q : Point3) :
    orient3 a b c q * (-orient3 a b d p) - orient3 a b c p * (-orient3 a b d q) =
      orient3 a b c d * orient3 p q a b := by
  rw [orient3_eq_cross_dot a b c q, orient3_eq_cross_dot a b d p,
      orient3_eq_cross_dot a b c p, orient3_eq_cross_dot a b d q,
      dot_det2_eq_cross_dot, cross_cross_shared_dot, ← orient3_pqab_eq a b p q]
  rfl

private theorem plucker_02 (a b c d p q : Point3) :
    orient3 a b c q * orient3 a c d p - orient3 a b c p * orient3 a c d q =
      orient3 a b c d * orient3 p q c a := by
  have h := plucker_01 c a b d p q
  rw [← orient3_cyclic_abc c a b q, ← orient3_cyclic_abc c a b p, ← orient3_cyclic_abc c a b d,
      orient3_swap_ab a c d p, orient3_swap_ab a c d q] at h
  have hL : orient3 a b c q * orient3 a c d p - orient3 a b c p * orient3 a c d q =
      orient3 a b c q * - -orient3 a c d p - orient3 a b c p * - -orient3 a c d q := by ring1
  rw [hL]; exact h

private theorem plucker_03 (a b c d p q : Point3) :
    orient3 a b c q * (-orient3 b c d p) - orient3 a b c p * (-orient3 b c d q) =
      orient3 a b c d * orient3 p q b c := by
  have h := plucker_01 b c a d p q
  rw [orient3_cyclic_abc a b c q, orient3_cyclic_abc a b c p, orient3_cyclic_abc a b c d] at h
  exact h

private theorem plucker_12 (a b c d p q : Point3) :
    (-orient3 a b d q) * orient3 a c d p - (-orient3 a b d p) * orient3 a c d q =
      orient3 a b c d * orient3 p q a d := by
  have h := plucker_01 a d b c p q
  rw [orient3_swap_bc a b d q, orient3_swap_bc a b d p, orient3_swap_bc a c d p,
      orient3_swap_bc a c d q, orient3_swap_bc a b d c, orient3_swap_cd a b c d] at h
  have hL : (-orient3 a b d q) * orient3 a c d p - (-orient3 a b d p) * orient3 a c d q =
      -orient3 a b d q * - -orient3 a c d p - -orient3 a b d p * - -orient3 a c d q := by ring1
  have hR : orient3 a b c d * orient3 p q a d = - -orient3 a b c d * orient3 p q a d := by ring1
  rw [hL, hR]; exact h

private theorem plucker_13 (a b c d p q : Point3) :
    (-orient3 a b d q) * (-orient3 b c d p) - (-orient3 a b d p) * (-orient3 b c d q) =
      orient3 a b c d * orient3 p q d b := by
  have h := plucker_01 d b a c p q
  have hdba : ∀ x, orient3 d b a x = -orient3 a b d x := fun x => by
    rw [orient3_swap_ab b d a x, orient3_swap_bc b a d x, orient3_swap_ab a b d x]; ring1
  have hdbc : ∀ x, orient3 d b c x = orient3 b c d x := fun x =>
    (orient3_cyclic_abc c d b x).trans (orient3_cyclic_abc b c d x)
  rw [hdba q, hdba p, hdba c, hdbc p, hdbc q, orient3_swap_cd a b c d] at h
  have hR : orient3 a b c d * orient3 p q d b = - -orient3 a b c d * orient3 p q d b := by ring1
  rw [hR]; exact h

private theorem plucker_23 (a b c d p q : Point3) :
    orient3 a c d q * (-orient3 b c d p) - orient3 a c d p * (-orient3 b c d q) =
      orient3 a b c d * orient3 p q c d := by
  have h := plucker_01 c d a b p q
  rw [orient3_cyclic_abc a c d q, orient3_cyclic_abc a c d p, orient3_cyclic_abc a c d b,
      orient3_cyclic_abc b c d p, orient3_cyclic_abc b c d q,
      orient3_swap_cd a c b d, orient3_swap_bc a b c d] at h
  have hR : orient3 a b c d * orient3 p q c d = - -orient3 a b c d * orient3 p q c d := by ring1
  rw [hR]; exact h

/-- Crossing sign of one linear function `(p_i, q_i)` among a 4-tuple `(p, q)` on `Fin 4`. -/
private def cross4 (p q : Fin 4 → Rational) (i : Fin 4) : Int :=
  if p i < 0 ∧ 0 < q i ∧
      (∀ j : Fin 4, j ≠ i → 0 < q i * p j - p i * q j) then 1
  else if 0 < p i ∧ q i < 0 ∧
      (∀ j : Fin 4, j ≠ i → q i * p j - p i * q j < 0) then -1
  else 0

/-- Crossing time `-p / (q - p)` of a sign-changing linear function. -/
private def crossTime (p q : Rational) : Rational :=
  -p / (q - p)

private theorem crossTime_sub (p1 q1 p2 q2 : Rational)
    (h1 : q1 - p1 ≠ 0) (h2 : q2 - p2 ≠ 0) :
    crossTime p1 q1 - crossTime p2 q2 =
      (q1 * p2 - p1 * q2) / ((q1 - p1) * (q2 - p2)) := by
  unfold crossTime
  have hProd : (q1 - p1) * (q2 - p2) ≠ 0 := mul_ne_zero_direct h1 h2
  apply mul_right_cancel_of_ne hProd
  rw [div_mul_cancel_of_ne _ _ hProd]
  have hDist : (-p1 / (q1 - p1) - -p2 / (q2 - p2)) * ((q1 - p1) * (q2 - p2)) =
      (-p1 / (q1 - p1) * (q1 - p1)) * (q2 - p2) -
      (-p2 / (q2 - p2) * (q2 - p2)) * (q1 - p1) := by ring1
  rw [hDist, div_mul_cancel_of_ne _ _ h1, div_mul_cancel_of_ne _ _ h2]
  ring1

private theorem cross_det_enter_enter {p1 q1 p2 q2 : Rational}
    (hp1 : p1 < 0) (hq1 : 0 < q1) (hp2 : p2 < 0) (hq2 : 0 < q2) :
    (0 < q1 * p2 - p1 * q2 → crossTime p2 q2 < crossTime p1 q1) ∧
    (crossTime p2 q2 < crossTime p1 q1 → 0 < q1 * p2 - p1 * q2) := by
  have hd1 : 0 < q1 - p1 := rat_sub_pos (rat_lt_trans hp1 hq1)
  have hd2 : 0 < q2 - p2 := rat_sub_pos (rat_lt_trans hp2 hq2)
  have hd1Ne : q1 - p1 ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hd2Ne : q2 - p2 ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hDen : 0 < (q1 - p1) * (q2 - p2) := rat_mul_pos hd1 hd2
  have hDiff := crossTime_sub p1 q1 p2 q2 hd1Ne hd2Ne
  constructor
  · intro hC
    exact rat_lt_of_sub_pos (hDiff ▸ rat_div_pos hC hDen)
  · intro hLt
    have hSub : 0 < crossTime p1 q1 - crossTime p2 q2 := rat_sub_pos hLt
    rw [hDiff] at hSub
    have hDenNe : (q1 - p1) * (q2 - p2) ≠ 0 := mul_ne_zero_direct hd1Ne hd2Ne
    have hMul := rat_mul_pos hSub hDen
    rw [div_mul_cancel_of_ne _ _ hDenNe] at hMul
    exact hMul

private theorem cross_det_exit_exit {p1 q1 p2 q2 : Rational}
    (hp1 : 0 < p1) (hq1 : q1 < 0) (hp2 : 0 < p2) (hq2 : q2 < 0) :
    (q1 * p2 - p1 * q2 < 0 → crossTime p1 q1 < crossTime p2 q2) ∧
    (crossTime p1 q1 < crossTime p2 q2 → q1 * p2 - p1 * q2 < 0) := by
  have hd1 : q1 - p1 < 0 := by
    have := rat_neg_neg (rat_sub_pos (rat_lt_trans hq1 hp1))
    have he : -(p1 - q1) = q1 - p1 := by ring1
    rw [he] at this; exact this
  have hd2 : q2 - p2 < 0 := by
    have := rat_neg_neg (rat_sub_pos (rat_lt_trans hq2 hp2))
    have he : -(p2 - q2) = q2 - p2 := by ring1
    rw [he] at this; exact this
  have hd1Ne : q1 - p1 ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hd2Ne : q2 - p2 ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hDen : 0 < (q1 - p1) * (q2 - p2) := rat_mul_pos_of_neg_neg hd1 hd2
  have hDiff := crossTime_sub p2 q2 p1 q1 hd2Ne hd1Ne
  have hSym : q2 * p1 - p2 * q1 = -(q1 * p2 - p1 * q2) := by ring1
  have hDenComm : (q2 - p2) * (q1 - p1) = (q1 - p1) * (q2 - p2) := by ring1
  rw [hSym, hDenComm] at hDiff
  constructor
  · intro hC
    exact rat_lt_of_sub_pos (hDiff ▸ rat_div_pos (rat_neg_pos hC) hDen)
  · intro hLt
    have hSub : 0 < crossTime p2 q2 - crossTime p1 q1 := rat_sub_pos hLt
    rw [hDiff] at hSub
    have hDenNe : (q1 - p1) * (q2 - p2) ≠ 0 := mul_ne_zero_direct hd1Ne hd2Ne
    have hMul := rat_mul_pos hSub hDen
    rw [div_mul_cancel_of_ne _ _ hDenNe] at hMul
    have hN := rat_neg_neg hMul
    have he : -(-(q1 * p2 - p1 * q2)) = q1 * p2 - p1 * q2 := by ring1
    rw [he] at hN; exact hN

private theorem cross_det_enter_exit {p1 q1 p2 q2 : Rational}
    (hp1 : p1 < 0) (hq1 : 0 < q1) (hp2 : 0 < p2) (hq2 : q2 < 0) :
    (0 < q1 * p2 - p1 * q2 → crossTime p1 q1 < crossTime p2 q2) ∧
    (crossTime p1 q1 < crossTime p2 q2 → 0 < q1 * p2 - p1 * q2) := by
  have hd1 : 0 < q1 - p1 := rat_sub_pos (rat_lt_trans hp1 hq1)
  have hd2 : q2 - p2 < 0 := by
    have := rat_neg_neg (rat_sub_pos (rat_lt_trans hq2 hp2))
    have he : -(p2 - q2) = q2 - p2 := by ring1
    rw [he] at this; exact this
  have hd1Ne : q1 - p1 ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hd2Ne : q2 - p2 ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hDenNeg : (q1 - p1) * (q2 - p2) < 0 := rat_mul_neg_of_pos_neg hd1 hd2
  have hDenPos : 0 < -((q1 - p1) * (q2 - p2)) := rat_neg_pos hDenNeg
  have hDiff := crossTime_sub p2 q2 p1 q1 hd2Ne hd1Ne
  have hEq : (q2 * p1 - p2 * q1) / ((q2 - p2) * (q1 - p1)) =
      (q1 * p2 - p1 * q2) / (-((q1 - p1) * (q2 - p2))) := by
    have hD1 : (q2 - p2) * (q1 - p1) ≠ 0 := mul_ne_zero_direct hd2Ne hd1Ne
    have hD2 : -((q1 - p1) * (q2 - p2)) ≠ 0 := fun h => hDenPos.2 (h ▸ Order.Basic.le_refl (0 : Rational))
    apply mul_right_cancel_of_ne (mul_ne_zero_direct hD1 hD2)
    have hL : (q2 * p1 - p2 * q1) / ((q2 - p2) * (q1 - p1)) * (((q2 - p2) * (q1 - p1)) * (-((q1 - p1) * (q2 - p2)))) =
        ((q2 * p1 - p2 * q1) / ((q2 - p2) * (q1 - p1)) * ((q2 - p2) * (q1 - p1))) * (-((q1 - p1) * (q2 - p2))) := by
      ring1
    have hR : (q1 * p2 - p1 * q2) / (-((q1 - p1) * (q2 - p2))) *
        (((q2 - p2) * (q1 - p1)) * (-((q1 - p1) * (q2 - p2)))) =
        ((q1 * p2 - p1 * q2) / (-((q1 - p1) * (q2 - p2))) * (-((q1 - p1) * (q2 - p2)))) *
          ((q2 - p2) * (q1 - p1)) := by
      ring1
    rw [hL, hR, div_mul_cancel_of_ne _ _ hD1, div_mul_cancel_of_ne _ _ hD2]
    ring1
  rw [hEq] at hDiff
  constructor
  · intro hC
    exact rat_lt_of_sub_pos (hDiff ▸ rat_div_pos hC hDenPos)
  · intro hLt
    have hSub : 0 < crossTime p2 q2 - crossTime p1 q1 := rat_sub_pos hLt
    rw [hDiff] at hSub
    have hD2 : -((q1 - p1) * (q2 - p2)) ≠ 0 := fun h => hDenPos.2 (h ▸ Order.Basic.le_refl (0 : Rational))
    have hMul := rat_mul_pos hSub hDenPos
    rw [div_mul_cancel_of_ne _ _ hD2] at hMul
    exact hMul

private theorem cross_det_enter_pos {p1 q1 p2 q2 : Rational}
    (hp1 : p1 < 0) (hq1 : 0 < q1) (hp2 : 0 < p2) (hq2 : 0 < q2) :
    0 < q1 * p2 - p1 * q2 := by
  have h1 := rat_mul_pos hq1 hp2
  have h2 := rat_mul_pos (rat_neg_pos hp1) hq2
  have hEq : q1 * p2 + (-p1) * q2 = q1 * p2 - p1 * q2 := by ring1
  rw [← hEq]; exact rat_add_pos h1 h2

private theorem cross_det_exit_pos {p1 q1 p2 q2 : Rational}
    (hp1 : 0 < p1) (hq1 : q1 < 0) (hp2 : 0 < p2) (hq2 : 0 < q2) :
    q1 * p2 - p1 * q2 < 0 := by
  have h1 := rat_mul_pos (rat_neg_pos hq1) hp2
  have h2 := rat_mul_pos hp1 hq2
  have hEq : -((-q1) * p2 + p1 * q2) = q1 * p2 - p1 * q2 := by ring1
  rw [← hEq]; exact rat_neg_neg (rat_add_pos h1 h2)

private theorem cross_det_enter_neg {p1 q1 p2 q2 : Rational}
    (hp1 : p1 < 0) (hq1 : 0 < q1) (hp2 : p2 < 0) (hq2 : q2 < 0) :
    q1 * p2 - p1 * q2 < 0 := by
  have h1 := rat_mul_pos hq1 (rat_neg_pos hp2)
  have h2 := rat_mul_pos (rat_neg_pos hp1) (rat_neg_pos hq2)
  have hEq : -(q1 * (-p2) + (-p1) * (-q2)) = q1 * p2 - p1 * q2 := by ring1
  rw [← hEq]; exact rat_neg_neg (rat_add_pos h1 h2)

private theorem cross_det_exit_neg {p1 q1 p2 q2 : Rational}
    (hp1 : 0 < p1) (hq1 : q1 < 0) (hp2 : p2 < 0) (hq2 : q2 < 0) :
    0 < q1 * p2 - p1 * q2 := by
  have h1 := rat_mul_pos_of_neg_neg hq1 hp2
  have h2 := rat_mul_pos hp1 (rat_neg_pos hq2)
  have hEq : q1 * p2 + p1 * (-q2) = q1 * p2 - p1 * q2 := by ring1
  rw [← hEq]; exact rat_add_pos h1 h2

/-- Pick an index in `Fin 4` maximizing `f` among indices satisfying decidable predicate `P`. -/
private theorem exists_max_fin4 (P : Fin 4 → Prop) [DecidablePred P] (f : Fin 4 → Rational)
    (hEx : ∃ i : Fin 4, P i) :
    ∃ m : Fin 4, P m ∧ ∀ j : Fin 4, P j → f j ≤ f m := by
  have hPair : ∀ (a b : Fin 4), P a → P b → ∃ m : Fin 4, P m ∧ f a ≤ f m ∧ f b ≤ f m := by
    intro a b ha hb
    rcases rat_trichotomy (f a - f b) with hLt | hEq | hGt
    · exact ⟨b, hb, (rat_lt_of_sub_pos (by
        have h := rat_neg_pos hLt
        have he : -(f a - f b) = f b - f a := by ring1
        rw [he] at h; exact h)).1, Order.Basic.le_refl _⟩
    · have hf : f a = f b := by
        have h1 : f a = (f a - f b) + f b := by ring1
        rw [h1, hEq]; ring1
      exact ⟨a, ha, Order.Basic.le_refl _, hf ▸ Order.Basic.le_refl _⟩
    · exact ⟨a, ha, Order.Basic.le_refl _, (rat_lt_of_sub_pos hGt).1⟩
  let step : List (Fin 4) → Fin 4 → Fin 4 :=
    fun xs acc => List.foldl (fun best j => if P j ∧ f best < f j then j else best) acc xs
  have hFold : ∀ (xs : List (Fin 4)) (acc : Fin 4), P acc →
      P (step xs acc) ∧ f acc ≤ f (step xs acc) ∧
        ∀ j ∈ xs, P j → f j ≤ f (step xs acc) := by
    intro xs
    induction xs with
    | nil =>
        intro acc hacc
        exact ⟨hacc, Order.Basic.le_refl _, fun _ hm => False.elim (by cases hm)⟩
    | cons hd tl ih =>
        intro acc hacc
        have hStepCons : step (hd :: tl) acc =
            step tl (if P hd ∧ f acc < f hd then hd else acc) := rfl
        rw [hStepCons]
        by_cases hCond : P hd ∧ f acc < f hd
        · rw [ite_eq_left hCond]
          rcases ih hd hCond.1 with ⟨hP, hLe, hAll⟩
          refine ⟨hP, Order.Basic.le_trans _ _ _ hCond.2.1 hLe, ?_⟩
          intro j hj hPj
          cases hj with
          | head => exact hLe
          | tail _ ht => exact hAll j ht hPj
        · rw [ite_eq_right hCond]
          rcases ih acc hacc with ⟨hP, hLe, hAll⟩
          refine ⟨hP, hLe, ?_⟩
          intro j hj hPj
          cases hj with
          | head =>
              have hNotLt : ¬ f acc < f hd := fun h => hCond ⟨hPj, h⟩
              rcases rat_trichotomy (f hd - f acc) with hNeg | hEq | hPos
              · have h1 := rat_lt_of_sub_pos (by
                  have h := rat_neg_pos hNeg
                  have he : -(f hd - f acc) = f acc - f hd := by ring1
                  rw [he] at h; exact h)
                exact Order.Basic.le_trans _ _ _ h1.1 hLe
              · have hf : f hd = f acc := by
                  have h1 : f hd = (f hd - f acc) + f acc := by ring1
                  rw [h1, hEq]; ring1
                rw [hf]; exact hLe
              · exact False.elim (hNotLt (rat_lt_of_sub_pos hPos))
          | tail _ ht => exact hAll j ht hPj
  rcases hEx with ⟨i0, hi0⟩
  have hRes := hFold [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] i0 hi0
  refine ⟨step [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] i0, hRes.1, ?_⟩
  intro j hPj
  apply hRes.2.2 j _ hPj
  rcases j with ⟨jv, hjv⟩
  match jv, hjv with
  | 0, _ => exact List.Mem.head _
  | 1, _ => exact List.Mem.tail _ (List.Mem.head _)
  | 2, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem exists_min_fin4 (P : Fin 4 → Prop) [DecidablePred P] (f : Fin 4 → Rational)
    (hEx : ∃ i : Fin 4, P i) :
    ∃ m : Fin 4, P m ∧ ∀ j : Fin 4, P j → f m ≤ f j := by
  rcases exists_max_fin4 P (fun j => -f j) hEx with ⟨m, hm, hMax⟩
  refine ⟨m, hm, fun j hPj => ?_⟩
  have h := hMax j hPj
  have hAdd := Order.Arithmetic.add_le_add_right_direct h (f j + f m)
  have hL : -f j + (f j + f m) = f m := by ring1
  have hR : -f m + (f j + f m) = f j := by ring1
  rw [hL, hR] at hAdd; exact hAdd

private theorem sum_fin4_single (g : Fin 4 → Int) (m : Fin 4)
    (hOther : ∀ j : Fin 4, j ≠ m → g j = 0) :
    g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ = g m := by
  rcases m with ⟨mv, hmv⟩
  match mv, hmv with
  | 0, _ =>
      rw [hOther ⟨1, by decide⟩ (fun h => (by decide : (1 : Nat) ≠ 0) (congrArg Fin.val h)),
          hOther ⟨2, by decide⟩ (fun h => (by decide : (2 : Nat) ≠ 0) (congrArg Fin.val h)),
          hOther ⟨3, by decide⟩ (fun h => (by decide : (3 : Nat) ≠ 0) (congrArg Fin.val h))]; omega0
  | 1, _ =>
      rw [hOther ⟨0, by decide⟩ (fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)),
          hOther ⟨2, by decide⟩ (fun h => (by decide : (2 : Nat) ≠ 1) (congrArg Fin.val h)),
          hOther ⟨3, by decide⟩ (fun h => (by decide : (3 : Nat) ≠ 1) (congrArg Fin.val h))]; omega0
  | 2, _ =>
      rw [hOther ⟨0, by decide⟩ (fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)),
          hOther ⟨1, by decide⟩ (fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)),
          hOther ⟨3, by decide⟩ (fun h => (by decide : (3 : Nat) ≠ 2) (congrArg Fin.val h))]; omega0
  | 3, _ =>
      rw [hOther ⟨0, by decide⟩ (fun h => (by decide : (0 : Nat) ≠ 3) (congrArg Fin.val h)),
          hOther ⟨1, by decide⟩ (fun h => (by decide : (1 : Nat) ≠ 3) (congrArg Fin.val h)),
          hOther ⟨2, by decide⟩ (fun h => (by decide : (2 : Nat) ≠ 3) (congrArg Fin.val h))]; omega0

private theorem sum_fin4_pair (g : Fin 4 → Int) (m1 m2 : Fin 4) (hNe : m1 ≠ m2)
    (hOther : ∀ j : Fin 4, j ≠ m1 → j ≠ m2 → g j = 0) :
    g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ = g m1 + g m2 := by
  have hSplit : ∀ k : Fin 4,
      g k = (if k = m1 then g m1 else 0) + (if k = m2 then g m2 else 0) := by
    intro k
    by_cases h1 : k = m1
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hNe]; omega0
    · by_cases h2 : k = m2
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]; omega0
      · rw [ite_eq_right h1, ite_eq_right h2, hOther k h1 h2]; omega0
  have h1 := sum_fin4_single (fun k => if k = m1 then g m1 else 0) m1
    (fun j hj => ite_eq_right hj)
  have h2 := sum_fin4_single (fun k => if k = m2 then g m2 else 0) m2
    (fun j hj => ite_eq_right hj)
  rw [ite_eq_left rfl] at h1 h2
  rw [hSplit ⟨0, by decide⟩, hSplit ⟨1, by decide⟩, hSplit ⟨2, by decide⟩, hSplit ⟨3, by decide⟩]
  omega0

/-- Pure 1D linear coboundary lemma on 4 generic linear functions `(p_i, q_i)` over `ℚ`. -/
private theorem linear4_coboundary (p q : Fin 4 → Rational)
    (hpNe : ∀ i : Fin 4, p i ≠ 0) (hqNe : ∀ i : Fin 4, q i ≠ 0)
    (hDetNe : ∀ i j : Fin 4, i ≠ j → q i * p j - p i * q j ≠ 0) :
    cross4 p q ⟨0, by decide⟩ + cross4 p q ⟨1, by decide⟩ +
      cross4 p q ⟨2, by decide⟩ + cross4 p q ⟨3, by decide⟩ =
    (if 0 < q ⟨0, by decide⟩ ∧ 0 < q ⟨1, by decide⟩ ∧ 0 < q ⟨2, by decide⟩ ∧ 0 < q ⟨3, by decide⟩
      then 1 else 0) -
    (if 0 < p ⟨0, by decide⟩ ∧ 0 < p ⟨1, by decide⟩ ∧ 0 < p ⟨2, by decide⟩ ∧ 0 < p ⟨3, by decide⟩
      then 1 else 0) := by
  have hEnterUniq : ∀ i j : Fin 4, cross4 p q i = 1 → cross4 p q j = 1 → i = j := by
    intro i j hi hj
    by_cases hEq : i = j
    · exact hEq
    · unfold cross4 at hi hj
      by_cases hci : p i < 0 ∧ 0 < q i ∧ ∀ k : Fin 4, k ≠ i → 0 < q i * p k - p i * q k
      · by_cases hcj : p j < 0 ∧ 0 < q j ∧ ∀ k : Fin 4, k ≠ j → 0 < q j * p k - p j * q k
        · have h1 := hci.2.2 j (fun h => hEq h.symm)
          have h2 := hcj.2.2 i hEq
          have hSym : q j * p i - p j * q i = -(q i * p j - p i * q j) := by ring1
          rw [hSym] at h2
          exact False.elim (rat_lt_asymm h2 (rat_neg_neg h1))
        · rw [ite_eq_right hcj] at hj
          by_cases hcj2 : 0 < p j ∧ q j < 0 ∧ ∀ k : Fin 4, k ≠ j → q j * p k - p j * q k < 0
          · rw [ite_eq_left hcj2] at hj; exact False.elim (by omega0)
          · rw [ite_eq_right hcj2] at hj; exact False.elim (by omega0)
      · rw [ite_eq_right hci] at hi
        by_cases hci2 : 0 < p i ∧ q i < 0 ∧ ∀ k : Fin 4, k ≠ i → q i * p k - p i * q k < 0
        · rw [ite_eq_left hci2] at hi; exact False.elim (by omega0)
        · rw [ite_eq_right hci2] at hi; exact False.elim (by omega0)
  have hExitUniq : ∀ i j : Fin 4, cross4 p q i = -1 → cross4 p q j = -1 → i = j := by
    intro i j hi hj
    by_cases hEq : i = j
    · exact hEq
    · unfold cross4 at hi hj
      by_cases hci1 : p i < 0 ∧ 0 < q i ∧ ∀ k : Fin 4, k ≠ i → 0 < q i * p k - p i * q k
      · rw [ite_eq_left hci1] at hi; exact False.elim (by omega0)
      · rw [ite_eq_right hci1] at hi
        by_cases hci2 : 0 < p i ∧ q i < 0 ∧ ∀ k : Fin 4, k ≠ i → q i * p k - p i * q k < 0
        · by_cases hcj1 : p j < 0 ∧ 0 < q j ∧ ∀ k : Fin 4, k ≠ j → 0 < q j * p k - p j * q k
          · rw [ite_eq_left hcj1] at hj; exact False.elim (by omega0)
          · rw [ite_eq_right hcj1] at hj
            by_cases hcj2 : 0 < p j ∧ q j < 0 ∧ ∀ k : Fin 4, k ≠ j → q j * p k - p j * q k < 0
            · have h1 := hci2.2.2 j (fun h => hEq h.symm)
              have h2 := hcj2.2.2 i hEq
              have hSym : q j * p i - p j * q i = -(q i * p j - p i * q j) := by ring1
              rw [hSym] at h2
              exact False.elim (rat_lt_asymm (rat_neg_pos h1) h2)
            · rw [ite_eq_right hcj2] at hj; exact False.elim (by omega0)
        · rw [ite_eq_right hci2] at hi; exact False.elim (by omega0)
  have hAllFin4 : ∀ (P : Fin 4 → Prop),
      (P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ ∧ P ⟨2, by decide⟩ ∧ P ⟨3, by decide⟩) ↔ ∀ k : Fin 4, P k := by
    intro P
    constructor
    · intro ⟨h0, h1, h2, h3⟩ ⟨kv, hkv⟩
      match kv, hkv with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
    · intro h; exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩⟩
  have hExNeg : ∀ (f : Fin 4 → Rational), (∀ k, f k ≠ 0) →
      (∀ k, 0 < f k) ∨ (∃ k : Fin 4, f k < 0) := by
    intro f hne
    rcases rat_pos_or_neg_of_ne (hne ⟨0, by decide⟩) with h0 | h0
    · rcases rat_pos_or_neg_of_ne (hne ⟨1, by decide⟩) with h1 | h1
      · rcases rat_pos_or_neg_of_ne (hne ⟨2, by decide⟩) with h2 | h2
        · rcases rat_pos_or_neg_of_ne (hne ⟨3, by decide⟩) with h3 | h3
          · exact Or.inl ((hAllFin4 (fun k => 0 < f k)).mp ⟨h0, h1, h2, h3⟩)
          · exact Or.inr ⟨⟨3, by decide⟩, h3⟩
        · exact Or.inr ⟨⟨2, by decide⟩, h2⟩
      · exact Or.inr ⟨⟨1, by decide⟩, h1⟩
    · exact Or.inr ⟨⟨0, by decide⟩, h0⟩
  have hExBothNeg : (∃ k : Fin 4, p k < 0 ∧ q k < 0) ∨ (∀ k : Fin 4, ¬ (p k < 0 ∧ q k < 0)) := by
    by_cases h0 : p ⟨0, by decide⟩ < 0 ∧ q ⟨0, by decide⟩ < 0
    · exact Or.inl ⟨⟨0, by decide⟩, h0⟩
    · by_cases h1 : p ⟨1, by decide⟩ < 0 ∧ q ⟨1, by decide⟩ < 0
      · exact Or.inl ⟨⟨1, by decide⟩, h1⟩
      · by_cases h2 : p ⟨2, by decide⟩ < 0 ∧ q ⟨2, by decide⟩ < 0
        · exact Or.inl ⟨⟨2, by decide⟩, h2⟩
        · by_cases h3 : p ⟨3, by decide⟩ < 0 ∧ q ⟨3, by decide⟩ < 0
          · exact Or.inl ⟨⟨3, by decide⟩, h3⟩
          · exact Or.inr ((hAllFin4 (fun k => ¬ (p k < 0 ∧ q k < 0))).mp ⟨h0, h1, h2, h3⟩)
  -- Case A: some face stays strictly negative at both p and q
  rcases hExBothNeg with ⟨k0, hpk0, hqk0⟩ | hNoBothNeg
  · have hAllZero : ∀ i : Fin 4, cross4 p q i = 0 := by
      intro i
      unfold cross4
      have hn1 : ¬ (p i < 0 ∧ 0 < q i ∧ ∀ j : Fin 4, j ≠ i → 0 < q i * p j - p i * q j) := by
        intro h
        have hNe : k0 ≠ i := fun heq => rat_lt_asymm h.2.1 (heq ▸ hqk0)
        exact rat_lt_asymm (h.2.2 k0 hNe) (cross_det_enter_neg h.1 h.2.1 hpk0 hqk0)
      have hn2 : ¬ (0 < p i ∧ q i < 0 ∧ ∀ j : Fin 4, j ≠ i → q i * p j - p i * q j < 0) := by
        intro h
        have hNe : k0 ≠ i := fun heq => rat_lt_asymm h.1 (heq ▸ hpk0)
        exact rat_lt_asymm (cross_det_exit_neg h.1 h.2.1 hpk0 hqk0) (h.2.2 k0 hNe)
      rw [ite_eq_right hn1, ite_eq_right hn2]
    have hNotQ : ¬ (0 < q ⟨0, by decide⟩ ∧ 0 < q ⟨1, by decide⟩ ∧ 0 < q ⟨2, by decide⟩ ∧ 0 < q ⟨3, by decide⟩) :=
      fun h => rat_lt_asymm ((hAllFin4 (fun k => 0 < q k)).mp h k0) hqk0
    have hNotP : ¬ (0 < p ⟨0, by decide⟩ ∧ 0 < p ⟨1, by decide⟩ ∧ 0 < p ⟨2, by decide⟩ ∧ 0 < p ⟨3, by decide⟩) :=
      fun h => rat_lt_asymm ((hAllFin4 (fun k => 0 < p k)).mp h k0) hpk0
    rw [hAllZero ⟨0, by decide⟩, hAllZero ⟨1, by decide⟩, hAllZero ⟨2, by decide⟩, hAllZero ⟨3, by decide⟩,
        ite_eq_right hNotQ, ite_eq_right hNotP]
    rfl
  -- Otherwise no face is negative at both p and q
  · rcases hExNeg p hpNe with hAllP | hSomeP
    · -- All p_k > 0
      have hInP : 0 < p ⟨0, by decide⟩ ∧ 0 < p ⟨1, by decide⟩ ∧ 0 < p ⟨2, by decide⟩ ∧ 0 < p ⟨3, by decide⟩ :=
        (hAllFin4 (fun k => 0 < p k)).mpr hAllP
      rcases hExNeg q hqNe with hAllQ | hSomeQ
      · -- Also all q_k > 0
        have hInQ : 0 < q ⟨0, by decide⟩ ∧ 0 < q ⟨1, by decide⟩ ∧ 0 < q ⟨2, by decide⟩ ∧ 0 < q ⟨3, by decide⟩ :=
          (hAllFin4 (fun k => 0 < q k)).mpr hAllQ
        have hAllZero : ∀ i : Fin 4, cross4 p q i = 0 := by
          intro i; unfold cross4
          rw [ite_eq_right (fun h => rat_lt_asymm (hAllP i) h.1),
              ite_eq_right (fun h => rat_lt_asymm (hAllQ i) h.2.1)]
        rw [hAllZero ⟨0, by decide⟩, hAllZero ⟨1, by decide⟩, hAllZero ⟨2, by decide⟩, hAllZero ⟨3, by decide⟩,
            ite_eq_left hInQ, ite_eq_left hInP]
        rfl
      · -- All p_k > 0, some q_k < 0: unique exiting face m
        have hNotQ : ¬ (0 < q ⟨0, by decide⟩ ∧ 0 < q ⟨1, by decide⟩ ∧ 0 < q ⟨2, by decide⟩ ∧ 0 < q ⟨3, by decide⟩) := by
          intro h; rcases hSomeQ with ⟨k, hk⟩
          exact rat_lt_asymm ((hAllFin4 (fun j => 0 < q j)).mp h k) hk
        rcases exists_min_fin4 (fun j => q j < 0) (fun j => crossTime (p j) (q j)) hSomeQ with ⟨m, hqm, hMin⟩
        have hmCross : cross4 p q m = -1 := by
          unfold cross4
          rw [ite_eq_right (fun h => rat_lt_asymm (hAllP m) h.1)]
          have hCond : 0 < p m ∧ q m < 0 ∧ ∀ j : Fin 4, j ≠ m → q m * p j - p m * q j < 0 := by
            refine ⟨hAllP m, hqm, fun j hjNe => ?_⟩
            rcases rat_pos_or_neg_of_ne (hqNe j) with hqjPos | hqjNeg
            · exact cross_det_exit_pos (hAllP m) hqm (hAllP j) hqjPos
            · have hLe := hMin j hqjNeg
              have hNeT : crossTime (p m) (q m) ≠ crossTime (p j) (q j) := by
                intro hEq
                have hd1 : q m - p m < 0 := by
                  have h1 := rat_neg_neg (rat_sub_pos (rat_lt_trans hqm (hAllP m)))
                  have he : -(p m - q m) = q m - p m := by ring1
                  rw [he] at h1; exact h1
                have hd2 : q j - p j < 0 := by
                  have h1 := rat_neg_neg (rat_sub_pos (rat_lt_trans hqjNeg (hAllP j)))
                  have he : -(p j - q j) = q j - p j := by ring1
                  rw [he] at h1; exact h1
                have hd1Ne : q m - p m ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                have hd2Ne : q j - p j ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                have hSub := crossTime_sub (p m) (q m) (p j) (q j) hd1Ne hd2Ne
                rw [hEq] at hSub
                have hZ : crossTime (p j) (q j) - crossTime (p j) (q j) = 0 := by ring1
                rw [hZ] at hSub
                have hProd := mul_ne_zero_direct hd1Ne hd2Ne
                have hZeroNum : q m * p j - p m * q j = 0 := by
                  have hM := congrArg (fun x => x * ((q m - p m) * (q j - p j))) hSub
                  rw [div_mul_cancel_of_ne _ _ hProd] at hM
                  have hL : 0 * ((q m - p m) * (q j - p j)) = 0 := by ring1
                  rw [hL] at hM; exact hM.symm
                exact hDetNe m j (fun h => hjNe h.symm) hZeroNum
              exact (cross_det_exit_exit (hAllP m) hqm (hAllP j) hqjNeg).2
                ⟨hLe, fun hGe => hNeT (Order.Basic.le_antisymm _ _ hLe hGe)⟩
          rw [ite_eq_left hCond]
        have hOther : ∀ j : Fin 4, j ≠ m → cross4 p q j = 0 := by
          intro j hjNe
          unfold cross4
          rw [ite_eq_right (fun h => rat_lt_asymm (hAllP j) h.1)]
          by_cases h2 : 0 < p j ∧ q j < 0 ∧ ∀ k : Fin 4, k ≠ j → q j * p k - p j * q k < 0
          · have hjM : cross4 p q j = -1 := by
              unfold cross4
              rw [ite_eq_right (fun h => rat_lt_asymm (hAllP j) h.1), ite_eq_left h2]
            exact False.elim (hjNe (hExitUniq j m hjM hmCross))
          · rw [ite_eq_right h2]
        rw [sum_fin4_single (cross4 p q) m hOther, hmCross, ite_eq_right hNotQ, ite_eq_left hInP]
        rfl
    · -- Some p_k < 0
      have hNotP : ¬ (0 < p ⟨0, by decide⟩ ∧ 0 < p ⟨1, by decide⟩ ∧ 0 < p ⟨2, by decide⟩ ∧ 0 < p ⟨3, by decide⟩) := by
        intro h; rcases hSomeP with ⟨k, hk⟩
        exact rat_lt_asymm ((hAllFin4 (fun j => 0 < p j)).mp h k) hk
      rcases hExNeg q hqNe with hAllQ | hSomeQ
      · -- Some p_k < 0, all q_k > 0: unique entering face m
        have hInQ : 0 < q ⟨0, by decide⟩ ∧ 0 < q ⟨1, by decide⟩ ∧ 0 < q ⟨2, by decide⟩ ∧ 0 < q ⟨3, by decide⟩ :=
          (hAllFin4 (fun k => 0 < q k)).mpr hAllQ
        rcases exists_max_fin4 (fun j => p j < 0) (fun j => crossTime (p j) (q j)) hSomeP with ⟨m, hpm, hMax⟩
        have hmCross : cross4 p q m = 1 := by
          unfold cross4
          have hCond : p m < 0 ∧ 0 < q m ∧ ∀ j : Fin 4, j ≠ m → 0 < q m * p j - p m * q j := by
            refine ⟨hpm, hAllQ m, fun j hjNe => ?_⟩
            rcases rat_pos_or_neg_of_ne (hpNe j) with hpjPos | hpjNeg
            · exact cross_det_enter_pos hpm (hAllQ m) hpjPos (hAllQ j)
            · have hLe := hMax j hpjNeg
              have hNeT : crossTime (p j) (q j) ≠ crossTime (p m) (q m) := by
                intro hEq
                have hd1 : 0 < q m - p m := rat_sub_pos (rat_lt_trans hpm (hAllQ m))
                have hd2 : 0 < q j - p j := rat_sub_pos (rat_lt_trans hpjNeg (hAllQ j))
                have hd1Ne : q m - p m ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                have hd2Ne : q j - p j ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                have hSub := crossTime_sub (p m) (q m) (p j) (q j) hd1Ne hd2Ne
                rw [hEq] at hSub
                have hZ : crossTime (p m) (q m) - crossTime (p m) (q m) = 0 := by ring1
                rw [hZ] at hSub
                have hProd := mul_ne_zero_direct hd1Ne hd2Ne
                have hZeroNum : q m * p j - p m * q j = 0 := by
                  have hM := congrArg (fun x => x * ((q m - p m) * (q j - p j))) hSub
                  rw [div_mul_cancel_of_ne _ _ hProd] at hM
                  have hL : 0 * ((q m - p m) * (q j - p j)) = 0 := by ring1
                  rw [hL] at hM; exact hM.symm
                exact hDetNe m j (fun h => hjNe h.symm) hZeroNum
              exact (cross_det_enter_enter hpm (hAllQ m) hpjNeg (hAllQ j)).2
                ⟨hLe, fun hGe => hNeT (Order.Basic.le_antisymm _ _ hLe hGe)⟩
          rw [ite_eq_left hCond]
        have hOther : ∀ j : Fin 4, j ≠ m → cross4 p q j = 0 := by
          intro j hjNe
          unfold cross4
          by_cases h1 : p j < 0 ∧ 0 < q j ∧ ∀ k : Fin 4, k ≠ j → 0 < q j * p k - p j * q k
          · have hjM : cross4 p q j = 1 := by unfold cross4; rw [ite_eq_left h1]
            exact False.elim (hjNe (hEnterUniq j m hjM hmCross))
          · rw [ite_eq_right h1, ite_eq_right (fun h => rat_lt_asymm (hAllQ j) h.2.1)]
        rw [sum_fin4_single (cross4 p q) m hOther, hmCross, ite_eq_left hInQ, ite_eq_right hNotP]
        rfl
      · -- Some p_k < 0 AND some q_k < 0 (and none both < 0)
        have hNotQ : ¬ (0 < q ⟨0, by decide⟩ ∧ 0 < q ⟨1, by decide⟩ ∧ 0 < q ⟨2, by decide⟩ ∧ 0 < q ⟨3, by decide⟩) := by
          intro h; rcases hSomeQ with ⟨k, hk⟩
          exact rat_lt_asymm ((hAllFin4 (fun j => 0 < q j)).mp h k) hk
        rcases exists_max_fin4 (fun j => p j < 0) (fun j => crossTime (p j) (q j)) hSomeP with ⟨iS, hpiS, hMax⟩
        rcases exists_min_fin4 (fun j => q j < 0) (fun j => crossTime (p j) (q j)) hSomeQ with ⟨jS, hqjS, hMin⟩
        have hqiS : 0 < q iS := by
          rcases rat_pos_or_neg_of_ne (hqNe iS) with h | h
          · exact h
          · exact False.elim (hNoBothNeg iS ⟨hpiS, h⟩)
        have hpjS : 0 < p jS := by
          rcases rat_pos_or_neg_of_ne (hpNe jS) with h | h
          · exact h
          · exact False.elim (hNoBothNeg jS ⟨h, hqjS⟩)
        have hIJNe : iS ≠ jS := fun h => rat_lt_asymm hqiS (h ▸ hqjS)
        rcases rat_pos_or_neg_of_ne (hDetNe iS jS hIJNe) with hDetPos | hDetNeg
        · -- t_{iS} < t_{jS}: cross4 iS = +1 and cross4 jS = -1, all others 0
          have hTlt : crossTime (p iS) (q iS) < crossTime (p jS) (q jS) :=
            (cross_det_enter_exit hpiS hqiS hpjS hqjS).1 hDetPos
          have hiCross : cross4 p q iS = 1 := by
            unfold cross4
            have hCond : p iS < 0 ∧ 0 < q iS ∧ ∀ k : Fin 4, k ≠ iS → 0 < q iS * p k - p iS * q k := by
              refine ⟨hpiS, hqiS, fun k hkNe => ?_⟩
              rcases rat_pos_or_neg_of_ne (hpNe k) with hpkPos | hpkNeg
              · rcases rat_pos_or_neg_of_ne (hqNe k) with hqkPos | hqkNeg
                · exact cross_det_enter_pos hpiS hqiS hpkPos hqkPos
                · have hTk : crossTime (p iS) (q iS) < crossTime (p k) (q k) :=
                    ⟨Order.Basic.le_trans _ _ _ hTlt.1 (hMin k hqkNeg),
                     fun hGe => hTlt.2 (Order.Basic.le_trans _ _ _ (hMin k hqkNeg) hGe)⟩
                  exact (cross_det_enter_exit hpiS hqiS hpkPos hqkNeg).2 hTk
              · have hqkPos : 0 < q k := by
                  rcases rat_pos_or_neg_of_ne (hqNe k) with h | h
                  · exact h
                  · exact False.elim (hNoBothNeg k ⟨hpkNeg, h⟩)
                have hLe := hMax k hpkNeg
                have hNeT : crossTime (p k) (q k) ≠ crossTime (p iS) (q iS) := by
                  intro hEq
                  have hd1 : 0 < q iS - p iS := rat_sub_pos (rat_lt_trans hpiS hqiS)
                  have hd2 : 0 < q k - p k := rat_sub_pos (rat_lt_trans hpkNeg hqkPos)
                  have hd1Ne : q iS - p iS ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                  have hd2Ne : q k - p k ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                  have hSub := crossTime_sub (p iS) (q iS) (p k) (q k) hd1Ne hd2Ne
                  rw [hEq] at hSub
                  have hZ : crossTime (p iS) (q iS) - crossTime (p iS) (q iS) = 0 := by ring1
                  rw [hZ] at hSub
                  have hProd := mul_ne_zero_direct hd1Ne hd2Ne
                  have hZeroNum : q iS * p k - p iS * q k = 0 := by
                    have hM := congrArg (fun x => x * ((q iS - p iS) * (q k - p k))) hSub
                    rw [div_mul_cancel_of_ne _ _ hProd] at hM
                    have hL : 0 * ((q iS - p iS) * (q k - p k)) = 0 := by ring1
                    rw [hL] at hM; exact hM.symm
                  exact hDetNe iS k (fun h => hkNe h.symm) hZeroNum
                exact (cross_det_enter_enter hpiS hqiS hpkNeg hqkPos).2
                  ⟨hLe, fun hGe => hNeT (Order.Basic.le_antisymm _ _ hLe hGe)⟩
            rw [ite_eq_left hCond]
          have hjCross : cross4 p q jS = -1 := by
            unfold cross4
            rw [ite_eq_right (fun h => rat_lt_asymm hpjS h.1)]
            have hCond : 0 < p jS ∧ q jS < 0 ∧ ∀ k : Fin 4, k ≠ jS → q jS * p k - p jS * q k < 0 := by
              refine ⟨hpjS, hqjS, fun k hkNe => ?_⟩
              rcases rat_pos_or_neg_of_ne (hqNe k) with hqkPos | hqkNeg
              · rcases rat_pos_or_neg_of_ne (hpNe k) with hpkPos | hpkNeg
                · exact cross_det_exit_pos hpjS hqjS hpkPos hqkPos
                · have hTk : crossTime (p k) (q k) < crossTime (p jS) (q jS) :=
                    ⟨Order.Basic.le_trans _ _ _ (hMax k hpkNeg) hTlt.1,
                     fun hGe => hTlt.2 (Order.Basic.le_trans _ _ _ hGe (hMax k hpkNeg))⟩
                  have hPos := (cross_det_enter_exit hpkNeg hqkPos hpjS hqjS).2 hTk
                  have hSym : q jS * p k - p jS * q k = -(q k * p jS - p k * q jS) := by ring1
                  rw [hSym]; exact rat_neg_neg hPos
              · have hpkPos : 0 < p k := by
                  rcases rat_pos_or_neg_of_ne (hpNe k) with h | h
                  · exact h
                  · exact False.elim (hNoBothNeg k ⟨h, hqkNeg⟩)
                have hLe := hMin k hqkNeg
                have hNeT : crossTime (p jS) (q jS) ≠ crossTime (p k) (q k) := by
                  intro hEq
                  have hd1 : q jS - p jS < 0 := by
                    have h1 := rat_neg_neg (rat_sub_pos (rat_lt_trans hqjS hpjS))
                    have he : -(p jS - q jS) = q jS - p jS := by ring1
                    rw [he] at h1; exact h1
                  have hd2 : q k - p k < 0 := by
                    have h1 := rat_neg_neg (rat_sub_pos (rat_lt_trans hqkNeg hpkPos))
                    have he : -(p k - q k) = q k - p k := by ring1
                    rw [he] at h1; exact h1
                  have hd1Ne : q jS - p jS ≠ 0 := fun h => hd1.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                  have hd2Ne : q k - p k ≠ 0 := fun h => hd2.2 (h ▸ Order.Basic.le_refl (0 : Rational))
                  have hSub := crossTime_sub (p jS) (q jS) (p k) (q k) hd1Ne hd2Ne
                  rw [hEq] at hSub
                  have hZ : crossTime (p k) (q k) - crossTime (p k) (q k) = 0 := by ring1
                  rw [hZ] at hSub
                  have hProd := mul_ne_zero_direct hd1Ne hd2Ne
                  have hZeroNum : q jS * p k - p jS * q k = 0 := by
                    have hM := congrArg (fun x => x * ((q jS - p jS) * (q k - p k))) hSub
                    rw [div_mul_cancel_of_ne _ _ hProd] at hM
                    have hL : 0 * ((q jS - p jS) * (q k - p k)) = 0 := by ring1
                    rw [hL] at hM; exact hM.symm
                  exact hDetNe jS k (fun h => hkNe h.symm) hZeroNum
                exact (cross_det_exit_exit hpjS hqjS hpkPos hqkNeg).2
                  ⟨hLe, fun hGe => hNeT (Order.Basic.le_antisymm _ _ hLe hGe)⟩
            rw [ite_eq_left hCond]
          have hOther : ∀ k : Fin 4, k ≠ iS → k ≠ jS → cross4 p q k = 0 := by
            intro k hki hkj
            unfold cross4
            by_cases h1 : p k < 0 ∧ 0 < q k ∧ ∀ r : Fin 4, r ≠ k → 0 < q k * p r - p k * q r
            · have hk1 : cross4 p q k = 1 := by unfold cross4; rw [ite_eq_left h1]
              exact False.elim (hki (hEnterUniq k iS hk1 hiCross))
            · rw [ite_eq_right h1]
              by_cases h2 : 0 < p k ∧ q k < 0 ∧ ∀ r : Fin 4, r ≠ k → q k * p r - p k * q r < 0
              · have hk2 : cross4 p q k = -1 := by
                  unfold cross4; rw [ite_eq_right h1, ite_eq_left h2]
                exact False.elim (hkj (hExitUniq k jS hk2 hjCross))
              · rw [ite_eq_right h2]
          rw [sum_fin4_pair (cross4 p q) iS jS hIJNe hOther, hiCross, hjCross,
              ite_eq_right hNotQ, ite_eq_right hNotP]
          rfl
        · -- t_{jS} < t_{iS}: every cross4 k = 0
          have hAllZero : ∀ k : Fin 4, cross4 p q k = 0 := by
            intro k
            unfold cross4
            have hn1 : ¬ (p k < 0 ∧ 0 < q k ∧ ∀ r : Fin 4, r ≠ k → 0 < q k * p r - p k * q r) := by
              intro h
              by_cases hkEq : k = iS
              · subst hkEq
                exact rat_lt_asymm (h.2.2 jS (fun he => hIJNe he.symm)) hDetNeg
              · have h1 := h.2.2 iS (fun he => hkEq he.symm)
                have hGt := (cross_det_enter_enter h.1 h.2.1 hpiS hqiS).1 h1
                exact hGt.2 (hMax k h.1)
            have hn2 : ¬ (0 < p k ∧ q k < 0 ∧ ∀ r : Fin 4, r ≠ k → q k * p r - p k * q r < 0) := by
              intro h
              by_cases hkEq : k = jS
              · subst hkEq
                have h1 := h.2.2 iS hIJNe
                have hSym : q k * p iS - p k * q iS = -(q iS * p k - p iS * q k) := by ring1
                rw [hSym] at h1
                exact rat_lt_asymm (rat_neg_pos hDetNeg) h1
              · have h1 := h.2.2 jS (fun he => hkEq he.symm)
                have hLt := (cross_det_exit_exit h.1 h.2.1 hpjS hqjS).1 h1
                exact hLt.2 (hMin k h.2.1)
            rw [ite_eq_right hn1, ite_eq_right hn2]
          rw [hAllZero ⟨0, by decide⟩, hAllZero ⟨1, by decide⟩,
              hAllZero ⟨2, by decide⟩, hAllZero ⟨3, by decide⟩,
              ite_eq_right hNotQ, ite_eq_right hNotP]
          rfl

private def tetFace (a b c d x : Point3) : Fin 4 → Rational
  | ⟨0, _⟩ => orient3 a b c x
  | ⟨1, _⟩ => -orient3 a b d x
  | ⟨2, _⟩ => orient3 a c d x
  | ⟨3, _⟩ => -orient3 b c d x

section
attribute [local irreducible] orient3

private theorem cross4_face_0 {a b c d : Point3} {seg : Segment3}
    (hVol : 0 < orient3 a b c d) :
    cross4 (tetFace a b c d seg.start) (tetFace a b c d seg.finish) ⟨0, by decide⟩ =
      segmentTrianglePierceSign seg ⟨a, b, c⟩ := by
  let p := tetFace a b c d seg.start
  let q := tetFace a b c d seg.finish
  have hDet01 : q ⟨0, by decide⟩ * p ⟨1, by decide⟩ - p ⟨0, by decide⟩ * q ⟨1, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish a b := plucker_01 a b c d seg.start seg.finish
  have hDet02 : q ⟨0, by decide⟩ * p ⟨2, by decide⟩ - p ⟨0, by decide⟩ * q ⟨2, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish c a := plucker_02 a b c d seg.start seg.finish
  have hDet03 : q ⟨0, by decide⟩ * p ⟨3, by decide⟩ - p ⟨0, by decide⟩ * q ⟨3, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish b c := plucker_03 a b c d seg.start seg.finish
  have hPosIff : ∀ x : Rational, (0 < orient3 a b c d * x) ↔ 0 < x := fun x =>
    ⟨rat_pos_of_mul_pos_left hVol, rat_mul_pos hVol⟩
  have hNegIff : ∀ x : Rational, (orient3 a b c d * x < 0) ↔ x < 0 := fun x =>
    ⟨rat_neg_of_mul_neg_left hVol, rat_mul_neg_of_pos_neg hVol⟩
  have hE1 : (∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → 0 < q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j) ↔
      (0 < orient3 seg.start seg.finish a b ∧ 0 < orient3 seg.start seg.finish b c ∧
        0 < orient3 seg.start seg.finish c a) := by
    constructor
    · intro h
      exact ⟨(hPosIff _).mp (hDet01 ▸ h ⟨1, by decide⟩ (by decide)),
             (hPosIff _).mp (hDet03 ▸ h ⟨3, by decide⟩ (by decide)),
             (hPosIff _).mp (hDet02 ▸ h ⟨2, by decide⟩ (by decide))⟩
    · intro ⟨hab, hbc, hca⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 0, _ => exact False.elim (hjNe rfl)
      | 1, _ => exact hDet01.symm ▸ (hPosIff _).mpr hab
      | 2, _ => exact hDet02.symm ▸ (hPosIff _).mpr hca
      | 3, _ => exact hDet03.symm ▸ (hPosIff _).mpr hbc
  have hE2 : (∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j < 0) ↔
      (orient3 seg.start seg.finish a b < 0 ∧ orient3 seg.start seg.finish b c < 0 ∧
        orient3 seg.start seg.finish c a < 0) := by
    constructor
    · intro h
      exact ⟨(hNegIff _).mp (hDet01 ▸ h ⟨1, by decide⟩ (by decide)),
             (hNegIff _).mp (hDet03 ▸ h ⟨3, by decide⟩ (by decide)),
             (hNegIff _).mp (hDet02 ▸ h ⟨2, by decide⟩ (by decide))⟩
    · intro ⟨hab, hbc, hca⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 0, _ => exact False.elim (hjNe rfl)
      | 1, _ => exact hDet01.symm ▸ (hNegIff _).mpr hab
      | 2, _ => exact hDet02.symm ▸ (hNegIff _).mpr hca
      | 3, _ => exact hDet03.symm ▸ (hNegIff _).mpr hbc
  unfold cross4 segmentTrianglePierceSign
  change (if p ⟨0, by decide⟩ < 0 ∧ 0 < q ⟨0, by decide⟩ ∧
      (∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → 0 < q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j) then 1
    else if 0 < p ⟨0, by decide⟩ ∧ q ⟨0, by decide⟩ < 0 ∧
      (∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j < 0) then -1
    else 0) = _
  have hp0 : p ⟨0, by decide⟩ = orient3 a b c seg.start := rfl
  have hq0 : q ⟨0, by decide⟩ = orient3 a b c seg.finish := rfl
  by_cases h1 : orient3 a b c seg.start < 0 ∧ 0 < orient3 a b c seg.finish ∧
      0 < orient3 seg.start seg.finish a b ∧ 0 < orient3 seg.start seg.finish b c ∧
      0 < orient3 seg.start seg.finish c a
  · have h1' : p ⟨0, by decide⟩ < 0 ∧ 0 < q ⟨0, by decide⟩ ∧
        ∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → 0 < q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j :=
      ⟨hp0.symm ▸ h1.1, hq0.symm ▸ h1.2.1, hE1.mpr h1.2.2⟩
    rw [ite_eq_left h1', ite_eq_left h1]
  · have h1' : ¬ (p ⟨0, by decide⟩ < 0 ∧ 0 < q ⟨0, by decide⟩ ∧
        ∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → 0 < q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j) :=
      fun h => h1 ⟨hp0 ▸ h.1, hq0 ▸ h.2.1, hE1.mp h.2.2⟩
    rw [ite_eq_right h1', ite_eq_right h1]
    by_cases h2 : 0 < orient3 a b c seg.start ∧ orient3 a b c seg.finish < 0 ∧
        orient3 seg.start seg.finish a b < 0 ∧ orient3 seg.start seg.finish b c < 0 ∧
        orient3 seg.start seg.finish c a < 0
    · have h2' : 0 < p ⟨0, by decide⟩ ∧ q ⟨0, by decide⟩ < 0 ∧
          ∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j < 0 :=
        ⟨hp0.symm ▸ h2.1, hq0.symm ▸ h2.2.1, hE2.mpr h2.2.2⟩
      rw [ite_eq_left h2', ite_eq_left h2]
    · have h2' : ¬ (0 < p ⟨0, by decide⟩ ∧ q ⟨0, by decide⟩ < 0 ∧
          ∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → q ⟨0, by decide⟩ * p j - p ⟨0, by decide⟩ * q j < 0) :=
        fun h => h2 ⟨hp0 ▸ h.1, hq0 ▸ h.2.1, hE2.mp h.2.2⟩
      rw [ite_eq_right h2', ite_eq_right h2]

private theorem cross4_face_1 {a b c d : Point3} {seg : Segment3}
    (hVol : 0 < orient3 a b c d) :
    cross4 (tetFace a b c d seg.start) (tetFace a b c d seg.finish) ⟨1, by decide⟩ =
      -segmentTrianglePierceSign seg ⟨a, b, d⟩ := by
  let p := tetFace a b c d seg.start
  let q := tetFace a b c d seg.finish
  have hDet01 : q ⟨0, by decide⟩ * p ⟨1, by decide⟩ - p ⟨0, by decide⟩ * q ⟨1, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish a b := plucker_01 a b c d seg.start seg.finish
  have hDet12 : q ⟨1, by decide⟩ * p ⟨2, by decide⟩ - p ⟨1, by decide⟩ * q ⟨2, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish a d := plucker_12 a b c d seg.start seg.finish
  have hDet13 : q ⟨1, by decide⟩ * p ⟨3, by decide⟩ - p ⟨1, by decide⟩ * q ⟨3, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish d b := plucker_13 a b c d seg.start seg.finish
  have hPosIff : ∀ x : Rational, (0 < orient3 a b c d * x) ↔ 0 < x := fun x =>
    ⟨rat_pos_of_mul_pos_left hVol, rat_mul_pos hVol⟩
  have hNegIff : ∀ x : Rational, (orient3 a b c d * x < 0) ↔ x < 0 := fun x =>
    ⟨rat_neg_of_mul_neg_left hVol, rat_mul_neg_of_pos_neg hVol⟩
  have hSwap := fun x y => orient3_swap_cd seg.start seg.finish y x
  have hE1 : (∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → 0 < q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j) ↔
      (orient3 seg.start seg.finish a b < 0 ∧ orient3 seg.start seg.finish b d < 0 ∧
        orient3 seg.start seg.finish d a < 0) := by
    constructor
    · intro h
      have h0 := h ⟨0, by decide⟩ (by decide)
      have h2 := h ⟨2, by decide⟩ (by decide)
      have h3 := h ⟨3, by decide⟩ (by decide)
      have hs0 : q ⟨1, by decide⟩ * p ⟨0, by decide⟩ - p ⟨1, by decide⟩ * q ⟨0, by decide⟩ =
          -(orient3 a b c d * orient3 seg.start seg.finish a b) := by rw [← hDet01]; ring1
      rw [hs0] at h0; rw [hDet12] at h2; rw [hDet13] at h3
      refine ⟨(hNegIff _).mp (rat_neg_of_neg_pos h0), ?_, ?_⟩
      · have hdb := (hPosIff _).mp h3
        rw [hSwap b d]; exact rat_neg_neg hdb
      · have had := (hPosIff _).mp h2
        rw [hSwap d a]; exact rat_neg_neg had
    · intro ⟨hab, hbd, hda⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 1, _ => exact False.elim (hjNe rfl)
      | 0, _ =>
          have hs0 : q ⟨1, by decide⟩ * p ⟨0, by decide⟩ - p ⟨1, by decide⟩ * q ⟨0, by decide⟩ =
              -(orient3 a b c d * orient3 seg.start seg.finish a b) := by rw [← hDet01]; ring1
          rw [hs0]; exact rat_neg_pos ((hNegIff _).mpr hab)
      | 2, _ => rw [hDet12]; apply (hPosIff _).mpr; rw [hSwap a d]; exact rat_neg_pos hda
      | 3, _ => rw [hDet13]; apply (hPosIff _).mpr; rw [hSwap d b]; exact rat_neg_pos hbd
  have hE2 : (∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j < 0) ↔
      (0 < orient3 seg.start seg.finish a b ∧ 0 < orient3 seg.start seg.finish b d ∧
        0 < orient3 seg.start seg.finish d a) := by
    constructor
    · intro h
      have h0 := h ⟨0, by decide⟩ (by decide)
      have h2 := h ⟨2, by decide⟩ (by decide)
      have h3 := h ⟨3, by decide⟩ (by decide)
      have hs0 : q ⟨1, by decide⟩ * p ⟨0, by decide⟩ - p ⟨1, by decide⟩ * q ⟨0, by decide⟩ =
          -(orient3 a b c d * orient3 seg.start seg.finish a b) := by rw [← hDet01]; ring1
      rw [hs0] at h0; rw [hDet12] at h2; rw [hDet13] at h3
      refine ⟨(hPosIff _).mp (rat_pos_of_neg_neg h0), ?_, ?_⟩
      · have hdb := (hNegIff _).mp h3
        rw [hSwap b d]; exact rat_neg_pos hdb
      · have had := (hNegIff _).mp h2
        rw [hSwap d a]; exact rat_neg_pos had
    · intro ⟨hab, hbd, hda⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 1, _ => exact False.elim (hjNe rfl)
      | 0, _ =>
          have hs0 : q ⟨1, by decide⟩ * p ⟨0, by decide⟩ - p ⟨1, by decide⟩ * q ⟨0, by decide⟩ =
              -(orient3 a b c d * orient3 seg.start seg.finish a b) := by rw [← hDet01]; ring1
          rw [hs0]; exact rat_neg_neg ((hPosIff _).mpr hab)
      | 2, _ => rw [hDet12]; apply (hNegIff _).mpr; rw [hSwap a d]; exact rat_neg_neg hda
      | 3, _ => rw [hDet13]; apply (hNegIff _).mpr; rw [hSwap d b]; exact rat_neg_neg hbd
  unfold cross4 segmentTrianglePierceSign
  change (if p ⟨1, by decide⟩ < 0 ∧ 0 < q ⟨1, by decide⟩ ∧
      (∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → 0 < q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j) then 1
    else if 0 < p ⟨1, by decide⟩ ∧ q ⟨1, by decide⟩ < 0 ∧
      (∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j < 0) then -1
    else 0) = _
  have hp1 : p ⟨1, by decide⟩ = -orient3 a b d seg.start := rfl
  have hq1 : q ⟨1, by decide⟩ = -orient3 a b d seg.finish := rfl
  by_cases h1 : orient3 a b d seg.start < 0 ∧ 0 < orient3 a b d seg.finish ∧
      0 < orient3 seg.start seg.finish a b ∧ 0 < orient3 seg.start seg.finish b d ∧
      0 < orient3 seg.start seg.finish d a
  · have hn1 : ¬ (p ⟨1, by decide⟩ < 0 ∧ 0 < q ⟨1, by decide⟩ ∧
        ∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → 0 < q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j) :=
      fun h => rat_lt_asymm (rat_pos_of_neg_neg (hp1 ▸ h.1)) h1.1
    have h2' : 0 < p ⟨1, by decide⟩ ∧ q ⟨1, by decide⟩ < 0 ∧
        ∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j < 0 :=
      ⟨hp1.symm ▸ rat_neg_pos h1.1, hq1.symm ▸ rat_neg_neg h1.2.1, hE2.mpr h1.2.2⟩
    rw [ite_eq_left h1, ite_eq_right hn1, ite_eq_left h2']
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < orient3 a b d seg.start ∧ orient3 a b d seg.finish < 0 ∧
        orient3 seg.start seg.finish a b < 0 ∧ orient3 seg.start seg.finish b d < 0 ∧
        orient3 seg.start seg.finish d a < 0
    · have h1' : p ⟨1, by decide⟩ < 0 ∧ 0 < q ⟨1, by decide⟩ ∧
          ∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → 0 < q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j :=
        ⟨hp1.symm ▸ rat_neg_neg h2.1, hq1.symm ▸ rat_neg_pos h2.2.1, hE1.mpr h2.2.2⟩
      rw [ite_eq_left h2, ite_eq_left h1']; rfl
    · have hn1 : ¬ (p ⟨1, by decide⟩ < 0 ∧ 0 < q ⟨1, by decide⟩ ∧
          ∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → 0 < q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j) :=
        fun h => h2 ⟨rat_pos_of_neg_neg (hp1 ▸ h.1), rat_neg_of_neg_pos (hq1 ▸ h.2.1), hE1.mp h.2.2⟩
      have hn2 : ¬ (0 < p ⟨1, by decide⟩ ∧ q ⟨1, by decide⟩ < 0 ∧
          ∀ j : Fin 4, j ≠ ⟨1, by decide⟩ → q ⟨1, by decide⟩ * p j - p ⟨1, by decide⟩ * q j < 0) :=
        fun h => h1 ⟨rat_neg_of_neg_pos (hp1 ▸ h.1), rat_pos_of_neg_neg (hq1 ▸ h.2.1), hE2.mp h.2.2⟩
      rw [ite_eq_right h2, ite_eq_right hn1, ite_eq_right hn2]; rfl

private theorem cross4_face_2 {a b c d : Point3} {seg : Segment3}
    (hVol : 0 < orient3 a b c d) :
    cross4 (tetFace a b c d seg.start) (tetFace a b c d seg.finish) ⟨2, by decide⟩ =
      segmentTrianglePierceSign seg ⟨a, c, d⟩ := by
  let p := tetFace a b c d seg.start
  let q := tetFace a b c d seg.finish
  have hDet02 : q ⟨0, by decide⟩ * p ⟨2, by decide⟩ - p ⟨0, by decide⟩ * q ⟨2, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish c a := plucker_02 a b c d seg.start seg.finish
  have hDet12 : q ⟨1, by decide⟩ * p ⟨2, by decide⟩ - p ⟨1, by decide⟩ * q ⟨2, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish a d := plucker_12 a b c d seg.start seg.finish
  have hDet23 : q ⟨2, by decide⟩ * p ⟨3, by decide⟩ - p ⟨2, by decide⟩ * q ⟨3, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish c d := plucker_23 a b c d seg.start seg.finish
  have hPosIff : ∀ x : Rational, (0 < orient3 a b c d * x) ↔ 0 < x := fun x =>
    ⟨rat_pos_of_mul_pos_left hVol, rat_mul_pos hVol⟩
  have hNegIff : ∀ x : Rational, (orient3 a b c d * x < 0) ↔ x < 0 := fun x =>
    ⟨rat_neg_of_mul_neg_left hVol, rat_mul_neg_of_pos_neg hVol⟩
  have hSwap := fun x y => orient3_swap_cd seg.start seg.finish y x
  have hs0 : q ⟨2, by decide⟩ * p ⟨0, by decide⟩ - p ⟨2, by decide⟩ * q ⟨0, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish a c := by
    have h : q ⟨2, by decide⟩ * p ⟨0, by decide⟩ - p ⟨2, by decide⟩ * q ⟨0, by decide⟩ =
        -(orient3 a b c d * orient3 seg.start seg.finish c a) := by rw [← hDet02]; ring1
    rw [h, hSwap c a]; ring1
  have hs1 : q ⟨2, by decide⟩ * p ⟨1, by decide⟩ - p ⟨2, by decide⟩ * q ⟨1, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish d a := by
    have h : q ⟨2, by decide⟩ * p ⟨1, by decide⟩ - p ⟨2, by decide⟩ * q ⟨1, by decide⟩ =
        -(orient3 a b c d * orient3 seg.start seg.finish a d) := by rw [← hDet12]; ring1
    rw [h, hSwap a d]; ring1
  have hE1 : (∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → 0 < q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j) ↔
      (0 < orient3 seg.start seg.finish a c ∧ 0 < orient3 seg.start seg.finish c d ∧
        0 < orient3 seg.start seg.finish d a) := by
    constructor
    · intro h
      exact ⟨(hPosIff _).mp (hs0 ▸ h ⟨0, by decide⟩ (by decide)),
             (hPosIff _).mp (hDet23 ▸ h ⟨3, by decide⟩ (by decide)),
             (hPosIff _).mp (hs1 ▸ h ⟨1, by decide⟩ (by decide))⟩
    · intro ⟨hac, hcd, hda⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 2, _ => exact False.elim (hjNe rfl)
      | 0, _ => exact hs0.symm ▸ (hPosIff _).mpr hac
      | 1, _ => exact hs1.symm ▸ (hPosIff _).mpr hda
      | 3, _ => exact hDet23.symm ▸ (hPosIff _).mpr hcd
  have hE2 : (∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j < 0) ↔
      (orient3 seg.start seg.finish a c < 0 ∧ orient3 seg.start seg.finish c d < 0 ∧
        orient3 seg.start seg.finish d a < 0) := by
    constructor
    · intro h
      exact ⟨(hNegIff _).mp (hs0 ▸ h ⟨0, by decide⟩ (by decide)),
             (hNegIff _).mp (hDet23 ▸ h ⟨3, by decide⟩ (by decide)),
             (hNegIff _).mp (hs1 ▸ h ⟨1, by decide⟩ (by decide))⟩
    · intro ⟨hac, hcd, hda⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 2, _ => exact False.elim (hjNe rfl)
      | 0, _ => exact hs0.symm ▸ (hNegIff _).mpr hac
      | 1, _ => exact hs1.symm ▸ (hNegIff _).mpr hda
      | 3, _ => exact hDet23.symm ▸ (hNegIff _).mpr hcd
  unfold cross4 segmentTrianglePierceSign
  change (if p ⟨2, by decide⟩ < 0 ∧ 0 < q ⟨2, by decide⟩ ∧
      (∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → 0 < q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j) then 1
    else if 0 < p ⟨2, by decide⟩ ∧ q ⟨2, by decide⟩ < 0 ∧
      (∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j < 0) then -1
    else 0) = _
  have hp2 : p ⟨2, by decide⟩ = orient3 a c d seg.start := rfl
  have hq2 : q ⟨2, by decide⟩ = orient3 a c d seg.finish := rfl
  by_cases h1 : orient3 a c d seg.start < 0 ∧ 0 < orient3 a c d seg.finish ∧
      0 < orient3 seg.start seg.finish a c ∧ 0 < orient3 seg.start seg.finish c d ∧
      0 < orient3 seg.start seg.finish d a
  · have h1' : p ⟨2, by decide⟩ < 0 ∧ 0 < q ⟨2, by decide⟩ ∧
        ∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → 0 < q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j :=
      ⟨hp2.symm ▸ h1.1, hq2.symm ▸ h1.2.1, hE1.mpr h1.2.2⟩
    rw [ite_eq_left h1', ite_eq_left h1]
  · have h1' : ¬ (p ⟨2, by decide⟩ < 0 ∧ 0 < q ⟨2, by decide⟩ ∧
        ∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → 0 < q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j) :=
      fun h => h1 ⟨hp2 ▸ h.1, hq2 ▸ h.2.1, hE1.mp h.2.2⟩
    rw [ite_eq_right h1', ite_eq_right h1]
    by_cases h2 : 0 < orient3 a c d seg.start ∧ orient3 a c d seg.finish < 0 ∧
        orient3 seg.start seg.finish a c < 0 ∧ orient3 seg.start seg.finish c d < 0 ∧
        orient3 seg.start seg.finish d a < 0
    · have h2' : 0 < p ⟨2, by decide⟩ ∧ q ⟨2, by decide⟩ < 0 ∧
          ∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j < 0 :=
        ⟨hp2.symm ▸ h2.1, hq2.symm ▸ h2.2.1, hE2.mpr h2.2.2⟩
      rw [ite_eq_left h2', ite_eq_left h2]
    · have h2' : ¬ (0 < p ⟨2, by decide⟩ ∧ q ⟨2, by decide⟩ < 0 ∧
          ∀ j : Fin 4, j ≠ ⟨2, by decide⟩ → q ⟨2, by decide⟩ * p j - p ⟨2, by decide⟩ * q j < 0) :=
        fun h => h2 ⟨hp2 ▸ h.1, hq2 ▸ h.2.1, hE2.mp h.2.2⟩
      rw [ite_eq_right h2', ite_eq_right h2]

private theorem cross4_face_3 {a b c d : Point3} {seg : Segment3}
    (hVol : 0 < orient3 a b c d) :
    cross4 (tetFace a b c d seg.start) (tetFace a b c d seg.finish) ⟨3, by decide⟩ =
      -segmentTrianglePierceSign seg ⟨b, c, d⟩ := by
  let p := tetFace a b c d seg.start
  let q := tetFace a b c d seg.finish
  have hDet03 : q ⟨0, by decide⟩ * p ⟨3, by decide⟩ - p ⟨0, by decide⟩ * q ⟨3, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish b c := plucker_03 a b c d seg.start seg.finish
  have hDet13 : q ⟨1, by decide⟩ * p ⟨3, by decide⟩ - p ⟨1, by decide⟩ * q ⟨3, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish d b := plucker_13 a b c d seg.start seg.finish
  have hDet23 : q ⟨2, by decide⟩ * p ⟨3, by decide⟩ - p ⟨2, by decide⟩ * q ⟨3, by decide⟩ =
      orient3 a b c d * orient3 seg.start seg.finish c d := plucker_23 a b c d seg.start seg.finish
  have hPosIff : ∀ x : Rational, (0 < orient3 a b c d * x) ↔ 0 < x := fun x =>
    ⟨rat_pos_of_mul_pos_left hVol, rat_mul_pos hVol⟩
  have hNegIff : ∀ x : Rational, (orient3 a b c d * x < 0) ↔ x < 0 := fun x =>
    ⟨rat_neg_of_mul_neg_left hVol, rat_mul_neg_of_pos_neg hVol⟩
  have hs0 : q ⟨3, by decide⟩ * p ⟨0, by decide⟩ - p ⟨3, by decide⟩ * q ⟨0, by decide⟩ =
      -(orient3 a b c d * orient3 seg.start seg.finish b c) := by rw [← hDet03]; ring1
  have hs1 : q ⟨3, by decide⟩ * p ⟨1, by decide⟩ - p ⟨3, by decide⟩ * q ⟨1, by decide⟩ =
      -(orient3 a b c d * orient3 seg.start seg.finish d b) := by rw [← hDet13]; ring1
  have hs2 : q ⟨3, by decide⟩ * p ⟨2, by decide⟩ - p ⟨3, by decide⟩ * q ⟨2, by decide⟩ =
      -(orient3 a b c d * orient3 seg.start seg.finish c d) := by rw [← hDet23]; ring1
  have hE1 : (∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → 0 < q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j) ↔
      (orient3 seg.start seg.finish b c < 0 ∧ orient3 seg.start seg.finish c d < 0 ∧
        orient3 seg.start seg.finish d b < 0) := by
    constructor
    · intro h
      exact ⟨(hNegIff _).mp (rat_neg_of_neg_pos (hs0 ▸ h ⟨0, by decide⟩ (by decide))),
             (hNegIff _).mp (rat_neg_of_neg_pos (hs2 ▸ h ⟨2, by decide⟩ (by decide))),
             (hNegIff _).mp (rat_neg_of_neg_pos (hs1 ▸ h ⟨1, by decide⟩ (by decide)))⟩
    · intro ⟨hbc, hcd, hdb⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 3, _ => exact False.elim (hjNe rfl)
      | 0, _ => rw [hs0]; exact rat_neg_pos ((hNegIff _).mpr hbc)
      | 1, _ => rw [hs1]; exact rat_neg_pos ((hNegIff _).mpr hdb)
      | 2, _ => rw [hs2]; exact rat_neg_pos ((hNegIff _).mpr hcd)
  have hE2 : (∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j < 0) ↔
      (0 < orient3 seg.start seg.finish b c ∧ 0 < orient3 seg.start seg.finish c d ∧
        0 < orient3 seg.start seg.finish d b) := by
    constructor
    · intro h
      exact ⟨(hPosIff _).mp (rat_pos_of_neg_neg (hs0 ▸ h ⟨0, by decide⟩ (by decide))),
             (hPosIff _).mp (rat_pos_of_neg_neg (hs2 ▸ h ⟨2, by decide⟩ (by decide))),
             (hPosIff _).mp (rat_pos_of_neg_neg (hs1 ▸ h ⟨1, by decide⟩ (by decide)))⟩
    · intro ⟨hbc, hcd, hdb⟩ ⟨jv, hjv⟩ hjNe
      match jv, hjv with
      | 3, _ => exact False.elim (hjNe rfl)
      | 0, _ => rw [hs0]; exact rat_neg_neg ((hPosIff _).mpr hbc)
      | 1, _ => rw [hs1]; exact rat_neg_neg ((hPosIff _).mpr hdb)
      | 2, _ => rw [hs2]; exact rat_neg_neg ((hPosIff _).mpr hcd)
  unfold cross4 segmentTrianglePierceSign
  change (if p ⟨3, by decide⟩ < 0 ∧ 0 < q ⟨3, by decide⟩ ∧
      (∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → 0 < q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j) then 1
    else if 0 < p ⟨3, by decide⟩ ∧ q ⟨3, by decide⟩ < 0 ∧
      (∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j < 0) then -1
    else 0) = _
  have hp3 : p ⟨3, by decide⟩ = -orient3 b c d seg.start := rfl
  have hq3 : q ⟨3, by decide⟩ = -orient3 b c d seg.finish := rfl
  by_cases h1 : orient3 b c d seg.start < 0 ∧ 0 < orient3 b c d seg.finish ∧
      0 < orient3 seg.start seg.finish b c ∧ 0 < orient3 seg.start seg.finish c d ∧
      0 < orient3 seg.start seg.finish d b
  · have hn1 : ¬ (p ⟨3, by decide⟩ < 0 ∧ 0 < q ⟨3, by decide⟩ ∧
        ∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → 0 < q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j) :=
      fun h => rat_lt_asymm (rat_pos_of_neg_neg (hp3 ▸ h.1)) h1.1
    have h2' : 0 < p ⟨3, by decide⟩ ∧ q ⟨3, by decide⟩ < 0 ∧
        ∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j < 0 :=
      ⟨hp3.symm ▸ rat_neg_pos h1.1, hq3.symm ▸ rat_neg_neg h1.2.1, hE2.mpr h1.2.2⟩
    rw [ite_eq_left h1, ite_eq_right hn1, ite_eq_left h2']
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < orient3 b c d seg.start ∧ orient3 b c d seg.finish < 0 ∧
        orient3 seg.start seg.finish b c < 0 ∧ orient3 seg.start seg.finish c d < 0 ∧
        orient3 seg.start seg.finish d b < 0
    · have h1' : p ⟨3, by decide⟩ < 0 ∧ 0 < q ⟨3, by decide⟩ ∧
          ∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → 0 < q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j :=
        ⟨hp3.symm ▸ rat_neg_neg h2.1, hq3.symm ▸ rat_neg_pos h2.2.1, hE1.mpr h2.2.2⟩
      rw [ite_eq_left h2, ite_eq_left h1']; rfl
    · have hn1 : ¬ (p ⟨3, by decide⟩ < 0 ∧ 0 < q ⟨3, by decide⟩ ∧
          ∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → 0 < q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j) :=
        fun h => h2 ⟨rat_pos_of_neg_neg (hp3 ▸ h.1), rat_neg_of_neg_pos (hq3 ▸ h.2.1), hE1.mp h.2.2⟩
      have hn2 : ¬ (0 < p ⟨3, by decide⟩ ∧ q ⟨3, by decide⟩ < 0 ∧
          ∀ j : Fin 4, j ≠ ⟨3, by decide⟩ → q ⟨3, by decide⟩ * p j - p ⟨3, by decide⟩ * q j < 0) :=
        fun h => h1 ⟨rat_neg_of_neg_pos (hp3 ▸ h.1), rat_pos_of_neg_neg (hq3 ▸ h.2.1), hE2.mp h.2.2⟩
      rw [ite_eq_right h2, ite_eq_right hn1, ite_eq_right hn2]; rfl

private theorem inTetrahedron_pos_vol {a b c d x : Point3} (hVol : 0 < orient3 a b c d) :
    inTetrahedron a b c d x =
      if 0 < orient3 a b c x ∧ 0 < -orient3 a b d x ∧ 0 < orient3 a c d x ∧ 0 < -orient3 b c d x
      then 1 else 0 := by
  unfold inTetrahedron
  by_cases h1 : 0 < orient3 a b c x ∧ 0 < -orient3 a b d x ∧
      0 < orient3 a c d x ∧ 0 < -orient3 b c d x
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hNotNeg : ¬ (orient3 a b c x < 0 ∧ -orient3 a b d x < 0 ∧
        orient3 a c d x < 0 ∧ -orient3 b c d x < 0) := by
      intro ⟨h0, h1', h2, h3⟩
      have hSum := orient3_tetrahedron_sum a b c d x
      have hPos : 0 < -(orient3 a b c x + -orient3 a b d x + orient3 a c d x + -orient3 b c d x) := by
        have ha := rat_add_pos (rat_neg_pos h0) (rat_neg_pos h1')
        have hb := rat_add_pos (rat_neg_pos h2) (rat_neg_pos h3)
        have hc := rat_add_pos ha hb
        have he : (-orient3 a b c x + -(-orient3 a b d x)) + (-orient3 a c d x + -(-orient3 b c d x)) =
            -(orient3 a b c x + -orient3 a b d x + orient3 a c d x + -orient3 b c d x) := by ring1
        rw [← he]; exact hc
      have hEq : orient3 a b c x + -orient3 a b d x + orient3 a c d x + -orient3 b c d x =
          orient3 a b c d := by rw [← hSum]; ring1
      rw [hEq] at hPos
      exact rat_lt_asymm hVol (rat_neg_of_neg_pos hPos)
    rw [ite_eq_right hNotNeg]

private theorem tetrahedron_coboundary_pos {a b c d : Point3} {seg : Segment3}
    (hGen : SegmentTetGeneric a b c d seg) (hVol : 0 < orient3 a b c d) :
    segmentTrianglePierceSign seg ⟨a, b, c⟩ - segmentTrianglePierceSign seg ⟨a, b, d⟩ +
      segmentTrianglePierceSign seg ⟨a, c, d⟩ - segmentTrianglePierceSign seg ⟨b, c, d⟩ =
    inTetrahedron a b c d seg.finish - inTetrahedron a b c d seg.start := by
  let p := tetFace a b c d seg.start
  let q := tetFace a b c d seg.finish
  have hpNe : ∀ k : Fin 4, p k ≠ 0 := by
    intro ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ => exact hGen.p0Ne
    | 1, _ => exact rat_neg_ne_zero hGen.p1Ne
    | 2, _ => exact hGen.p2Ne
    | 3, _ => exact rat_neg_ne_zero hGen.p3Ne
  have hqNe : ∀ k : Fin 4, q k ≠ 0 := by
    intro ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ => exact hGen.q0Ne
    | 1, _ => exact rat_neg_ne_zero hGen.q1Ne
    | 2, _ => exact hGen.q2Ne
    | 3, _ => exact rat_neg_ne_zero hGen.q3Ne
  have hSwap := fun x y => orient3_swap_cd seg.start seg.finish y x
  have hDetNe : ∀ i j : Fin 4, i ≠ j → q i * p j - p i * q j ≠ 0 := by
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
    have hVNe := hGen.volNe
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => exact False.elim (hij rfl)
    | 0, _, 1, _ =>
        change orient3 a b c seg.finish * (-orient3 a b d seg.start) -
          orient3 a b c seg.start * (-orient3 a b d seg.finish) ≠ 0
        rw [plucker_01]; exact mul_ne_zero_direct hVNe hGen.eAB
    | 0, _, 2, _ =>
        change orient3 a b c seg.finish * orient3 a c d seg.start -
          orient3 a b c seg.start * orient3 a c d seg.finish ≠ 0
        rw [plucker_02, hSwap c a]; exact mul_ne_zero_direct hVNe (rat_neg_ne_zero hGen.eAC)
    | 0, _, 3, _ =>
        change orient3 a b c seg.finish * (-orient3 b c d seg.start) -
          orient3 a b c seg.start * (-orient3 b c d seg.finish) ≠ 0
        rw [plucker_03]; exact mul_ne_zero_direct hVNe hGen.eBC
    | 1, _, 0, _ =>
        change (-orient3 a b d seg.finish) * orient3 a b c seg.start -
          (-orient3 a b d seg.start) * orient3 a b c seg.finish ≠ 0
        have hs : (-orient3 a b d seg.finish) * orient3 a b c seg.start -
            (-orient3 a b d seg.start) * orient3 a b c seg.finish =
            -(orient3 a b c d * orient3 seg.start seg.finish a b) := by
          rw [← plucker_01 a b c d seg.start seg.finish]; ring1
        rw [hs]; exact rat_neg_ne_zero (mul_ne_zero_direct hVNe hGen.eAB)
    | 1, _, 1, _ => exact False.elim (hij rfl)
    | 1, _, 2, _ =>
        change (-orient3 a b d seg.finish) * orient3 a c d seg.start -
          (-orient3 a b d seg.start) * orient3 a c d seg.finish ≠ 0
        rw [plucker_12]; exact mul_ne_zero_direct hVNe hGen.eAD
    | 1, _, 3, _ =>
        change (-orient3 a b d seg.finish) * (-orient3 b c d seg.start) -
          (-orient3 a b d seg.start) * (-orient3 b c d seg.finish) ≠ 0
        rw [plucker_13, hSwap d b]; exact mul_ne_zero_direct hVNe (rat_neg_ne_zero hGen.eBD)
    | 2, _, 0, _ =>
        change orient3 a c d seg.finish * orient3 a b c seg.start -
          orient3 a c d seg.start * orient3 a b c seg.finish ≠ 0
        have hs : orient3 a c d seg.finish * orient3 a b c seg.start -
            orient3 a c d seg.start * orient3 a b c seg.finish =
            -(orient3 a b c d * orient3 seg.start seg.finish c a) := by
          rw [← plucker_02 a b c d seg.start seg.finish]; ring1
        rw [hs, hSwap c a]; exact rat_neg_ne_zero (mul_ne_zero_direct hVNe (rat_neg_ne_zero hGen.eAC))
    | 2, _, 1, _ =>
        change orient3 a c d seg.finish * (-orient3 a b d seg.start) -
          orient3 a c d seg.start * (-orient3 a b d seg.finish) ≠ 0
        have hs : orient3 a c d seg.finish * (-orient3 a b d seg.start) -
            orient3 a c d seg.start * (-orient3 a b d seg.finish) =
            -(orient3 a b c d * orient3 seg.start seg.finish a d) := by
          rw [← plucker_12 a b c d seg.start seg.finish]; ring1
        rw [hs]; exact rat_neg_ne_zero (mul_ne_zero_direct hVNe hGen.eAD)
    | 2, _, 2, _ => exact False.elim (hij rfl)
    | 2, _, 3, _ =>
        change orient3 a c d seg.finish * (-orient3 b c d seg.start) -
          orient3 a c d seg.start * (-orient3 b c d seg.finish) ≠ 0
        rw [plucker_23]; exact mul_ne_zero_direct hVNe hGen.eCD
    | 3, _, 0, _ =>
        change (-orient3 b c d seg.finish) * orient3 a b c seg.start -
          (-orient3 b c d seg.start) * orient3 a b c seg.finish ≠ 0
        have hs : (-orient3 b c d seg.finish) * orient3 a b c seg.start -
            (-orient3 b c d seg.start) * orient3 a b c seg.finish =
            -(orient3 a b c d * orient3 seg.start seg.finish b c) := by
          rw [← plucker_03 a b c d seg.start seg.finish]; ring1
        rw [hs]; exact rat_neg_ne_zero (mul_ne_zero_direct hVNe hGen.eBC)
    | 3, _, 1, _ =>
        change (-orient3 b c d seg.finish) * (-orient3 a b d seg.start) -
          (-orient3 b c d seg.start) * (-orient3 a b d seg.finish) ≠ 0
        have hs : (-orient3 b c d seg.finish) * (-orient3 a b d seg.start) -
            (-orient3 b c d seg.start) * (-orient3 a b d seg.finish) =
            -(orient3 a b c d * orient3 seg.start seg.finish d b) := by
          rw [← plucker_13 a b c d seg.start seg.finish]; ring1
        rw [hs, hSwap d b]; exact rat_neg_ne_zero (mul_ne_zero_direct hVNe (rat_neg_ne_zero hGen.eBD))
    | 3, _, 2, _ =>
        change (-orient3 b c d seg.finish) * orient3 a c d seg.start -
          (-orient3 b c d seg.start) * orient3 a c d seg.finish ≠ 0
        have hs : (-orient3 b c d seg.finish) * orient3 a c d seg.start -
            (-orient3 b c d seg.start) * orient3 a c d seg.finish =
            -(orient3 a b c d * orient3 seg.start seg.finish c d) := by
          rw [← plucker_23 a b c d seg.start seg.finish]; ring1
        rw [hs]; exact rat_neg_ne_zero (mul_ne_zero_direct hVNe hGen.eCD)
    | 3, _, 3, _ => exact False.elim (hij rfl)
  have hLin := linear4_coboundary p q hpNe hqNe hDetNe
  rw [cross4_face_0 hVol, cross4_face_1 hVol, cross4_face_2 hVol, cross4_face_3 hVol] at hLin
  rw [inTetrahedron_pos_vol hVol, inTetrahedron_pos_vol hVol]
  have hSumEq :
      segmentTrianglePierceSign seg ⟨a, b, c⟩ - segmentTrianglePierceSign seg ⟨a, b, d⟩ +
        segmentTrianglePierceSign seg ⟨a, c, d⟩ - segmentTrianglePierceSign seg ⟨b, c, d⟩ =
      segmentTrianglePierceSign seg ⟨a, b, c⟩ + -segmentTrianglePierceSign seg ⟨a, b, d⟩ +
        segmentTrianglePierceSign seg ⟨a, c, d⟩ + -segmentTrianglePierceSign seg ⟨b, c, d⟩ := by
    omega0
  rw [hSumEq]
  exact hLin

end

/-- **Exact discrete 3D tetrahedron Stokes coboundary theorem** over `ℚ`:
for any generic segment `seg` and non-degenerate tetrahedron `(a, b, c, d)`, the alternating sum
of signed face piercings equals `inTetrahedron(seg.finish) - inTetrahedron(seg.start)`. -/
theorem tetrahedron_pierce_coboundary {a b c d : Point3} {seg : Segment3}
    (hGen : SegmentTetGeneric a b c d seg) :
    segmentTrianglePierceSign seg ⟨a, b, c⟩ - segmentTrianglePierceSign seg ⟨a, b, d⟩ +
      segmentTrianglePierceSign seg ⟨a, c, d⟩ - segmentTrianglePierceSign seg ⟨b, c, d⟩ =
    inTetrahedron a b c d seg.finish - inTetrahedron a b c d seg.start := by
  rcases rat_pos_or_neg_of_ne hGen.volNe with hPos | hNeg
  · exact tetrahedron_coboundary_pos hGen hPos
  · -- Swap `b` and `c` to make volume positive!
    have hVol' : 0 < orient3 a c b d := by
      have hSw : orient3 a c b d = -orient3 a b c d := by
        unfold orient3 Point3.dot Point3.sub cross; ring1
      rw [hSw]; exact rat_neg_pos hNeg
    have hGen' : SegmentTetGeneric a c b d seg := by
      have hNegNe : ∀ {x : Rational}, x ≠ 0 → -x ≠ 0 := rat_neg_ne_zero
      have hSw1 : ∀ x y z w : Point3, orient3 x z y w = -orient3 x y z w := by
        intro x y z w; unfold orient3 Point3.dot Point3.sub cross; ring1
      have hSw2 : ∀ x y z w : Point3, orient3 y x z w = -orient3 x y z w := by
        intro x y z w; unfold orient3 Point3.dot Point3.sub cross; ring1
      have hSw3 : ∀ x y z w : Point3, orient3 x y w z = -orient3 x y z w := by
        intro x y z w; unfold orient3 Point3.dot Point3.sub cross; ring1
      exact
        { volNe := fun h => hVol'.2 (h ▸ Order.Basic.le_refl (0 : Rational))
          startFaces :=
            { faceABC := hSw1 a b c seg.start ▸ hNegNe hGen.p0Ne
              faceABD := hGen.p2Ne
              faceACD := hGen.p1Ne
              faceBCD := hSw2 b c d seg.start ▸ hNegNe hGen.p3Ne }
          finishFaces :=
            { faceABC := hSw1 a b c seg.finish ▸ hNegNe hGen.q0Ne
              faceABD := hGen.q2Ne
              faceACD := hGen.q1Ne
              faceBCD := hSw2 b c d seg.finish ▸ hNegNe hGen.q3Ne }
          edges :=
            { eAB := hGen.eAC
              eAC := hGen.eAB
              eAD := hGen.eAD
              eBC := hSw3 seg.start seg.finish b c ▸ hNegNe hGen.eBC
              eBD := hGen.eCD
              eCD := hGen.eBD } }
    have hMain := tetrahedron_coboundary_pos hGen' hVol'
    have hInSwap : ∀ x : Point3, inTetrahedron a c b d x = -inTetrahedron a b c d x := by
      intro x
      unfold inTetrahedron
      have hf0 : orient3 a c b x = -orient3 a b c x := by
        unfold orient3 Point3.dot Point3.sub cross; ring1
      have hf3 : orient3 c b d x = -orient3 b c d x := by
        unfold orient3 Point3.dot Point3.sub cross; ring1
      rw [hf0, hf3]
      set f0 := orient3 a b c x
      set f1 := orient3 a b d x
      set f2 := orient3 a c d x
      set f3 := orient3 b c d x
      have hNegLt : ∀ y : Rational, (-y < 0) ↔ 0 < y := fun y =>
        ⟨rat_pos_of_neg_neg, rat_neg_neg⟩
      have hNegGt : ∀ y : Rational, (0 < -y) ↔ y < 0 := fun y =>
        ⟨rat_neg_of_neg_pos, rat_neg_pos⟩
      have hNN : -(-f3) = f3 := by ring1
      rw [hNN]
      by_cases h1 : 0 < f0 ∧ 0 < -f1 ∧ 0 < f2 ∧ 0 < -f3
      · have hL1 : ¬ (0 < -f0 ∧ 0 < -f2 ∧ 0 < f1 ∧ 0 < f3) := fun h => rat_lt_asymm h1.1 ((hNegGt _).mp h.1)
        have hL2 : -f0 < 0 ∧ -f2 < 0 ∧ f1 < 0 ∧ f3 < 0 :=
          ⟨(hNegLt _).mpr h1.1, (hNegLt _).mpr h1.2.2.1, (hNegGt _).mp h1.2.1, (hNegGt _).mp h1.2.2.2⟩
        rw [ite_eq_left h1, ite_eq_right hL1, ite_eq_left hL2]
      · rw [ite_eq_right h1]
        by_cases h2 : f0 < 0 ∧ -f1 < 0 ∧ f2 < 0 ∧ -f3 < 0
        · have hL1 : 0 < -f0 ∧ 0 < -f2 ∧ 0 < f1 ∧ 0 < f3 :=
            ⟨(hNegGt _).mpr h2.1, (hNegGt _).mpr h2.2.2.1, (hNegLt _).mp h2.2.1, (hNegLt _).mp h2.2.2.2⟩
          rw [ite_eq_left h2, ite_eq_left hL1]; rfl
        · have hL1 : ¬ (0 < -f0 ∧ 0 < -f2 ∧ 0 < f1 ∧ 0 < f3) := fun h =>
            h2 ⟨(hNegGt _).mp h.1, (hNegLt _).mpr h.2.2.1, (hNegGt _).mp h.2.1, (hNegLt _).mpr h.2.2.2⟩
          have hL2 : ¬ (-f0 < 0 ∧ -f2 < 0 ∧ f1 < 0 ∧ f3 < 0) := fun h =>
            h1 ⟨(hNegLt _).mp h.1, (hNegGt _).mpr h.2.2.1, (hNegLt _).mp h.2.1, (hNegGt _).mpr h.2.2.2⟩
          rw [ite_eq_right h2, ite_eq_right hL1, ite_eq_right hL2]; rfl
    have hP0 := segmentTrianglePierceSign_swap_bc seg ⟨a, b, c⟩
    have hP3 : segmentTrianglePierceSign seg ⟨c, b, d⟩ = -segmentTrianglePierceSign seg ⟨b, c, d⟩ := by
      rw [segmentTrianglePierceSign_cyc seg c b d, segmentTrianglePierceSign_cyc seg b c d,
          segmentTrianglePierceSign_swap_bc seg ⟨d, b, c⟩]
    rw [hP0, hP3, hInSwap seg.finish, hInSwap seg.start] at hMain
    omega0

/-! ## Rational cone linking number and closed-loop telescoping -/

/-- Sum an integer function over the first `k` indices of `Fin n`. -/
@[expose] def sumFinPrefix {n : Nat} (f : Fin n → Int) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk => sumFinPrefix f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Sum an integer function over all `i : Fin n`. -/
@[expose] def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumFinPrefix f n (Nat.le_refl n)

/-- Additivity of finite prefix integer sums over `Fin n`. -/
theorem sumFinPrefix_add {n : Nat} (f g : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinPrefix (fun i => f i + g i) k hk = sumFinPrefix f k hk + sumFinPrefix g k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change sumFinPrefix (fun i => f i + g i) k _ + (f ⟨k, hk⟩ + g ⟨k, hk⟩) =
        (sumFinPrefix f k _ + f ⟨k, hk⟩) + (sumFinPrefix g k _ + g ⟨k, hk⟩)
      rw [sumFinPrefix_add f g k (Nat.le_of_succ_le hk)]
      omega0

private theorem sumFinPrefix_sub {n : Nat} (f g : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinPrefix (fun i => f i - g i) k hk = sumFinPrefix f k hk - sumFinPrefix g k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change sumFinPrefix (fun i => f i - g i) k _ + (f ⟨k, hk⟩ - g ⟨k, hk⟩) =
        (sumFinPrefix f k _ + f ⟨k, hk⟩) - (sumFinPrefix g k _ + g ⟨k, hk⟩)
      rw [sumFinPrefix_sub f g k (Nat.le_of_succ_le hk)]
      omega0

/-- Pointwise congruence for finite prefix integer sums over `Fin n`. -/
theorem sumFinPrefix_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i : Fin n, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ n), sumFinPrefix f k hk = sumFinPrefix g k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change sumFinPrefix f k _ + f ⟨k, hk⟩ = sumFinPrefix g k _ + g ⟨k, hk⟩
      rw [sumFinPrefix_congr h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

/-- A finite prefix sum of zeros equals `0`. -/
theorem sumFinPrefix_zero {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), sumFinPrefix (fun _ : Fin n => (0 : Int)) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
      change sumFinPrefix (fun _ : Fin n => (0 : Int)) k _ + 0 = 0
      rw [sumFinPrefix_zero k (Nat.le_of_succ_le hk)]
      rfl

private theorem sumFinPrefix_eq_of_eq {n m k : Nat} (f : Fin n → Int)
    (h : m = k) (hm : m ≤ n) (hk : k ≤ n) :
    sumFinPrefix f m hm = sumFinPrefix f k hk := by
  subst h; rfl

private theorem sumFinPrefix_telescope (loop : PolygonalLoop) (φ : Point3 → Int) :
    ∀ (k : Nat) (hk : k < loop.edgeCount),
      sumFinPrefix (fun j : Fin loop.edgeCount =>
          φ (loop.edge j).finish - φ (loop.edge j).start) (k + 1) (Nat.succ_le_of_lt hk) =
        φ (loop.edge ⟨k, hk⟩).finish - φ (loop.vertexAt ⟨0, Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree⟩)
  | 0, hk => by
      have h0 : (loop.edge ⟨0, hk⟩).start =
          loop.vertexAt ⟨0, Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree⟩ := rfl
      change 0 + (φ (loop.edge ⟨0, hk⟩).finish - φ (loop.edge ⟨0, hk⟩).start) = _
      rw [h0]
      omega0
  | k + 1, hk => by
      have hk' : k < loop.edgeCount := Nat.lt_of_succ_lt hk
      change sumFinPrefix (fun j : Fin loop.edgeCount =>
          φ (loop.edge j).finish - φ (loop.edge j).start) (k + 1) (Nat.succ_le_of_lt hk') +
          (φ (loop.edge ⟨k + 1, hk⟩).finish - φ (loop.edge ⟨k + 1, hk⟩).start) = _
      rw [sumFinPrefix_telescope loop φ k hk']
      have hLink : (loop.edge ⟨k, hk'⟩).finish = (loop.edge ⟨k + 1, hk⟩).start := by
        unfold PolygonalLoop.edge PolygonalLoop.vertexAt PolygonalLoop.nextIndex
        dsimp only
        have hMod : (k + 1) % loop.edgeCount = k + 1 :=
          Remainder.mod_eq_of_lt hk
        have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b) (ha : a < xs.length) (hb : b < xs.length),
            xs[a]'ha = xs[b]'hb := by intro xs a b hab; subst hab; intro ha hb; rfl
        exact hGet loop.vertices _ _ hMod _ _
      rw [hLink]
      omega0

/-- Telescoping sum of `φ(edge.finish) - φ(edge.start)` around any closed `PolygonalLoop` is `0`. -/
theorem sumFin_loop_telescope (loop : PolygonalLoop) (φ : Point3 → Int) :
    sumFin (fun j : Fin loop.edgeCount => φ (loop.edge j).finish - φ (loop.edge j).start) = 0 := by
  have hPos : 0 < loop.edgeCount := Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree
  have hLast : loop.edgeCount - 1 < loop.edgeCount := by omega0
  have hEqN : (loop.edgeCount - 1) + 1 = loop.edgeCount := by omega0
  have hTele := sumFinPrefix_telescope loop φ (loop.edgeCount - 1) hLast
  have hWrap : (loop.edge ⟨loop.edgeCount - 1, hLast⟩).finish =
      loop.vertexAt ⟨0, hPos⟩ := by
    unfold PolygonalLoop.edge PolygonalLoop.vertexAt PolygonalLoop.nextIndex
    dsimp only
    have hMod : ((loop.edgeCount - 1) + 1) % loop.edgeCount = 0 := by
      rw [hEqN]
      have h := Remainder.mul_add_mod loop.edgeCount 1 0
      rw [Nat.mul_one, Nat.add_zero] at h
      rw [h, Remainder.mod_eq_of_lt hPos]
    have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b) (ha : a < xs.length) (hb : b < xs.length),
        xs[a]'ha = xs[b]'hb := by intro xs a b hab; subst hab; intro ha hb; rfl
    exact hGet loop.vertices _ _ hMod _ _
  have hSumEq : sumFin (fun j : Fin loop.edgeCount => φ (loop.edge j).finish - φ (loop.edge j).start) =
      sumFinPrefix (fun j : Fin loop.edgeCount => φ (loop.edge j).finish - φ (loop.edge j).start)
        ((loop.edgeCount - 1) + 1) (Nat.succ_le_of_lt hLast) :=
    sumFinPrefix_eq_of_eq _ hEqN.symm (Nat.le_refl _) (Nat.succ_le_of_lt hLast)
  rw [hSumEq, hTele, hWrap]
  omega0

/-- Signed piercing count of all edges of `L₂` through a single rational triangle `tri`. -/
@[expose] def loopTrianglePierce (L₂ : PolygonalLoop) (tri : Triangle3) : Int :=
  sumFin (fun j : Fin L₂.edgeCount => segmentTrianglePierceSign (L₂.edge j) tri)

/-- Swapping `b` and `c` in a triangle negates `loopTrianglePierce`. -/
theorem loopTrianglePierce_swap_bc (L₂ : PolygonalLoop) (a b c : Point3) :
    loopTrianglePierce L₂ ⟨a, c, b⟩ = -loopTrianglePierce L₂ ⟨a, b, c⟩ := by
  unfold loopTrianglePierce sumFin
  have hNeg : ∀ (k : Nat) (hk : k ≤ L₂.edgeCount),
      sumFinPrefix (fun j => segmentTrianglePierceSign (L₂.edge j) ⟨a, c, b⟩) k hk =
        -sumFinPrefix (fun j => segmentTrianglePierceSign (L₂.edge j) ⟨a, b, c⟩) k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
        intro hk
        change sumFinPrefix _ k' _ + segmentTrianglePierceSign (L₂.edge ⟨k', hk⟩) ⟨a, c, b⟩ =
          -(sumFinPrefix _ k' _ + segmentTrianglePierceSign (L₂.edge ⟨k', hk⟩) ⟨a, b, c⟩)
        rw [ih (Nat.le_of_succ_le hk), segmentTrianglePierceSign_swap_bc (L₂.edge ⟨k', hk⟩) ⟨a, b, c⟩]
        omega0
  exact hNeg L₂.edgeCount (Nat.le_refl _)

/-- Cyclic permutation of triangle vertices preserves `loopTrianglePierce`. -/
theorem loopTrianglePierce_cyc (L₂ : PolygonalLoop) (a b c : Point3) :
    loopTrianglePierce L₂ ⟨a, b, c⟩ = loopTrianglePierce L₂ ⟨c, a, b⟩ := by
  unfold loopTrianglePierce sumFin
  exact sumFinPrefix_congr (fun j => segmentTrianglePierceSign_cyc (L₂.edge j) a b c) _ _

private theorem list_length_reverse_rl {α : Type} (xs : List α) :
    xs.reverse.length = xs.length :=
  Purelib.Data.List.Reverse.length_reverse xs

private theorem list_getElem_reverse_rl {α : Type} (xs : List α) (k : Nat)
    (h1 : k < xs.reverse.length) (h2 : xs.length - 1 - k < xs.length) :
    xs.reverse[k]'h1 = xs[xs.length - 1 - k]'h2 := by
  have hkLt : k < xs.length := list_length_reverse_rl xs ▸ h1
  have hSub : xs.length - (k + 1) = xs.length - 1 - k := by omega0
  have hOrig : xs.length - (k + 1) < xs.length := hSub.symm ▸ h2
  exact (Purelib.Data.List.Reverse.getElem_reverse xs k hkLt h1 hOrig).trans
    (getElem_congr rfl hSub hOrig)

/-- Reverse the orientation of a rational polygonal loop (`vertices.reverse`). -/
@[expose] def reverseLoop (L : PolygonalLoop) : PolygonalLoop :=
  ⟨L.vertices.reverse, by rw [list_length_reverse_rl]; exact L.lengthGeThree⟩

private theorem reverseLoop_edgeCount (L : PolygonalLoop) :
    (reverseLoop L).edgeCount = L.edgeCount :=
  list_length_reverse_rl L.vertices

private theorem reverseLoop_edge_lt (L : PolygonalLoop) (k : Nat) (hk : k + 1 < L.edgeCount) :
    (reverseLoop L).edge ⟨k, by rw [reverseLoop_edgeCount]; omega0⟩ =
      let e := L.edge ⟨L.edgeCount - 2 - k, by omega0⟩
      ⟨e.finish, e.start⟩ := by
  have hLen := reverseLoop_edgeCount L
  have hModRev : (k + 1) % (reverseLoop L).edgeCount = k + 1 :=
    Remainder.mod_eq_of_lt (by rw [hLen]; exact hk)
  have hModOld : (L.edgeCount - 2 - k + 1) % L.edgeCount = L.edgeCount - 1 - k := by
    have hEq : L.edgeCount - 2 - k + 1 = L.edgeCount - 1 - k := by omega0
    rw [hEq]
    exact Remainder.mod_eq_of_lt (by omega0)
  have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b) (ha : a < xs.length) (hb : b < xs.length),
      xs[a]'ha = xs[b]'hb := by intro xs a b hab; subst hab; intro _ _; rfl
  have hkRev : k < L.vertices.reverse.length := by rw [list_length_reverse_rl]; change k < L.edgeCount; omega0
  have hk1Rev : k + 1 < L.vertices.reverse.length := by rw [list_length_reverse_rl]; exact hk
  have hOld1 : L.vertices.length - 1 - k < L.vertices.length := by change L.edgeCount - 1 - k < L.edgeCount; omega0
  have hOld2 : L.vertices.length - 1 - (k + 1) < L.vertices.length := by
    change L.edgeCount - 1 - (k + 1) < L.edgeCount; omega0
  apply Segment3.ext
  · exact (list_getElem_reverse_rl L.vertices k hkRev hOld1).trans
      (hGet L.vertices _ _ hModOld.symm hOld1 _)
  · exact (hGet L.vertices.reverse _ (k + 1) hModRev _ hk1Rev).trans
      ((list_getElem_reverse_rl L.vertices (k + 1) hk1Rev hOld2).trans
        (hGet L.vertices _ _ (by change L.edgeCount - 1 - (k + 1) = L.edgeCount - 2 - k; omega0) hOld2 _))

private theorem reverseLoop_edge_last (L : PolygonalLoop) :
    (reverseLoop L).edge ⟨L.edgeCount - 1, by
      rw [reverseLoop_edgeCount]; have h3 : 3 ≤ L.edgeCount := L.lengthGeThree; omega0⟩ =
      let e := L.edge ⟨L.edgeCount - 1, by have h3 : 3 ≤ L.edgeCount := L.lengthGeThree; omega0⟩
      ⟨e.finish, e.start⟩ := by
  have hLen := reverseLoop_edgeCount L
  have h3 : 3 ≤ L.edgeCount := L.lengthGeThree
  have hPos : 0 < L.edgeCount := by omega0
  have hMod0 : (L.edgeCount - 1 + 1) % L.edgeCount = 0 := by
    have hEq : L.edgeCount - 1 + 1 = L.edgeCount := by omega0
    rw [hEq]
    have h := Remainder.mul_add_mod L.edgeCount 1 0
    rw [Nat.mul_one, Nat.add_zero] at h
    rw [h, Remainder.mod_eq_of_lt hPos]
  have hModRev0 : (L.edgeCount - 1 + 1) % (reverseLoop L).edgeCount = 0 := by
    rw [hLen]; exact hMod0
  have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b) (ha : a < xs.length) (hb : b < xs.length),
      xs[a]'ha = xs[b]'hb := by intro xs a b hab; subst hab; intro _ _; rfl
  have hLastRev : L.edgeCount - 1 < L.vertices.reverse.length := by
    rw [list_length_reverse_rl]; change L.edgeCount - 1 < L.edgeCount; omega0
  have h0Rev : 0 < L.vertices.reverse.length := by rw [list_length_reverse_rl]; exact hPos
  have hOld0 : L.vertices.length - 1 - (L.edgeCount - 1) < L.vertices.length := by
    change L.edgeCount - 1 - (L.edgeCount - 1) < L.edgeCount; omega0
  have hOldL : L.vertices.length - 1 - 0 < L.vertices.length := by
    change L.edgeCount - 1 - 0 < L.edgeCount; omega0
  apply Segment3.ext
  · exact (list_getElem_reverse_rl L.vertices (L.edgeCount - 1) hLastRev hOld0).trans
      (hGet L.vertices _ _ (by
        change L.edgeCount - 1 - (L.edgeCount - 1) = (L.edgeCount - 1 + 1) % L.edgeCount
        rw [hMod0]; omega0) hOld0 _)
  · exact (hGet L.vertices.reverse _ 0 hModRev0 _ h0Rev).trans
      ((list_getElem_reverse_rl L.vertices 0 h0Rev hOldL).trans
        (hGet L.vertices _ _ (by change L.edgeCount - 1 - 0 = L.edgeCount - 1; omega0) hOldL _))

private theorem sumFinPrefix_reverse_shift {n : Nat} (f : Fin n → Int) (hn : 1 ≤ n) :
    ∀ (k : Nat) (hk : k ≤ n - 1),
      sumFinPrefix (fun j : Fin n =>
          if h : j.val + 1 < n then f ⟨n - 2 - j.val, by omega0⟩ else f ⟨n - 1, by omega0⟩)
        k (by omega0) +
      sumFinPrefix f (n - 1 - k) (by omega0) = sumFinPrefix f (n - 1) (by omega0)
  | 0, _ => by
      have hSub : n - 1 - 0 = n - 1 := Nat.sub_zero (n - 1)
      change 0 + sumFinPrefix f (n - 1 - 0) _ = sumFinPrefix f (n - 1) _
      rw [sumFinPrefix_eq_of_eq f hSub (by omega0) (by omega0)]
      omega0
  | k + 1, hk => by
      have ih := sumFinPrefix_reverse_shift f hn k (Nat.le_of_succ_le hk)
      have hLt : k + 1 < n := by omega0
      have hEq1 : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega0
      have hStep := sumFinPrefix_eq_of_eq f hEq1 (by omega0) (by omega0)
      change (sumFinPrefix _ k _ +
          (if h : k + 1 < n then f ⟨n - 2 - k, by omega0⟩ else f ⟨n - 1, by omega0⟩)) +
          sumFinPrefix f (n - 1 - (k + 1)) _ = sumFinPrefix f (n - 1) _
      rw [dite_eq_left hLt]
      rw [hStep] at ih
      change sumFinPrefix _ k _ + (sumFinPrefix f (n - 1 - (k + 1)) _ + f ⟨n - 1 - (k + 1), _⟩) =
        sumFinPrefix f (n - 1) _ at ih
      have hIdx : (⟨n - 2 - k, by omega0⟩ : Fin n) = ⟨n - 1 - (k + 1), by omega0⟩ :=
        Fin.ext (show n - 2 - k = n - 1 - (k + 1) by omega0)
      rw [hIdx]
      omega0

private theorem sumFin_reverse_reidx {n : Nat} (f : Fin n → Int) (hn : 1 ≤ n) :
    sumFin (fun j : Fin n =>
        if h : j.val + 1 < n then f ⟨n - 2 - j.val, by omega0⟩ else f ⟨n - 1, by omega0⟩) =
      sumFin f := by
  have hMain := sumFinPrefix_reverse_shift f hn (n - 1) (Nat.le_refl _)
  have hSub0 : n - 1 - (n - 1) = 0 := Nat.sub_self (n - 1)
  rw [sumFinPrefix_eq_of_eq f hSub0 (by omega0) (Nat.zero_le n)] at hMain
  have hMain' : sumFinPrefix (fun j : Fin n =>
      if h : j.val + 1 < n then f ⟨n - 2 - j.val, by omega0⟩ else f ⟨n - 1, by omega0⟩)
      (n - 1) (by omega0) = sumFinPrefix f (n - 1) (by omega0) := by
    change _ + 0 = _ at hMain; omega0
  have hEqN : (n - 1) + 1 = n := by omega0
  unfold sumFin
  rw [← sumFinPrefix_eq_of_eq _ hEqN (by omega0) (Nat.le_refl n),
      ← sumFinPrefix_eq_of_eq f hEqN (by omega0) (Nat.le_refl n)]
  change sumFinPrefix _ (n - 1) _ +
      (if h : (n - 1) + 1 < n then f ⟨n - 2 - (n - 1), by omega0⟩ else f ⟨n - 1, by omega0⟩) =
    sumFinPrefix f (n - 1) _ + f ⟨n - 1, by omega0⟩
  have hNotLt : ¬ ((n - 1) + 1 < n) := by omega0
  rw [dite_eq_right hNotLt, hMain']

/-- Negating every summand negates `sumFin`. -/
theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun j => -f j) = -sumFin f := by
  unfold sumFin
  have hGo : ∀ (k : Nat) (hk : k ≤ n),
      sumFinPrefix (fun j => -f j) k hk = -sumFinPrefix f k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
        intro hk
        change sumFinPrefix (fun j => -f j) k' _ + -f ⟨k', hk⟩ =
          -(sumFinPrefix f k' _ + f ⟨k', hk⟩)
        rw [ih (Nat.le_of_succ_le hk)]; omega0
  exact hGo n (Nat.le_refl n)

/-- Reversing `L₂` negates its triangle piercing count: `pierce(reverseLoop L₂, tri) = -pierce(L₂, tri)`. -/
theorem loopTrianglePierce_reverse (L₂ : PolygonalLoop) (tri : Triangle3) :
    loopTrianglePierce (reverseLoop L₂) tri = -loopTrianglePierce L₂ tri := by
  have hLen := reverseLoop_edgeCount L₂
  have h3 : 3 ≤ L₂.edgeCount := L₂.lengthGeThree
  have hGe1 : 1 ≤ L₂.edgeCount := by omega0
  unfold loopTrianglePierce
  have hShift :
      sumFin (fun j : Fin (reverseLoop L₂).edgeCount =>
          segmentTrianglePierceSign ((reverseLoop L₂).edge j) tri) =
        sumFin (fun j : Fin L₂.edgeCount =>
          if h : j.val + 1 < L₂.edgeCount then
            -segmentTrianglePierceSign (L₂.edge ⟨L₂.edgeCount - 2 - j.val, by omega0⟩) tri
          else
            -segmentTrianglePierceSign (L₂.edge ⟨L₂.edgeCount - 1, by omega0⟩) tri) := by
    unfold sumFin
    have hPref : ∀ (k : Nat) (hk1 : k ≤ (reverseLoop L₂).edgeCount) (hk2 : k ≤ L₂.edgeCount),
        sumFinPrefix (fun j : Fin (reverseLoop L₂).edgeCount =>
            segmentTrianglePierceSign ((reverseLoop L₂).edge j) tri) k hk1 =
          sumFinPrefix (fun j : Fin L₂.edgeCount =>
            if h : j.val + 1 < L₂.edgeCount then
              -segmentTrianglePierceSign (L₂.edge ⟨L₂.edgeCount - 2 - j.val, by omega0⟩) tri
            else
              -segmentTrianglePierceSign (L₂.edge ⟨L₂.edgeCount - 1, by omega0⟩) tri) k hk2 := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k' ih =>
          intro hk1 hk2
          change sumFinPrefix _ k' _ + segmentTrianglePierceSign ((reverseLoop L₂).edge ⟨k', hk1⟩) tri =
            sumFinPrefix _ k' _ + _
          rw [ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2)]
          congr 1
          cases Nat.decLt (k' + 1) L₂.edgeCount with
          | isTrue hLt =>
              dsimp only
              rw [dite_eq_left hLt]
              have hE := reverseLoop_edge_lt L₂ k' hLt
              have hFin : (⟨k', hk1⟩ : Fin (reverseLoop L₂).edgeCount) =
                  ⟨k', by rw [hLen]; omega0⟩ := Fin.ext rfl
              rw [hFin, hE]
              exact segmentTrianglePierceSign_rev (L₂.edge ⟨L₂.edgeCount - 2 - k', by omega0⟩) tri
          | isFalse hNot =>
              dsimp only
              rw [dite_eq_right hNot]
              have hkLast : k' = L₂.edgeCount - 1 := by omega0
              have hE := reverseLoop_edge_last L₂
              have hFin : (⟨k', hk1⟩ : Fin (reverseLoop L₂).edgeCount) =
                  ⟨L₂.edgeCount - 1, by rw [hLen]; omega0⟩ := Fin.ext hkLast
              rw [hFin, hE]
              exact segmentTrianglePierceSign_rev (L₂.edge ⟨L₂.edgeCount - 1, by omega0⟩) tri
    exact (hPref (reverseLoop L₂).edgeCount (Nat.le_refl _) (hLen ▸ Nat.le_refl _)).trans
      (sumFinPrefix_eq_of_eq _ hLen (hLen ▸ Nat.le_refl _) (Nat.le_refl _))
  rw [hShift]
  exact (sumFin_reverse_reidx (fun j => -segmentTrianglePierceSign (L₂.edge j) tri) hGe1).trans
    (sumFin_neg (fun j => segmentTrianglePierceSign (L₂.edge j) tri))

/-- **Closed-loop discrete Stokes theorem**: the alternating sum of `loopTrianglePierce L₂` over
the 4 faces of any generic tetrahedron `(a, b, c, d)` is identically `0`. -/
theorem loop_tetrahedron_pierce_sum_zero (L₂ : PolygonalLoop) {a b c d : Point3}
    (hGen : ∀ j : Fin L₂.edgeCount, SegmentTetGeneric a b c d (L₂.edge j)) :
    loopTrianglePierce L₂ ⟨a, b, c⟩ - loopTrianglePierce L₂ ⟨a, b, d⟩ +
      loopTrianglePierce L₂ ⟨a, c, d⟩ - loopTrianglePierce L₂ ⟨b, c, d⟩ = 0 := by
  unfold loopTrianglePierce sumFin
  rw [← sumFinPrefix_sub, ← sumFinPrefix_add, ← sumFinPrefix_sub]
  have hStep : ∀ j : Fin L₂.edgeCount,
      segmentTrianglePierceSign (L₂.edge j) ⟨a, b, c⟩ -
        segmentTrianglePierceSign (L₂.edge j) ⟨a, b, d⟩ +
        segmentTrianglePierceSign (L₂.edge j) ⟨a, c, d⟩ -
        segmentTrianglePierceSign (L₂.edge j) ⟨b, c, d⟩ =
      inTetrahedron a b c d (L₂.edge j).finish - inTetrahedron a b c d (L₂.edge j).start :=
    fun j => tetrahedron_pierce_coboundary (hGen j)
  rw [sumFinPrefix_congr hStep]
  exact sumFin_loop_telescope L₂ (inTetrahedron a b c d)

/-- Purely rational 3D **cone linking number** `lk(L₁, L₂)` from rational cone apex `apex ∈ ℚ³`:
sums the signed `orient3` piercing numbers of all edges of `L₂` through the cone triangles
`△(apex, P_i, P_{i+1})` of `L₁` (zero solid angles, zero `π`, zero `√`). -/
@[expose] def coneLinkingNumber (apex : Point3) (L₁ L₂ : PolygonalLoop) : Int :=
  sumFin (fun i : Fin L₁.edgeCount =>
    loopTrianglePierce L₂ ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩)

/-- Reversing the second loop negates `coneLinkingNumber`. -/
theorem coneLinkingNumber_reverse_right (apex : Point3) (L₁ L₂ : PolygonalLoop) :
    coneLinkingNumber apex L₁ (reverseLoop L₂) = -coneLinkingNumber apex L₁ L₂ := by
  unfold coneLinkingNumber
  have hCongr : sumFin (fun i : Fin L₁.edgeCount =>
      loopTrianglePierce (reverseLoop L₂) ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩) =
      sumFin (fun i : Fin L₁.edgeCount =>
      -loopTrianglePierce L₂ ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩) := by
    unfold sumFin
    exact sumFinPrefix_congr (fun i => loopTrianglePierce_reverse L₂ _) _ _
  rw [hCongr, sumFin_neg]

/-- Reversing the first loop negates `coneLinkingNumber`. -/
theorem coneLinkingNumber_reverse_left (apex : Point3) (L₁ L₂ : PolygonalLoop) :
    coneLinkingNumber apex (reverseLoop L₁) L₂ = -coneLinkingNumber apex L₁ L₂ := by
  have hLen := reverseLoop_edgeCount L₁
  have h3 : 3 ≤ L₁.edgeCount := L₁.lengthGeThree
  have hGe1 : 1 ≤ L₁.edgeCount := by omega0
  unfold coneLinkingNumber
  have hShift :
      sumFin (fun i : Fin (reverseLoop L₁).edgeCount =>
          loopTrianglePierce L₂ ⟨apex, ((reverseLoop L₁).edge i).start, ((reverseLoop L₁).edge i).finish⟩) =
        sumFin (fun i : Fin L₁.edgeCount =>
          if h : i.val + 1 < L₁.edgeCount then
            -loopTrianglePierce L₂ ⟨apex, (L₁.edge ⟨L₁.edgeCount - 2 - i.val, by omega0⟩).start,
              (L₁.edge ⟨L₁.edgeCount - 2 - i.val, by omega0⟩).finish⟩
          else
            -loopTrianglePierce L₂ ⟨apex, (L₁.edge ⟨L₁.edgeCount - 1, by omega0⟩).start,
              (L₁.edge ⟨L₁.edgeCount - 1, by omega0⟩).finish⟩) := by
    unfold sumFin
    have hPref : ∀ (k : Nat) (hk1 : k ≤ (reverseLoop L₁).edgeCount) (hk2 : k ≤ L₁.edgeCount),
        sumFinPrefix (fun i : Fin (reverseLoop L₁).edgeCount =>
            loopTrianglePierce L₂ ⟨apex, ((reverseLoop L₁).edge i).start,
              ((reverseLoop L₁).edge i).finish⟩) k hk1 =
          sumFinPrefix (fun i : Fin L₁.edgeCount =>
            if h : i.val + 1 < L₁.edgeCount then
              -loopTrianglePierce L₂ ⟨apex, (L₁.edge ⟨L₁.edgeCount - 2 - i.val, by omega0⟩).start,
                (L₁.edge ⟨L₁.edgeCount - 2 - i.val, by omega0⟩).finish⟩
            else
              -loopTrianglePierce L₂ ⟨apex, (L₁.edge ⟨L₁.edgeCount - 1, by omega0⟩).start,
                (L₁.edge ⟨L₁.edgeCount - 1, by omega0⟩).finish⟩) k hk2 := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k' ih =>
          intro hk1 hk2
          change sumFinPrefix _ k' _ + _ = sumFinPrefix _ k' _ + _
          rw [ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2)]
          congr 1
          cases Nat.decLt (k' + 1) L₁.edgeCount with
          | isTrue hLt =>
              dsimp only
              rw [dite_eq_left hLt]
              have hE := reverseLoop_edge_lt L₁ k' hLt
              have hFin : (⟨k', hk1⟩ : Fin (reverseLoop L₁).edgeCount) =
                  ⟨k', by rw [hLen]; omega0⟩ := Fin.ext rfl
              rw [hFin, hE]
              exact loopTrianglePierce_swap_bc L₂ apex _ _
          | isFalse hNot =>
              dsimp only
              rw [dite_eq_right hNot]
              have hkLast : k' = L₁.edgeCount - 1 := by omega0
              have hE := reverseLoop_edge_last L₁
              have hFin : (⟨k', hk1⟩ : Fin (reverseLoop L₁).edgeCount) =
                  ⟨L₁.edgeCount - 1, by rw [hLen]; omega0⟩ := Fin.ext hkLast
              rw [hFin, hE]
              exact loopTrianglePierce_swap_bc L₂ apex _ _
    exact (hPref (reverseLoop L₁).edgeCount (Nat.le_refl _) (hLen ▸ Nat.le_refl _)).trans
      (sumFinPrefix_eq_of_eq _ hLen (hLen ▸ Nat.le_refl _) (Nat.le_refl _))
  rw [hShift]
  exact (sumFin_reverse_reidx (fun i =>
      -loopTrianglePierce L₂ ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩) hGe1).trans
    (sumFin_neg (fun i => loopTrianglePierce L₂ ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩))

/-- Exact `SO(3, ℚ)` rotation invariance of `loopTrianglePierce`. -/
theorem loopTrianglePierce_rotation (R : Basic.Rotation Rational)
    (L₂ : PolygonalLoop) (tri : Triangle3) :
    loopTrianglePierce (applyRotationLoop R L₂) (Triangle3.applyRotation R tri) =
      loopTrianglePierce L₂ tri := by
  unfold loopTrianglePierce sumFin
  have hLen : (applyRotationLoop R L₂).edgeCount = L₂.edgeCount := by
    unfold applyRotationLoop PolygonalLoop.edgeCount
    have hM : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
      intro α β f xs; induction xs with | nil => rfl | cons _ tl ih => exact congrArg Nat.succ ih
    exact hM _ _
  have hEdge : ∀ (k : Nat) (hk1 : k < (applyRotationLoop R L₂).edgeCount) (hk2 : k < L₂.edgeCount),
      (applyRotationLoop R L₂).edge ⟨k, hk1⟩ = applyRotationSegment R (L₂.edge ⟨k, hk2⟩) := by
    intro k hk1 hk2
    have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b)
        (ha : a < (xs.map (applyRotation R)).length) (hb : b < xs.length),
        (xs.map (applyRotation R))[a]'ha = applyRotation R (xs[b]'hb) := by
      intro xs a b hab ha hb; subst hab
      induction xs generalizing a with
      | nil => exact False.elim (Nat.not_lt_zero _ hb)
      | cons _ tl ih =>
          cases a with
          | zero => rfl
          | succ a' => exact ih a' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
    apply Segment3.ext
    · exact hGet L₂.vertices k k rfl hk1 hk2
    · exact hGet L₂.vertices _ _ (congrArg (fun m => (k + 1) % m) hLen) _ _
  have hPref : ∀ (k : Nat) (hk1 : k ≤ (applyRotationLoop R L₂).edgeCount) (hk2 : k ≤ L₂.edgeCount),
      sumFinPrefix (fun j => segmentTrianglePierceSign ((applyRotationLoop R L₂).edge j)
          (Triangle3.applyRotation R tri)) k hk1 =
        sumFinPrefix (fun j => segmentTrianglePierceSign (L₂.edge j) tri) k hk2 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
        intro hk1 hk2
        change sumFinPrefix _ k' _ + segmentTrianglePierceSign
            ((applyRotationLoop R L₂).edge ⟨k', hk1⟩) (Triangle3.applyRotation R tri) =
          sumFinPrefix _ k' _ + segmentTrianglePierceSign (L₂.edge ⟨k', hk2⟩) tri
        rw [ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2),
            hEdge k' hk1 hk2, segmentTrianglePierceSign_rotation]
  exact (hPref (applyRotationLoop R L₂).edgeCount (Nat.le_refl _) (hLen ▸ Nat.le_refl _)).trans
    (sumFinPrefix_eq_of_eq _ hLen (hLen ▸ Nat.le_refl _) (Nat.le_refl _))

/-- **Exact `SO(3, ℚ)` rotation invariance of `coneLinkingNumber`**: rotating the apex and both
spatial loops by any `R ∈ SO(3, ℚ)` preserves the rational cone linking number identically. -/
theorem coneLinkingNumber_rotation (R : Basic.Rotation Rational)
    (apex : Point3) (L₁ L₂ : PolygonalLoop) :
    coneLinkingNumber (applyRotation R apex) (applyRotationLoop R L₁) (applyRotationLoop R L₂) =
      coneLinkingNumber apex L₁ L₂ := by
  unfold coneLinkingNumber sumFin
  have hLen : (applyRotationLoop R L₁).edgeCount = L₁.edgeCount := by
    unfold applyRotationLoop PolygonalLoop.edgeCount
    have hM : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
      intro α β f xs; induction xs with | nil => rfl | cons _ tl ih => exact congrArg Nat.succ ih
    exact hM _ _
  have hEdge : ∀ (k : Nat) (hk1 : k < (applyRotationLoop R L₁).edgeCount) (hk2 : k < L₁.edgeCount),
      (applyRotationLoop R L₁).edge ⟨k, hk1⟩ = applyRotationSegment R (L₁.edge ⟨k, hk2⟩) := by
    intro k hk1 hk2
    have hGet : ∀ (xs : List Point3) (a b : Nat) (hab : a = b)
        (ha : a < (xs.map (applyRotation R)).length) (hb : b < xs.length),
        (xs.map (applyRotation R))[a]'ha = applyRotation R (xs[b]'hb) := by
      intro xs a b hab ha hb; subst hab
      induction xs generalizing a with
      | nil => exact False.elim (Nat.not_lt_zero _ hb)
      | cons _ tl ih =>
          cases a with
          | zero => rfl
          | succ a' => exact ih a' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
    apply Segment3.ext
    · exact hGet L₁.vertices k k rfl hk1 hk2
    · exact hGet L₁.vertices _ _ (congrArg (fun m => (k + 1) % m) hLen) _ _
  have hPref : ∀ (k : Nat) (hk1 : k ≤ (applyRotationLoop R L₁).edgeCount) (hk2 : k ≤ L₁.edgeCount),
      sumFinPrefix (fun i => loopTrianglePierce (applyRotationLoop R L₂)
          ⟨applyRotation R apex, ((applyRotationLoop R L₁).edge i).start,
            ((applyRotationLoop R L₁).edge i).finish⟩) k hk1 =
        sumFinPrefix (fun i => loopTrianglePierce L₂
          ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩) k hk2 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
        intro hk1 hk2
        change sumFinPrefix _ k' _ + loopTrianglePierce (applyRotationLoop R L₂)
            ⟨applyRotation R apex, ((applyRotationLoop R L₁).edge ⟨k', hk1⟩).start,
              ((applyRotationLoop R L₁).edge ⟨k', hk1⟩).finish⟩ =
          sumFinPrefix _ k' _ + loopTrianglePierce L₂
            ⟨apex, (L₁.edge ⟨k', hk2⟩).start, (L₁.edge ⟨k', hk2⟩).finish⟩
        rw [ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2), hEdge k' hk1 hk2]
        have hTri : (⟨applyRotation R apex, (applyRotationSegment R (L₁.edge ⟨k', hk2⟩)).start,
            (applyRotationSegment R (L₁.edge ⟨k', hk2⟩)).finish⟩ : Triangle3) =
            Triangle3.applyRotation R ⟨apex, (L₁.edge ⟨k', hk2⟩).start, (L₁.edge ⟨k', hk2⟩).finish⟩ := rfl
        rw [hTri, loopTrianglePierce_rotation]
  exact (hPref (applyRotationLoop R L₁).edgeCount (Nat.le_refl _) (hLen ▸ Nat.le_refl _)).trans
    (sumFinPrefix_eq_of_eq _ hLen (hLen ▸ Nat.le_refl _) (Nat.le_refl _))

/-- **Apex independence of `coneLinkingNumber`**: moving the rational cone apex from `O₁` to `O₂`
preserves `coneLinkingNumber` identically whenever the prism tetrahedra `(O₁, O₂, P_i, P_{i+1})`
are generic relative to `L₂`. -/
theorem coneLinkingNumber_apex_indep (O₁ O₂ : Point3) (L₁ L₂ : PolygonalLoop)
    (hGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      SegmentTetGeneric O₁ O₂ (L₁.edge i).start (L₁.edge i).finish (L₂.edge j)) :
    coneLinkingNumber O₁ L₁ L₂ = coneLinkingNumber O₂ L₁ L₂ := by
  have hDiff : coneLinkingNumber O₁ L₁ L₂ - coneLinkingNumber O₂ L₁ L₂ = 0 := by
    unfold coneLinkingNumber sumFin
    rw [← sumFinPrefix_sub]
    have hEdgeStep : ∀ i : Fin L₁.edgeCount,
        loopTrianglePierce L₂ ⟨O₁, (L₁.edge i).start, (L₁.edge i).finish⟩ -
          loopTrianglePierce L₂ ⟨O₂, (L₁.edge i).start, (L₁.edge i).finish⟩ =
        loopTrianglePierce L₂ ⟨O₁, O₂, (L₁.edge i).finish⟩ -
          loopTrianglePierce L₂ ⟨O₁, O₂, (L₁.edge i).start⟩ := by
      intro i
      have hTet := loop_tetrahedron_pierce_sum_zero L₂ (hGen i)
      omega0
    rw [sumFinPrefix_congr hEdgeStep]
    exact sumFin_loop_telescope L₁ (fun v => loopTrianglePierce L₂ ⟨O₁, O₂, v⟩)
  omega0

/-- **Weakened `Prop`-only `Δ`-move invariance of `coneLinkingNumber`** (on component `L₁`):
requires only that the net signed piercing `loopTrianglePierce L₂ ⟨A, B, C⟩ = 0` vanishes
(in particular, no `Type`-valued `SegmentTriangleDisjoint` certificate is required). -/
theorem coneLinkingNumber_delta_inv_of_pierce_zero (apex : Point3) (L₁ L₂ : PolygonalLoop)
    (idx : Fin L₁.edgeCount) (c : Point3)
    (hABC : loopTrianglePierce L₂ ⟨(L₁.edge idx).start, (L₁.edge idx).finish, c⟩ = 0)
    (hGen : ∀ j : Fin L₂.edgeCount,
      SegmentTetGeneric apex (L₁.edge idx).start (L₁.edge idx).finish c (L₂.edge j)) :
    coneLinkingNumber apex (insertVertex L₁ idx c) L₂ = coneLinkingNumber apex L₁ L₂ := by
  set a := (L₁.edge idx).start
  set b := (L₁.edge idx).finish
  have hSplitTri :
      loopTrianglePierce L₂ ⟨apex, a, c⟩ + loopTrianglePierce L₂ ⟨apex, c, b⟩ =
        loopTrianglePierce L₂ ⟨apex, a, b⟩ := by
    have hTet := loop_tetrahedron_pierce_sum_zero L₂ hGen
    have hSwapCB := loopTrianglePierce_swap_bc L₂ apex b c
    rw [hABC] at hTet
    omega0
  -- Step 2: Compare prefix sums of `insertVertex L₁ idx c` and `L₁`!
  have hLen := insertVertex_edgeCount L₁ idx c
  let fNew : Fin (insertVertex L₁ idx c).edgeCount → Int :=
    fun i => loopTrianglePierce L₂ ⟨apex, ((insertVertex L₁ idx c).edge i).start,
      ((insertVertex L₁ idx c).edge i).finish⟩
  let fOld : Fin L₁.edgeCount → Int :=
    fun i => loopTrianglePierce L₂ ⟨apex, (L₁.edge i).start, (L₁.edge i).finish⟩
  have hEdgeLt : ∀ (k : Nat) (hk : k < idx.val),
      fNew ⟨k, by rw [hLen]; have := idx.isLt; omega0⟩ =
        fOld ⟨k, Nat.lt_trans hk idx.isLt⟩ := by
    intro k hk
    dsimp only [fNew, fOld]
    have he := insertVertex_edge_lt L₁ idx c k hk
    rw [he]
  have hEdgeAC : fNew ⟨idx.val, by rw [hLen]; exact Nat.lt_succ_of_lt idx.isLt⟩ =
      loopTrianglePierce L₂ ⟨apex, a, c⟩ := by
    dsimp only [fNew]; rw [insertVertex_edge_AC]
  have hEdgeCB : fNew ⟨idx.val + 1, by rw [hLen]; exact Nat.succ_lt_succ idx.isLt⟩ =
      loopTrianglePierce L₂ ⟨apex, c, b⟩ := by
    dsimp only [fNew]; rw [insertVertex_edge_CB]
  have hEdgeGt : ∀ (k : Nat) (hkGt : idx.val + 1 < k) (hkNew : k < (insertVertex L₁ idx c).edgeCount),
      fNew ⟨k, hkNew⟩ = fOld ⟨k - 1, by rw [hLen] at hkNew; omega0⟩ := by
    intro k hkGt hkNew
    dsimp only [fNew, fOld]
    have he := insertVertex_edge_gt L₁ idx c k hkGt hkNew
    rw [he]
  have hPrefLt : ∀ (k : Nat) (hk : k ≤ idx.val),
      sumFinPrefix fNew k (by rw [hLen]; have := idx.isLt; omega0) =
        sumFinPrefix fOld k (Nat.le_trans hk (Nat.le_of_lt idx.isLt)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
        intro hk
        change sumFinPrefix fNew k' _ + fNew ⟨k', _⟩ = sumFinPrefix fOld k' _ + fOld ⟨k', _⟩
        rw [ih (Nat.le_of_succ_le hk), hEdgeLt k' hk]
  have hPrefAt :
      sumFinPrefix fNew (idx.val + 2) (by rw [hLen]; exact Nat.succ_le_succ idx.isLt) =
        sumFinPrefix fOld (idx.val + 1) idx.isLt := by
    change (sumFinPrefix fNew idx.val _ + fNew ⟨idx.val, _⟩) + fNew ⟨idx.val + 1, _⟩ =
      sumFinPrefix fOld idx.val _ + fOld idx
    rw [hPrefLt idx.val (Nat.le_refl _), hEdgeAC, hEdgeCB]
    have hOldAt : fOld idx = loopTrianglePierce L₂ ⟨apex, a, b⟩ := rfl
    rw [hOldAt]
    omega0
  have hPrefGe : ∀ (d : Nat) (hd : idx.val + 1 + d ≤ L₁.edgeCount),
      sumFinPrefix fNew (idx.val + 2 + d) (by rw [hLen]; omega0) =
        sumFinPrefix fOld (idx.val + 1 + d) hd := by
    intro d
    induction d with
    | zero =>
        intro hd
        exact hPrefAt
    | succ d' ih =>
        intro hd
        have hStepNew : idx.val + 2 + (d' + 1) = (idx.val + 2 + d') + 1 := by omega0
        have hStepOld : idx.val + 1 + (d' + 1) = (idx.val + 1 + d') + 1 := by omega0
        change sumFinPrefix fNew (idx.val + 2 + d') _ + fNew ⟨idx.val + 2 + d', _⟩ =
          sumFinPrefix fOld (idx.val + 1 + d') _ + fOld ⟨idx.val + 1 + d', _⟩
        rw [ih (Nat.le_of_succ_le hd)]
        have hGt := hEdgeGt (idx.val + 2 + d') (by omega0) (by rw [hLen]; omega0)
        have hSub : idx.val + 2 + d' - 1 = idx.val + 1 + d' := by omega0
        have hFinEq : (⟨idx.val + 2 + d' - 1, by rw [hLen] at *; omega0⟩ : Fin L₁.edgeCount) =
            ⟨idx.val + 1 + d', hd⟩ := Fin.ext hSub
        rw [hGt, hFinEq]
  have hFull := hPrefGe (L₁.edgeCount - (idx.val + 1)) (by have := idx.isLt; omega0)
  have hEqNew : idx.val + 2 + (L₁.edgeCount - (idx.val + 1)) = (insertVertex L₁ idx c).edgeCount := by
    rw [hLen]; have := idx.isLt; omega0
  have hEqOld : idx.val + 1 + (L₁.edgeCount - (idx.val + 1)) = L₁.edgeCount := by
    have := idx.isLt; omega0
  unfold coneLinkingNumber sumFin
  have hTransport : ∀ {n : Nat} (f : Fin n → Int) {m : Nat} (hm : m = n) (hle : m ≤ n),
      sumFinPrefix f m hle = sumFinPrefix f n (Nat.le_refl n) := by
    intro n f m hm; subst hm; intro _; rfl
  rw [← hTransport fNew hEqNew (by rw [hLen]; have := idx.isLt; omega0),
      ← hTransport fOld hEqOld (by have := idx.isLt; omega0)]
  exact hFull

/-- **Rational `Δ`-move invariance of `coneLinkingNumber`** (on component `L₁`): replacing edge
`AB` of `L₁` by `AC, CB` via `insertVertex` leaves `coneLinkingNumber apex L₁ L₂` unchanged
whenever `△ABC` is disjoint from every edge of `L₂` and tetrahedron `(apex, A, B, C)` is generic
relative to `L₂`. -/
theorem coneLinkingNumber_delta_inv (apex : Point3) (L₁ L₂ : PolygonalLoop)
    (idx : Fin L₁.edgeCount) (c : Point3)
    (hDisj : ∀ j : Fin L₂.edgeCount,
      SegmentTriangleDisjoint (L₂.edge j) ⟨(L₁.edge idx).start, (L₁.edge idx).finish, c⟩)
    (hGen : ∀ j : Fin L₂.edgeCount,
      SegmentTetGeneric apex (L₁.edge idx).start (L₁.edge idx).finish c (L₂.edge j)) :
    coneLinkingNumber apex (insertVertex L₁ idx c) L₂ = coneLinkingNumber apex L₁ L₂ := by
  refine coneLinkingNumber_delta_inv_of_pierce_zero apex L₁ L₂ idx c ?_ hGen
  unfold loopTrianglePierce sumFin
  rw [sumFinPrefix_congr (fun j => segmentTrianglePierceSign_eq_zero_of_disjoint (hDisj j))]
  exact sumFinPrefix_zero _ _


end

end Purelib.Topology.Knot.Spatial.RationalLinking
