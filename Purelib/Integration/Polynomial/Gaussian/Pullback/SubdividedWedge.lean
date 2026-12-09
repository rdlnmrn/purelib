module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Edge
public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Geometry
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Dyadic midpoint subdivision for paired dense primitive wedges

Subdivides a triangle in a common convex coordinate box by 4-way dyadic
midpoints. The paired wedge sum telescopes identically to the dyadic
boundary edge wedges, decays as `(1/4)^d` via `pairedTriangleArea_le`,
and preserves exact cancellation of oppositely shifted paired boundary edges.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_symm)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy.AffineTriangle
  (segmentMidpoint segmentMidpoint_reverse segmentMidpoint_normSq_left segmentMidpoint_normSq_right
    segmentMidpoint_normSq_parallel)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea edgeArea_reverse triangleWedgeArea)

/-- Dyadic midpoint subdivision of the doubled edge wedge along a straight coordinate segment. -/
@[expose] public def dyadicEdgeWedge (read : Canonical → PrimitivePoint) :
    Canonical → Canonical → Nat → Canonical
  | first, last, 0 => edgeArea (read first) (read last)
  | first, last, depth + 1 =>
    let middle := segmentMidpoint first last
    dyadicEdgeWedge read first middle depth + dyadicEdgeWedge read middle last depth

/-- Reversing the endpoints negates the dyadic edge wedge at every subdivision depth. -/
public theorem dyadicEdgeWedge_reverse (read : Canonical → PrimitivePoint)
    (first last : Canonical) (depth : Nat) :
    dyadicEdgeWedge read last first depth = -dyadicEdgeWedge read first last depth := by
  induction depth generalizing first last with
  | zero => exact edgeArea_reverse (read first) (read last)
  | succ depth ih =>
    change dyadicEdgeWedge read last (segmentMidpoint last first) depth +
        dyadicEdgeWedge read (segmentMidpoint last first) first depth =
      -(dyadicEdgeWedge read first (segmentMidpoint first last) depth +
        dyadicEdgeWedge read (segmentMidpoint first last) last depth)
    rw [segmentMidpoint_reverse first last, ih (segmentMidpoint first last) last,
      ih first (segmentMidpoint first last)]
    ring1

/-- Sum of the three dyadic boundary edge wedges around an oriented triangle. -/
@[expose] public def dyadicTriangleBoundaryWedge (read : Canonical → PrimitivePoint)
    (first second third : Canonical) (depth : Nat) : Canonical :=
  dyadicEdgeWedge read first second depth +
    dyadicEdgeWedge read second third depth +
    dyadicEdgeWedge read third first depth

/-- At depth zero, the dyadic triangle boundary wedge is the literal `triangleWedgeArea`. -/
public theorem dyadicTriangleBoundaryWedge_zero (read : Canonical → PrimitivePoint)
    (first second third : Canonical) :
    dyadicTriangleBoundaryWedge read first second third 0 =
      triangleWedgeArea (read first) (read second) (read third) := by
  unfold dyadicTriangleBoundaryWedge dyadicEdgeWedge triangleWedgeArea edgeArea
  ring1

/-- One dyadic subdivision decomposes a triangle boundary wedge into four half-scale sub-triangles. -/
public theorem dyadicTriangleBoundaryWedge_succ (read : Canonical → PrimitivePoint)
    (first second third : Canonical) (depth : Nat) :
    dyadicTriangleBoundaryWedge read first second third (depth + 1) =
      (dyadicTriangleBoundaryWedge read first (segmentMidpoint first second) (segmentMidpoint third first) depth +
        dyadicTriangleBoundaryWedge read (segmentMidpoint first second) second (segmentMidpoint second third) depth) +
      (dyadicTriangleBoundaryWedge read (segmentMidpoint third first) (segmentMidpoint second third) third depth +
        dyadicTriangleBoundaryWedge read (segmentMidpoint first second) (segmentMidpoint second third)
          (segmentMidpoint third first) depth) := by
  let ab := segmentMidpoint first second
  let bc := segmentMidpoint second third
  let ca := segmentMidpoint third first
  have h1 := dyadicEdgeWedge_reverse read ab ca depth
  have h2 := dyadicEdgeWedge_reverse read bc ab depth
  have h3 := dyadicEdgeWedge_reverse read ca bc depth
  change (dyadicEdgeWedge read first ab depth + dyadicEdgeWedge read ab second depth) +
      (dyadicEdgeWedge read second bc depth + dyadicEdgeWedge read bc third depth) +
      (dyadicEdgeWedge read third ca depth + dyadicEdgeWedge read ca first depth) =
    ((dyadicEdgeWedge read first ab depth + dyadicEdgeWedge read ab ca depth +
        dyadicEdgeWedge read ca first depth) +
      (dyadicEdgeWedge read ab second depth + dyadicEdgeWedge read second bc depth +
        dyadicEdgeWedge read bc ab depth)) +
    ((dyadicEdgeWedge read ca bc depth + dyadicEdgeWedge read bc third depth +
        dyadicEdgeWedge read third ca depth) +
      (dyadicEdgeWedge read ab bc depth + dyadicEdgeWedge read bc ca depth +
        dyadicEdgeWedge read ca ab depth))
  rw [h1, h2, h3]
  ring1

/-- Opposite dyadic edge wedges with a constant primitive shift telescope identically at any depth. -/
public theorem dyadicEdgeWedge_shifted_pair_eq (read : Canonical → PrimitivePoint)
    (shift : PrimitivePoint) (first last : Canonical) (depth : Nat) :
    let shifted (point : Canonical) : PrimitivePoint := (read point).add shift
    dyadicEdgeWedge read first last depth + dyadicEdgeWedge shifted last first depth =
      -(shift.left * ((read last).right - (read first).right) -
        shift.right * ((read last).left - (read first).left)) := by
  intro shifted
  induction depth generalizing first last with
  | zero =>
    unfold dyadicEdgeWedge edgeArea shifted PrimitivePoint.add
    ring1
  | succ depth ih =>
    let middle := segmentMidpoint first last
    have rev : segmentMidpoint last first = middle := segmentMidpoint_reverse first last
    change (dyadicEdgeWedge read first middle depth + dyadicEdgeWedge read middle last depth) +
      (dyadicEdgeWedge shifted last (segmentMidpoint last first) depth +
        dyadicEdgeWedge shifted (segmentMidpoint last first) first depth) = _
    rw [rev]
    have leftPair := ih first middle
    have rightPair := ih middle last
    calc
      _ = (dyadicEdgeWedge read first middle depth + dyadicEdgeWedge shifted middle first depth) +
          (dyadicEdgeWedge read middle last depth + dyadicEdgeWedge shifted last middle depth) := by ring1
      _ = -(shift.left * ((read middle).right - (read first).right) -
            shift.right * ((read middle).left - (read first).left)) +
          -(shift.left * ((read last).right - (read middle).right) -
            shift.right * ((read last).left - (read middle).left)) :=
        congrArg₂ (· + ·) leftPair rightPair
      _ = _ := by ring1

set_option genInjectivity false in
/-- One directed triangle edge in a convex box with a squared-diameter upper bound. -/
public structure BoxEdgeDiameter (box : Box) (start finish : Canonical) (diamSq : Rational) : Prop where
  /-- Starting vertex lies in the box. -/
  inside : box.Contains start
  /-- Squared length of the directed edge is at most `diamSq`. -/
  bound : normSq (finish - start) ≤ diamSq

set_option genInjectivity false in
/-- A triangle inside a convex box with a common squared-diameter bound on all three sides. -/
public structure BoxTriangleDiameter (box : Box) (first second third : Canonical) (diamSq : Rational) : Prop where
  /-- First vertex containment and first side squared-diameter bound. -/
  firstEdge : BoxEdgeDiameter box first second diamSq
  /-- Second vertex containment and second side squared-diameter bound. -/
  secondEdge : BoxEdgeDiameter box second third diamSq
  /-- Third vertex containment and third side squared-diameter bound. -/
  thirdEdge : BoxEdgeDiameter box third first diamSq

namespace BoxTriangleDiameter

variable {box : Box} {first second third : Canonical} {diamSq : Rational}

/-- First vertex lies in the box. -/
public theorem firstInside (tri : BoxTriangleDiameter box first second third diamSq) : box.Contains first :=
  tri.firstEdge.inside

/-- Second vertex lies in the box. -/
public theorem secondInside (tri : BoxTriangleDiameter box first second third diamSq) : box.Contains second :=
  tri.secondEdge.inside

/-- Third vertex lies in the box. -/
public theorem thirdInside (tri : BoxTriangleDiameter box first second third diamSq) : box.Contains third :=
  tri.thirdEdge.inside

/-- Squared length of first side is at most `diamSq`. -/
public theorem firstBound (tri : BoxTriangleDiameter box first second third diamSq) :
    normSq (second - first) ≤ diamSq :=
  tri.firstEdge.bound

/-- Squared length of second side is at most `diamSq`. -/
public theorem secondBound (tri : BoxTriangleDiameter box first second third diamSq) :
    normSq (third - second) ≤ diamSq :=
  tri.secondEdge.bound

/-- Squared length of third side is at most `diamSq`. -/
public theorem thirdBound (tri : BoxTriangleDiameter box first second third diamSq) :
    normSq (first - third) ≤ diamSq :=
  tri.thirdEdge.bound

end BoxTriangleDiameter

private theorem quarter_bound {a d : Rational} (h : a ≤ d) : (1 / 4 : Rational) * a ≤ d / 4 := by
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Rational) ≤ 1 / 4)
  exact scaled.trans_eq (by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.mul_comm]
    rfl)

private theorem mid_inside {box : Box} {a b : Canonical} (ha : box.Contains a) (hb : box.Contains b) :
    box.Contains (segmentMidpoint a b) :=
  Geometry.Rational.Box.contains_line ha hb (by decide)

private theorem boxTriangle_corner1 {box : Box} {a b c : Canonical} {d : Rational}
    (h : BoxTriangleDiameter box a b c d) :
    BoxTriangleDiameter box a (segmentMidpoint a b) (segmentMidpoint c a) (d / 4) :=
  ⟨⟨h.firstInside, (segmentMidpoint_normSq_left a b).trans_le (quarter_bound h.firstBound)⟩,
    ⟨mid_inside h.firstInside h.secondInside,
      ((congrArg (fun m => normSq (m - segmentMidpoint a b)) (segmentMidpoint_reverse a c)).trans
        (segmentMidpoint_normSq_parallel a c b)).trans_le (quarter_bound h.secondBound)⟩,
    ⟨mid_inside h.thirdInside h.firstInside,
      (segmentMidpoint_normSq_right c a).trans_le (quarter_bound h.thirdBound)⟩⟩

private theorem boxTriangle_rotate {box : Box} {a b c : Canonical} {d : Rational}
    (h : BoxTriangleDiameter box a b c d) : BoxTriangleDiameter box b c a d :=
  ⟨h.secondEdge, h.thirdEdge, h.firstEdge⟩

private theorem boxTriangle_center {box : Box} {a b c : Canonical} {d : Rational}
    (h : BoxTriangleDiameter box a b c d) :
    BoxTriangleDiameter box (segmentMidpoint a b) (segmentMidpoint b c) (segmentMidpoint c a) (d / 4) :=
  ⟨⟨mid_inside h.firstInside h.secondInside,
      ((congrArg (fun m => normSq (segmentMidpoint b c - m)) (segmentMidpoint_reverse b a)).trans
        (segmentMidpoint_normSq_parallel b c a)).trans_le
        (quarter_bound ((normSq_sub_symm c a).trans_le h.thirdBound))⟩,
    ⟨mid_inside h.secondInside h.thirdInside,
      ((congrArg (fun m => normSq (segmentMidpoint c a - m)) (segmentMidpoint_reverse c b)).trans
        (segmentMidpoint_normSq_parallel c a b)).trans_le
        (quarter_bound ((normSq_sub_symm a b).trans_le h.firstBound))⟩,
    ⟨mid_inside h.thirdInside h.firstInside,
      ((congrArg (fun m => normSq (segmentMidpoint a b - m)) (segmentMidpoint_reverse a c)).trans
        (segmentMidpoint_normSq_parallel a b c)).trans_le
        (quarter_bound ((normSq_sub_symm b c).trans_le h.secondBound))⟩⟩

/-- Norm-squared bound on a 4-way sum of Gaussian rationals. -/
private theorem normSq_four_sum_le (x y z w : Canonical) :
    normSq ((x + y) + (z + w)) ≤ 4 * (normSq x + normSq y + normSq z + normSq w) := by
  have h1 := normSq_add_le_two (x + y) (z + w)
  have h2 := normSq_add_le_two x y
  have h3 := normSq_add_le_two z w
  have h23 := Arithmetic.add_le_add_direct h2 h3
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct h23 (by decide : (0 : Rational) ≤ 2)
  exact h1.trans (scaled.trans_eq (by ring1))

/-- Algebraic identity for one step of the 4-way dyadic triangle bound. -/
private theorem quarter_cube_step (factor diamSq : Rational) (depth : Nat) :
    4 * (quarterRadius (factor * (diamSq / 4) ^ 3) depth +
        quarterRadius (factor * (diamSq / 4) ^ 3) depth +
        quarterRadius (factor * (diamSq / 4) ^ 3) depth +
        quarterRadius (factor * (diamSq / 4) ^ 3) depth) =
      quarterRadius (factor * diamSq ^ 3) (depth + 1) := by
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ (1 / 4 : Rational) depth]
  have div4 : (diamSq / 4) ^ 3 = diamSq ^ 3 * (1 / 4) ^ 3 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have inv4 : (4 : Rational)⁻¹ = 1 / 4 := by decide
    rw [inv4]; ring1
  rw [div4]
  have scaleEq : (4 : Rational) * (4 * (1 / 4) ^ 3) = 1 / 4 := by decide
  calc
    4 * (factor * (diamSq ^ 3 * (1 / 4) ^ 3) * (1 / 4) ^ depth +
        factor * (diamSq ^ 3 * (1 / 4) ^ 3) * (1 / 4) ^ depth +
        factor * (diamSq ^ 3 * (1 / 4) ^ 3) * (1 / 4) ^ depth +
        factor * (diamSq ^ 3 * (1 / 4) ^ 3) * (1 / 4) ^ depth) =
        (4 * (4 * (1 / 4) ^ 3)) * (factor * diamSq ^ 3 * (1 / 4) ^ depth) := by ring1
    _ = (1 / 4) * (factor * diamSq ^ 3 * (1 / 4) ^ depth) := by rw [scaleEq]
    _ = factor * diamSq ^ 3 * ((1 / 4) ^ depth * (1 / 4)) := by ring1

/-- The dyadic triangle boundary wedge of two dense primitives decays geometrically as `(1/4)^depth`. -/
public theorem dyadicTriangleBoundaryWedge_normSq_le {p q : CoefficientPolynomial} {box : Box}
    (left : DensePrimitive p box) (right : DensePrimitive q box)
    {coeffBound remBound diamSq : Rational}
    (coeffOk : ∀ z, box.Contains z → max (normSq (p.eval z)) (normSq (q.eval z)) ≤ coeffBound)
    (remOk : max left.remainderBound right.remainderBound ≤ remBound)
    (diamNonneg : 0 ≤ diamSq) (diamUnit : diamSq ≤ 1)
    {first second third : Canonical}
    (tri : BoxTriangleDiameter box first second third diamSq)
    (depth : Nat) :
    let pair (point : Canonical) : PrimitivePoint := ⟨left.value.eval point, right.value.eval point⟩
    let factor := 16 * (2 * coeffBound * remBound + remBound ^ 2)
    normSq (dyadicTriangleBoundaryWedge pair first second third depth) ≤
      quarterRadius (factor * diamSq ^ 3) depth := by
  intro pair factor
  induction depth generalizing first second third diamSq with
  | zero =>
    have h0 : dyadicTriangleBoundaryWedge pair first second third 0 =
        triangleWedgeArea (pair first) (pair second) (pair third) :=
      dyadicTriangleBoundaryWedge_zero pair first second third
    have hq : quarterRadius (factor * diamSq ^ 3) 0 = factor * diamSq ^ 3 :=
      (quarterRadius_eq_mul_pow _ 0).trans (Rat.Fraction.Field.mul_one_direct _)
    have coeffC : max (Gaussian.Basic.Canonical.normSq (p.eval first))
        (Gaussian.Basic.Canonical.normSq (q.eval first)) ≤ coeffBound := by
      rw [← Gaussian.Norm.Basic.normSq_eq_canonical, ← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact coeffOk first tri.firstInside
    have firstC : Gaussian.Basic.Canonical.normSq (second - first) ≤ diamSq := by
      rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact tri.firstBound
    have thirdC : Gaussian.Basic.Canonical.normSq (third - first) ≤ diamSq := by
      rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact (normSq_sub_symm third first).trans_le tri.thirdBound
    have h1 := left.pairedTriangleArea_le right tri.firstInside tri.secondInside tri.thirdInside
      tri.firstInside tri.secondInside tri.thirdInside
    have h2 := left.pairedTriangleAllowance_le right first second third
      coeffC remOk firstC thirdC diamUnit
    have h3 : 16 * ((2 * coeffBound * remBound + remBound ^ 2) * diamSq ^ 3) = factor * diamSq ^ 3 := by
      dsimp only [factor]; ring1
    have h1' : normSq (triangleWedgeArea (pair first) (pair second) (pair third)) ≤
        left.pairedTriangleAllowance right first second third := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      exact h1
    exact (congrArg normSq h0).trans_le (h1'.trans ((h2.trans_eq h3).trans_eq hq.symm))
  | succ depth ih =>
    have decomp := dyadicTriangleBoundaryWedge_succ pair first second third depth
    have d4Nonneg : 0 ≤ diamSq / 4 :=
      Rat.Fraction.Order.Field.div_nonneg_direct diamNonneg (by decide)
    have d4Unit : diamSq / 4 ≤ 1 :=
      (Rat.Fraction.Order.Field.divide_le_self diamNonneg (by decide)).trans diamUnit
    have c1 := boxTriangle_corner1 tri
    have c2 := boxTriangle_corner1 (boxTriangle_rotate tri)
    have c3 := boxTriangle_corner1 (boxTriangle_rotate (boxTriangle_rotate tri))
    have c4 := boxTriangle_center tri
    have b1 := ih d4Nonneg d4Unit c1
    have b2 := ih d4Nonneg d4Unit c2
    have b3 := ih d4Nonneg d4Unit c3
    have b4 := ih d4Nonneg d4Unit c4
    have rotWedge (u v w : Canonical) :
        dyadicTriangleBoundaryWedge pair u v w depth =
          dyadicTriangleBoundaryWedge pair v w u depth := by
      unfold dyadicTriangleBoundaryWedge; ring1
    have b2' : normSq (dyadicTriangleBoundaryWedge pair (segmentMidpoint first second) second
        (segmentMidpoint second third) depth) ≤ quarterRadius (factor * (diamSq / 4) ^ 3) depth :=
      (congrArg normSq (rotWedge _ _ _)).trans_le b2
    have b3' : normSq (dyadicTriangleBoundaryWedge pair (segmentMidpoint third first)
        (segmentMidpoint second third) third depth) ≤ quarterRadius (factor * (diamSq / 4) ^ 3) depth :=
      (congrArg normSq ((rotWedge _ _ _).trans (rotWedge _ _ _))).trans_le b3
    have sum4 := normSq_four_sum_le
      (dyadicTriangleBoundaryWedge pair first (segmentMidpoint first second) (segmentMidpoint third first) depth)
      (dyadicTriangleBoundaryWedge pair (segmentMidpoint first second) second (segmentMidpoint second third) depth)
      (dyadicTriangleBoundaryWedge pair (segmentMidpoint third first) (segmentMidpoint second third) third depth)
      (dyadicTriangleBoundaryWedge pair (segmentMidpoint first second) (segmentMidpoint second third)
        (segmentMidpoint third first) depth)
    have bound4 := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct b1 b2') b3') b4)
      (by decide : (0 : Rational) ≤ 4)
    exact (congrArg normSq decomp).trans_le
      (sum4.trans (bound4.trans_eq (quarter_cube_step factor diamSq depth)))

end Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
