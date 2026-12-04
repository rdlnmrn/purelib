module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Stability
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Refinement
public import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Data.Rat.Interval.Arithmetic.Width
public import Purelib.Data.Rat.Interval.Bounds
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Spatial stability of the actual original lifted-face brackets

Convex reweighting bounds movement of the complementary endpoints.
The original coordinate secants bound the residual after keeping the
old clock but moving to the new fiber. The retained crossing admission
converts this residual and the new bracket width into a clock allowance.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_sub_comm_direct abs_of_nonnegative)
open Fraction (Rational)
open Interval.Bisection (Bracket)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The finite endpoint error uses the original normalization floor and vertex coordinate magnitude. -/
public def endpointAllowance (seed : FaceLift prepared index weights) (budget : Rational) (axis : Fin 3) : Rational :=
  2 * budget / seed.massFloor * ((input.partition.leaves.get (divNat seed.cell)).axis axis).magnitude

/-- The original coordinate secants pay the change of equation value at a fixed fiber clock. -/
public def fixedClockAllowance (seed : FaceLift prepared index weights) (budget : Rational) : Rational :=
  SecantRanges.coordinatePairing (seed.endpointAllowance budget)
    (fun axis => (seed.attempt.secants axis).range.magnitude)

/-- Clock movement on the original face is paid by the actual residuals and reweighting. -/
public def spatialClockAllowance (seed : FaceLift prepared index weights)
    (budget firstResidual lastWidth : Rational) : Rational :=
  lastWidth + (Fraction.abs firstResidual + seed.fixedClockAllowance budget) / seed.attempt.clockFloor

/-- Exact spatial error from reweighting and movement of the retained original clock. -/
public def spatialCoordinateAllowance (seed : FaceLift prepared index weights)
    (budget firstResidual lastWidth : Rational) (axis : Fin 3) : Rational :=
  seed.endpointAllowance budget axis + seed.spatialClockAllowance budget firstResidual lastWidth *
    ((input.partition.leaves.get (divNat seed.cell)).axis axis).width

/-- Scaling the original radial budget scales the corresponding endpoint allowance. -/
public theorem endpointAllowance_scale (seed : FaceLift prepared index weights)
    (budget scale : Rational) (axis : Fin 3) :
    seed.endpointAllowance (budget * scale) axis = seed.endpointAllowance budget axis * scale := by
  unfold endpointAllowance
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Scaling all three original payments scales the corresponding actual clock allowance. -/
public theorem spatialClockAllowance_scale (seed : FaceLift prepared index weights)
    (budget residual width scale : Rational) (nonnegative : 0 ≤ scale) :
    seed.spatialClockAllowance (budget * scale) (residual * scale) (width * scale) =
      seed.spatialClockAllowance budget residual width * scale := by
  unfold spatialClockAllowance fixedClockAllowance SecantRanges.coordinatePairing
  rw [Bounds.Abs.abs_mul_direct, abs_of_nonnegative nonnegative]
  repeat rewrite [seed.endpointAllowance_scale]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Increasing the residual magnitude and bracket width preserves the spatial clock payment. -/
public theorem spatialClockAllowance_mono (seed : FaceLift prepared index weights) (budget : Rational)
    {firstResidual lastResidual firstWidth lastWidth : Rational}
    (residual : Fraction.abs firstResidual ≤ Fraction.abs lastResidual) (width : firstWidth ≤ lastWidth) :
    seed.spatialClockAllowance budget firstResidual firstWidth ≤
      seed.spatialClockAllowance budget lastResidual lastWidth :=
  Arithmetic.add_le_add_direct width (Field.divide_mono
    (Arithmetic.add_le_add_direct residual (Basic.le_refl (seed.fixedClockAllowance budget)))
    seed.admitted.clockPositive)

variable {seed : FaceLift prepared index weights} {firstWeights lastWeights : ConvexWeights}

/-- Both original endpoint coordinate differences obey the same certified bound. -/
public theorem endpointGap_le (seed : FaceLift prepared index weights) (firstWeights lastWeights : ConvexWeights)
    (budget : Rational) (paid : weightGap firstWeights lastWeights ≤ budget) (axis : Fin 3) :
    let left := seed.withWeights firstWeights
    let right := seed.withWeights lastWeights
    let values := (input.partition.leaves.get (divNat seed.cell)).tetrahedronCoordinate (modNat seed.cell) axis
    Fraction.abs (left.fiber.first.affine values - right.fiber.first.affine values) ≤
      seed.endpointAllowance budget axis ∧
    Fraction.abs (left.fiber.last.affine values - right.fiber.last.affine values) ≤
      seed.endpointAllowance budget axis := by
  let left := seed.withWeights firstWeights
  let right := seed.withWeights lastWeights
  let child := input.partition.leaves.get (divNat seed.cell)
  let native := modNat seed.cell
  let values := child.tetrahedronCoordinate native axis
  let magnitude := (child.axis axis).magnitude
  have leftFirst := seed.massFloor_le left.coordinates false
  have leftLast := seed.massFloor_le left.coordinates true
  have distance := left.point.fiber_distance right.point seed.readings.label left.mixed right.mixed
    seed.massFloor_pos leftFirst leftLast
  have paidWeights := (seed.reweight_weightDistance_le firstWeights lastWeights).trans paid
  have scaled := Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct paidWeights
    (show (0 : Rational) ≤ 2 by decide +kernel)) seed.massFloor_pos
  have vertexBound (vertex : Fin 4) : Fraction.abs (values vertex) ≤ magnitude := by
    have inside := child.tetrahedron_contains native (Barycentric.vertex vertex) axis
    change (child.axis axis).Contains ((Barycentric.vertex vertex).affine values) at inside
    rw [Barycentric.vertex_affine] at inside
    exact Interval.Bounds.abs_le_magnitude (interval := child.axis axis) inside
  have bounded (first last : Barycentric)
      (dist : first.weightDistance last ≤ 2 * left.point.weightDistance right.point / seed.massFloor) :
      Fraction.abs (first.affine values - last.affine values) ≤ seed.endpointAllowance budget axis :=
    (first.affine_distance last values magnitude vertexBound).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (dist.trans scaled) (child.axis axis).magnitude_nonneg)
  exact ⟨bounded left.fiber.first right.fiber.first distance.1, bounded left.fiber.last right.fiber.last distance.2⟩

/-- Keep the original clock but read the point on its new actual complementary-face fiber. -/
private def transported (seed : FaceLift prepared index weights) (weights : ConvexWeights)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) : Barycentric :=
  ((seed.withWeights weights).fiber).atTime time inside.1 inside.2

/-- The same-clock coordinate gap uses only the two original endpoint errors. -/
private theorem transported_gap (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (budget : Rational) (paid : weightGap firstWeights lastWeights ≤ budget) (axis : Fin 3) :
    let time := initial.bracket.interval.lower
    let carried := transported seed lastWeights time initial.clock
    let values := (input.partition.leaves.get (divNat seed.cell)).tetrahedronCoordinate (modNat seed.cell) axis
    Fraction.abs (initial.point axis - carried.affine values) ≤ seed.endpointAllowance budget axis := by
  let left := seed.withWeights firstWeights
  let right := seed.withWeights lastWeights
  let child := input.partition.leaves.get (divNat seed.cell)
  let time := initial.bracket.interval.lower
  let values := child.tetrahedronCoordinate (modNat seed.cell) axis
  have endpoints := endpointGap_le seed firstWeights lastWeights budget paid axis
  have bound := left.fiber.atTime_affine_distance right.fiber values time time
    initial.clock.1 initial.clock.2 initial.clock.1 initial.clock.2 endpoints.1 endpoints.2
  rw [sub_self time, abs_of_nonnegative (Basic.le_refl (0 : Rational)), zero_mul, add_zero] at bound
  change Fraction.abs (initial.point axis -
    ((right.fiber.atTime time initial.clock.1 initial.clock.2).affine values)) ≤ seed.endpointAllowance budget axis
  rw [initial.point_eq, initial.barycentric_eq]
  exact bound

/-- Read the actual new fiber at the old retained clock and pay its original equation residual. -/
private theorem transported_residual (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (budget : Rational) (paid : weightGap firstWeights lastWeights ≤ budget) :
    let right := seed.withWeights lastWeights
    Fraction.abs (right.fiber.restrict right.vertices (spatialEval equation) initial.bracket.interval.lower) ≤
      Fraction.abs initial.bracket.lowerValue + seed.fixedClockAllowance budget := by
  let left := seed.withWeights firstWeights
  let right := seed.withWeights lastWeights
  let time := initial.bracket.interval.lower
  let carried := transported seed lastWeights time initial.clock
  let child := input.partition.leaves.get (divNat seed.cell)
  let native := modNat seed.cell
  let point := fun axis => carried.affine (child.tetrahedronCoordinate native axis)
  have inChild : child.Contains point := child.tetrahedron_contains native carried
  have read : right.fiber.restrict right.vertices (spatialEval equation) time = equation.eval point := by
    rw [right.fiber.restrict_atTime right.vertices (spatialEval equation) time initial.clock.1 initial.clock.2]
    change spatialEval equation (carried.position (child.tetrahedronVertices native)) = _
    rw [child.tetrahedron_position_eq]
    exact spatialEval_coordinates equation point
  have shift := seed.attempt.secants.abs_eval_sub_le initial.in_leaf inChild
  have component (axis : Fin 3) :
      Fraction.abs (point axis - initial.point axis) * (seed.attempt.secants axis).range.magnitude ≤
        seed.endpointAllowance budget axis * (seed.attempt.secants axis).range.magnitude :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((abs_sub_comm_direct _ _).le.trans (transported_gap (lastWeights := lastWeights) initial budget paid axis))
      (seed.attempt.secants axis).range.magnitude_nonneg
  have allowance :
      SecantRanges.coordinatePairing (fun axis => Fraction.abs (point axis - initial.point axis))
        (fun axis => (seed.attempt.secants axis).range.magnitude) ≤ seed.fixedClockAllowance budget :=
    Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (component 0) (component 1)) (component 2)
  change Fraction.abs (right.fiber.restrict right.vertices (spatialEval equation) time) ≤ _
  rw [read]
  calc
    _ = Fraction.abs (equation.eval initial.point + (equation.eval point - equation.eval initial.point)) := by
      apply congrArg Fraction.abs
      ring1
    _ ≤ Fraction.abs (equation.eval initial.point) + Fraction.abs (equation.eval point - equation.eval initial.point) :=
      abs_add_le_direct _ _
    _ ≤ _ := Arithmetic.add_le_add_direct
      (congrArg Fraction.abs initial.value_eq).symm.le (shift.trans allowance)

/-- The actual distinct-fiber lower clocks differ by the computed spatial allowance. -/
public theorem spatialClockGap_le (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth)
    (budget : Rational) (paid : weightGap firstWeights lastWeights ≤ budget) :
    Fraction.abs (initial.bracket.interval.lower - last.bracket.interval.lower) ≤
      seed.spatialClockAllowance budget initial.bracket.lowerValue last.bracket.interval.width := by
  let right := seed.withWeights lastWeights
  let time := initial.bracket.interval.lower
  let residual := Fraction.abs initial.bracket.lowerValue + seed.fixedClockAllowance budget
  let value := right.fiber.restrict right.vertices (spatialEval equation) time
  let payment := residual / seed.attempt.clockFloor
  have small : Fraction.abs value ≤ residual := transported_residual (lastWeights := lastWeights) initial budget paid
  have nonnegative := (Arithmetic.abs_nonneg_direct value).trans small
  have sides : -residual ≤ value ∧ value ≤ residual := by
    have original := (Basic.le_max_right value (-value)).trans small
    have reflected := Arithmetic.neg_le_neg_direct original
    rw [neg_neg] at reflected
    exact ⟨reflected, (Basic.le_max_left value (-value)).trans small⟩
  have near := right.admitted.crossingNear right.point right.mixed time initial.clock residual nonnegative
    sides lastDepth
  let crossing := right.admitted.faceSigns.crossing right.point right.mixed
  change (Bracket.latest (crossing.refine lastDepth)).interval.lower - payment ≤ time ∧
    time ≤ (Bracket.latest (crossing.refine lastDepth)).interval.upper + payment at near
  have original : right.crossing = crossing := right.crossing_eq
  rw [← original, ← last.bracket_eq] at near
  apply Basic.max_le
  · calc
      _ ≤ last.bracket.interval.upper + payment - last.bracket.interval.lower :=
        Arithmetic.sub_le_sub_right_direct near.2 last.bracket.interval.lower
      _ = _ := by
        change last.bracket.interval.upper + payment - last.bracket.interval.lower =
          last.bracket.interval.upper - last.bracket.interval.lower + payment
        ring1
  · have bound := Arithmetic.sub_le_sub_left_direct near.1 last.bracket.interval.lower
    change last.bracket.interval.lower - time ≤ last.bracket.interval.lower -
      (last.bracket.interval.lower - payment) at bound
    calc
      _ = last.bracket.interval.lower - time := by ring1
      _ ≤ last.bracket.interval.lower - (last.bracket.interval.lower - payment) := bound
      _ = payment := by ring1
      _ ≤ _ := by
        change payment ≤ last.bracket.interval.width + payment
        exact (zero_add payment).symm.trans_le
          (Arithmetic.add_le_add_direct last.bracket.interval.width_nonneg (Basic.le_refl _))

/-- Two true retained samples on the same original face have a certified coordinate-gap bound.

The normalized endpoint contribution is linear in the paid original
radial weight change. The other term uses the actual retained residual,
the new bracket width and the same original positive clock floor.
-/
public theorem spatialPointGap_le (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth)
    (budget : Rational) (paid : weightGap firstWeights lastWeights ≤ budget) (axis : Fin 3) :
    Fraction.abs (initial.point axis - last.point axis) ≤
      seed.spatialCoordinateAllowance budget initial.bracket.lowerValue last.bracket.interval.width axis := by
  let left := seed.withWeights firstWeights
  let right := seed.withWeights lastWeights
  let child := input.partition.leaves.get (divNat seed.cell)
  let native := modNat seed.cell
  let values := child.tetrahedronCoordinate native axis
  let clockGap := Fraction.abs (initial.bracket.interval.lower - last.bracket.interval.lower)
  let allowance := seed.spatialClockAllowance budget initial.bracket.lowerValue last.bracket.interval.width
  have endpoints := endpointGap_le seed firstWeights lastWeights budget paid axis
  have affineGap := left.fiber.atTime_affine_distance right.fiber values
    initial.bracket.interval.lower last.bracket.interval.lower
    initial.clock.1 initial.clock.2 last.clock.1 last.clock.2 endpoints.1 endpoints.2
  have move : Fraction.abs (initial.point axis - last.point axis) ≤
      seed.endpointAllowance budget axis + clockGap *
        Fraction.abs (right.fiber.last.affine values - right.fiber.first.affine values) := by
    rw [initial.point_eq, initial.barycentric_eq, last.point_eq, last.barycentric_eq]
    exact affineGap
  have span := (child.axis axis).abs_sub_le_width (child.tetrahedron_contains native right.fiber.last axis)
    (child.tetrahedron_contains native right.fiber.first axis)
  have clockBound := spatialClockGap_le initial last budget paid
  have nonnegative : 0 ≤ allowance := (Arithmetic.abs_nonneg_direct _).trans clockBound
  exact move.trans (Arithmetic.add_le_add_direct (Basic.le_refl _)
    (Arithmetic.mul_le_mul_direct clockBound span (Arithmetic.abs_nonneg_direct _) nonnegative))

/-- Unit-scale squared bracket contraction is the square of the original dyadic cell width. -/
private theorem quarter_one_eq_half_sq (depth : Nat) :
    quarterRadius 1 depth = ((1 / 2 : Rational) ^ depth) ^ 2 := by
  rw [quarterRadius_eq_mul_pow, one_mul,
    show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel, Fraction.Field.mul_pow_direct]
  ring1

/-- Every sufficiently deep original bracket has width at most the actual spatial-grid width. -/
public theorem CrossingSample.width_le_halfPower {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (spatialDepth : Nat) (sufficient : spatialDepth ≤ depth) :
    sample.bracket.interval.width ≤ (1 / 2 : Rational) ^ spatialDepth := by
  have width := lifted.crossing.refine_latest_width_sq depth
  rw [← sample.bracket_eq, lifted.clock_width, one_pow] at width
  have paid := quarterRadius_antitone (show (0 : Rational) ≤ 1 by decide +kernel) sufficient
  rw [quarter_one_eq_half_sq spatialDepth] at paid
  exact Arithmetic.nonnegative_le_of_sq_le_sq (Arithmetic.pow_nonneg_direct (by decide +kernel) _) (width.trans_le paid)

/-- The actual cached residual shrinks at least at the original dyadic spatial-grid width. -/
public theorem CrossingSample.residual_abs_le_halfPower {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (spatialDepth : Nat) (sufficient : spatialDepth ≤ depth) :
    Fraction.abs sample.bracket.lowerValue ≤ lifted.attempt.slope.magnitude * (1 / 2 : Rational) ^ spatialDepth := by
  have residual := sample.residual_sq
  rw [lifted.clock_width, one_pow, ← Bounds.Abs.abs_sq_direct] at residual
  have paid := quarterRadius_antitone (show (0 : Rational) ≤ 1 by decide +kernel) sufficient
  rw [quarter_one_eq_half_sq spatialDepth] at paid
  apply Arithmetic.nonnegative_le_of_sq_le_sq
    (Arithmetic.mul_nonneg_direct lifted.attempt.slope.magnitude_nonneg
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _))
  rw [Fraction.Field.mul_pow_direct]
  exact residual.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct paid (Arithmetic.sq_nonneg_direct _))

/-- One explicit fixed coefficient pays all the same original cell's spatial coordinate comparisons. -/
public def spatialRate (seed : FaceLift prepared index weights) (axis : Fin 3) : Rational :=
  seed.spatialCoordinateAllowance 5 seed.attempt.slope.magnitude 1 axis

/-- Scaling the radial, residual and clock budgets scales the exact same original coefficient. -/
private theorem spatialCoordinateAllowance_scale (seed : FaceLift prepared index weights)
    (scale : Rational) (nonnegative : 0 ≤ scale) (axis : Fin 3) :
    seed.spatialCoordinateAllowance (5 * scale) (seed.attempt.slope.magnitude * scale) scale axis =
      seed.spatialRate axis * scale := by
  unfold spatialRate spatialCoordinateAllowance spatialClockAllowance
  rw [abs_of_nonnegative (Arithmetic.mul_nonneg_direct seed.attempt.slope.magnitude_nonneg nonnegative),
    abs_of_nonnegative seed.attempt.slope.magnitude_nonneg]
  unfold fixedClockAllowance endpointAllowance SecantRanges.coordinatePairing
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Retained residual and width payments at the spatial cutoff scale the entire original clock allowance. -/
public theorem spatialClockAllowance_le_halfPower (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth) (spatialDepth : Nat)
    (firstSufficient : spatialDepth ≤ firstDepth) (lastSufficient : spatialDepth ≤ lastDepth) :
    let scale := (1 / 2 : Rational) ^ spatialDepth
    seed.spatialClockAllowance (5 * scale) initial.bracket.lowerValue last.bracket.interval.width ≤
      seed.spatialClockAllowance 5 seed.attempt.slope.magnitude 1 * scale := by
  let scale := (1 / 2 : Rational) ^ spatialDepth
  let magnitude := seed.attempt.slope.magnitude
  have nonnegative : 0 ≤ scale := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have residual := initial.residual_abs_le_halfPower spatialDepth firstSufficient
  have width := last.width_le_halfPower spatialDepth lastSufficient
  have compared := seed.spatialClockAllowance_mono (5 * scale)
    (residual.trans_eq (abs_of_nonnegative (Arithmetic.mul_nonneg_direct seed.attempt.slope.magnitude_nonneg
      nonnegative)).symm) width
  have scaled := seed.spatialClockAllowance_scale 5 magnitude 1 scale nonnegative
  rw [one_mul] at scaled
  exact compared.trans_eq scaled

/-- The complete computed coordinate allowance scales with the same original dyadic width. -/
public theorem spatialCoordinateAllowance_le_halfPower
    (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth) (spatialDepth : Nat)
    (firstSufficient : spatialDepth ≤ firstDepth) (lastSufficient : spatialDepth ≤ lastDepth) (axis : Fin 3) :
    let scale := (1 / 2 : Rational) ^ spatialDepth
    seed.spatialCoordinateAllowance (5 * scale) initial.bracket.lowerValue last.bracket.interval.width axis ≤
      seed.spatialRate axis * scale := by
  let scale := (1 / 2 : Rational) ^ spatialDepth
  have nonnegative : 0 ≤ scale := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have compared := spatialClockAllowance_le_halfPower initial last spatialDepth firstSufficient lastSufficient
  have scaled := seed.spatialClockAllowance_scale 5 seed.attempt.slope.magnitude 1 scale nonnegative
  rw [one_mul] at scaled
  have time := compared.trans_eq scaled.symm
  change seed.spatialCoordinateAllowance (5 * scale) initial.bracket.lowerValue last.bracket.interval.width axis ≤
    seed.spatialRate axis * scale
  rw [← seed.spatialCoordinateAllowance_scale scale nonnegative axis]
  unfold spatialCoordinateAllowance
  let child := input.partition.leaves.get (divNat seed.cell)
  exact Arithmetic.add_le_add_direct (Basic.le_refl (seed.endpointAllowance (5 * scale) axis))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct time (child.axis axis).width_nonneg)

/-- Once both actual clocks are refined to the spatial depth, the original geometry has a dyadic spatial rate.

Only the genuine radial weight change must fit the displayed cell budget.
The residual and the bracket width are paid from the two original depths.
-/
public theorem spatialPointGap_le_halfPower (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth)
    (spatialDepth : Nat) (firstSufficient : spatialDepth ≤ firstDepth) (lastSufficient : spatialDepth ≤ lastDepth)
    (paid : weightGap firstWeights lastWeights ≤ 5 * (1 / 2 : Rational) ^ spatialDepth) (axis : Fin 3) :
    Fraction.abs (initial.point axis - last.point axis) ≤
      seed.spatialRate axis * (1 / 2 : Rational) ^ spatialDepth := by
  exact (spatialPointGap_le initial last _ paid axis).trans
    (spatialCoordinateAllowance_le_halfPower initial last spatialDepth firstSufficient lastSufficient axis)

/-- One square coefficient controls every original coordinate of the same lifted face. -/
public def spatialRateSq (seed : FaceLift prepared index weights) : Rational :=
  maximum (fun axis => (seed.spatialRate axis) ^ 2)

/-- The largest squared spatial rate bounds the original rate of every coordinate. -/
public theorem spatialRate_sq_le (seed : FaceLift prepared index weights) (axis : Fin 3) :
    (seed.spatialRate axis) ^ 2 ≤ seed.spatialRateSq :=
  le_maximum _ axis

/-- The largest squared spatial rate is nonnegative. -/
public theorem spatialRateSq_nonnegative (seed : FaceLift prepared index weights) : 0 ≤ seed.spatialRateSq :=
  maximum_nonnegative _

/-- The exact original polynomial readings inherit the squared dyadic spatial modulus.

The polynomial may be any cached original first or ordered second
derivative. The Horner rate is computed on the original tetrahedral
leaf and uses the actual retained spatial coordinates on both sides.
-/
public theorem spatialPolynomialGapSq_le_halfPower
    (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth) (spatialDepth : Nat)
    (earlyDeep : spatialDepth ≤ firstDepth) (lateDeep : spatialDepth ≤ lastDepth)
    (paid : weightGap firstWeights lastWeights ≤ 5 * (1 / 2 : Rational) ^ spatialDepth)
    (polynomial : Sparse Rational 3) :
    let child := input.partition.leaves.get (divNat seed.cell)
    let radius := maximum (fun axis => (child.axis axis).squareBound)
    (polynomial.eval initial.point - polynomial.eval last.point) ^ 2 ≤
      (Sparse.Bounds.bounds polynomial radius).slope *
        (seed.spatialRateSq * ((1 / 2 : Rational) ^ spatialDepth) ^ 2) := by
  let child := input.partition.leaves.get (divNat seed.cell)
  let radius := maximum (fun axis => (child.axis axis).squareBound)
  let scale := (1 / 2 : Rational) ^ spatialDepth
  let distance := seed.spatialRateSq * scale ^ 2
  have nonnegative : 0 ≤ distance :=
    Arithmetic.mul_nonneg_direct (maximum_nonnegative _) (Arithmetic.sq_nonneg_direct _)
  have coordinates (point : Fin 3 → Rational) (inside : child.Contains point) (axis : Fin 3) :
      point axis ^ 2 ≤ radius :=
    (Interval.Bounds.sq_le_squareBound (interval := child.axis axis) (inside axis)).trans
      (le_maximum (fun axis => (child.axis axis).squareBound) axis)
  have gap (axis : Fin 3) : (initial.point axis - last.point axis) ^ 2 ≤ distance := by
    have bounded := spatialPointGap_le_halfPower initial last spatialDepth earlyDeep lateDeep paid axis
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bounded 2
    rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct] at squared
    exact squared.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (le_maximum (fun direction => (seed.spatialRate direction) ^ 2) axis)
      (Arithmetic.sq_nonneg_direct _))
  exact Sparse.Bounds.difference_sq_le polynomial radius distance (maximum_nonnegative _) nonnegative
    initial.point last.point (coordinates _ initial.in_leaf) (coordinates _ last.in_leaf) gap

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
