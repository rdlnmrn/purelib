module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Green
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Rational.Budget.Geometric
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Requested Gauss–Bonnet readings of the exact varying conformal upper-envelope region -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Examples.Geometry.GraphStrip
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean (slopeKernel)
open Purelib.Integration.Partition renaming Interval → Clock

namespace Reading

set_option genInjectivity false in
/-- Retained dyadic wing clocks for the original line and parabola arcs. -/
public structure Clocks (candidate : Cut crossing) (depth : Nat) where
  /-- The actual physical and geodesic clocks of the original line wing. -/
  left : List Clock
  /-- The retained line clock is the original selected dyadic partition. -/
  left_eq : left = Clock.dyadic (leftSpan candidate) depth
  /-- The actual physical, geodesic and angular clocks of the original parabolic wing. -/
  right : List Clock
  /-- The retained parabola clock is the original selected dyadic partition. -/
  right_eq : right = Clock.dyadic (rightSpan candidate) depth

set_option genInjectivity false in
/-- Physical Gaussian curvature observations split across the three original vertical-fibre zones. -/
public structure Curvature where
  /-- The physical curvature before the original uncertainty interval. -/
  left : Rational
  /-- The physical curvature inside the original uncertainty interval. -/
  middle : Rational
  /-- The physical curvature after the original uncertainty interval. -/
  right : Rational

set_option genInjectivity false in
/-- Original smooth boundary geodesic readings across the three walls and two genuine graph arcs. -/
public structure Geodesic where
  /-- The original positively directed bottom geodesic coefficient. -/
  bottom : Rational
  /-- The original upward wall geodesic coefficient. -/
  right : Rational
  /-- The retained original parabolic arc geodesic coefficient. -/
  parabola : Rational
  /-- The retained original line arc geodesic coefficient. -/
  line : Rational
  /-- The original downward wall geodesic coefficient. -/
  left : Rational

end Reading

set_option genInjectivity false in
/-- The three original signed observations, retaining the two genuine original graph arcs separately.

Curvature samples all exact original vertical fibres, including the
enclosed middle ones. The smooth exterior retains the true graph arcs
through their safe endpoints, and the five original corner observations
retain the actual candidate joining rays and their geometric period grid.
-/
public structure Reading (candidate : Cut crossing) (depth : Nat) where
  /-- The actual original midpoint and original bracket choice are retained with the readback. -/
  cut : Cut crossing
  /-- The stored original cut has the same nominated geometric owner as this reading. -/
  cut_eq : cut = candidate
  /-- Retained dyadic wing clocks for the original line and parabola arcs. -/
  clocks : Reading.Clocks candidate depth
  /-- Retained physical curvature samples across the three original zones. -/
  curvatureParts : Reading.Curvature
  /-- Retained smooth boundary geodesic coefficients across the five exterior segments. -/
  geodesicParts : Reading.Geodesic
  /-- The signed five original corner samples and their retained quarter clock. -/
  corners : Corners candidate

namespace Reading

/-- The actual physical and geodesic clocks of the original line wing. -/
public abbrev leftClock {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : List Clock :=
  saved.clocks.left

/-- The retained line clock is the original selected dyadic partition. -/
public theorem leftClock_eq {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) :
    saved.leftClock = Clock.dyadic (leftSpan candidate) depth :=
  saved.clocks.left_eq

/-- The actual physical, geodesic and angular clocks of the original parabolic wing. -/
public abbrev rightClock {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : List Clock :=
  saved.clocks.right

/-- The retained parabola clock is the original selected dyadic partition. -/
public theorem rightClock_eq {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) :
    saved.rightClock = Clock.dyadic (rightSpan candidate) depth :=
  saved.clocks.right_eq

/-- The physical curvature before the original uncertainty interval. -/
public abbrev curvatureLeft {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.curvatureParts.left

/-- The physical curvature inside the original uncertainty interval. -/
public abbrev curvatureMiddle {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.curvatureParts.middle

/-- The physical curvature after the original uncertainty interval. -/
public abbrev curvatureRight {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.curvatureParts.right

/-- The original positively directed bottom geodesic coefficient. -/
public abbrev geodesicBottom {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.geodesicParts.bottom

/-- The original upward wall geodesic coefficient. -/
public abbrev geodesicRight {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.geodesicParts.right

/-- The retained original parabolic arc geodesic coefficient. -/
public abbrev geodesicParabola {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.geodesicParts.parabola

/-- The retained original line arc geodesic coefficient. -/
public abbrev geodesicLine {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.geodesicParts.line

/-- The original downward wall geodesic coefficient. -/
public abbrev geodesicLeft {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.geodesicParts.left

/-- Independently observe the three original banks on their retained physical and angular clocks. -/
public def read (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) : Reading candidate depth :=
  let left := Clock.dyadic (leftSpan candidate) depth
  let right := Clock.dyadic (rightSpan candidate) depth
  ⟨candidate, rfl, ⟨left, rfl, right, rfl⟩,
    ⟨Clock.taggedReading left physicalFibre, areaRead (middleSpan candidate) depth,
      Clock.taggedReading right physicalFibre⟩,
    ⟨bottomWall depth, rightWall depth, Clock.taggedReading right (LineParabola.geodesic parabola),
      Clock.taggedReading left (LineParabola.geodesic line), leftWall depth⟩,
    Corners.readOn candidate depth grid right rfl⟩

/-- Every actual retained original line tag lies on its checked exterior occurrence. -/
public theorem line_tag {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth)
    {cell : Clock} (member : cell ∈ saved.leftClock) :
    let time := (candidate.marker - cell.start) / candidate.marker
    extent.Contains time ∧ Topology.edge candidate ⟨3, 4⟩ time = ⟨cell.start, ordinate line cell.start⟩ := by
  have contained := (Clock.dyadic_contained (leftSpan candidate) depth (saved.leftClock_eq ▸ member)).1
  exact Topology.line_edge candidate cell.start (left_inside candidate contained) contained.2

/-- Every actual retained original parabola tag lies on its checked exterior occurrence. -/
public theorem parabola_tag {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth)
    {cell : Clock} (member : cell ∈ saved.rightClock) :
    let time := (1 - cell.start) / (1 - candidate.marker)
    extent.Contains time ∧ Topology.edge candidate ⟨2, 3⟩ time = ⟨cell.start, ordinate parabola cell.start⟩ := by
  have contained := (Clock.dyadic_contained (rightSpan candidate) depth (saved.rightClock_eq ▸ member)).1
  exact Topology.parabola_edge candidate cell.start (right_inside candidate contained) contained.1

/-- The actual sampled signed Gaussian curvature over the original region. -/
@[expose] public def curvature {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.curvatureLeft + saved.curvatureMiddle + saved.curvatureRight

/-- The original directed smooth boundary readings in the checked exterior order. -/
@[expose] public def geodesic {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.geodesicBottom + saved.geodesicRight + saved.geodesicParabola + saved.geodesicLine + saved.geodesicLeft

/-- Combine the independently observed original curvature, smooth boundary, and signed corners. -/
@[expose] public def raw {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.curvature + saved.geodesic + saved.corners.total

/-- The canonical full-turn denominator uses the same retained period samples as the corner bank. -/
@[expose] public def denominator {candidate : Cut crossing} {depth : Nat}
    (saved : Reading candidate depth) : Rational :=
  4 * saved.corners.grid.read 1

/-- Normalize the actual original signed Gauss–Bonnet reading in full-turn units. -/
@[expose] public def normalized {candidate : Cut crossing} {depth : Nat} (saved : Reading candidate depth) : Rational :=
  saved.raw / saved.denominator

/-- The retained original quarter bank gives a positive full-turn denominator at least four. -/
public theorem denominator_floor {candidate : Cut crossing} {depth : Nat}
    (saved : Reading candidate depth) : 4 ≤ saved.denominator :=
  (show (4 : Rational) = 4 * 1 by decide +kernel).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct saved.corners.grid.one_le_read_one (by decide +kernel))

/-- Both genuine Green telescopes and the signed shape pairing pay the actual raw whole-region discrepancy. -/
public theorem raw_error (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) :
    Fraction.abs ((read candidate depth grid).raw - 4 * grid.read 1) ≤
      6 * (1 / 2 : Rational) ^ depth + 6 * (middleSpan candidate).width := by
  let left := areaRead (leftSpan candidate) depth
  let middle := areaRead (middleSpan candidate) depth
  let right := areaRead (rightSpan candidate) depth
  let active := Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) slopeKernel
  let omitted := Clock.taggedReading (Clock.dyadic (omittedSlopes candidate) depth) slopeKernel
  let a := FirstAxis.primitive (ordinate line) (leftSpan candidate).upper
  let b := FirstAxis.primitive (ordinate parabola) (rightSpan candidate).lower
  let l := FirstAxis.primitive (ordinate line) 0
  let r := FirstAxis.primitive (ordinate parabola) 1
  let leftDefect := left + leftArc candidate depth - (a - l)
  let rightDefect := right + rightArc candidate depth + active - (r - b)
  change Fraction.abs (left + middle + right +
    (bottomWall depth + rightWall depth + rightArc candidate depth + leftArc candidate depth + leftWall depth) +
    (Corners.read candidate depth grid).total - 4 * grid.read 1) ≤ _
  rw [Corners.total_read, bottomWall_read, rightWall_read, leftWall_read]
  have decomposition :
      left + middle + right +
        (0 + -r + rightArc candidate depth + leftArc candidate depth + l) +
        (4 * grid.read 1 + omitted + active) - 4 * grid.read 1 =
      (leftDefect + rightDefect) + ((a - b) + (middle + omitted)) := by
    dsimp only [leftDefect, rightDefect]
    ring1
  change Fraction.abs (left + middle + right +
    (0 + -r + rightArc candidate depth + leftArc candidate depth + l) +
    (4 * grid.read 1 + omitted + active) - 4 * grid.read 1) ≤ _
  rw [decomposition]
  have leftPaid := leftGreen candidate depth
  have rightPaid := rightGreen candidate depth
  have centre := endpointGreen candidate
  have middlePaid := middleArea candidate depth
  have angle := omittedShape candidate depth
  have middleBound : Fraction.abs (middle + omitted) ≤ (middleSpan candidate).width + (middleSpan candidate).width := by
    rw [abs_of_nonnegative
      ((by decide +kernel : (0 : Rational) = 0 + 0).trans_le
        (Arithmetic.add_le_add_direct middlePaid.1 angle.1))]
    exact Arithmetic.add_le_add_direct middlePaid.2 angle.2
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct leftPaid rightPaid))
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct centre middleBound)))).trans_eq (by ring1)

/-- The actual denominator reads precisely the original independent quarter clock used to construct the corners. -/
public theorem read_denominator (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) :
    (read candidate depth grid).denominator = 4 * grid.read 1 := by
  change 4 * (Corners.read candidate depth grid).grid.read 1 = _
  exact congrArg (fun original : Quadrature => 4 * original.read 1) (Corners.read_grid candidate depth grid)

/-- The original physical read is within the retained uncertainty of the independently realized Euler count. -/
public theorem normalized_error (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) :
    Fraction.abs ((read candidate depth grid).normalized -
      (UpperEnvelope.triangulation.eulerCharacteristic : Rational)) ≤
      6 * (1 / 2 : Rational) ^ depth + 6 * (middleSpan candidate).width := by
  let saved := read candidate depth grid
  let denominator := saved.denominator
  have atLeastOne : 1 ≤ denominator := (by decide +kernel : (1 : Rational) ≤ 4).trans saved.denominator_floor
  have one : (0 : Rational) < 1 := by decide +kernel
  have positive := one.trans_le atLeastOne
  have reciprocal := (Field.inv_le_inv_of_pos_direct one atLeastOne).trans_eq (by decide +kernel : (1 : Rational)⁻¹ = 1)
  rw [Topology.euler]
  change Fraction.abs (saved.raw / denominator - 1) ≤ _
  have denominatorOne := Fraction.Field.mul_inv_cancel denominator positive.ne'
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have factored : saved.raw * denominator⁻¹ - 1 = (saved.raw - denominator) * denominator⁻¹ := by
    calc
      _ = saved.raw * denominator⁻¹ - denominator * denominator⁻¹ := by rw [denominatorOne]
      _ = _ := by ring1
  rw [factored, abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct positive).le]
  have budget : Fraction.abs (saved.raw - denominator) ≤
      6 * (1 / 2 : Rational) ^ depth + 6 * (middleSpan candidate).width := by
    change Fraction.abs (saved.raw - saved.denominator) ≤ _
    rw [read_denominator]
    exact raw_error candidate depth grid
  exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct reciprocal (Arithmetic.abs_nonneg_direct _)).trans_eq
    (by ring1)).trans budget

end Reading

/-- One stage's explicit raw bound includes the physical bracket and original quadrature clock. -/
@[expose] public def allowance (depth : Nat) : Rational := 7 * (1 / 2 : Rational) ^ depth

/-- Each captured stage retains the genuine three independent banks of readings for its original midpoint. -/
public def atDepth (depth : Nat) : Reading (cut depth) depth :=
  Reading.read (cut depth) depth (Quadrature.build depth)

/-- The genuine original signed sample pays the stage's computed allowance. -/
public theorem atDepth_error (depth : Nat) :
    Fraction.abs ((atDepth depth).normalized - (UpperEnvelope.triangulation.eulerCharacteristic : Rational)) ≤
      allowance depth := by
  refine (Reading.normalized_error (cut depth) depth (Quadrature.build depth)).trans ?_
  change 6 * (1 / 2 : Rational) ^ depth + 6 * (crossing.bracket (cut depth).depth).interval.width ≤ allowance depth
  rw [cut_depth, bracket_width]
  let decay := (1 / 2 : Rational) ^ depth
  have nonnegative : 0 ≤ decay := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) depth
  change 6 * decay + 6 * (decay * (1 / 40)) ≤ 7 * decay
  have rate : 6 * decay + 6 * (decay * (1 / 40)) = (123 / 20 : Rational) * decay := by
    have constant : (6 : Rational) + 6 * (1 / 40) = 123 / 20 := by decide +kernel
    rw [← constant]
    ring1
  exact rate.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) nonnegative)

set_option genInjectivity false in
/-- A paid full Euler request retains the actual original stage and its normalized error certificate. -/
public structure Paid (request : Request) (depth : Nat) where
  /-- The original actual geometric and angular observations at the same selected stage. -/
  reading : Reading (cut depth) depth
  /-- The retained observation is exactly the original physical and angular stage. -/
  original : reading = atDepth depth
  /-- The same actual sampled signed value meets the requested error against the independent Euler count. -/
  paid : (reading.normalized - (UpperEnvelope.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq

set_option genInjectivity false in
/-- A bounded original step retains either the paid stage or the exact unresolved error of those same observations. -/
public inductive Attempt (request : Request) (depth : Nat)
  | paid (reading : Paid request depth)
  | inconclusive (reading : Reading (cut depth) depth) (original : reading = atDepth depth)
      (remaining : request.targetSq ≤ allowance depth ^ 2)

/-- The error proof uses the original retained stage and bounds the square of its actual signed residual. -/
private theorem finish {request : Request} {depth : Nat} (good : allowance depth ^ 2 < request.targetSq) :
    ((atDepth depth).normalized - (UpperEnvelope.triangulation.eulerCharacteristic : Rational)) ^ 2 <
      request.targetSq := by
  have compared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (atDepth_error depth) 2
  rw [abs_sq_direct] at compared
  exact compared.trans_lt good

/-- Inspect the independent whole-region readings at a requested finite stage. -/
public def attempt (request : Request) (depth : Nat) : Attempt request depth :=
  let value := atDepth depth
  if good : allowance depth ^ 2 < request.targetSq then
    .paid ⟨value, rfl, finish good⟩
  else .inconclusive value rfl (Arithmetic.le_of_not_gt_direct good)

namespace Attempt

/-- The bounded result retains an unresolved obligation when its actual stage could not pay. -/
@[expose] public def Unresolved {request : Request} {depth : Nat} : Attempt request depth → Prop
  | .paid _ => False
  | .inconclusive _ _ _ => True

end Attempt

/-- Insufficient original bracket and quadrature budget returns the actual unresolved stage. -/
public theorem attempt_unresolved {request : Request} {depth : Nat}
    (remaining : request.targetSq ≤ allowance depth ^ 2) : (attempt request depth).Unresolved := by
  unfold attempt
  rw [dite_eq_right (fun paid => paid.2 remaining)]
  exact True.intro

/-- Choose the original finite depth from the actual half-power decay of both paid effects. -/
public def requestedDepth (request : Request) : Nat :=
  Geometric.firstQuarterBelow (7 ^ 2) 0 request.targetSq

/-- The finite geometric index pays the original positive squared error. -/
private theorem requestedDepth_paid (request : Request) :
    allowance (requestedDepth request) ^ 2 < request.targetSq := by
  let depth := requestedDepth request
  have decay : ((1 / 2 : Rational) ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := by
    calc
      _ = (1 / 2 : Rational) ^ depth * (1 / 2 : Rational) ^ depth := by ring1
      _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ depth :=
        (Fraction.Field.mul_pow_direct _ _ depth).symm
      _ = _ := congrArg (fun rate : Rational => rate ^ depth) (by decide +kernel)
  unfold allowance
  rw [Fraction.Field.mul_pow_direct, decay, ← Geometric.quarterAllowance_eq_mul_pow]
  exact Geometric.firstQuarterBelow_accurate (7 ^ 2) (by decide +kernel) 0 request.targetSq request.positive

/-- Read and pay the whole original signed conformal Euler request at every positive squared target. -/
public def requestReading (request : Request) : Paid request (requestedDepth request) :=
  ⟨atDepth (requestedDepth request), rfl, finish (requestedDepth_paid request)⟩

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
