module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Angles
public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Area
public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Triangulation
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Rational.Budget.Geometric
import Purelib.Tactic.Ring

/-! # Requested signed Gauss–Bonnet readings for the Euclidean upper envelope -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Approximation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

set_option genInjectivity false in
/-- The actual retained exterior angles and tagged physical curvature at one original bracket stage. -/
public structure Reading (depth : Nat) where
  /-- The original smooth parabolic direction and five signed corner observations. -/
  angles : Angles
  /-- The actual original clock is the quadrature selected at the supplied depth. -/
  clock_eq : angles.grid = Quadrature.build depth
  /-- The original angular observations use the exact bracket marker and original selected clock. -/
  angles_eq : angles = Angles.read angles.grid (cut depth)
  /-- The sampled turning of the original straight bottom, right, top-left and left arcs. -/
  straight : Rational
  /-- The retained straight side total is the sum of those original sampled geodesic coefficients. -/
  straight_eq : straight =
    straightReading angles.grid depth ⟨0, by decide +kernel⟩ +
      straightReading angles.grid depth ⟨1, by decide +kernel⟩ +
      straightReading angles.grid depth ⟨3, by decide +kernel⟩ +
      straightReading angles.grid depth ⟨4, by decide +kernel⟩
  /-- The actual physical samples are read on the original flat mesh inside the upper-envelope mask. -/
  area : Mesh.Observation flatMesh restrictedDensity
  /-- The area cache is the actual tagged observation of the original flat metric density. -/
  area_eq : area = readArea flatMesh

namespace Reading

/-- Acquire the original signed angular and physical samples on their retained finite clocks. -/
public def atDepth (depth : Nat) : Reading depth := by
  let grid := Quadrature.build depth
  let saved := Angles.read grid (cut depth)
  have same : saved.grid = grid := Angles.read_grid grid (cut depth)
  let straight := straightReading grid depth ⟨0, by decide +kernel⟩ +
    straightReading grid depth ⟨1, by decide +kernel⟩ + straightReading grid depth ⟨3, by decide +kernel⟩ +
      straightReading grid depth ⟨4, by decide +kernel⟩
  refine ⟨saved, same, congrArg (fun clock => Angles.read clock (cut depth)) same.symm, straight, ?_,
    readArea flatMesh, rfl⟩
  rw [same]

/-- Combine the independently sampled original physical density, smooth turn and signed corners. -/
@[expose] public def raw {depth : Nat} (saved : Reading depth) : Rational :=
  saved.area.total + saved.straight + saved.angles.total

/-- Normalize the original sampled total using the same retained positive Euclidean quarter. -/
@[expose] public def normalized {depth : Nat} (saved : Reading depth) : Rational :=
  (saved.angles.quarter * saved.raw) / (4 * saved.angles.quarter ^ 2)

/-- The original crossing sample agrees with the productive signed observation at the retained stage. -/
public theorem crossing_read {depth : Nat} (saved : Reading depth) :
    saved.angles.crossing = readCorner depth := by
  calc
    _ = (Angles.read saved.angles.grid (cut depth)).crossing := congrArg Angles.crossing saved.angles_eq
    _ = _ := by rw [saved.clock_eq]; exact Angles.read_crossing depth

/-- The two exact signed clock cancellations and the original flat metric imply the independent Euler count. -/
public theorem normalized_euler {depth : Nat} (saved : Reading depth) :
    saved.normalized = (triangulation.eulerCharacteristic : Rational) := by
  have selected : extent.Contains (cut depth) :=
    ⟨(cut_interior depth).1.le, (cut_interior depth).2.le⟩
  have angular : saved.angles.total = 4 * saved.angles.quarter := by
    calc
      _ = (Angles.read saved.angles.grid (cut depth)).total := congrArg Angles.total saved.angles_eq
      _ = 4 * (Angles.read saved.angles.grid (cut depth)).quarter := Angles.total_read _ selected (cut_interior depth).2
      _ = _ := congrArg (fun angles : Angles => 4 * angles.quarter) saved.angles_eq.symm
  have area : saved.area.total = 0 := (congrArg Mesh.Observation.total saved.area_eq).trans (readArea_zero flatMesh)
  have positive : 0 < saved.angles.quarter :=
    (by decide +kernel : (0 : Rational) < 1).trans_le (saved.angles.quarter_eq ▸ saved.angles.grid.one_le_read_one)
  have denominator : 0 < 4 * saved.angles.quarter ^ 2 :=
    Arithmetic.mul_pos_direct (by decide +kernel) (Arithmetic.pow_pos_direct positive _)
  have straight : saved.straight = 0 := by
    rw [saved.straight_eq, straightReading_zero, straightReading_zero, straightReading_zero, straightReading_zero]
    decide +kernel
  unfold normalized raw
  rw [angular, area, straight,
    show saved.angles.quarter * (0 + 0 + 4 * saved.angles.quarter) = 4 * saved.angles.quarter ^ 2 by ring1]
  calc
    _ = (1 : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      exact Fraction.Field.mul_inv_cancel _ denominator.ne'
    _ = _ := by rw [topology.2]; rfl

end Reading

/-- The retained upper bound for the independently refined original crossing observation. -/
@[expose] public def crossingError (depth : Nat) : Rational := 33 * (1 / 2 : Rational) ^ depth

/-- The joint bound retains both changing original crossing and omitted original smooth arc. -/
@[expose] public def boundaryError (depth : Nat) : Rational := 34 * (1 / 2 : Rational) ^ depth

set_option genInjectivity false in
/-- A successful request retains the original samples with strictly paid angular enclosure and Euler residual. -/
public structure Paid (request : Request) (depth : Nat) where
  /-- The actual original samples at the selected bracket and clock depth. -/
  reading : Reading depth
  /-- The joint original boundary uncertainty is paid at the requested squared target. -/
  boundary_paid : boundaryError depth ^ 2 < request.targetSq
  /-- The actual normalized signed sample pays the independent constructive Euler count. -/
  euler_paid : (reading.normalized - (triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq

set_option genInjectivity false in
/-- At an externally supplied depth, report acceptance or the exact remaining angular obligation. -/
public inductive Attempt (request : Request) (depth : Nat)
  | paid (saved : Paid request depth)
  | inconclusive (reading : Reading depth) (remaining : request.targetSq ≤ boundaryError depth ^ 2)

namespace Attempt

/-- A finite attempt is unresolved when its retained boundary enclosure did not pay. -/
@[expose] public def Unresolved {request : Request} {depth : Nat} : Attempt request depth → Prop
  | .paid _ => False
  | .inconclusive _ _ => True

end Attempt

/-- The productive original crossing holds its same signed source at every further refinement. -/
public theorem crossing_tail {earlier later : Nat} (first : Reading earlier) (last : Reading later)
    (ordered : earlier ≤ later) :
    Fraction.abs (last.angles.crossing - first.angles.crossing) ≤ crossingError earlier := by
  rw [first.crossing_read, last.crossing_read]
  exact readCorner_error ordered

/-- The joint enclosure compares the independently refined original corner and enclosed smooth arc.

The original smooth tags lie between the supplied rational endpoints in
the retained earlier bracket. Their payment is added to the discrepancy of
the actual original corner observation on the two independently selected stages.
-/
public theorem boundary_tail {earlier later : Nat} (first : Reading earlier) (last : Reading later)
    (laterStage : earlier ≤ later) {start finish : Rational} {cells : List Clock}
    (startInside : (crossing.bracket earlier).interval.Contains start)
    (finishInside : (crossing.bracket earlier).interval.Contains finish)
    (chain : Clock.Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish) :
    Fraction.abs (last.angles.crossing - first.angles.crossing) +
      Fraction.abs (Clock.taggedReading cells parabolaDensity) ≤ boundaryError earlier := by
  have paid := Arithmetic.add_le_add_direct (crossing_tail first last laterStage)
    (parabolaOmission_le earlier startInside finishInside chain ordered)
  refine paid.trans ?_
  let contraction := (1 / 2 : Rational) ^ earlier
  have nonnegative : 0 ≤ contraction := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  change 33 * contraction + 2 * (contraction * (1 / 20)) ≤ 34 * contraction
  calc
    _ = (331 / 10 : Rational) * contraction := by
      have constants : (33 : Rational) + 2 * (1 / 20) = 331 / 10 := by decide +kernel
      rw [← constants]
      ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) nonnegative

/-- Use the same acquired original samples and Euler readback for every successful request. -/
private def finish (request : Request) {depth : Nat} (reading : Reading depth)
    (paid : boundaryError depth ^ 2 < request.targetSq) : Paid request depth :=
  ⟨reading, paid, by
    rw [reading.normalized_euler, topology.2]
    exact (by decide +kernel : ((1 : Rational) - 1) ^ 2 = 0).symm ▸ request.positive⟩

/-- Inspect a bounded finite depth while retaining the actual original observations in either case. -/
public def attempt (request : Request) (depth : Nat) : Attempt request depth :=
  let reading := Reading.atDepth depth
  if accepted : boundaryError depth ^ 2 < request.targetSq then
    .paid (finish request reading accepted)
  else
    .inconclusive reading (Arithmetic.le_of_not_gt_direct accepted)

/-- An excessive retained boundary enclosure produces the actual inconclusive branch. -/
public theorem attempt_unresolved {request : Request} {depth : Nat}
    (unpaid : request.targetSq ≤ boundaryError depth ^ 2) :
    (attempt request depth).Unresolved := by
  unfold attempt
  rw [dite_eq_right (fun paid => paid.2 unpaid)]
  exact True.intro

/-- The selected depth uses the original finite geometric search and the exact squared boundary radius. -/
public def requestDepth (request : Request) : Nat :=
  Geometric.firstQuarterBelow (34 ^ 2) 0 request.targetSq

/-- At the selected depth the original joint enclosure meets the requested squared target. -/
public theorem requestDepth_paid (request : Request) : boundaryError (requestDepth request) ^ 2 < request.targetSq := by
  let depth := requestDepth request
  have decay : ((1 / 2 : Rational) ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := by
    calc
      _ = (1 / 2 : Rational) ^ depth * (1 / 2 : Rational) ^ depth := by ring1
      _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ depth :=
        (Fraction.Field.mul_pow_direct _ _ depth).symm
      _ = _ := congrArg (fun value : Rational => value ^ depth) (by decide +kernel)
  unfold boundaryError
  rw [Fraction.Field.mul_pow_direct, decay, ← Geometric.quarterAllowance_eq_mul_pow]
  exact Geometric.firstQuarterBelow_accurate (34 ^ 2) (by decide +kernel) 0 request.targetSq request.positive

/-- Read the original signed Gauss–Bonnet observation for every positive squared target.

The original upper envelope supplies the physical mask, the bracketed signed
crossing and the true smooth parabolic direction. Their actual observations
and the original quarter clock pay the exact independent Euler count.
-/
public def requestReading (request : Request) : Paid request (requestDepth request) :=
  finish request (Reading.atDepth (requestDepth request)) (requestDepth_paid request)

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
