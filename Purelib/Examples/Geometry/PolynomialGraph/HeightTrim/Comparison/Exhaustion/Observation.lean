module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Exhaustion.Plan
-- The area-depth preflight reuses exactly the cut tree of the original capped observation.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Truncation
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Observe the actual finite cap and its original trim reading at a selected schedule -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab.ExhaustionPlan

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric polynomialMetric_admission)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {tailTolerance : Rational} (plan : ExhaustionPlan tailTolerance)

/-- The plan's shared original cap and rational-corner clock. -/
@[expose] public def cornerClock : Quadrature := Quadrature.build plan.cornerDepth

/-- Select exactly the original capped-area mesh depth before enumerating its original cells. -/
public def areaDepth : Nat :=
  let margin := Mesh.coverMargin (plan.stage.enclosures plan.verticalDepth) plan.extra
  firstQuarterBelow Box.unit.diagonalSq 0 (margin ^ 2)

set_option genInjectivity false in
/-- The actual two independently computed readings at the plan's exact cap.

The native reading retains its original period, occurrence and area
samples. The earlier geometry reader has the original capped mask and
original edge and corner tags. Both refer to the same finite disk.
-/
public structure Observation (grid clock : Quadrature) (spatial : Nat) where
  /-- The checked sewn atlas samples on this particular original disk. -/
  native : Sewing.PeriodSamples (plan.stage.sewnDiskRegion plan.proper) (polynomialMetric height) grid clock spatial
  /-- The cached whole signed reading of those exact original atlas samples. -/
  nativeTotal : Rational
  /-- The cache consumes the original normalized Gaussian, smooth and corner samples once. -/
  nativeTotal_eq : nativeTotal = native.curvature + native.geodesic + native.corners
  /-- The separately observed original signed capped estimate. -/
  capped : Rational
  /-- The cap observation uses the original plan and the same actual period grid as the atlas. -/
  capped_eq : capped = plan.stage.cappedGaussBonnetReading grid plan.cornerClock plan.cornerClock plan.cornerClock
    plan.verticalDepth clock.depth clock.depth plan.extra

namespace Observation

variable {plan} {grid clock : Quadrature} {spatial : Nat}

/-- The actual tagged disagreement is computed directly from both complete signed finite observations. -/
@[expose] public def disagreement (saved : Observation plan grid clock spatial) : Rational :=
  Fraction.abs (saved.capped - saved.nativeTotal)

/-- The actual native error is measured against the independently counted disk Euler value one. -/
@[expose] public def eulerResidual (saved : Observation plan grid clock spatial) : Rational :=
  Fraction.abs (saved.nativeTotal - 1)

/-- The literal error target is the independent Euler count of this very original sewn layout. -/
public theorem eulerResidual_eq (saved : Observation plan grid clock spatial) :
    saved.eulerResidual = Fraction.abs (saved.nativeTotal -
      ((plan.stage.sewnDiskLayout plan.proper).triangulation.eulerCharacteristic : Rational)) := by
  rw [plan.stage.sewnDiskEuler plan.proper]
  rfl

/-- Combine the verified future endpoint allowance and the two actual finite residuals. -/
@[expose] public def allowance (saved : Observation plan grid clock spatial) : Rational :=
  capExhaustionAllowance plan.capDepth plan.verticalDepth plan.cornerDepth plan.extra +
    (saved.disagreement + saved.eulerResidual)

/-- The analytic area, side and corner allowances also bound the measured disagreement of the same observations. -/
public theorem disagreement_le_readback (saved : Observation plan grid clock spatial) :
    saved.disagreement ≤ plan.stage.cappedPeriodReadbackAllowance plan.proper grid clock
      plan.cornerClock plan.cornerClock plan.cornerClock plan.verticalDepth spatial plan.extra := by
  unfold disagreement
  rw [saved.capped_eq, saved.nativeTotal_eq]
  exact plan.stage.cappedGaussBonnetReading_sub_periodSamples_le plan.proper saved.native
    plan.cornerClock plan.cornerClock plan.cornerClock plan.verticalDepth clock.depth plan.extra

/-- Pay every later bracket sample of the original oriented trim at the same retained finite schedules.

The retained signed area observation, top and smooth clocks, shared
period and corner clock are the original finite ones. This enclosure
quantifies over every later original bracket marker and every choice
of finite endpoint extension depth.
-/
public theorem later_trim_le (saved : Observation plan grid clock spatial)
    {later : Nat} (next : Slab unit later) (nested : plan.capDepth ≤ later) (endpointDepth : Nat) :
    Fraction.abs (plan.stage.gaussBonnetReading next nested grid plan.cornerClock plan.verticalDepth
      clock.depth endpointDepth plan.extra - 1) ≤ saved.allowance := by
  let stage := plan.stage
  let corner := plan.cornerClock
  let target := stage.gaussBonnetReading next nested grid corner plan.verticalDepth clock.depth
    endpointDepth plan.extra
  let capped := stage.cappedGaussBonnetReading grid corner corner corner plan.verticalDepth
    clock.depth endpointDepth plan.extra
  have same : capped = saved.capped := by
    rw [saved.capped_eq]
    unfold capped
    rw [stage.cappedGaussBonnetReading_eq_terms, stage.cappedGaussBonnetReading_eq_terms]
  have tail := stage.cappedGaussBonnetReading_sub_later_le next nested grid corner plan.verticalDepth
    clock.depth endpointDepth plan.extra_positive
  change Fraction.abs (capped - target) ≤ _ at tail
  rw [same] at tail
  rw [show corner.depth = plan.cornerDepth from Quadrature.build_depth plan.cornerDepth] at tail
  have finite := (abs_add_le_direct (saved.capped - saved.nativeTotal) (saved.nativeTotal - 1)).trans
    (Arithmetic.add_le_add_direct (le_rfl : saved.disagreement ≤ saved.disagreement)
      (le_rfl : saved.eulerResidual ≤ saved.eulerResidual))
  change Fraction.abs (target - 1) ≤ _
  rw [show target - 1 =
    (target - saved.capped) + ((saved.capped - saved.nativeTotal) + (saved.nativeTotal - 1)) by ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct ((abs_sub_comm_direct target saved.capped).trans_le tail) finite)

/-- The finite observed allowance either pays the request or retains the actual exceeded bound. -/
public inductive Payment (saved : Observation plan grid clock spatial) (tolerance : Rational) where
  /-- The original observed allowance pays the supplied request. -/
  | paid (within : saved.allowance ≤ tolerance)
  /-- The actual measured allowance exceeds the current finite request. -/
  | unresolved (exceeds : tolerance < saved.allowance)

/-- Classify the already retained original numerical observations without recomputing the samples. -/
public def pay (saved : Observation plan grid clock spatial) (tolerance : Rational) : saved.Payment tolerance :=
  if within : saved.allowance ≤ tolerance then .paid within else .unresolved (Arithmetic.lt_of_not_ge_direct within)

end Observation

/-- Observe one exact finite schedule using the native winding's retained original occurrence jets.

The preflight depth determines the exact old midpoint cut tree. Both the
old and atlas estimates consume the actual unchanged tagged samples
from their respective meshes.
-/
public def observe (native : Sewing.NativeWinding (plan.stage.sewnDiskRegion plan.proper))
    (grid clock : Quadrature) (spatial selectedAreaDepth : Nat) (original : selectedAreaDepth = plan.areaDepth) :
    Observation plan grid clock spatial := by
  let stage := plan.stage
  let sources := Sewing.PeriodSources.ofEdgeJets native.occurrences (polynomialMetric height)
    (fun bank => polynomialMetric_admission height (stage.diskStrip bank).Contains)
  let nativeSamples := (Sewing.PeriodSamples.observeFrom (stage.sewnDiskRegion plan.proper)
    sources grid clock spatial).val
  let total := nativeSamples.curvature + nativeSamples.geodesic + nativeSamples.corners
  let corner := plan.cornerClock
  let area := (((Mesh.uniform Box.unit selectedAreaDepth).observe (maskedCurvature grid)).mask
    (fun point => point.re ≤ stage.lower.interval.lower)).total
  let smooth := readHorizontal grid 1 0 stage.bottomSpan clock.depth + stage.readArc grid clock.depth +
    readHorizontal grid (-1) 1 topSpan clock.depth
  let turns := rationalCorners grid corner + stage.capCorners grid corner corner
  refine ⟨nativeSamples, total, rfl, area + smooth + turns, ?_⟩
  have used : area = stage.truncationAreaReading grid plan.verticalDepth plan.extra := by
    unfold area truncationAreaReading truncationAreaObservation maskedAreaObservation
    rw [original]
    rfl
  rw [stage.cappedGaussBonnetReading_eq_terms, used]

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab.ExhaustionPlan
