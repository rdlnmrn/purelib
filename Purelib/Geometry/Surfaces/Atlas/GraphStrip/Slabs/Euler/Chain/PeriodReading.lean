module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodSources
public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Approximation.Rational.Request.Square
import Purelib.Tactic.Ring

/-! # Retained signed readings in the shared rational full-turn units -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Approximation.Gaussian
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (Index)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Integration.Partition renaming Interval → SideCell

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}

/-- Pay the normalized Euler residual from the original Green and winding readings. -/
public abbrev paidPeriodEuler := Plane.Metric.Turning.Period.Budget.paidPeriodEuler

set_option genInjectivity false in
/-- The original curvature, boundary, and corner samples before Euclidean period normalization.

The chart reading keeps its actual area observation. Each signed boundary
sum uses the same four original sides or corners in the original cyclic
order. All use the same retained metric and auxiliary period grid.
-/
public structure PeriodEulerSamples (saved : PeriodEulerSources checked metric grid) where
  /-- The actual chart mesh. -/
  mesh : Mesh strip.box
  /-- The original signed Gaussian samples with the chart's Jacobian weight. -/
  curvature : Mesh.Observation mesh saved.nativeCurvature
  /-- The actual left tags of the original side and corner parameter. -/
  clock : List SideCell
  /-- The signed observations of the original smooth metric angles. -/
  angular : Rational
  /-- The exact angular samples at the original clock tags. -/
  angular_eq : angular = (List.ofFn fun side : Index => saved.angularReading side clock).sum
  /-- The connection contribution on the same directed sides. -/
  connection : Rational
  /-- The exact connection samples at the original clock tags. -/
  connection_eq : connection = (List.ofFn fun side : Index => saved.connectionReading side clock).sum
  /-- The signed fixed-metric turning at the original corners. -/
  corner : Rational
  /-- The exact corner samples at the original clock tags. -/
  corner_eq : corner = (List.ofFn fun side : Index => saved.cornerReading side clock).sum

namespace PeriodEulerSamples

variable {saved : PeriodEulerSources checked metric grid}

/-- Retain the original chart observation and evaluate all original boundary terms on one shared clock grid. -/
@[noinline] public def observe (saved : PeriodEulerSources checked metric grid) {mesh : Mesh strip.box}
    (area : Mesh.Observation mesh saved.nativeCurvature) (clock : List SideCell) : PeriodEulerSamples saved :=
  ⟨mesh, area, clock,
    (List.ofFn fun side : Index => saved.angularReading side clock).sum, rfl,
    (List.ofFn fun side : Index => saved.connectionReading side clock).sum, rfl,
    (List.ofFn fun side : Index => saved.cornerReading side clock).sum, rfl⟩

/-- The signed readings keep the same native area mesh supplied by the caller. -/
public theorem observe_mesh {mesh : Mesh strip.box} (area : Mesh.Observation mesh saved.nativeCurvature)
    (clock : List SideCell) : (observe saved area clock).mesh = mesh := (rfl)

/-- The signed readings consume the supplied area total. -/
public theorem observe_area {mesh : Mesh strip.box} (area : Mesh.Observation mesh saved.nativeCurvature)
    (clock : List SideCell) : (observe saved area clock).curvature.total = area.total := (rfl)

/-- The signed readings keep the same side and corner tags supplied by the caller. -/
public theorem observe_clock {mesh : Mesh strip.box} (area : Mesh.Observation mesh saved.nativeCurvature)
    (clock : List SideCell) : (observe saved area clock).clock = clock := (rfl)

/-- The sum of the two retained smooth observations is the original geodesic reading. -/
public theorem geodesic_eq (samples : PeriodEulerSamples saved) :
    samples.angular + samples.connection = (List.ofFn fun side : Index =>
      saved.geodesicReading side samples.clock).sum := by
  rw [samples.angular_eq, samples.connection_eq]
  exact (saved.sum_geodesic_eq samples.clock).symm

/-- Read the original sampled curvature in full-turn units. -/
@[expose] public def curvatureTurns (samples : PeriodEulerSamples saved) : Rational :=
  samples.curvature.total / saved.fullTurnDenominator

/-- Read the original sampled smooth boundary contribution in full-turn units. -/
@[expose] public def geodesicTurns (samples : PeriodEulerSamples saved) : Rational :=
  (samples.angular + samples.connection) / saved.fullTurnDenominator

/-- Read the original sampled corner contribution in full-turn units. -/
@[expose] public def cornerTurns (samples : PeriodEulerSamples saved) : Rational :=
  samples.corner / saved.fullTurnDenominator

/-- The selected samples pay the request against the exact Euler count retained with the original strip. -/
public theorem paid (samples : PeriodEulerSamples saved) (request : Observation.Request)
    (green : Fraction.abs (samples.curvature.total + samples.connection) ≤ Square.pairTarget 4 1 request.targetSq)
    (winding : Fraction.abs (samples.angular + samples.corner -
      (checked.slabs.triangulation.eulerCharacteristic : Rational) * grid.fullTurnDenominator) ≤
      Square.pairTarget 4 1 request.targetSq) :
    (samples.curvatureTurns + samples.geodesicTurns + samples.cornerTurns -
      (checked.slabs.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq := by
  have paid := paidPeriodEuler samples.curvature.total (samples.angular + samples.connection)
    samples.corner samples.angular samples.connection grid.fullTurnDenominator
    (checked.slabs.triangulation.eulerCharacteristic : Rational) 4 request.targetSq (by decide +kernel)
    grid.four_le_fullTurnDenominator request.positive rfl green winding
  have sum_eq : samples.curvatureTurns + samples.geodesicTurns + samples.cornerTurns =
      (samples.curvature.total + (samples.angular + samples.connection) + samples.corner) /
        grid.fullTurnDenominator := by
    dsimp only [curvatureTurns, geodesicTurns, cornerTurns]
    simp only [saved.fullTurnDenominator_eq, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rwa [sum_eq]

end PeriodEulerSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
