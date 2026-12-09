module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Euler
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Jet
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Tactic.Ring

/-! # Gauss–Bonnet from the original regular-strip metric and angular sources -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field Curvature)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {metric : Field} {parameter : Rational} {density : RationalFunction 2}
variable {geometry : Boundary.Bank strip}
variable {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
variable {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}
variable {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
variable {curvature : Curvature.Expressions connection}

/-- Read the original moving-frame angular coefficient at a directed side occurrence. -/
private abbrev sideAngular (saved : Bank metric density geometry sides corners) (side : Index) :=
  (saved.get (.inl side)).direction.turningCoefficient parameter

/-- Derive the actual intrinsic coefficient as the framed angular and original scaled connection coefficients. -/
public theorem side_coefficient (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (scaled : Scaled curvature factor.factorization)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (side : Index) (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
    Geodesic.curveExpression factor.factorization connection (geometry.get side).differential
      (sides side).differential 0 1 unit =
      (saved.get (.inl side)).direction.turningCoefficient parameter unit +
        RationalForm.coefficient scaled.forms (geometry.get side).curve (geometry.get side).differential unit := by
  let native := geometry.get side
  let image := (saved.get (.inl side)).direction
  let time := (0 : Rational) + (1 - 0) * unit
  let point := (Boundary.image strip side).eval ⟨unit, 0⟩
  have inside : strip.Contains point := Side.image_mem regular unit lower upper
  let admitted := metricAdmitted point inside
  let data := Field.Differential.ofPoint partials point admitted
  let atPoint := Connection.ofDifferential data
  let differential := Connection.Differential.ofConnection connection data rfl atPoint
  let parameterMap := factor.parameterMap data inside
  let frame := factor.frame data inside
  have densityOriginal := factor.parameterMap_factor data inside
  have jets := saved.side_jet factor regular side unit lower upper admitted data atPoint parameterMap frame
    densityOriginal
  have unit_eq : time = unit := by dsimp only [time]; ring1
  have baseDefined : native.curve.denominatorAt time ≠ 0 :=
    unit_eq.symm ▸ native.defined regular unit lower upper
  have imageDefined : (saved.get (.inl side)).action.horizontal.curve.denominatorAt time ≠ 0 :=
    unit_eq.symm ▸ saved.defined factor partials metricAdmitted regular proper expressions (.inl side) unit lower upper
  have nonzero : native.differential.tangent time ≠ 0 :=
    unit_eq.symm ▸ native.tangent_ne_zero regular proper expressions unit lower upper
  have coefficient := Geodesic.curve_frame_coefficient factor.factorization native.differential
    (sides side).differential image unit time rfl point (Frame.sidePoint native regular unit lower upper)
    differential scaled frame densityOriginal baseDefined imageDefined nonzero jets.1 jets.2
  have width : (⟨1 - 0, 0⟩ : Canonical) = 1 := by decide +kernel
  have reparameterized : RationalForm.coefficient scaled.forms native.curve native.differential time * ⟨1 - 0, 0⟩ =
      RationalForm.coefficient scaled.forms native.curve native.differential unit := by
    rw [unit_eq, width, Purelib.Data.Gaussian.Basic.mul_one]
  unfold Geodesic.curveExpression
  dsimp only
  rw [Frame.sidePoint native regular unit lower upper]
  exact coefficient.trans (congrArg (fun part => image.turningCoefficient parameter unit + part) reparameterized)

/-- The genuine indexed frame word supplies the admitted side angular program at its matching original side. -/
private theorem angular_admitted (saved : Bank metric density geometry sides corners)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (saved.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (side : Index) :
    (angular.programs (angularSide side)).Admits (sideAngular (parameter := parameter) saved side) := by
  have observed := (angular.input.segments (angularSide side)).readback.admitted
  change (angular.programs (angularSide side)).Admits
    ((saved.get (Frame.occurrence (Frame.ordinal (.inl side)))).direction.turningCoefficient parameter) at observed
  rw [Frame.occurrence_ordinal] at observed
  exact observed

/-- Assemble the unchanged metric boundary sources with their retained original signed area and period.

The framed side jets admit the intrinsic programs. The individual terms
remain accessible for a physical request without re-running the angular
or Stokes preparations.
-/
@[noinline] public def prepareMetricEulerTerms (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (scaled : Scaled curvature factor.factorization)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (saved.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name)
    {area : CachedProgram} {connections : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area connections)
    (observed : ∀ side, (connections.get side).Observation)
    (admitted : ∀ side, (connections.get side).Admits (RationalForm.coefficient scaled.forms
      (geometry.get side).curve (geometry.get side).differential))
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.area.name))
    : EulerTerms angular.observations observed
      (fun side => Geodesic.curveExpression factor.factorization connection (geometry.get side).differential
        (sides side).differential 0 1) (selectedArea stokes.area alternative) period.1 :=
  prepareEulerTerms stokes angular.programs angular.observations observed angular.whole period.1 full
    (angular_admitted saved scans canonical period angular) admitted
    (saved.side_coefficient factor metricAdmitted scaled regular proper expressions) alternative

/-- The actual regular-strip metric gives the paid Euler reading from its original angular and Stokes sources.

The original frame preparation supplies the certified angular coefficient
at every side. The original side connection admissions and the metric's
retained first jets give the intrinsic coefficient and its own program.
The area and corner contributions remain distinct before normalization.
A supplied comparison permits an equivalent refined signed-area head in
that same original boundary computation.
-/
@[noinline] public def readMetricEulerOfArea (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (scaled : Scaled curvature factor.factorization)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (saved.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name)
    (prepared : Division.Prepared period.1)
    {area : CachedProgram} {connections : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area connections)
    (observed : ∀ side, (connections.get side).Observation)
    (admitted : ∀ side, (connections.get side).Admits (RationalForm.coefficient scaled.forms
      (geometry.get side).curve (geometry.get side).differential))
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.area.name))
    (target : Rational) (positive : 0 < target) :
    EulerSources angular.observations observed
      (fun side => Geodesic.curveExpression factor.factorization connection (geometry.get side).differential
        (sides side).differential 0 1) period.1 target :=
  let terms := prepareMetricEulerTerms saved factor metricAdmitted scaled regular proper expressions scans
    canonical period angular full stokes observed admitted alternative
  terms.request prepared target positive

/-- Normalize the original metric's signed area and its intrinsic side and corner observations. -/
@[noinline] public def readMetricEuler (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (scaled : Scaled curvature factor.factorization)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (saved.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name)
    (prepared : Division.Prepared period.1)
    {area : CachedProgram} {connections : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area connections)
    (observed : ∀ side, (connections.get side).Observation)
    (admitted : ∀ side, (connections.get side).Admits (RationalForm.coefficient scaled.forms
      (geometry.get side).curve (geometry.get side).differential))
    (target : Rational) (positive : 0 < target) :
    EulerSources angular.observations observed
      (fun side => Geodesic.curveExpression factor.factorization connection (geometry.get side).differential
        (sides side).differential 0 1) period.1 target :=
  readMetricEulerOfArea saved factor metricAdmitted scaled regular proper expressions scans canonical period angular
    full prepared stokes observed admitted none target positive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank
