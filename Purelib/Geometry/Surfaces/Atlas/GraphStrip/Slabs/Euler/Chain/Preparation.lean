module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.Rational
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Period.Bounded
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent

/-! # Uncut angular reference for a checked generated graph-strip chain -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {metric : Field} {parameter : Rational} {density : RationalFunction 2}

/-- The original geometric ray and metric floors derive the whole chain's exterior angular source.

All clearances are indexed by the true original uncut boundary directions.
The same checked region supplies the original factor and metric domain.
The canonical period builder selects finite actual scans and retains all
original angular observations for either chain Euler reader.
-/
public def uncutAngularOfClearances (checked : Prepared strip cuts depth)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    {sides : ∀ side : Index,
      TurnPrepared ((ofSlab checked.uncut checked.uncutCell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked.uncut checked.uncutCell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked.uncut checked.uncutCell) sides corners)
    (nativeClearance : ∀ side : Index, Certificate (sides side).edge.realPart (sides side).edge.imagPart
      (directionInterval (sides side).edge (Side.direction_proper (sides side))))
    (frameClearance : ∀ item : Sum Index Index,
      Certificate (frame.get item).direction.edge.realPart (frame.get item).direction.edge.imagPart
        (directionInterval (frame.get item).direction.edge (frame.get item).proper))
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared)
    (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    frame.Angular canonical period :=
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  frame.angularOfClearances (factor.restrict checked.uncut_contains) metricExpressions
    (fun point inside => metricAdmitted point (checked.uncut_contains point inside)) (whole.regularAt only) proper
    (RationalMap.Expressions.ofMap chart.forward) nativeClearance frameClearance lowerA lowerD mixedSquared
    positiveA positiveD mixedNonnegative (fun point inside => bounds point (checked.uncut_contains point inside))
    canonical heads headsOriginal period periodOriginal periodGeometric

set_option genInjectivity false in
/-- Uniform metric admissions and bounds on the original physical strip. -/
public structure MetricBounds (strip : GraphStrip) (metric : Field) (density : RationalFunction 2) where
  /-- The metric is defined and positive throughout the original region. -/
  admitted : ∀ point, strip.Contains point → metric.Admitted point
  /-- Uniform positive floor for the first metric coefficient. -/
  first : Rational
  /-- Uniform positive floor for the original density. -/
  densityFloor : Rational
  /-- Uniform ceiling for the square of the mixed metric coefficient. -/
  mixedSquared : Rational
  /-- The first metric floor is strictly positive. -/
  firstPositive : 0 < first
  /-- The density floor is strictly positive. -/
  densityPositive : 0 < densityFloor
  /-- The mixed coefficient ceiling is nonnegative. -/
  mixedNonnegative : 0 ≤ mixedSquared
  /-- All three bounds concern the same original physical point. -/
  bounds : ∀ point, strip.Contains point →
    first ≤ (metric.formAt point).matrix.a ∧ densityFloor ≤ density.eval (environment point) ∧
      (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared

attribute [local irreducible] Boundary.ofStrip Boundary.cornerCurve Boundary.image GraphStrip.forward Boundary.clock in
set_option genInjectivity false in
/-- The native sides, native corners and framed rays of the same checked original uncut strip. -/
public structure UncutFrame (checked : Prepared strip cuts depth) (metric : Field) (density : RationalFunction 2) where
  /-- The original native vector preparations on each directed side. -/
  sides : ∀ side : Index,
    TurnPrepared ((ofSlab checked.uncut checked.uncutCell).get side).differential.tangentCurve 0 1
  /-- The original native vector preparations at each original corner. -/
  corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked.uncut checked.uncutCell) side) 0 1
  /-- The same native preparation functions supply the exact frame actions. -/
  frame : Frame.Bank metric density (ofSlab checked.uncut checked.uncutCell) sides corners

/-- Construct the original uncut frame bank while retaining each original side and corner preparation. -/
public def uncutFrame (checked : Prepared strip cuts depth) (metric : Field) (density : RationalFunction 2) :
    UncutFrame checked metric density :=
  let geometry := ofSlab checked.uncut checked.uncutCell
  let sides := DependentVector.ofFn fun side : Index => (geometry.get side).direction
  let corners := DependentVector.ofFn (cornerDirection geometry)
  ⟨sides.get, corners.get, Frame.Bank.prepare metric density geometry sides.get corners.get⟩

set_option genInjectivity false in
/-- The actual angular observations and paid canonical period for one original uncut frame. -/
public structure UncutAngular {checked : Prepared strip cuts depth} (saved : UncutFrame checked metric density)
    (parameter : Rational) where
  /-- The original positive-parameter diamond source bank. -/
  canonical : Source parameter
  /-- The retained canonical whole output and geometric period. -/
  period : CoherentNamed × GeometricApproximation
  /-- The original native and framed scans and their actual full angular comparison. -/
  angular : saved.frame.Angular canonical period
  /-- The same original period's paid apartness preparation. -/
  paidPeriod : Division.Prepared period.1

set_option genInjectivity false in
/-- The original canonical source, cached observations and apart denominator used by uncut angular readers. -/
private structure CanonicalPeriod (parameter : Rational) where
  /-- The original four directed diamond sides. -/
  source : Source parameter
  /-- Their original coherent output heads. -/
  heads : VectorData CoherentNamed 4
  /-- The cache uses the output at each actual side. -/
  headOriginal : ∀ index, heads index = (source.programs index).output
  /-- The original coherent period and its geometric view. -/
  period : CoherentNamed × GeometricApproximation
  /-- The coherent period sums the original source word. -/
  periodOriginal : period.1 = RefinementProgram.outputSum source.word
  /-- The geometric view uses the same source word. -/
  periodGeometric : period.2 = RefinementProgram.geometricSum source.word
  /-- The apart denominator prepares the original coherent period. -/
  paid : Division.Prepared period.1

/-- Build the canonical period and establish apartness at one retained original state. -/
@[noinline] private def prepareCanonicalPeriod (parameter : Rational) (positive : 0 < parameter) :
    CanonicalPeriod parameter := by
  let source := Source.build parameter positive
  let observation := source.observePeriod
  let heads := observation.1
  let period := observation.2.val
  have periodOriginal := observation.2.property.2.1
  let program := source.periodProgram
  let state := (program.prepare ⟨0, 1, by decide +kernel⟩).toState
  let comparison := RefinementProgram.OutputSumComparison.ofOutputs period.1 period.1
    periodOriginal periodOriginal (NamedEquivalent.refl _)
  let paid := source.preparePeriod comparison program rfl state
  exact ⟨source, heads, observation.2.property.1, period, periodOriginal, observation.2.property.2.2, paid⟩

/-- The retained successful scans determine the original canonical angular comparison and period divisor. -/
@[noinline] public def UncutFrame.angularOfScans {checked : Prepared strip cuts depth}
    (saved : UncutFrame checked metric density) (positive : 0 < parameter)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (bounds : MetricBounds strip metric density) (scans : saved.frame.DirectionScans parameter) :
    UncutAngular saved parameter := by
  let canonical := prepareCanonicalPeriod parameter positive
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  let actual := saved.frame.angularOfDomains
    (fun point inside => bounds.admitted point (checked.uncut_contains point inside))
    (fun point inside => densityDefined point (checked.uncut_contains point inside))
    (whole.regularAt only) proper (RationalMap.Expressions.ofMap chart.forward)
    scans.1.get scans.2.1.get scans.frameAt positive bounds.first bounds.densityFloor
    bounds.mixedSquared bounds.firstPositive bounds.densityPositive bounds.mixedNonnegative
    (fun point inside => bounds.bounds point (checked.uncut_contains point inside)) canonical.source canonical.heads
    canonical.headOriginal canonical.period canonical.periodOriginal canonical.periodGeometric
  exact ⟨canonical.source, canonical.period, ⟨scans.1.get, scans.2.1.get, scans.frameAt, actual.1, actual.2⟩,
    canonical.paid⟩

set_option genInjectivity false in
/-- Positive clearances for the actual native and framed rays of the same geometry. -/
public structure DirectionClearances {checked : Prepared strip cuts depth}
    (saved : UncutFrame checked metric density) where
  /-- The whole native directions of the original four sides are strictly separated from zero. -/
  native : ∀ side : Index,
    Certificate (saved.sides side).edge.realPart (saved.sides side).edge.imagPart
      (directionInterval (saved.sides side).edge (Side.direction_proper (saved.sides side)))
  /-- Each original framed side or corner has its own positive clearance on the same directed interval. -/
  framed : ∀ item : Sum Index Index,
    Certificate (saved.frame.get item).direction.edge.realPart (saved.frame.get item).direction.edge.imagPart
      (directionInterval (saved.frame.get item).direction.edge (saved.frame.get item).proper)

/-- Recover a clearance from its accepted bounded check at the original polynomial edge. -/
private def checkedClearance {edge : PolynomialEdge} {proper : edge.start < edge.stop}
    (outcome : OrderedPreparation.RayOutcome edge proper) (accepted : outcome.accepted = true) :
    Certificate edge.realPart edge.imagPart (directionInterval edge proper) :=
  match outcome with
  | .cleared attempt positive => directionClearance attempt positive
  | .inconclusive _ => nomatch accepted

/-- Use the retained positive floors of the already checked original rays. -/
public def DirectionClearances.ofChecks {checked : Prepared strip cuts depth}
    (saved : UncutFrame checked metric density)
    (checks : saved.frame.DirectionChecks) (accepted : Frame.Bank.DirectionsAccepted checks) :
    DirectionClearances saved :=
  ⟨fun side => checkedClearance (checks.1.get side) (accepted.1 side), fun item => by
    let slot := Frame.ordinal item
    have actual := checkedClearance (checks.2.get slot) (accepted.2 slot)
    exact Frame.occurrence_ordinal item ▸ actual⟩

/-- Construct the whole-strip angular reading from certified original ray clearances. -/
@[noinline] private def angularFromClearances (checked : Prepared strip cuts depth)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricExpressions : Field.Expressions metric) (bounds : MetricBounds strip metric density)
    (saved : UncutFrame checked metric density) (clearances : DirectionClearances saved) :
    UncutAngular saved parameter :=
  let canonical := prepareCanonicalPeriod parameter factor.parameter_positive
  let angular := checked.uncutAngularOfClearances factor metricExpressions bounds.admitted saved.frame
    clearances.native clearances.framed bounds.first bounds.densityFloor bounds.mixedSquared bounds.firstPositive
    bounds.densityPositive bounds.mixedNonnegative bounds.bounds canonical.source canonical.heads canonical.headOriginal
    canonical.period canonical.periodOriginal canonical.periodGeometric
  ⟨canonical.source, canonical.period, angular, canonical.paid⟩

/-- Construct all original angular and period observations and the resulting reading from certified clearances.

The certificate bank belongs to the frame computed from the original uncut
strip. Each finite scan uses the certified positive floor of its own ray.
-/
@[noinline] public def readWithUncutClearances (checked : Prepared strip cuts depth)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricExpressions : Field.Expressions metric) (bounds : MetricBounds strip metric density)
    (clearances : DirectionClearances (checked.uncutFrame metric density))
    {Result : (saved : UncutFrame checked metric density) → UncutAngular saved parameter → Type u}
    (read : (saved : UncutFrame checked metric density) → (angular : UncutAngular saved parameter) →
      Result saved angular) :
    let saved := checked.uncutFrame metric density
    (angular : UncutAngular saved parameter) × Result saved angular :=
  let saved := checked.uncutFrame metric density
  let angular := angularFromClearances checked factor metricExpressions bounds saved clearances
  ⟨angular, read saved angular⟩

set_option genInjectivity false in
/-- A bounded reading of an already retained frame with both actual check banks. -/
public structure CheckedFrameReading {checked : Prepared strip cuts depth} (saved : UncutFrame checked metric density)
    (parameter : Rational) (rayDepth : Nat) (Result : UncutAngular saved parameter → Type u) where
  /-- The retained native and framed direction check banks at the requested ray depth. -/
  checks : {checks : saved.frame.DirectionChecks // checks = saved.frame.checkDirections rayDepth}
  /-- Either the completed angular preparation and reading or the unresolved check positions. -/
  outcome : ((angular : UncutAngular saved parameter) ×
    {_result : Result angular // Frame.Bank.DirectionsAccepted checks.val}) ⊕
    Frame.Bank.UnresolvedDirections checks.val

/-- A bounded attempt retains both exact check banks and either their completed reading or unresolved slots. -/
public abbrev CheckedReading (checked : Prepared strip cuts depth) (metric : Field) (density : RationalFunction 2)
    (parameter : Rational) (rayDepth : Nat)
    (Result : (saved : UncutFrame checked metric density) → UncutAngular saved parameter → Type u) :=
  (saved : UncutFrame checked metric density) × CheckedFrameReading saved parameter rayDepth (Result saved)

namespace CheckedReading

/-- Read a projection of a successful original attempt without reducing its dependent observation types. -/
@[noinline] public def mapReady {checked : Prepared strip cuts depth}
    {Result : (saved : UncutFrame checked metric density) → UncutAngular saved parameter → Type u}
    {rayDepth : Nat} {Output : Type v}
    (attempt : CheckedReading checked metric density parameter rayDepth Result)
    (read : (saved : UncutFrame checked metric density) → (angular : UncutAngular saved parameter) →
      Result saved angular → Output) : Option Output :=
  match attempt.2.outcome with
  | .inl ready => some (read attempt.1 ready.1 ready.2.val)
  | .inr _ => none

end CheckedReading

/-- Try both actual direction banks and pass their shared angular preparation to the requested chain reading.

The bounded result retains every native and framed check at the supplied
depth. Success uses those same checks to construct the actual scans and
canonical period once. An inconclusive result retains the exact unresolved
positions in both banks.
-/
@[noinline] public def UncutFrame.readWithAngular {checked : Prepared strip cuts depth}
    (saved : UncutFrame checked metric density) (positive : 0 < parameter)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (bounds : MetricBounds strip metric density) (rayDepth : Nat)
    {Result : UncutAngular saved parameter → Type u}
    (read : (angular : UncutAngular saved parameter) → Result angular) :
    CheckedFrameReading saved parameter rayDepth Result :=
  let checks := saved.frame.checkDirections rayDepth
  match Frame.Bank.resolveDirections checks with
  | .inr unresolved => ⟨⟨checks, rfl⟩, .inr unresolved⟩
  | .inl accepted =>
      let whole := checked.uncut
      let only := checked.uncutCell
      let chart := whole.slabs.stripAt only
      let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt)
        (List.getElem_mem only.isLt)
      let scans := saved.frame.scanDirections checks accepted.property positive
        (whole.regularAt only) proper (RationalMap.Expressions.ofMap chart.forward)
      let angular := saved.angularOfScans positive densityDefined bounds scans
      ⟨⟨checks, rfl⟩, .inl ⟨angular, read angular, accepted.property⟩⟩

/-- Try both exact coframe direction banks and pass their shared angular preparation to the requested reading. -/
@[noinline] public def readWithUncutAngular (checked : Prepared strip cuts depth)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric) (bounds : MetricBounds strip metric density) (rayDepth : Nat)
    {Result : (saved : UncutFrame checked metric density) → UncutAngular saved parameter → Type u}
    (read : (saved : UncutFrame checked metric density) → (angular : UncutAngular saved parameter) →
      Result saved angular) :
    CheckedReading checked metric density parameter rayDepth Result :=
  let saved := checked.uncutFrame metric density
  ⟨saved, saved.readWithAngular factor.parameter_positive
    (fun point inside => factor.density_defined point (bounds.admitted point inside) inside)
    bounds rayDepth (read saved)⟩

variable {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} {curvature : Curvature.Expressions connection}

/-- Read the checked polynomial strip's Euler value using its generated area fold and finite angular attempt. -/
@[noinline] public def readPolynomialChainChecked (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (lowerUnit : strip.lower.denominator = Sparse.constant 1) (upperUnit : strip.upper.denominator = Sparse.constant 1)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (bounds : MetricBounds strip metric density) (rayDepth : Nat) (target : Rational) (positive : 0 < target) :=
  checked.readWithUncutAngular factor partials bounds rayDepth fun saved views =>
    readPolynomialChain checked expressions lowerUnit upperUnit original factor scaled identities bounds.admitted
      saved.frame views.angular.scans views.canonical views.period views.angular.actual views.angular.full
      views.paidPeriod target positive

/-- Read a checked rational strip's Euler value using its original pulled-denominator and metric floors. -/
@[noinline] public def readRationalChainChecked (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    (bounds : MetricBounds strip metric density) (rayDepth : Nat) (target : Rational) (positive : 0 < target) :=
  checked.readWithUncutAngular factor partials bounds rayDepth fun saved views =>
    readRationalChain checked expressions factor scaled bounds.admitted lower floors saved.frame
      views.angular.scans views.canonical views.period views.angular.actual views.angular.full
      views.paidPeriod target positive

/-- Pay the original generated polynomial strip at every positive request from certified direction floors. -/
@[noinline] public def readPolynomialChainOfClearances (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (lowerUnit : strip.lower.denominator = Sparse.constant 1) (upperUnit : strip.upper.denominator = Sparse.constant 1)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (bounds : MetricBounds strip metric density)
    (clearances : DirectionClearances (checked.uncutFrame metric density))
    (target : Rational) (positive : 0 < target) :=
  checked.readWithUncutClearances factor partials bounds clearances fun saved views =>
    readPolynomialChain checked expressions lowerUnit upperUnit original factor scaled identities bounds.admitted
      saved.frame views.angular.scans views.canonical views.period views.angular.actual views.angular.full
      views.paidPeriod target positive

/-- Pay the rational strip at every positive request using certified ray and denominator floors. -/
@[noinline] public def readRationalChainOfClearances (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    (bounds : MetricBounds strip metric density)
    (clearances : DirectionClearances (checked.uncutFrame metric density))
    (target : Rational) (positive : 0 < target) :=
  checked.readWithUncutClearances factor partials bounds clearances fun saved views =>
    readRationalChain checked expressions factor scaled bounds.admitted lower floors saved.frame
      views.angular.scans views.canonical views.period views.angular.actual views.angular.full
      views.paidPeriod target positive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared
