module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Rational
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Euler.Metric
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Data.Vector.Dependent

/-! # Gauss–Bonnet from the original rational scaled connection on a graph slab -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field Curvature)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)

variable {strip : GraphStrip} {cuts : List Rational} {metric : Field} {parameter : Rational}
variable {density : RationalFunction 2} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} {curvature : Curvature.Expressions connection}

/-- A restriction of the original map admits the same physical-side form using the retained parent expressions. -/
private theorem rationalSide_admitted {child : GraphStrip} {side : Index} (saved : Side child side)
    (regular : child.Regular) {map : RationalMap} (same : map = child.forward)
    (expressions : RationalMap.Expressions map)
    (forms : VectorData (RationalFunction 2) 2)
    (defined : ∀ point, child.Contains point → ∀ coordinate, (forms.get coordinate).Defined (environment point))
    (program : RefinementProgram)
    (admitted : program.Admits (Box.sideCoefficient child.box
      (RationalMap.pullbackForm expressions (RationalMap.composeForm map forms)) side)) :
    program.Admits (RationalForm.coefficient forms saved.curve saved.differential) := by
  cases same
  exact saved.admits regular expressions forms (RationalMap.composeForm child.forward forms)
    (RationalMap.pullbackForm expressions (RationalMap.composeForm child.forward forms))
    (RationalMap.composeForm_original _ _) rfl defined program admitted

/-- Assemble the retained signed rational area, original intrinsic side and corner terms, and canonical period.

The prepared rational Stokes sources consume the two original denominator
floors. Their exact directed connection observations and the retained
angular source establish the same signed relation against the period.
-/
@[noinline] public def prepareRationalEulerTerms {depth : Nat} (checked : Prepared strip cuts depth)
    (cell : checked.slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    {sides : ∀ side : Index, TurnPrepared ((ofSlab checked cell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked cell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked cell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.2.2.1.1.name period.1.name)
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name
      (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell).output.name))
    :
    (stokes : (programs : VectorData RefinementProgram 4) × Family.SourceComparison
      (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell) programs) ×
    (observed : DependentVector fun side => (stokes.1.get side).Observation) ×
    EulerTerms angular.2.1 observed.get
      (fun side => Geodesic.curveExpression factor.factorization connection
        ((ofSlab checked cell).get side).differential (sides side).differential 0 1)
        (selectedArea (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell).output
          alternative) period.1 := by
  let child := checked.slabs.stripAt cell
  let regular := checked.regularAt cell
  let proper := checked.slabs.interval_proper (checked.slabs.intervals[cell.val]'cell.isLt)
    (List.getElem_mem cell.isLt)
  let childFactor := factor.restrict (fun point inside => checked.slabs.contains_parent cell inside)
  let childAdmitted (point : Point Rational) (inside : child.Contains point) :=
    metricAdmitted point (checked.slabs.contains_parent cell inside)
  have domains (point : Point Rational) (inside : strip.Contains point) :
      density.Defined (environment point) := factor.density_defined point (metricAdmitted point inside) inside
  have formDomains (point : Point Rational) (inside : strip.Contains point) :
      ∀ coordinate, (scaled.forms.get coordinate).Defined (environment point) :=
    scaled.forms_defined point (metricAdmitted point inside) (domains point inside)
  let stokes := checked.slabs.rationalCurvatureSources checked.regular expressions scaled scaled.forms
    (fun _ => rfl) formDomains metricAdmitted domains lower floors cell
  let native := ofSlab checked cell
  have admits (side : Index) : (stokes.1.get side).Admits
      (RationalForm.coefficient scaled.forms (native.get side).curve (native.get side).differential) :=
    rationalSide_admitted (native.get side) regular (checked.slabs.forwardAt cell).symm expressions scaled.forms
      (fun point inside => formDomains point (checked.slabs.contains_parent cell inside)) (stokes.1.get side)
      (checked.slabs.rationalCurvatureSources_admits checked.regular expressions scaled scaled.forms
        (fun _ => rfl) formDomains metricAdmitted domains lower floors cell side)
  let observed := DependentVector.ofFn fun side : Index => RefinementProgram.Observation.prepare (stokes.1.get side)
  let signed : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.2.area.name) :=
    alternative.map fun selected => ⟨selected.1, stokes.2.area_eq.symm ▸ selected.2⟩
  let terms := frame.prepareMetricEulerTerms childFactor childAdmitted scaled regular proper
    (RationalMap.Expressions.ofMap child.forward) scans canonical period angular full stokes.2 observed.get
    admits signed
  have selected : selectedArea stokes.2.area signed = selectedArea
      (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell).output alternative := by
    cases alternative with
    | none => exact stokes.2.area_eq
    | some => rfl
  exact ⟨stokes, observed, selected ▸ terms⟩

/-- Derive the paid Euler reading on an original slab with a certified rational scaled connection.

The retained physical connection expressions index the same two positive
pullback denominator floors. Their native area and four signed source
programs are returned with their original observations. The same framed
angular source and prepared canonical period pay the result. An equivalent
supplied area head can be used directly by this same normalized reading.
-/
@[noinline] public def readRationalEulerOfArea {depth : Nat} (checked : Prepared strip cuts depth)
    (cell : checked.slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    {sides : ∀ side : Index, TurnPrepared ((ofSlab checked cell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked cell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked cell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.2.2.1.1.name period.1.name) (paidPeriod : Division.Prepared period.1)
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name
      (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell).output.name))
    (target : Rational) (positive : 0 < target) :
    (stokes : (programs : VectorData RefinementProgram 4) × Family.SourceComparison
      (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell) programs) ×
    (observed : DependentVector fun side => (stokes.1.get side).Observation) ×
    EulerSources angular.2.1 observed.get
      (fun side => Geodesic.curveExpression factor.factorization connection
        ((ofSlab checked cell).get side).differential (sides side).differential 0 1) period.1 target :=
  let prepared := prepareRationalEulerTerms checked cell expressions factor scaled metricAdmitted lower floors frame
    scans canonical period angular full alternative
  ⟨prepared.1, prepared.2.1, prepared.2.2.request paidPeriod target positive⟩

/-- Normalize the original rational slab area and the metric's original directed boundary bank. -/
@[noinline] public def readRationalEuler {depth : Nat} (checked : Prepared strip cuts depth)
    (cell : checked.slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    {sides : ∀ side : Index, TurnPrepared ((ofSlab checked cell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked cell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked cell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.2.2.1.1.name period.1.name) (paidPeriod : Division.Prepared period.1)
    (target : Rational) (positive : 0 < target) :
    (stokes : (programs : VectorData RefinementProgram 4) × Family.SourceComparison
      (checked.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors cell) programs) ×
    (observed : DependentVector fun side => (stokes.1.get side).Observation) ×
    EulerSources angular.2.1 observed.get
      (fun side => Geodesic.curveExpression factor.factorization connection
        ((ofSlab checked cell).get side).differential (sides side).differential 0 1) period.1 target :=
  readRationalEulerOfArea checked cell expressions factor scaled metricAdmitted lower floors frame
    scans canonical period angular full paidPeriod none target positive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
