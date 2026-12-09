module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Observation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Euler.Metric
import Purelib.Geometry.Plane.PolynomialForm.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Data.Vector.Basic

/-! # Gauss–Bonnet on an original slab with a polynomial scaled connection -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Connection Field Curvature)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)

variable {strip : GraphStrip} {cuts : List Rational} {metric : Field} {parameter : Rational}
variable {density : RationalFunction 2} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} {curvature : Curvature.Expressions connection}

/-- The exact polynomial pullback read at each original direction using the existing selected coordinate table. -/
private theorem pullback_original (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) (direction : Fin 2) :
    let coefficients := PolynomialForm.Pullback.coefficients expressions original
    (vectorOfFn fun index : Fin 2 => RationalFunction.ofPolynomial
      (if index.val = 0 then coefficients 0 else coefficients 1)).get direction =
      RationalFunction.ofPolynomial (coefficients direction) := by
  dsimp only
  rw [vectorOfFn_apply]
  have both : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases both direction with rfl | rfl <;> rfl

/-- Assemble the original polynomial slab boundary terms for an independent physical request.

The exact four source connection observations and the retained frame
derive their original intrinsic terms. The separate signed area is the
selected original head, and the period comparison is derived from these
same samples and angular admissions.
-/
@[noinline] public def preparePolynomialEulerTerms {depth : Nat} (checked : Prepared strip cuts depth)
    (cell : checked.slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (unit : strip.forward.UnitDenominators)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density (checked.slabs.stripAt cell).Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (metricAdmitted : ∀ point, (checked.slabs.stripAt cell).Contains point → metric.Admitted point)
    {sides : ∀ side : Index, TurnPrepared ((ofSlab checked cell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked cell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked cell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name)
    (alternative : Option ((head : CoherentNamed) ×
      NamedEquivalent head.name (checked.slabs.curvaturePrograms expressions original cell).output.name)) :
    (stokes : type_of% (checked.slabs.curvatureSources expressions original cell)) ×
      (observed : DependentVector fun side : Index => (stokes.1.get side).Observation) ×
      EulerTerms angular.observations observed.get (fun side =>
        Connection.Geodesic.curveExpression factor.factorization connection
          ((ofSlab checked cell).get side).differential (sides side).differential 0 1)
        (selectedArea (checked.slabs.curvaturePrograms expressions original cell).output alternative) period.1 := by
  let slab := checked.slabs.stripAt cell
  let regular := checked.regularAt cell
  let proper := checked.slabs.interval_proper (checked.slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  let coefficients := PolynomialForm.Pullback.coefficients expressions original
  let pulled := vectorOfFn fun index : Fin 2 =>
    RationalFunction.ofPolynomial (if index.val = 0 then coefficients 0 else coefficients 1)
  let stokes := checked.slabs.curvatureSources expressions original cell
  let saved := ofSlab checked cell
  have admits (side : Index) :
      (stokes.1.get side).Admits (RationalForm.coefficient scaled.forms (saved.get side).curve
        (saved.get side).differential) :=
    (saved.get side).admitsPolynomial regular (checked.slabs.forwardAt cell).symm unit expressions original scaled.forms
      pulled identities (pullback_original expressions original)
      (fun point inside => scaled.forms_defined point (metricAdmitted point inside)
        (factor.density_defined point (metricAdmitted point inside) inside))
      (stokes.1.get side) (checked.slabs.curvatureSources_admits expressions original cell side)
  let observed := DependentVector.ofFn fun side : Index => RefinementProgram.Observation.prepare (stokes.1.get side)
  let signed : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.2.area.name) :=
    alternative.map fun selected =>
      ⟨selected.1, stokes.2.area_eq.symm ▸ selected.2⟩
  let terms := frame.prepareMetricEulerTerms factor metricAdmitted scaled regular proper
    (RationalMap.Expressions.ofMap slab.forward) scans canonical period angular full stokes.2 observed.get
    admits signed
  have selected : selectedArea stokes.2.area signed =
      selectedArea (checked.slabs.curvaturePrograms expressions original cell).output alternative := by
    cases alternative with
    | none => exact stokes.2.area_eq
    | some => rfl
  exact ⟨stokes, observed, selected ▸ terms⟩

/-- Derive the intrinsic and paid Euler readings from the original polynomial slab sources.

The input frame and angular cache concern exactly the selected original slab.
The same source-box area program supplies positive curvature with the
opposite sign, and its same four directed Stokes programs are admitted on
the original physical side curves. The caller's original prepared period
and tolerance are consumed unchanged. A supplied equivalent signed area
head is used directly by the original normalization.
-/
@[noinline] public def readPolynomialEulerOfArea {depth : Nat} (checked : Prepared strip cuts depth)
    (cell : checked.slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (unit : strip.forward.UnitDenominators)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density (checked.slabs.stripAt cell).Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (metricAdmitted : ∀ point, (checked.slabs.stripAt cell).Contains point → metric.Admitted point)
    {sides : ∀ side : Index, TurnPrepared ((ofSlab checked cell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked cell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked cell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name) (paidPeriod : Division.Prepared period.1)
    (alternative : Option ((head : CoherentNamed) ×
      NamedEquivalent head.name (checked.slabs.curvaturePrograms expressions original cell).output.name))
    (target : Rational) (positive : 0 < target) := by
  let slab := checked.slabs.stripAt cell
  let regular := checked.regularAt cell
  let proper := checked.slabs.interval_proper (checked.slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  let coefficients := PolynomialForm.Pullback.coefficients expressions original
  let pulled := vectorOfFn fun index : Fin 2 =>
    RationalFunction.ofPolynomial (if index.val = 0 then coefficients 0 else coefficients 1)
  let stokes := checked.slabs.curvatureSources expressions original cell
  let saved := ofSlab checked cell
  have admits (side : Index) :
      (stokes.1.get side).Admits (RationalForm.coefficient scaled.forms (saved.get side).curve
        (saved.get side).differential) :=
    (saved.get side).admitsPolynomial regular (checked.slabs.forwardAt cell).symm unit expressions original scaled.forms
      pulled identities (pullback_original expressions original)
      (fun point inside => scaled.forms_defined point (metricAdmitted point inside)
        (factor.density_defined point (metricAdmitted point inside) inside))
      (stokes.1.get side) (checked.slabs.curvatureSources_admits expressions original cell side)
  let observed := DependentVector.ofFn fun side : Index => RefinementProgram.Observation.prepare (stokes.1.get side)
  let signed : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.2.area.name) :=
    alternative.map fun selected =>
      ⟨selected.1, stokes.2.area_eq.symm ▸ selected.2⟩
  let reading := frame.readMetricEulerOfArea factor metricAdmitted scaled regular proper
    (RationalMap.Expressions.ofMap slab.forward) scans canonical period angular full paidPeriod stokes.2 observed.get
    admits signed target positive
  exact (stokes, observed, reading)

/-- The original slab program gives the curvature head of its paid intrinsic boundary reading. -/
@[noinline] public def readPolynomialEuler {depth : Nat} (checked : Prepared strip cuts depth)
    (cell : checked.slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (unit : strip.forward.UnitDenominators)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density (checked.slabs.stripAt cell).Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (metricAdmitted : ∀ point, (checked.slabs.stripAt cell).Contains point → metric.Admitted point)
    {sides : ∀ side : Index, TurnPrepared ((ofSlab checked cell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked cell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked cell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name) (paidPeriod : Division.Prepared period.1)
    (target : Rational) (positive : 0 < target) :=
  readPolynomialEulerOfArea checked cell expressions unit original factor scaled identities metricAdmitted
    frame scans canonical period angular full paidPeriod none target positive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
