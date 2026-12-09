module
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Chain

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Rational

/-! # Whole-chain Gauss–Bonnet from admitted rational connection coefficients -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Connection Field Curvature)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {metric : Field} {parameter : Rational} {density : RationalFunction 2}
variable {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} {curvature : Curvature.Expressions connection}

/-- Compare the original rational slab bank using the supplied original uncut program. -/
private def compareRationalChainAreaOfUncut (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (area : CachedProgram)
    (areaOriginal : area =
      checked.uncut.slabs.rationalCurvaturePrograms expressions forms lower floors checked.uncutCell) := by
  let uncut := checked.uncut
  let only := checked.uncutCell
  let children := checked.slabs.rationalCurvaturePrograms expressions forms lower floors
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let horizontal := reciprocalTables pulled data 0
  let vertical := reciprocalTables pulled data 1
  let family (box : Box) : Family (box := box) horizontal vertical :=
    fun stage => PolynomialBoundary.ofPolynomials box (horizontal stage) (vertical stage)
  have boxEq : (uncut.slabs.stripAt only).box = strip.box := congrArg GraphStrip.box checked.uncut_strip
  have parentSamples (stage : Nat) : area.geometric.sample stage = (family strip.box stage).integral := by
    let value (box : Box) := (family box stage).integral
    have sampled : (uncut.slabs.rationalCurvaturePrograms expressions forms lower floors only).geometric.sample stage =
        value (uncut.slabs.stripAt only).box :=
      uncut.slabs.rationalCurvaturePrograms_sample expressions forms lower floors only stage
    have retained := congrArg (fun program : CachedProgram => program.geometric.sample stage) areaOriginal
    exact retained.trans (sampled.trans (congrArg value boxEq))
  let compared := checked.slabs.compareChainArea (family strip.box)
    (fun cell => family (checked.slabs.stripAt cell).box)
    area children parentSamples (checked.slabs.rationalCurvaturePrograms_sample expressions forms lower floors)
  have aligned := congrArg (fun program : CachedProgram =>
    NamedEquivalent compared.1.value.name program.output.name) areaOriginal
  exact (⟨compared.1, aligned ▸ compared.2⟩ :
    (fold : type_of% compared.1) × NamedEquivalent fold.value.name
      (checked.uncut.slabs.rationalCurvaturePrograms expressions forms lower floors checked.uncutCell).output.name)

/-- The original denominator floors yield the same reciprocal stages on the uncut and generated slab boxes. -/
public def compareRationalChainArea (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower) :=
  let area := checked.uncut.slabs.rationalCurvaturePrograms expressions forms lower floors checked.uncutCell
  compareRationalChainAreaOfUncut checked expressions forms lower floors area rfl

/-- Retain the exact original uncut rational area program alongside the chain assembly.

The ordered slab fold compares to this same cached program. The original
directed boundary and vertex terms are then assembled in their usual period.
-/
@[noinline] public def prepareRationalChainWithUncut (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    {sides : ∀ side : Index,
      TurnPrepared ((ofSlab checked.uncut checked.uncutCell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked.uncut checked.uncutCell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked.uncut checked.uncutCell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name) :
    {program : CachedProgram //
      program = checked.uncut.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors checked.uncutCell} ×
    (area : type_of% (compareRationalChainArea checked expressions scaled.forms lower floors)) ×
      type_of% (prepareRationalEulerTerms checked.uncut checked.uncutCell expressions factor scaled metricAdmitted
        lower floors frame scans canonical period angular full (some ⟨area.1.value, area.2⟩)) :=
  let program := checked.uncut.slabs.rationalCurvaturePrograms expressions scaled.forms lower floors checked.uncutCell
  let area := compareRationalChainAreaOfUncut checked expressions scaled.forms lower floors program rfl
  let native := prepareRationalEulerTerms checked.uncut checked.uncutCell expressions factor scaled metricAdmitted
    lower floors frame scans canonical period angular full (some ⟨area.1.value, area.2⟩)
  ⟨⟨program, rfl⟩, area, native⟩

/-- Retain the signed generated area and original uncut boundary terms with their rational denominator floors. -/
@[noinline] public def prepareRationalChain (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    {sides : ∀ side : Index,
      TurnPrepared ((ofSlab checked.uncut checked.uncutCell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked.uncut checked.uncutCell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked.uncut checked.uncutCell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name) :
    (area : type_of% (compareRationalChainArea checked expressions scaled.forms lower floors)) ×
      type_of% (prepareRationalEulerTerms checked.uncut checked.uncutCell expressions factor scaled metricAdmitted
        lower floors frame scans canonical period angular full (some ⟨area.1.value, area.2⟩)) :=
  (prepareRationalChainWithUncut checked expressions factor scaled metricAdmitted
    lower floors frame scans canonical period angular full).2

/-- Read the whole generated rational strip using its own area programs and original physical boundary.

The original positive denominator floors supply the shared reciprocal
stages. Their oriented interior contributions cancel before the generated
signed area is paired with the original unsplit boundary observations and
divided by the same prepared period.
-/
@[noinline] public def readRationalChain (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions scaled.forms) lower)
    {sides : ∀ side : Index,
      TurnPrepared ((ofSlab checked.uncut checked.uncutCell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked.uncut checked.uncutCell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked.uncut checked.uncutCell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name) (paidPeriod : Division.Prepared period.1)
    (target : Rational) (positive : 0 < target) :
    type_of% checked.coverage × type_of% checked.slabs.exterior ×
      type_of% (compareRationalChainArea checked expressions scaled.forms lower floors) ×
      type_of% (readRationalEuler checked.uncut checked.uncutCell expressions factor scaled metricAdmitted
        lower floors frame scans canonical period angular full paidPeriod target positive) :=
  let compared := compareRationalChainArea checked expressions scaled.forms lower floors
  let reading := readRationalEulerOfArea checked.uncut checked.uncutCell expressions factor scaled metricAdmitted
    lower floors frame scans canonical period angular full paidPeriod (some ⟨compared.1.value, compared.2⟩)
    target positive
  ⟨checked.coverage, checked.slabs.exterior, compared, reading⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
