module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Boundary
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Chain
import Purelib.Geometry.Rational.Box.Polynomial.Green

/-! # Whole-region Gauss–Bonnet on a generated chain of rational graph slabs -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Equivalence.Observation (PaidPair)
open Purelib.Data.Gaussian.Basic (Canonical)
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
open Purelib.Integration.Partition (Interval)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {metric : Field} {parameter : Rational} {density : RationalFunction 2}
variable {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} {curvature : Curvature.Expressions connection}

/-- Compare the original polynomial slab bank using the supplied original uncut program. -/
private def comparePolynomialChainAreaOfUncut (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) (original : VectorData (Sparse Rational 2) 2)
    (area : CachedProgram)
    (areaOriginal : area = checked.uncut.slabs.curvaturePrograms expressions original checked.uncutCell) := by
  let uncut := checked.uncut
  let only := checked.uncutCell
  let children := checked.slabs.curvaturePrograms expressions original
  let coeff := PolynomialForm.Pullback.coefficients expressions original
  let parent : Family (box := strip.box) (fun _ => coeff 0) (fun _ => coeff 1) :=
    fun _ => PolynomialBoundary.ofPolynomials strip.box (coeff 0) (coeff 1)
  let value (box : Box) := (PolynomialBoundary.ofPolynomials box (coeff 0) (coeff 1)).integral
  have boxEq : (uncut.slabs.stripAt only).box = strip.box := congrArg GraphStrip.box checked.uncut_strip
  have parentSamples (stage : Nat) : area.geometric.sample stage = (parent stage).integral := by
    have sampled : (uncut.slabs.curvaturePrograms expressions original only).geometric.sample stage =
        value (uncut.slabs.stripAt only).box :=
      uncut.slabs.curvaturePrograms_sample expressions original only stage
    have retained := congrArg (fun program : CachedProgram => program.geometric.sample stage) areaOriginal
    exact retained.trans (sampled.trans (congrArg value boxEq))
  let compared := checked.slabs.compareChainArea parent (checked.slabs.curvatureFamilies expressions original)
    area children parentSamples (checked.slabs.curvaturePrograms_sample expressions original)
  have aligned := congrArg (fun program : CachedProgram =>
    NamedEquivalent compared.1.value.name program.output.name) areaOriginal
  exact (⟨compared.1, aligned ▸ compared.2⟩ :
    (fold : type_of% compared.1) × NamedEquivalent fold.value.name
      (checked.uncut.slabs.curvaturePrograms expressions original checked.uncutCell).output.name)

/-- Read the original signed polynomial area from all of its generated slabs. -/
public def comparePolynomialChainArea (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) (original : VectorData (Sparse Rational 2) 2) :=
  let area := checked.uncut.slabs.curvaturePrograms expressions original checked.uncutCell
  comparePolynomialChainAreaOfUncut checked expressions original area rfl

/-- Retain the exact original uncut polynomial area program alongside the chain assembly.

The ordered slab fold compares to this same cached program. The original
directed boundary and vertex terms are then assembled in their usual period.
-/
@[noinline] public def preparePolynomialChainWithUncut (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (lowerUnit : strip.lower.denominator = Sparse.constant 1) (upperUnit : strip.upper.denominator = Sparse.constant 1)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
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
      program = checked.uncut.slabs.curvaturePrograms expressions original checked.uncutCell} ×
    (area : type_of% (comparePolynomialChainArea checked expressions original)) ×
      type_of% (preparePolynomialEulerTerms checked.uncut checked.uncutCell expressions
        (strip.forward_unit lowerUnit upperUnit) original (factor.restrict checked.uncut_contains) scaled identities
        (fun point inside => metricAdmitted point (checked.uncut_contains point inside))
        frame scans canonical period angular full (some ⟨area.1.value, area.2⟩)) :=
  let program := checked.uncut.slabs.curvaturePrograms expressions original checked.uncutCell
  let area := comparePolynomialChainAreaOfUncut checked expressions original program rfl
  let native := preparePolynomialEulerTerms checked.uncut checked.uncutCell expressions
    (strip.forward_unit lowerUnit upperUnit) original (factor.restrict checked.uncut_contains) scaled identities
    (fun point inside => metricAdmitted point (checked.uncut_contains point inside))
    frame scans canonical period angular full (some ⟨area.1.value, area.2⟩)
  ⟨⟨program, rfl⟩, area, native⟩

/-- Keep the original slab-area fold and the actual uncut intrinsic and corner terms together. -/
@[noinline] public def preparePolynomialChain (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (lowerUnit : strip.lower.denominator = Sparse.constant 1) (upperUnit : strip.upper.denominator = Sparse.constant 1)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    {sides : ∀ side : Index,
      TurnPrepared ((ofSlab checked.uncut checked.uncutCell).get side).differential.tangentCurve 0 1}
    {corners : ∀ side : Index, TurnPrepared (cornerCurve (ofSlab checked.uncut checked.uncutCell) side) 0 1}
    (frame : Frame.Bank metric density (ofSlab checked.uncut checked.uncutCell) sides corners)
    (scans : ∀ item, Comparison (frame.get item).direction.edge parameter)
    (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (angular : WordInputs.Preparation (fun index => (frame.get (Frame.occurrence index)).direction)
      (fun index => scans (Frame.occurrence index)) canonical period)
    (full : NamedEquivalent angular.whole.value.name period.1.name) :
    (area : type_of% (comparePolynomialChainArea checked expressions original)) ×
      type_of% (preparePolynomialEulerTerms checked.uncut checked.uncutCell expressions
        (strip.forward_unit lowerUnit upperUnit) original (factor.restrict checked.uncut_contains) scaled identities
        (fun point inside => metricAdmitted point (checked.uncut_contains point inside))
        frame scans canonical period angular full (some ⟨area.1.value, area.2⟩)) :=
  (preparePolynomialChainWithUncut checked expressions lowerUnit upperUnit original factor scaled
    identities metricAdmitted frame scans canonical period angular full).2

/-- Build one original signed Green area fold and paid Euler reading for all generated slabs.

The checked inspection and exact original cut bank provide executable
coverage and the exhaustive oriented exterior. The angular assembly is on
the original four physical boundary sides. Its independent corner tracks
remain unchanged when the actual ordered slab-area fold replaces the
uncut area in the physical numerator. The full chain identity cancels
both directed readings of every generated interior seam.
-/
@[noinline] public def readPolynomialChain (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (lowerUnit : strip.lower.denominator = Sparse.constant 1) (upperUnit : strip.upper.denominator = Sparse.constant 1)
    (original : VectorData (Sparse Rational 2) 2)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (scaled : Connection.Scaled curvature factor.factorization)
    (identities : ∀ direction,
      (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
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
      type_of% (comparePolynomialChainArea checked expressions original) ×
      type_of% (readPolynomialEuler checked.uncut checked.uncutCell expressions
        (strip.forward_unit lowerUnit upperUnit) original (factor.restrict checked.uncut_contains) scaled identities
        (fun point inside => metricAdmitted point (checked.uncut_contains point inside))
        frame scans canonical period angular full paidPeriod target positive) :=
  let uncut := checked.uncut
  let only := checked.uncutCell
  let compared := comparePolynomialChainArea checked expressions original
  let reading := readPolynomialEulerOfArea uncut only expressions (strip.forward_unit lowerUnit upperUnit) original
    (factor.restrict checked.uncut_contains) scaled identities
    (fun point inside => metricAdmitted point (checked.uncut_contains point inside))
    frame scans canonical period angular full paidPeriod (some ⟨compared.1.value, compared.2⟩) target positive
  ⟨checked.coverage, checked.slabs.exterior, compared, reading⟩

/-- Convert the numerical unit in a payment to a separately known equal integer Euler count. -/
private def eulerPayment {original : CoherentNamed} {target : Rational} {euler : Int}
    (count : euler = 1) (paid : PaidPair original (CoherentNamed.Coherence.exact 1) target) :
    PaidPair original (CoherentNamed.Coherence.exact (euler : Canonical)) target :=
  Eq.mp (congrArg (fun value : Int =>
    PaidPair original (CoherentNamed.Coherence.exact (value : Canonical)) target) count.symm) paid

/-- Read the paid original whole-chain result against its independently generated triangulation's Euler count.

The topology count changes the target index by equality. The same saved
process observations, allowances, and measured distance are returned.
-/
public def Prepared.paidAtEuler (checked : Prepared strip cuts depth)
    {original : CoherentNamed} {target : Rational}
    (paid : PaidPair original (CoherentNamed.Coherence.exact 1) target) :
    PaidPair original
      (CoherentNamed.Coherence.exact (checked.slabs.triangulation.eulerCharacteristic : Canonical)) target :=
  eulerPayment checked.slabs.eulerCharacteristic paid

/-- Euler-index transport preserves the original observations' values and the exact paid distance. -/
public theorem Prepared.paidAtEuler_readings (checked : Prepared strip cuts depth)
    {original : CoherentNamed} {target : Rational}
    (paid : PaidPair original (CoherentNamed.Coherence.exact 1) target) :
    let retained := checked.paidAtEuler paid
    retained.first = paid.first ∧ retained.last.value = paid.last.value ∧ retained.distance = paid.distance := by
  have transport {euler : Int} (count : euler = 1) :
      let retained := eulerPayment count paid
      retained.first = paid.first ∧ retained.last.value = paid.last.value ∧ retained.distance = paid.distance := by
    cases count
    exact ⟨rfl, rfl, rfl⟩
  exact transport checked.slabs.eulerCharacteristic

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
