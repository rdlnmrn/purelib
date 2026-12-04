module

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Partition
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source

import Purelib.Integration.Program.Comparison
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.List.Flatten
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Geometry.Surfaces.Atlas

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Cells
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient

/-!
# Reference Curved Phi Area on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Data.List

/-- The two actual native cells keep the original triangle and cap programme rows in that order. -/
@[expose] public def nativeTwoPrograms (quarter : Quadrant) : VectorData (VectorData RefinementProgram 4) 2 :=
  .cons (nativeTrianglePrograms quarter) (.cons (nativeCapPrograms quarter) .nil)

/-- Both signed area programmes remain their exact original native-preimage owners. -/
@[expose] public def nativeTwoAreas (quarter : Quadrant) : VectorData CachedProgram 2 :=
  .cons (Signed.trianglePrograms.get quarter) (.cons (PhysicalSources.capAreas.get quarter) .nil)

/-- The same actual two preimage maps and original formal expression banks are only regrouped by cell. -/
@[expose] public def nativeTwoRegions (quarter : Quadrant) :
    DependentVector (fun _ : Fin 2 => (map : RationalMap) × RationalMap.Expressions map) :=
  .cons ⟨(triangleRegion quarter).1.val, (triangleRegion quarter).2⟩
    (.cons ⟨(capRegion quarter).1.val, (capRegion quarter).2⟩ .nil)

/-- The original signed Green polynomial columns retain their exact triangle and cap families. -/
@[expose] public def nativeTwoCoefficients (quarter : Quadrant) (direction : Fin 2) (cell : Fin 2) (stage : Nat) :
    Sparse Rational 2 :=
  Fin.cases (Sparse.mul (Sparse.constant (-1))
    (Sector.Triangle.Integral.coefficients (Curvature.trianglePartials.get quarter) stage direction))
    (fun _ => Sparse.mul (Sparse.constant (-1)) (Sector.Cap.Polynomial.coefficients (2 * stage) direction)) cell

/-- Each cell selects its original polynomial family without any model or stage reconstruction. -/
@[expose] public def nativeTwoFamilies (quarter : Quadrant) (cell : Fin 2) :
    Family (box := Box.unit) (nativeTwoCoefficients quarter 0 cell) (nativeTwoCoefficients quarter 1 cell) :=
  Fin.cases (Signed.triangleFamilies.get quarter) (fun _ => Signed.capFamily) cell

/-- The exact two-cell curvature view keeps the already completed four-quadrant native bank entries. -/
@[expose] public def nativeTwoSources (quarter : Quadrant) : Scaled.Sources
    (fun _ : Fin 2 => (sourceForms.get quarter).2.1) (fun _ => Box.unit)
    (nativeTwoCoefficients quarter 0) (nativeTwoCoefficients quarter 1)
    (fun cell => (nativeTwoRegions quarter).get cell |>.1)
    (fun cell => (nativeTwoRegions quarter).get cell |>.2)
    (nativeTwoFamilies quarter) (fun _ => 64) (nativeTwoAreas quarter) (nativeTwoPrograms quarter) := by
  let retained := nativeCellSourceRows.get quarter
  refine ⟨.cons retained.1 (.cons retained.2 .nil), ?_⟩
  intro cell
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · exact trianglePreimageSources.integrates quarter
  · exact capPreimageSources.integrates quarter

/-- The two original cells use the same three bounded native vertices, including their actual collapsed slots. -/
@[expose] public def nativeTwoCells : VectorData (IndexedQuadrilateral 3) 2 :=
  .cons ⟨0, 1, 2, 0⟩ (.cons ⟨1, 1, 2, 1⟩ .nil)

/-- The actual two-cell boundary curves preserve all native, reflected and collapsed original curve owners. -/
@[expose] public def nativeTwoCurves (quarter : Quadrant) : VectorData (VectorData RationalCurve 4) 2 :=
  .cons (nativeTriangleCurves quarter) (.cons (nativeCapCurves quarter) .nil)

/-- Each supplied formal differential keeps its exact original curve occurrence. -/
@[expose] public def nativeTwoDifferentials (quarter : Quadrant) : Family.SourceComparison.Differentials
    (nativeTwoCurves quarter) :=
  .cons (nativeTriangleDifferentials quarter) (.cons (nativeCapDifferentials quarter) .nil)

/-- Every cell programme has its genuine native connection coefficient admission. -/
public theorem nativeTwo_admitted (quarter : Quadrant) (cell : Fin 2) (slot : Fin 4) :
    (((nativeTwoPrograms quarter).get cell).get slot).Admits
      (RationalForm.coefficient (sourceForms.get quarter).2.1.forms
        (((nativeTwoCurves quarter).get cell).get slot)
        (((nativeTwoDifferentials quarter).get cell).get slot)) :=
  Fin.cases (nativeTriangle_admitted quarter slot)
    (fun last => Fin.cases (nativeCap_admitted quarter slot) (fun empty => Fin.elim0 empty) last) cell

/-- All programme observations are exact getters of the already completed native triangle and cap owners. -/
@[expose] public def nativeTwoObservations (quarter : Quadrant) (cell : Fin 2) (slot : Fin 4) :
    (((nativeTwoPrograms quarter).get cell).get slot).Observation :=
  Fin.cases (nativeTriangleObservations quarter slot)
    (fun last => Fin.cases (nativeCapObservations quarter slot) (fun empty => Fin.elim0 empty) last) cell

/-- Only the original supplied productive heads are regrouped into the actual two-cell occurrence table. -/
@[expose] public def nativeTwoHeads (quarter : Quadrant) : VectorData (VectorData CoherentNamed 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun slot => (nativeTwoObservations quarter cell slot).output

/-- The exact original geometric observations retain the same two-cell and four-slot indices. -/
@[expose]
public def nativeTwoViews (quarter : Quadrant) : VectorData (VectorData Geometric.GeometricApproximation 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun slot => (nativeTwoObservations quarter cell slot).geometric

/-- Each retained head has its original programme factory equation without replaying that factory. -/
public theorem nativeTwoHeads_original (quarter : Quadrant) (cell : Fin 2) (slot : Fin 4) :
    ((nativeTwoHeads quarter).get cell).get slot = (((nativeTwoPrograms quarter).get cell).get slot).output := by
  change (vectorOfFn (fun selected => vectorOfFn fun slot =>
    (nativeTwoObservations quarter selected slot).output) cell) slot = _
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  exact (nativeTwoObservations quarter cell slot).output_original

/-- Every supplied geometric pointer retains its original programme provenance. -/
public theorem nativeTwoViews_original (quarter : Quadrant) (cell : Fin 2) (slot : Fin 4) :
    ((nativeTwoViews quarter).get cell).get slot = (((nativeTwoPrograms quarter).get cell).get slot).geometric := by
  change (vectorOfFn (fun selected => vectorOfFn fun slot =>
    (nativeTwoObservations quarter selected slot).geometric) cell) slot = _
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  exact (nativeTwoObservations quarter cell slot).geometric_original

/-- Whole two-cell sum adoption preserves the original local areas and changed-boundary comparison entries. -/
public def prepareNativeTwoSum (quarter : Quadrant)
    (cached : Option (Family.SourceComparison.SumComparison (nativeTwoSources quarter).bank [0, 1])) :
    Family.SourceComparison.SumComparison (nativeTwoSources quarter).bank [0, 1] :=
  match cached with
  | some retained => retained
  | none => Family.SourceComparison.sum (nativeTwoSources quarter).bank [0, 1]

/-- Both actual area and boundary whole folds are retained once before any time or occurrence callback. -/
@[expose] public def nativeTwoSums := DeferredRows.ofFn fun quarter : Quadrant => prepareNativeTwoSum quarter none

/-- The true paired inner occurrences retain their original bounded mesh edge, point and signed formal tangent. -/
public theorem native_inner_opposite (quarter : Quadrant) :
    Family.SourceComparison.Opposite nativeTwoCells (nativeTwoCurves quarter) (nativeTwoDifferentials quarter)
      ((0, 1), (1, 2)) := by
  refine ⟨rfl, ?_⟩
  intro time lower upper
  exact ⟨inner_reverse_point quarter (innerChords.get quarter) (innerPhases.get quarter)
    (innerPhaseSources.get quarter) (innerConnections.get quarter) (innerReverses.get quarter) time,
    inner_reverse_tangent quarter (innerChords.get quarter) (innerPhases.get quarter)
      (innerPhaseSources.get quarter) (innerConnections.get quarter) (innerReverses.get quarter) time lower upper⟩

/-- Actual local boundary labels keep the three active sides followed by their separately retained zero slots. -/
@[expose] public def nativeOuter : List (Fin 2 × Fin 4) := [(0, 0), (1, 1), (0, 2), (0, 3), (1, 0), (1, 3)]

/-- The actual two-cell inventory has exactly one genuine internal forward/reverse pair. -/
@[expose] public def nativePairs : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) := [((0, 1), (1, 2))]

/-- The original eight occurrences are permuted only for commutative source cancellation. -/
public theorem nativeTwo_incidence :
    List.Perm (Family.SourceComparison.occurrences nativeTwoCells [0, 1])
      (nativeOuter ++ nativePairs.flatMap (fun pair => [pair.1, pair.2])) := by
  let checked := Permutation.certify
    ([(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)] : List (Fin 2 × Fin 4))
    [(0, 0), (1, 1), (0, 2), (0, 3), (1, 0), (1, 3), (0, 1), (1, 2)]
  have success : (match checked with | .ok _ => true | .error _ => false) = true := by decide
  cases outcome : checked with
  | ok certificate => exact certificate.permutation
  | error invalid => rewrite [outcome] at success; cases success

/-- The same two complete inner observations cancel by genuine reversed physical coefficients and signed jets. -/
private def native_inner_cancel (quarter : Quadrant) :
    NamedEquivalent (CoherentNamed.add (nativeTwoObservations quarter 0 1).output
      (nativeTwoObservations quarter 1 2).output).name (CoherentNamed.Coherence.exact 0).name := by
  let first := nativeTwoObservations quarter 0 1
  let last := nativeTwoObservations quarter 1 2
  have reverse (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    RationalForm.coefficient_reverse (sourceForms.get quarter).2.1.forms
      (((nativeTwoDifferentials quarter).get 0).get 1) (((nativeTwoDifferentials quarter).get 1).get 2)
      time ((native_inner_opposite quarter).2 time lower upper).1
      ((native_inner_opposite quarter).2 time lower upper).2
  exact (nativeTwo_admitted quarter 0 1).reverse_output_zero_ofHeadComparisons
    (nativeTwo_admitted quarter 1 2) reverse first.output last.output first.geometric last.geometric
    first.output_original last.output_original first.geometric_original last.geometric_original
    first.comparison last.comparison first.comparison_original last.comparison_original

/-- Each inner seam payment is retained once before a face or occurrence consumer selects it. -/
private def nativeInnerMeanings := DeferredRows.ofFn native_inner_cancel

/-- The ordered active native programme word is the same already completed three-side connection whole. -/
private theorem nativeActive_original (quarter : Quadrant) :
    connectionWhole quarter = RefinementProgram.outputSum
      (([(0, 0), (1, 1), (0, 2)] : List (Fin 2 × Fin 4)).map
        (Family.SourceComparison.occurrenceProgram (nativeTwoPrograms quarter))) :=
  (connectionSums.get quarter).first_eq

/-- Both zero-area-independent curvature programmes are retained under the new two-cell grouping. -/
public def nativeArea_original (quarter : Quadrant) :
    NamedEquivalent (nativeTwoSums.get quarter).area.name (areaWhole quarter).name := by
  let first := ((nativeTwoSources quarter).bank.get 0).area
  let last := ((nativeTwoSources quarter).bank.get 1).area
  let oldFirst := PhysicalSources.sourceHead (quarter, 0)
  let oldLast := PhysicalSources.sourceHead (quarter, 1)
  have firstOriginal : first = oldFirst :=
    ((nativeTwoSources quarter).bank.get 0).area_eq.trans
      (PhysicalSources.sourceHead_original (quarter, 0)).symm
  have lastOriginal : last = oldLast :=
    (((nativeTwoSources quarter).bank.get 1).area_eq.trans
      (congrArg (fun program : CachedProgram => program.output) (PhysicalSources.cap_areas_original quarter))).trans
        (PhysicalSources.sourceHead_original (quarter, 1)).symm
  have head : (nativeTwoSums.get quarter).area =
      CoherentNamed.add first (CoherentNamed.add last (CoherentNamed.Coherence.exact 0)) :=
    (nativeTwoSums.get quarter).area_eq
  have target := areaWhole_original quarter
  let dropped := Congruence.coherentAdd_respects first first
    (CoherentNamed.add last (CoherentNamed.Coherence.exact 0)) last
    (NamedEquivalent.refl _) (Arithmetic.Add.coherentAdd_zero_right last)
  let aligned : NamedEquivalent (CoherentNamed.add first last).name (CoherentNamed.add oldFirst oldLast).name :=
    Eq.mpr (congrArg₂ (fun a b : CoherentNamed => NamedEquivalent (CoherentNamed.add a b).name
      (CoherentNamed.add oldFirst oldLast).name) firstOriginal lastOriginal) (NamedEquivalent.refl _)
  exact (Eq.mpr (congrArg (fun output : CoherentNamed =>
    NamedEquivalent output.name (CoherentNamed.add first last).name) head) dropped).trans
      (aligned.trans (Eq.mpr (congrArg (fun output : CoherentNamed =>
        NamedEquivalent (CoherentNamed.add oldFirst oldLast).name output.name) target) (NamedEquivalent.refl _)))

/-- Compare the actual positive curvature channels of the native and reference areas.

The original signed area observations are compared by `nativeArea_original`.
Their supplied operational negations preserve the existing curvature channels.
-/
public def nativeCurvature_reference (quarter : Quadrant) :
    NamedEquivalent (CoherentNamed.neg (nativeTwoSums.get quarter).area).name
      (positiveCurvature quarter).name :=
  coherentNeg_respects_ofCaches (nativeTwoSums.get quarter).area (areaWhole quarter)
    (CoherentNamed.neg (nativeTwoSums.get quarter).area) (positiveCurvature quarter)
    rfl (positiveCurvature_original quarter) (nativeArea_original quarter)

/-- Compare supplied original native and reference curvature quotients.

Each quotient retains its own denominator preparation and output. The actual
period comparison and the independently derived curvature comparison supply
the two inputs to division congruence; no quotient is rebuilt.
-/
public def nativeCurvature_reference_quotients (quarter : Quadrant)
    (nativePeriod referencePeriod : CoherentNamed)
    (native : Quotient (CoherentNamed.neg (nativeTwoSums.get quarter).area) nativePeriod)
    (reference : Quotient (positiveCurvature quarter) referencePeriod)
    (periods : NamedEquivalent nativePeriod.name referencePeriod.name) :
    NamedEquivalent native.output.name reference.output.name :=
  native.respects reference periods (nativeCurvature_reference quarter)

/-- The true two-cell bank sews to the same original native three-side connection whole.

Only the genuine inner forward/reverse coefficients are paired. The three
separately retained collapsed occurrences have actual zero one-form
coefficients and the same old paid zero observation. The finite permutation
changes additive source bookkeeping, while the active outer traversal and
its cached whole retain their original order and controllers.
-/
public def native_area_boundary (quarter : Quadrant) :
    NamedEquivalent (areaWhole quarter).name (connectionWhole quarter).name := by
  let program := Family.SourceComparison.occurrenceProgram (nativeTwoPrograms quarter)
  let heads := fun occurrence : Fin 2 × Fin 4 => (nativeTwoObservations quarter occurrence.1 occurrence.2).output
  let original := fun occurrence : Fin 2 × Fin 4 =>
    (nativeTwoObservations quarter occurrence.1 occurrence.2).output_original
  let active : List (Fin 2 × Fin 4) := [(0, 0), (1, 1), (0, 2)]
  let collapsed : List (Fin 2 × Fin 4) := [(0, 3), (1, 0), (1, 3)]
  let zero := CoherentNamed.Coherence.exact 0
  let collapsedWhole := Sum.sumList (collapsed.map heads)
  have collapsedOriginal : collapsedWhole = RefinementProgram.outputSum (collapsed.map program) :=
    Surface.Programs.headWord program RefinementProgram.output heads original collapsed
  have collapsedZero : NamedEquivalent collapsedWhole.name zero.name := by
    let head := PhysicalSources.Intrinsic.zeroObserved.output
    let one := (Arithmetic.Add.coherentAdd_zero_right head).trans zeroBoundaryMeaning
    let two := (Congruence.coherentAdd_respects head zero (CoherentNamed.add head zero) zero
      zeroBoundaryMeaning one).trans (Arithmetic.Add.coherentAdd_zero_left zero)
    exact (Congruence.coherentAdd_respects head zero
      (CoherentNamed.add head (CoherentNamed.add head zero)) zero zeroBoundaryMeaning two).trans
        (Arithmetic.Add.coherentAdd_zero_left zero)
  let joined := RefinementProgram.appendObservations program heads original active collapsed
    (connectionWhole quarter) collapsedWhole (nativeActive_original quarter) collapsedOriginal
  have fullOriginal : (nativeTwoSums.get quarter).sides = RefinementProgram.outputSum
      ((Family.SourceComparison.occurrences nativeTwoCells [0, 1]).map program) :=
    (nativeTwoSums.get quarter).sides_eq.trans
      (congrArg RefinementProgram.outputSum
        (Family.SourceComparison.occurrences_programs nativeTwoCells (nativeTwoPrograms quarter) [0, 1])).symm
  have paired : ∀ pair ∈ nativePairs, NamedEquivalent (CoherentNamed.add (heads pair.1) (heads pair.2)).name
      zero.name := by
    intro pair member
    have actual : pair = ((0, 1), (1, 2)) := by
      cases member with
      | head => rfl
      | tail _ absent => cases absent
    cases actual
    exact nativeInnerMeanings.get quarter
  let sewn := RefinementProgram.outputSum_sewn_zero_ofObservations program heads original
    (Family.SourceComparison.occurrences nativeTwoCells [0, 1]) nativeOuter nativePairs nativeTwo_incidence paired
    (nativeTwoSums.get quarter).sides joined.1 fullOriginal joined.2.property
  let unpadded := joined.2.val.trans
    ((Congruence.coherentAdd_respects (connectionWhole quarter) (connectionWhole quarter) collapsedWhole zero
      (NamedEquivalent.refl _) collapsedZero).trans (Arithmetic.Add.coherentAdd_zero_right (connectionWhole quarter)))
  exact (nativeArea_original quarter).symm.trans
    ((nativeTwoSums.get quarter).comparison.trans (sewn.trans unpadded))

/-- The actual new native sewing controllers are cached once, separately from the original target-area route. -/
@[expose] public def nativeAreaBoundaries := DeferredRows.ofFn native_area_boundary

open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The old zero programme admits each actual native intrinsic coefficient on its same original jets. -/
public theorem nativeIntrinsic_admitted (quarter : Quadrant) (side : Fin 3) :
    Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (compact_density_on quarter).factorization (sourceExpressions.get quarter).2
      ((nativeSide quarter side).2.1.chartPoint time)
      ((nativeSide quarter side).2.1.chartTangent time) ((nativeSide quarter side).2.1.chartTangent time)
      ⟨((nativeSide quarter side).2.2.tangent time).re,
        ((nativeSide quarter side).2.2.tangent time).im⟩, 0⟩ : Canonical)) := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
  · exact outgoing_intrinsic_admitted quarter
  · exact chord_intrinsic_admitted quarter
  · exact returning_intrinsic_admitted quarter

/-- The three intrinsic occurrences share their exact old programme observation while retaining all three positions. -/
public abbrev NativeIntrinsicFold := Sum.ObservedFold
  (fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.output)
  (fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.geometric) [0, 1, 2]

/-- Whole intrinsic-fold adoption precedes constructing only the missing ordered proper tails. -/
public def prepareNativeIntrinsicFold (cached : Option NativeIntrinsicFold) : NativeIntrinsicFold :=
  match cached with
  | some retained => retained
  | none => Sum.observedFold (fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.output)
      (fun _ => PhysicalSources.Intrinsic.zeroObserved.geometric)
      (fun _ => PhysicalSources.Intrinsic.zeroObserved.comparison) [0, 1, 2]

/-- A supplied whole intrinsic fold preserves its original productive, geometric and paid controller fields. -/
private theorem prepareNativeIntrinsicFold_saved (retained : NativeIntrinsicFold) :
    prepareNativeIntrinsicFold (some retained) = retained := by rfl

/-- The genuinely missing intrinsic sum tails are retained once across all actual quadrant occurrences. -/
@[expose] public def nativeIntrinsicFold := prepareNativeIntrinsicFold none

/-- Genuine native cell sewing and actual side/frame coefficients give the physical source plus exterior period.

Every boundary source, image preparation, scan, complete observation and
whole remains the supplied original cache. The side controllers were
proved from the true local metric and inverse-map C2 jets. The new native
cell sewing derives the signed curvature cancellation independently of
the original target-area route, while the original phase/product word
supplies its independently computed angular period.
-/
private def native_physical_period (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (whole : AngularFold quarter images scans sources)
    (retained : NativeSideComparisons quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output))) :
    NamedEquivalent (CoherentNamed.add
      (CoherentNamed.add (positiveCurvature quarter) nativeIntrinsicFold.1) exterior).name
      Realized.Canonical.canonicalFolds.1.name := by
  let source := fun _ : Fin 3 => Phases.Source.program
  let angular := fun side : Fin 3 => imageAngularProgram quarter images scans sources (sideSlot side)
  let sourceHeads := fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.output
  let angularHeads := fun side : Fin 3 => (imageAngularObservation quarter images scans sources (sideSlot side)).output
  let connectionHeads := fun side : Fin 3 => (connectionObservation quarter side).output
  let sourceOriginal := fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.output_original
  let angularOriginal := fun side : Fin 3 =>
    (imageAngularObservation quarter images scans sources (sideSlot side)).output_original
  let connectionOriginal := fun side : Fin 3 => (connectionObservation quarter side).output_original
  have firstWhole : nativeIntrinsicFold.1 = RefinementProgram.outputSum ([0, 1, 2].map source) :=
    RefinementProgram.observedFold_output source (fun _ => PhysicalSources.Intrinsic.zeroObserved)
      [0, 1, 2] nativeIntrinsicFold
  have secondWhole : native.1 = RefinementProgram.outputSum ([0, 1, 2].map angular) :=
    native.2.property.trans
      (Surface.Programs.headWord angular RefinementProgram.output angularHeads angularOriginal [0, 1, 2])
  have thirdWhole : connectionWhole quarter =
      RefinementProgram.outputSum ([0, 1, 2].map (connectionProgram quarter)) :=
    (connectionSums.get quarter).first_eq
  let compared := fun side : Fin 3 => fun _member : side ∈ [0, 1, 2] => retained.get side
  let boundary := RefinementProgram.outputSum_add_ofWholeObservations source angular (connectionProgram quarter)
    sourceHeads angularHeads connectionHeads sourceOriginal angularOriginal connectionOriginal [0, 1, 2] compared
    nativeIntrinsicFold.1 native.1 (connectionWhole quarter) firstWhole secondWhole thirdWhole
  have readings := RefinementProgram.outputSum_add_ofWholeObservations_outputs
    source angular (connectionProgram quarter) sourceHeads angularHeads connectionHeads
    sourceOriginal angularOriginal connectionOriginal [0, 1, 2] compared
    nativeIntrinsicFold.1 native.1 (connectionWhole quarter) firstWhole secondWhole thirdWhole
  have addition : NamedEquivalent nativeIntrinsicFold.1.name
      (CoherentNamed.add native.1 (connectionWhole quarter)).name :=
    Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
      readings.1 (congrArg₂ CoherentNamed.add readings.2.1 readings.2.2)) boundary.equivalent
  let zero := CoherentNamed.Coherence.exact 0
  let stokes := (nativeAreaBoundaries.get quarter).trans
    (Arithmetic.Add.coherentAdd_zero_right (connectionWhole quarter)).symm
  let frameBoundary := addition.trans
    (Congruence.coherentAdd_respects native.1 native.1 (connectionWhole quarter)
      (CoherentNamed.add (connectionWhole quarter) zero) (NamedEquivalent.refl _)
      (Arithmetic.Add.coherentAdd_zero_right (connectionWhole quarter)).symm)
  let assembled := Geodesic.Source.frame_cancel (areaWhole quarter) (positiveCurvature quarter)
    nativeIntrinsicFold.1 native.1 (connectionWhole quarter) zero zero exterior
    (positiveCurvature_original quarter) stokes frameBoundary
  let reduced := assembled.trans (Arithmetic.Add.addRightZero (CoherentNamed.add native.1 exterior)
    (CoherentNamed.add zero (CoherentNamed.neg zero)) (Arithmetic.Neg.coherentAdd_neg_right_ofCaches zero _ rfl))
  exact reduced.trans ((angular_grouped quarter images scans sources whole native exterior exteriorOriginal).symm.trans
    (angular_period quarter images scans sources whole native exteriors))

/-- The original native corner heads have their physical curvature plus true intrinsic-boundary source meaning.

Only the supplied original corner, whole and excess equations are used.
The actual two-cell bank and genuine phase/product angular word derive
the physical period independently of every earlier face-excess controller.
-/
private def native_curvature_geodesic_excess (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (whole : AngularFold quarter images scans sources)
    (retained : NativeSideComparisons quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoherentNamed)
    (cornerOriginal : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (corners.get position).1)))
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output)))
    (excess : CoherentNamed) (excessOriginal : excess =
      CoherentNamed.add cornerWhole (CoherentNamed.neg Weights.Euler.half)) :
    NamedEquivalent excess.name (CoherentNamed.add (positiveCurvature quarter) nativeIntrinsicFold.1).name := by
  let heads := fun position : Fin 3 => (imageAngularObservation quarter images scans sources
    (exteriorSlot (Occurrence.previousPosition position))).output
  let ordered := (previous_exterior_whole quarter images scans sources exterior exteriorOriginal).symm
  exact Geodesic.Source.excess_of_period (CoherentNamed.add (positiveCurvature quarter) nativeIntrinsicFold.1)
    exterior Weights.Euler.half Realized.Canonical.canonicalFolds.1 Weights.Euler.twiceHalf
    (native_physical_period quarter images scans sources whole retained native exteriors exterior exteriorOriginal)
    heads (fun position => (corners.get position).1) ordered
    (fun position => (corners.get position).2.property) cornerWhole cornerOriginal excess excessOriginal

/-- A physical face reading keeps only its derived controller and the same programmes' genuine intrinsic admissions. -/
public abbrev NativePhysicalFaceMeaning (quarter : Quadrant) (excess : CoherentNamed) :=
  { _comparison : NamedEquivalent excess.name
      (CoherentNamed.add (positiveCurvature quarter) nativeIntrinsicFold.1).name //
    ∀ side : Fin 3, Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (compact_density_on quarter).factorization (sourceExpressions.get quarter).2
      ((nativeSide quarter side).2.1.chartPoint time)
      ((nativeSide quarter side).2.1.chartTangent time) ((nativeSide quarter side).2.1.chartTangent time)
      ⟨((nativeSide quarter side).2.2.tangent time).re,
        ((nativeSide quarter side).2.2.tangent time).im⟩, 0⟩ : Canonical)) }

/-- Genuine lower-cache adoption constructs the native physical face reading without a period or excess premise.

The original six image preparations, scans, angular programmes and complete
observations remain supplied. Whole side and native-angular caches are
adopted before any missing inverse or first-bank construction. Both native
Green cells, true seam cancellation and the independent angular word
produce the source comparison; the original side metric/C2 laws retain
its actual intrinsic coefficient interpretation.
-/
private def nativePhysicalFaceMeaning (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (whole : AngularFold quarter images scans sources)
    (sideCache : Option (NativeSideComparisons quarter images scans sources))
    (nativeCache : Option (NativeAngularMeaning quarter images scans sources))
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoherentNamed)
    (cornerOriginal : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (corners.get position).1)))
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output)))
    (excess : CoherentNamed) (excessOriginal : excess =
      CoherentNamed.add cornerWhole (CoherentNamed.neg Weights.Euler.half)) :
    NativePhysicalFaceMeaning quarter excess :=
  let retained := prepareNativeSideComparisons quarter images scans sources sideCache
  let native := prepareNativeAngularMeaning quarter images scans sources retained nativeCache
  ⟨native_curvature_geodesic_excess quarter images scans sources whole retained native exteriors
    corners cornerWhole cornerOriginal exterior exteriorOriginal excess excessOriginal,
    nativeIntrinsic_admitted quarter⟩

/-- The completed native face supplies its original data while its earlier controller remains separately retained. -/
private def nativePhysicalFace_adopt (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (whole : AngularFold quarter images scans sources)
    (retained : NativeSideComparisons quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (completed : NativeFaceExcess quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output))) :
    NativePhysicalFaceMeaning quarter (nativeFaceExcess quarter images scans sources completed) :=
  nativePhysicalFaceMeaning quarter images scans sources whole (some retained) (some native) exteriors
    (nativeFaceCorners quarter images scans sources completed)
    (nativeFaceCornerWhole quarter images scans sources completed)
    (nativeFaceExcess_original quarter images scans sources completed).1 exterior exteriorOriginal
    (nativeFaceExcess quarter images scans sources completed)
    (nativeFaceExcess_original quarter images scans sources completed).2

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Surfaces.Atlas (Chart CellPreimage CellCoverage CellImages CellDisjoint CellInjective)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data.List

/-- Read the same retained two-cell source-region map at its original physical face and local cell occurrence. -/
@[expose] public def nativeRegionMap (cell : Fin 8 × Fin 2) : RationalMap :=
  ((nativeTwoRegions (Cells.quadrant cell.1)).get cell.2).1

/-- Read the same retained source-region first bank without constructing another expression family. -/
public def nativeRegionExpressions (cell : Fin 8 × Fin 2) : RationalMap.Expressions (nativeRegionMap cell) :=
  ((nativeTwoRegions (Cells.quadrant cell.1)).get cell.2).2

/-- The actual old face order retains the same active two-cell word in each original face. -/
@[expose] public def nativeRegionWord : List (Fin 8 × Fin 2) :=
  (List.ofFn (fun face : Fin 8 => face)).flatMap
    (fun face => ([0, 1] : List (Fin 2)).map (fun cell => (face, cell)))

/-- Each original face and local cell occurs in its same bounded face-major word. -/
private theorem nativeRegionWord_member (cell : Fin 8 × Fin 2) : cell ∈ nativeRegionWord := by
  have cellMember : cell.2 ∈ ([0, 1] : List (Fin 2)) := by
    rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) cell.2 with zero | one
    · exact Eq.mpr (congrArg (fun index : Fin 2 => index ∈ ([0, 1] : List (Fin 2))) zero)
        (List.Mem.head _)
    · exact Eq.mpr (congrArg (fun index : Fin 2 => index ∈ ([0, 1] : List (Fin 2))) one)
        (List.Mem.tail _ (List.Mem.head _))
  exact Flatten.mem_flatMap.mpr ⟨cell.1, OfFn.Basic.mem_ofFn.mpr ⟨cell.1, rfl⟩,
    Map.mem_map.mpr ⟨cell.2, cellMember, rfl⟩⟩

/-- The active face-cell word retains sixteen distinct original occurrences. -/
public theorem nativeRegionWord_unique : nativeRegionWord.Nodup := by decide

/-- Each original two-cell bank retains its exact duplicate-free active local word. -/
private theorem nativeTwo_word_unique : ([0, 1] : List (Fin 2)).Nodup := by decide

/-- The same two typed cells retain all eight distinct original side occurrences, including collapsed slots. -/
private theorem nativeTwo_occurrences_unique :
    (Family.SourceComparison.occurrences nativeTwoCells [0, 1]).Nodup := by
  change ([(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)] :
    List (Fin 2 × Fin 4)).Nodup
  decide

/-- Each original physical face uses its retained phi row after its same original hemisphere position. -/
@[expose] public def nativeRegionPosition (face : Fin 8) (point : Point Rational) :=
  Cells.position face ((caches.2.get (Cells.quadrant face)).1.val.eval point)

/-- Read the retained inverse-phi cache after the same original physical face inverse. -/
public def nativeRegionCoordinates (face : Fin 8) (ambient : Vector3 Rational) : Point Rational :=
  (areaCaches.get (Cells.quadrant face)).1.val.eval (Cells.coordinates face ambient)

/-- Actual cached phi and inverse maps retain the original certified nonlinear reference chart. -/
private theorem nativeRegionChart (face : Fin 8) :
    Chart (nativeRegionPosition face) (nativeRegionCoordinates face)
      (Triangle.Contains (Cells.quadrant face)) (Cells.Region face) := by
  change Chart (fun point => Cells.position face ((caches.2.get (Cells.quadrant face)).1.val.eval point))
    (fun ambient => (areaCaches.get (Cells.quadrant face)).1.val.eval (Cells.coordinates face ambient)) _ _
  exact Eq.mpr (congrArg₂ (fun forward inverse : RationalMap =>
    Chart (fun point => Cells.position face (forward.eval point))
      (fun ambient => inverse.eval (Cells.coordinates face ambient))
      (Triangle.Contains (Cells.quadrant face)) (Cells.Region face))
    (caches.2.get (Cells.quadrant face)).1.property (areaCaches.get (Cells.quadrant face)).1.property)
      (Cells.reference_chart face)

/-- The retained inverse-preimage cells are defined on their complete closed boxes and stay in the native triangle. -/
private theorem nativeRegion_inside (face : Fin 8) (cell : Fin 2) (parameter : Point Rational)
    (inside : Box.unit.Contains ⟨parameter.x, parameter.y⟩) :
    (nativeRegionMap (face, cell)).Defined parameter ∧
      Triangle.Contains (Cells.quadrant face) ((nativeRegionMap (face, cell)).eval parameter) := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · have defined : (Curvature.triangleMaps.get (Cells.quadrant face)).Defined parameter := by
      rewrite [Curvature.triangle_original]
      exact Triangle.Radial.Map.defined _ _
    have target := (Triangle.Integral.contains (Curvature.triangle_original (Cells.quadrant face))
      parameter inside).1
    exact preimage_region_domain (Cells.quadrant face) (areaCaches.get (Cells.quadrant face)).1
      (triangleRegion (Cells.quadrant face)) parameter defined target
  · have defined : (capMaps (Cells.quadrant face)).Defined parameter := by
      rewrite [cap_original]
      exact Cap.Map.defined _ _
    have target := (Cap.Integral.contains (preparations.get (Cells.quadrant face))
      (cap_original (Cells.quadrant face)) parameter inside).1
    exact preimage_region_domain (Cells.quadrant face) (areaCaches.get (Cells.quadrant face)).1
      (capRegion (Cells.quadrant face)) parameter defined target

/-- Adopt a completed target dissection branch through the same two native source-region caches.

The original inverse-preimage theorem supplies the native image equation.
The same target branch, square point, face and local cell are retained;
neither original region nor its expression bank is reconstructed.
-/
private def nativeRegionPreimage (face : Fin 8) (point : Point Rational)
    (inside : Triangle.Contains (Cells.quadrant face) point)
    (saved : Sector.Dissection.Parameters boundaries (Cells.quadrant face)
      ((Triangle.toSector (Cells.quadrant face)).eval point)) :
    CellPreimage (fun _ point => point) (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord face point := by
  have covered := area_preimage_eq (Cells.quadrant face) (areaCaches.get (Cells.quadrant face)).1
    (triangleRegion (Cells.quadrant face)) (capRegion (Cells.quadrant face)) point inside saved
  cases saved with
  | inl triangle =>
      refine ⟨(face, 0), triangle.val, nativeRegionWord_member _, rfl, covered.1, ?_, covered.2⟩
      exact (nativeRegion_inside face 0 triangle.val covered.1).1
  | inr cap =>
      refine ⟨(face, 1), cap.val, nativeRegionWord_member _, rfl, covered.1, ?_, covered.2⟩
      exact (nativeRegion_inside face 1 cap.val covered.1).1

/-- Native adoption preserves the saved target branch and its same original unit-square point. -/
private theorem nativeRegionPreimage_original (face : Fin 8) (point : Point Rational)
    (inside : Triangle.Contains (Cells.quadrant face) point)
    (saved : Sector.Dissection.Parameters boundaries (Cells.quadrant face)
      ((Triangle.toSector (Cells.quadrant face)).eval point)) :
    (nativeRegionPreimage face point inside saved).1 =
      (face, match saved with | .inl _ => 0 | .inr _ => 1) ∧
      (nativeRegionPreimage face point inside saved).2.val = saved.point := by
  cases saved <;> exact ⟨rfl, rfl⟩

/-- The original finite dissection computes native coverage through the same two retained inverse-phi maps. -/
public def nativeRegionCoverage :
    CellCoverage nativeRegionPosition Cells.Region (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord :=
  Chart.cellCoverage nativeRegionChart fun face point inside =>
    nativeRegionPreimage face point inside (Sector.Dissection.Parameters.ofPoint boundaries (Cells.quadrant face)
      ((Triangle.toSector (Cells.quadrant face)).eval point)
        (Triangle.toSector_contains (Cells.quadrant face) point inside))

/-- The original inverse coordinate lies in its native triangle for every point of the physical face. -/
public theorem nativeRegionCoordinates_mem (face : Fin 8) (ambient : Vector3 Rational)
    (inside : Cells.Region face ambient) :
    Triangle.Contains (Cells.quadrant face) (nativeRegionCoordinates face ambient) :=
  (nativeRegionChart face).coordinates_mem ambient inside

/-- The native inverse coordinate recovers every point of the original triangle. -/
public theorem nativeRegionCoordinates_position (face : Fin 8) (point : Point Rational)
    (inside : Triangle.Contains (Cells.quadrant face) point) :
    nativeRegionCoordinates face (nativeRegionPosition face point) = point :=
  (nativeRegionChart face).coordinates_position point inside

/-- The original physical chart point is recovered by the native inverse followed by the sector map. -/
public theorem nativeRegionCoordinates_sector (face : Fin 8) (point : Point Rational)
    (inside : Sector.Contains (Cells.quadrant face) point) :
    (Triangle.toSector (Cells.quadrant face)).eval
      (nativeRegionCoordinates face (Cells.position face point)) = point := by
  unfold nativeRegionCoordinates
  rw [Cells.coordinates_position, (areaCaches.get (Cells.quadrant face)).1.property]
  exact Triangle.toSector_fromSector (Cells.quadrant face) point inside

-- Read the saved branch without unfolding the dissection during elaboration.
attribute [local irreducible] Sector.Dissection.Parameters.ofPoint in
/-- Physical coverage retains the actual dissection branch and its original square point.

The selector is applied to the original inverse coordinate in the retained
physical chart. Its triangle and cap branches select the original cells zero
and one respectively, without changing the stored parameter.
-/
public theorem nativeRegionCoverage_original (face : Fin 8) (ambient : Vector3 Rational)
    (inside : Cells.Region face ambient)
    (nativeInside : Triangle.Contains (Cells.quadrant face) (nativeRegionCoordinates face ambient)) :
    let point := nativeRegionCoordinates face ambient
    let saved := Sector.Dissection.Parameters.ofPoint boundaries (Cells.quadrant face)
      ((Triangle.toSector (Cells.quadrant face)).eval point)
      (Triangle.toSector_contains (Cells.quadrant face) point nativeInside)
    (nativeRegionCoverage face ambient inside).1 =
      (face, match saved with | .inl _ => 0 | .inr _ => 1) ∧
      (nativeRegionCoverage face ambient inside).2.val = saved.point := by
  unfold nativeRegionCoverage
  rw [Chart.cellCoverage_factory]
  have retained := Chart.cellPreimage_original nativeRegionChart face ambient inside
    (nativeRegionPreimage face (nativeRegionCoordinates face ambient)
      ((nativeRegionChart face).coordinates_mem ambient inside)
      (Sector.Dissection.Parameters.ofPoint boundaries (Cells.quadrant face)
        ((Triangle.toSector (Cells.quadrant face)).eval (nativeRegionCoordinates face ambient))
        (Triangle.toSector_contains (Cells.quadrant face) _
          ((nativeRegionChart face).coordinates_mem ambient inside))))
  have original := nativeRegionPreimage_original face (nativeRegionCoordinates face ambient)
    ((nativeRegionChart face).coordinates_mem ambient inside)
    (Sector.Dissection.Parameters.ofPoint boundaries (Cells.quadrant face)
      ((Triangle.toSector (Cells.quadrant face)).eval (nativeRegionCoordinates face ambient))
      (Triangle.toSector_contains (Cells.quadrant face) _
        ((nativeRegionChart face).coordinates_mem ambient inside)))
  exact ⟨retained.1.trans original.1, retained.2.trans original.2⟩

/-- The entire actual closed source-cell boxes lie in their independently specified original physical faces. -/
private theorem nativeRegionImages :
    CellImages nativeRegionPosition Cells.Region (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord := by
  apply Chart.cellImages nativeRegionChart
  intro cell _ point inside
  exact nativeRegion_inside cell.1 cell.2 point inside

/-- The same inverse-preimage and chart first banks retain their actual signed determinant product.

Only the original phi chart is invertible. The source region may have a
zero Jacobian; its actual signed determinant remains in the product.
-/
private theorem preimage_region_determinants (quarter : Quadrant) (row : Row quarter)
    (inverse : { value : RationalMap // value = Triangle.fromSector quarter })
    (inverseExpressions : RationalMap.Expressions inverse.val) {target : RationalMap}
    (targetExpressions : RationalMap.Expressions target) (region : PreimageRegion inverse.val target)
    (point : Point Rational) (defined : target.Defined point)
    (inside : Sector.Contains quarter (target.eval point)) :
    0 < row.2.1.determinant.eval (Point.environment (region.1.val.eval point)) ∧
      targetExpressions.determinant.eval (Point.environment point) =
        row.2.1.determinant.eval (Point.environment (region.1.val.eval point)) *
          region.2.determinant.eval (Point.environment point) := by
  have domain := preimage_region_domain quarter inverse region point defined inside
  let data := RationalMap.Differential.ofPoint row.2.1 _ (row_admitted quarter row _ domain.2)
  have geometry := area_preimage_geometry quarter row inverse inverseExpressions targetExpressions region
    point defined inside data
  refine ⟨(map_positive quarter row _ domain.2 data).trans_eq data.factor_original, ?_⟩
  calc
    _ = (Matrix2.RationalFunctions.eval (Point.environment point) targetExpressions.jacobian).determinant :=
      targetExpressions.determinant_eval point defined
    _ = (Matrix2.mul data.jacobian
        (Matrix2.RationalFunctions.eval (Point.environment point) region.2.jacobian)).determinant :=
      congrArg Matrix2.determinant geometry.2.2.2
    _ = _ := by
      rewrite [Matrix2.determinant_mul, ← data.factor_eq, data.factor_original,
        ← region.2.determinant_eval point domain.1]
      rfl

/-- The actual native cells have positive signed Jacobian on their genuine noncollapsed parameters. -/
public theorem nativeRegion_positive (face : Fin 8) (cell : Fin 2) (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) (scalePositive : 0 < point.x)
    (capPositive : cell = 1 → 0 < point.y) :
    0 < (nativeRegionExpressions (face, cell)).determinant.eval (Point.environment point) := by
  let quarter := Cells.quadrant face
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · have defined : (Curvature.triangleMaps.get quarter).Defined point := by
      rewrite [Curvature.triangle_original]
      exact Triangle.Radial.Map.defined _ _
    have target := (Triangle.Integral.contains (Curvature.triangle_original quarter) point inside).1
    have positive : 0 < (Curvature.trianglePartials.get quarter).determinant.eval point.environment := by
      have fromEquation (map : RationalMap) (same : map = Triangle.Radial.Map.ofQuadrant quarter)
          (expressions : RationalMap.Expressions map) : 0 < expressions.determinant.eval point.environment := by
        cases same
        exact scalePositive.trans_eq (Triangle.Radial.Map.determinant_eval quarter expressions point).symm
      exact fromEquation _ (Curvature.triangle_original quarter) (Curvature.trianglePartials.get quarter)
    have product := preimage_region_determinants quarter (caches.2.get quarter) (areaCaches.get quarter).1
      (areaCaches.get quarter).2.1.get (Curvature.trianglePartials.get quarter) (triangleRegion quarter)
      point defined target
    exact Arithmetic.pos_of_mul_pos_right_direct (positive.trans_eq product.2) product.1.le
  · have defined : (capMaps quarter).Defined point := by
      rewrite [cap_original]
      exact Cap.Map.defined _ _
    have target := (Cap.Integral.contains (preparations.get quarter) (cap_original quarter) point inside).1
    have positive : 0 < (capPartials.get quarter).determinant.eval point.environment := by
      have fromEquation (map : RationalMap) (same : map = Cap.Map.ofPrepared (preparations.get quarter))
          (expressions : RationalMap.Expressions map) : 0 < expressions.determinant.eval point.environment := by
        cases same
        exact Cap.Map.determinant_positive (preparations.get quarter) expressions point
          scalePositive (capPositive rfl)
      exact fromEquation _ (cap_original quarter) (capPartials.get quarter)
    have product := preimage_region_determinants quarter (caches.2.get quarter) (areaCaches.get quarter).1
      (areaCaches.get quarter).2.1.get (capPartials.get quarter) (capRegion quarter) point defined target
    exact Arithmetic.pos_of_mul_pos_right_direct (positive.trans_eq product.2) product.1.le

/-- A zero determinant of the retained target region stays zero in its actual inverse-phi preimage. -/
private theorem preimage_region_zero (quarter : Quadrant) (row : Row quarter)
    (inverse : { value : RationalMap // value = Triangle.fromSector quarter })
    (inverseExpressions : RationalMap.Expressions inverse.val) {target : RationalMap}
    (targetExpressions : RationalMap.Expressions target) (region : PreimageRegion inverse.val target)
    (point : Point Rational) (defined : target.Defined point) (inside : Sector.Contains quarter (target.eval point))
    (zero : targetExpressions.determinant.eval point.environment = 0) :
    region.2.determinant.eval point.environment = 0 := by
  have product := preimage_region_determinants quarter row inverse inverseExpressions targetExpressions region
    point defined inside
  apply Fraction.Field.mul_right_cancel_of_ne product.1.ne'
  calc
    _ = row.2.1.determinant.eval (Point.environment (region.1.val.eval point)) *
        region.2.determinant.eval point.environment := by ring1
    _ = targetExpressions.determinant.eval point.environment := product.2.symm
    _ = 0 := zero
    _ = _ := by ring1

/-- Both original native cells retain their actual scale-zero determinant boundary. -/
private theorem nativeRegion_collapsed (face : Fin 8) (cell : Fin 2) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeRegionExpressions (face, cell)).determinant.eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  let quarter := Cells.quadrant face
  let point : Point Rational := ⟨0, time⟩
  have inside : Box.unit.Contains ⟨point.x, point.y⟩ :=
    ⟨show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide, lower, upper⟩
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · have defined : (Curvature.triangleMaps.get quarter).Defined point := by
      rewrite [Curvature.triangle_original]
      exact Triangle.Radial.Map.defined _ _
    have target := (Triangle.Integral.contains (Curvature.triangle_original quarter) point inside).1
    have zero : (Curvature.trianglePartials.get quarter).determinant.eval point.environment = 0 := by
      have fromEquation (map : RationalMap) (same : map = Triangle.Radial.Map.ofQuadrant quarter)
          (expressions : RationalMap.Expressions map) : expressions.determinant.eval point.environment = 0 := by
        cases same
        exact Triangle.Radial.Map.determinant_eval quarter expressions point
      exact fromEquation _ (Curvature.triangle_original quarter) (Curvature.trianglePartials.get quarter)
    exact preimage_region_zero quarter (caches.2.get quarter) (areaCaches.get quarter).1
      (areaCaches.get quarter).2.1.get (Curvature.trianglePartials.get quarter) (triangleRegion quarter)
      point defined target zero
  · have defined : (capMaps quarter).Defined point := by
      rewrite [cap_original]
      exact Cap.Map.defined _ _
    have target := (Cap.Integral.contains (preparations.get quarter) (cap_original quarter) point inside).1
    have zero : (capPartials.get quarter).determinant.eval point.environment = 0 := by
      have fromEquation (map : RationalMap) (same : map = Cap.Map.ofPrepared (preparations.get quarter))
          (expressions : RationalMap.Expressions map) : expressions.determinant.eval point.environment = 0 := by
        cases same
        exact (Cap.Map.determinant_eval (preparations.get quarter) expressions point).trans
          (Cap.Differential.jacobian_zero (preparations.get quarter) time)
      exact fromEquation _ (cap_original quarter) (capPartials.get quarter)
    exact preimage_region_zero quarter (caches.2.get quarter) (areaCaches.get quarter).1
      (areaCaches.get quarter).2.1.get (capPartials.get quarter) (capRegion quarter) point defined target zero

/-- The original cap's time-zero collapsed boundary retains its actual zero native determinant. -/
private theorem nativeCap_initial (face : Fin 8) (scale : Rational) (lower : 0 ≤ scale) (upper : scale ≤ 1) :
    (nativeRegionExpressions (face, 1)).determinant.eval (Point.environment (⟨scale, 0⟩ : Point Rational)) = 0 := by
  let quarter := Cells.quadrant face
  let point : Point Rational := ⟨scale, 0⟩
  have inside : Box.unit.Contains ⟨point.x, point.y⟩ :=
    ⟨lower, upper, show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide⟩
  have defined : (capMaps quarter).Defined point := by
    rewrite [cap_original]
    exact Cap.Map.defined _ _
  have target := (Cap.Integral.contains (preparations.get quarter) (cap_original quarter) point inside).1
  have zero : (capPartials.get quarter).determinant.eval point.environment = 0 := by
    have fromEquation (map : RationalMap) (same : map = Cap.Map.ofPrepared (preparations.get quarter))
        (expressions : RationalMap.Expressions map) : expressions.determinant.eval point.environment = 0 := by
      cases same
      exact (Cap.Map.determinant_eval (preparations.get quarter) expressions point).trans
        (Cap.Differential.jacobian_initial (preparations.get quarter) scale)
    exact fromEquation _ (cap_original quarter) (capPartials.get quarter)
  exact preimage_region_zero quarter (caches.2.get quarter) (areaCaches.get quarter).1
    (areaCaches.get quarter).2.1.get (capPartials.get quarter) (capRegion quarter) point defined target zero

/-- The original phi map sends each retained inverse-preimage point back to its same original target region point. -/
private theorem preimage_region_image (quarter : Quadrant)
    (inverse : { value : RationalMap // value = Triangle.fromSector quarter })
    {target : RationalMap} (region : PreimageRegion inverse.val target) (point : Point Rational)
    (defined : target.Defined point) (inside : Sector.Contains quarter (target.eval point)) :
    (Triangle.toSector quarter).eval (region.1.val.eval point) = target.eval point := by
  have inverseDefined : inverse.val.Defined (target.eval point) := by
    rewrite [inverse.property]
    exact Triangle.fromSector_defined quarter _ inside
  have value : region.1.val.eval point = (Triangle.fromSector quarter).eval (target.eval point) := by
    rewrite [region.1.property]
    exact (RationalMap.compose_eval _ _ _ defined inverseDefined).trans
      (congrArg (fun map : RationalMap => map.eval (target.eval point)) inverse.property)
  exact (congrArg (fun source => (Triangle.toSector quarter).eval source) value).trans
    (Triangle.toSector_fromSector quarter _ inside)

/-- The retained native triangle cell has its original target-triangle image under the same phi map. -/
public theorem nativeTriangle_image (face : Fin 8) (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    (Triangle.toSector (Cells.quadrant face)).eval ((nativeRegionMap (face, 0)).eval point) =
      (Curvature.triangleMaps.get (Cells.quadrant face)).eval point := by
  have defined : (Curvature.triangleMaps.get (Cells.quadrant face)).Defined point := by
    rewrite [Curvature.triangle_original]
    exact Triangle.Radial.Map.defined _ _
  exact preimage_region_image (Cells.quadrant face) (areaCaches.get (Cells.quadrant face)).1
    (triangleRegion (Cells.quadrant face)) point defined
    (Triangle.Integral.contains (Curvature.triangle_original (Cells.quadrant face)) point inside).1

/-- The retained native cap cell has its original target-cap image under the same phi map. -/
public theorem nativeCap_image (face : Fin 8) (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    (Triangle.toSector (Cells.quadrant face)).eval ((nativeRegionMap (face, 1)).eval point) =
      (capMaps (Cells.quadrant face)).eval point := by
  have defined : (capMaps (Cells.quadrant face)).Defined point := by
    rewrite [cap_original]
    exact Cap.Map.defined _ _
  exact preimage_region_image (Cells.quadrant face) (areaCaches.get (Cells.quadrant face)).1
    (capRegion (Cells.quadrant face)) point defined
    (Cap.Integral.contains (preparations.get (Cells.quadrant face))
      (cap_original (Cells.quadrant face)) point inside).1

/-- Equal physical images give equality in the same genuine nonlinear reference chart. -/
private theorem nativeRegion_physical_equal (face : Fin 8) (first last : Fin 2)
    (firstPoint lastPoint : Point Rational)
    (firstInside : Box.unit.Contains ⟨firstPoint.x, firstPoint.y⟩)
    (lastInside : Box.unit.Contains ⟨lastPoint.x, lastPoint.y⟩)
    (same : nativeRegionPosition face ((nativeRegionMap (face, first)).eval firstPoint) =
      nativeRegionPosition face ((nativeRegionMap (face, last)).eval lastPoint)) :
    (nativeRegionMap (face, first)).eval firstPoint = (nativeRegionMap (face, last)).eval lastPoint :=
  (((nativeRegionChart face).coordinates_position _
    (nativeRegion_inside face first firstPoint firstInside).2).symm.trans
      (congrArg (nativeRegionCoordinates face) same)).trans
        ((nativeRegionChart face).coordinates_position _
          (nativeRegion_inside face last lastPoint lastInside).2)

/-- The native triangle's open scale range is disjoint from the whole retained native cap cell. -/
private theorem nativeRegion_native_interiors_disjoint (face : Fin 8) (trianglePoint capPoint : Point Rational)
    (triangleInside : Box.unit.Contains ⟨trianglePoint.x, trianglePoint.y⟩)
    (capInside : Box.unit.Contains ⟨capPoint.x, capPoint.y⟩) (scaleUpper : trianglePoint.x < 1) :
    (nativeRegionMap (face, 0)).eval trianglePoint ≠ (nativeRegionMap (face, 1)).eval capPoint := by
  intro same
  have targetSame := ((nativeTriangle_image face trianglePoint triangleInside).symm.trans
    (congrArg (fun point => (Triangle.toSector (Cells.quadrant face)).eval point) same)).trans
      (nativeCap_image face capPoint capInside)
  rewrite [Curvature.triangle_original, cap_original] at targetSame
  exact Sector.Dissection.interiors_disjoint (preparations.get (Cells.quadrant face))
    trianglePoint capPoint triangleInside capInside scaleUpper targetSame

/-- The native triangle's open scale range is physically disjoint from the whole retained cap cell. -/
public theorem nativeRegion_interiors_disjoint (face : Fin 8) (trianglePoint capPoint : Point Rational)
    (triangleInside : Box.unit.Contains ⟨trianglePoint.x, trianglePoint.y⟩)
    (capInside : Box.unit.Contains ⟨capPoint.x, capPoint.y⟩) (scaleUpper : trianglePoint.x < 1) :
    nativeRegionPosition face ((nativeRegionMap (face, 0)).eval trianglePoint) ≠
      nativeRegionPosition face ((nativeRegionMap (face, 1)).eval capPoint) := by
  intro same
  exact nativeRegion_native_interiors_disjoint face trianglePoint capPoint triangleInside capInside scaleUpper
    (nativeRegion_physical_equal face 0 1 trianglePoint capPoint triangleInside capInside same)

/-- Each noncollapsed native cell has unique parameters through its original inverse. -/
private theorem nativeRegion_native_parameters_unique (face : Fin 8) (cell : Fin 2) (first last : Point Rational)
    (firstInside : Box.unit.StrictContains ⟨first.x, first.y⟩)
    (lastInside : Box.unit.StrictContains ⟨last.x, last.y⟩)
    (nativeSame : (nativeRegionMap (face, cell)).eval first =
      (nativeRegionMap (face, cell)).eval last) : first = last := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · have targetSame := ((nativeTriangle_image face first firstInside.contains).symm.trans
      (congrArg (fun point => (Triangle.toSector (Cells.quadrant face)).eval point) nativeSame)).trans
        (nativeTriangle_image face last lastInside.contains)
    have inverse (point : Point Rational) (nonzero : point.x ≠ 0) :
        Triangle.Radial.coordinates (Cells.quadrant face)
          ((Curvature.triangleMaps.get (Cells.quadrant face)).eval point) = point := by
      rewrite [Curvature.triangle_original]
      exact Triangle.Radial.Map.coordinates_eval _ point nonzero
    exact (inverse first firstInside.1.ne').symm.trans
      ((congrArg (Triangle.Radial.coordinates (Cells.quadrant face)) targetSame).trans
        (inverse last lastInside.1.ne'))
  · have targetSame := ((nativeCap_image face first firstInside.contains).symm.trans
      (congrArg (fun point => (Triangle.toSector (Cells.quadrant face)).eval point) nativeSame)).trans
        (nativeCap_image face last lastInside.contains)
    have inverse (point : Point Rational) (inside : Box.unit.StrictContains ⟨point.x, point.y⟩) :
        Cap.coordinates (Cells.quadrant face) ((capMaps (Cells.quadrant face)).eval point) = point := by
      rewrite [cap_original]
      exact Cap.Map.coordinates_eval (preparations.get (Cells.quadrant face)) point
        inside.1 inside.2.1.le inside.2.2.1 inside.2.2.2.le
    exact (inverse first firstInside).symm.trans
      ((congrArg (Cap.coordinates (Cells.quadrant face)) targetSame).trans (inverse last lastInside))

/-- Each noncollapsed cell has unique parameters through its original inverse and physical chart. -/
public theorem nativeRegion_parameters_unique (face : Fin 8) (cell : Fin 2) (first last : Point Rational)
    (firstInside : Box.unit.StrictContains ⟨first.x, first.y⟩)
    (lastInside : Box.unit.StrictContains ⟨last.x, last.y⟩)
    (same : nativeRegionPosition face ((nativeRegionMap (face, cell)).eval first) =
      nativeRegionPosition face ((nativeRegionMap (face, cell)).eval last)) : first = last :=
  nativeRegion_native_parameters_unique face cell first last firstInside lastInside
    (nativeRegion_physical_equal face cell cell first last firstInside.contains lastInside.contains same)

/-- The original triangle and cap cells have disjoint native interiors on each face. -/
private theorem nativeRegion_native_cells_disjoint :
    CellDisjoint (fun _ point => point) (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord := by
  intro first _ last _ different sameFace
  rcases first with ⟨face, firstCell⟩
  rcases last with ⟨lastFace, lastCell⟩
  change face = lastFace at sameFace
  cases sameFace
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) firstCell with rfl | rfl
  · rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) lastCell with rfl | rfl
    · exact False.elim (different rfl)
    · intro firstPoint firstInside _ lastPoint lastInside _ same
      exact nativeRegion_native_interiors_disjoint face firstPoint lastPoint firstInside.contains lastInside.contains
        firstInside.2.1 same
  · rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) lastCell with rfl | rfl
    · intro firstPoint firstInside _ lastPoint lastInside _ same
      exact nativeRegion_native_interiors_disjoint face lastPoint firstPoint lastInside.contains firstInside.contains
        lastInside.2.1 same.symm
    · exact False.elim (different rfl)

/-- The original native cells have injective open-box parameter maps. -/
private theorem nativeRegion_native_cells_injective :
    CellInjective (fun _ point => point) (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord := by
  intro cell _ first last firstInside _ lastInside _ same
  exact nativeRegion_native_parameters_unique cell.1 cell.2 first last firstInside lastInside same

/-- The original charts transport native separation to the same physical face cells. -/
public theorem nativeRegion_cells_disjoint :
    CellDisjoint nativeRegionPosition (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord := by
  apply Chart.cellDisjoint nativeRegionChart
  · intro cell _ point inside
    exact nativeRegion_inside cell.1 cell.2 point inside
  · exact nativeRegion_native_cells_disjoint

/-- The original charts transport native parameter injectivity to their physical cells. -/
public theorem nativeRegion_cells_injective :
    CellInjective nativeRegionPosition (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord := by
  apply Chart.cellInjective nativeRegionChart
  · intro cell _ point inside
    exact nativeRegion_inside cell.1 cell.2 point inside
  · exact nativeRegion_native_cells_injective

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
