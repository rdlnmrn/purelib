module

meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.Point.Determinant

import Purelib.Integration.Program.Comparison
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Approximation.Gaussian.Equivalence

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Jets

/-!
# Reference Curved Phi Curvature on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Seams
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows.Weights

/-- The original chronological six observations index their actual productive and geometric whole. -/
public abbrev AngularFold (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  Sum.ObservedFold (fun index => (imageAngularObservation quarter images scans sources index).output)
    (fun index => (imageAngularObservation quarter images scans sources index).geometric) Ordinary.TangentWord.order

/-- Adopt a whole angular fold before constructing its missing six-head fold from the same original observations. -/
public def prepareAngularFold (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (cached : Option (AngularFold quarter images scans sources)) : AngularFold quarter images scans sources :=
  match cached with
  | some completed => completed
  | none => Sum.observedFold
      (fun index => (imageAngularObservation quarter images scans sources index).output)
      (fun index => (imageAngularObservation quarter images scans sources index).geometric)
      (fun index => (imageAngularObservation quarter images scans sources index).comparison) Ordinary.TangentWord.order

/-- A completed six-word fold retains its entire original productive head, geometric stream and controller. -/
public theorem prepareAngularFold_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (completed : AngularFold quarter images scans sources) :
    prepareAngularFold quarter images scans sources (some completed) = completed := (rfl)

/-- The absent fold is exactly one original ordered fold of the same complete six observations. -/
private theorem prepareAngularFold_original (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) : prepareAngularFold quarter images scans sources none =
      Sum.observedFold (fun index => (imageAngularObservation quarter images scans sources index).output)
        (fun index => (imageAngularObservation quarter images scans sources index).geometric)
        (fun index => (imageAngularObservation quarter images scans sources index).comparison)
        Ordinary.TangentWord.order := by rfl

/-- The exact original six occurrences regroup into the native sides followed by the three exteriors. -/
public theorem angular_group_order : List.Perm Ordinary.TangentWord.order ([0, 2, 4, 1, 3, 5] : List (Fin 6)) := by
  let checked := Permutation.certify ([0, 1, 2, 3, 4, 5] : List (Fin 6)) [0, 2, 4, 1, 3, 5]
  have success : (match checked with | .ok _ => true | .error _ => false) = true := by decide
  cases outcome : checked with
  | ok certificate => exact certificate.permutation
  | error invalid => rewrite [outcome] at success; cases success

/-- The same retained native-side whole has one original canonical-quarter source meaning. -/
public def native_angular_quarter (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (native : NativeAngularMeaning quarter images scans sources) :
    NamedEquivalent (nativeAngularWhole quarter images scans sources native).name
      (Realized.Canonical.canonicalHeads 0).name := by
  have cancelled := equivalent_neg_of_add_zero SideSources.arcHead Phase.Readings.kernelHead
    (CutMaps.Source.Descending.cancellation quarter)
  exact (nativeAngularMeaning quarter images scans sources native).trans
    (cancelled.symm.trans (Phase.Readings.canonicalMeanings.get 0).symm)

/-- The three original exterior controllers retain their exact angular and canonical head owners. -/
public abbrev ExteriorAngularMeanings (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  DependentVector (fun side : Fin 3 => NamedEquivalent
    (imageAngularObservation quarter images scans sources (exteriorSlot side)).output.name
    (Realized.Canonical.canonicalHeads (exteriorQuarter quarter side)).name)

/-- Each retained exterior comparison adopts its original canonical-quarter cycle controller. -/
public def exterior_angular_quarter (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (exteriors : ExteriorAngularMeanings quarter images scans sources) (side : Fin 3) :
    NamedEquivalent (imageAngularObservation quarter images scans sources (exteriorSlot side)).output.name
      (Realized.Canonical.canonicalHeads side.succ).name :=
  (exteriors.get side).trans
    ((quarterMeanings.get (exteriorQuarter quarter side)).symm.trans (quarterMeanings.get side.succ))

/-- Genuine retained source meanings identify the same chronological six-angular whole with one original period.

The supplied whole and native subwhole remain operands. Only the missing
reordered whole and exterior subfold are formed from the saved heads; the
original geometric comparisons transport the actual finite permutation.
Native cancellation and the three genuine exterior controllers then read
the original four-quarter period. No count or period identity is assumed.
-/
@[expose] public def angular_period (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (whole : AngularFold quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources) :
    NamedEquivalent whole.value.name Realized.Canonical.canonicalFolds.1.name := by
  let heads (index : Fin 6) := (imageAngularObservation quarter images scans sources index).output
  let views (index : Fin 6) := (imageAngularObservation quarter images scans sources index).geometric
  let groupedWord : List (Fin 6) := [0, 2, 4, 1, 3, 5]
  let grouped := Sum.sumList (groupedWord.map heads)
  let groupedGeometry := Sum.geometricList (groupedWord.map views)
  let compared := Sum.equivalent_geometric_ofHeadComparisons heads views
    (fun index => (imageAngularObservation quarter images scans sources index).comparison)
    groupedWord grouped groupedGeometry rfl rfl
  let reordered := Sum.reordering_ofComparisons heads views angular_group_order
    whole.value grouped whole.geometric groupedGeometry whole.value_eq rfl whole.geometric_eq rfl
    whole.relation compared
  let exterior := Sum.sumList (([1, 3, 5] : List (Fin 6)).map heads)
  have nativeHeads : nativeAngularWhole quarter images scans sources native =
      Sum.sumList (([0, 2, 4] : List (Fin 6)).map heads) :=
    nativeAngularWhole_heads quarter images scans sources native
  let appended := Sum.append_ofObservations heads [0, 2, 4] [1, 3, 5]
    (nativeAngularWhole quarter images scans sources native) exterior grouped nativeHeads rfl rfl
  let zero := CoherentNamed.Coherence.exact 0
  have exteriorCompared : NamedEquivalent exterior.name
      (Sum.sumList [Realized.Canonical.canonicalHeads 1, Realized.Canonical.canonicalHeads 2,
        Realized.Canonical.canonicalHeads 3]).name :=
    coherentAdd_respects _ _ _ _ (exterior_angular_quarter quarter images scans sources exteriors 0)
      (coherentAdd_respects _ _ _ _ (exterior_angular_quarter quarter images scans sources exteriors 1)
        (coherentAdd_respects _ _ zero zero (exterior_angular_quarter quarter images scans sources exteriors 2)
          (NamedEquivalent.refl zero.name)))
  have complete : NamedEquivalent
      (CoherentNamed.add (nativeAngularWhole quarter images scans sources native) exterior).name
      Realized.Canonical.canonicalFolds.1.name :=
    coherentAdd_respects _ _ _ _ (native_angular_quarter quarter images scans sources native) exteriorCompared
  exact reordered.trans (appended.trans complete)

/-- The genuine source-period comparison retains the independently computed original scan readings. -/
private theorem angular_period_readings (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (cached : Option (AngularFold quarter images scans sources)) :
    ∃ _meaning : NamedEquivalent (prepareAngularFold quarter images scans sources cached).value.name
        Realized.Canonical.canonicalFolds.1.name,
      (Ordinary.TangentWord.order.map (fun index => (scans.get index).traversal.crossings)).foldl Int.add 0 = 1 ∧
        (Ordinary.TangentWord.order.map (fun index =>
          (images.get index).2.edge.doubledWinding)).foldl Int.add 0 = 4 :=
  ⟨angular_period quarter images scans sources
      (prepareAngularFold quarter images scans sources cached) native exteriors,
    source_count_one quarter (phaseRows.get quarter) images scans,
    source_raw_four quarter (phaseRows.get quarter) images scans⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Retain the positive native-curvature channels as the actual negatives of the original signed area wholes.

The original area programmes integrate negative native curvature on the
two genuine preimage regions. This arithmetic negation preserves both
original area outputs; no area programme or observation is constructed.
-/
public def positiveCurvatures : DependentVector (fun _ : Quadrant => CoherentNamed) :=
  .ofFn fun quarter => CoherentNamed.neg (areaWhole quarter)

/-- Read the same once-retained positive native-curvature channel at the original quadrant. -/
@[expose] public def positiveCurvature (quarter : Quadrant) : CoherentNamed := positiveCurvatures.get quarter

/-- The positive curvature channel is exactly the original operational negation of the negative-curvature whole. -/
public theorem positiveCurvature_original (quarter : Quadrant) :
    positiveCurvature quarter = CoherentNamed.neg (areaWhole quarter) :=
  DependentVector.ofFn_get _ quarter

/-- Genuine signed area and native boundary comparisons identify positive curvature with the same angular subwhole. -/
private def positive_curvature_native (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (native : NativeAngularMeaning quarter images scans sources) :
    NamedEquivalent (positiveCurvature quarter).name
      (nativeAngularWhole quarter images scans sources native).name :=
  (coherentNeg_respects_ofCaches (areaWhole quarter) Curvature.Signed.SideSources.arcHead
    (positiveCurvature quarter) (CoherentNamed.neg Curvature.Signed.SideSources.arcHead)
    (positiveCurvature_original quarter) rfl
    ((area_boundary_compared quarter).trans (connectionWhole_arc quarter))).trans
      (nativeAngularMeaning quarter images scans sources native).symm

/-- The actual six-source whole regroups into its supplied native and exterior subwholes.

Only the genuine finite arithmetic permutation is used. The chronological
word, both supplied subwholes, original geometric fold and all completed
observation controllers remain operands; no physical path is reordered.
-/
@[expose] public def angular_grouped (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (whole : AngularFold quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output))) :
    NamedEquivalent whole.value.name
      (CoherentNamed.add (nativeAngularWhole quarter images scans sources native) exterior).name := by
  let heads (index : Fin 6) := (imageAngularObservation quarter images scans sources index).output
  let views (index : Fin 6) := (imageAngularObservation quarter images scans sources index).geometric
  let groupedWord : List (Fin 6) := [0, 2, 4, 1, 3, 5]
  let grouped := Sum.sumList (groupedWord.map heads)
  let groupedGeometry := Sum.geometricList (groupedWord.map views)
  let compared := Sum.equivalent_geometric_ofHeadComparisons heads views
    (fun index => (imageAngularObservation quarter images scans sources index).comparison)
    groupedWord grouped groupedGeometry rfl rfl
  let reordered := Sum.reordering_ofComparisons heads views angular_group_order
    whole.value grouped whole.geometric groupedGeometry whole.value_eq rfl whole.geometric_eq rfl
    whole.relation compared
  have nativeHeads : nativeAngularWhole quarter images scans sources native =
      Sum.sumList (([0, 2, 4] : List (Fin 6)).map heads) :=
    nativeAngularWhole_heads quarter images scans sources native
  let appended := Sum.append_ofObservations heads [0, 2, 4] [1, 3, 5]
    (nativeAngularWhole quarter images scans sources native) exterior grouped nativeHeads exteriorOriginal rfl
  exact reordered.trans appended

/-- Positive native curvature and the three actual exterior source outputs give the same retained period.

The original signed area comparison first supplies the positive native
angular subwhole. Its genuine six-source regrouping then consumes the
original angular-period comparison. All area, native, exterior, whole-word
and canonical period owners remain distinct retained operands; no total
curvature, winding, Euler or source-period equality is a premise.
-/
private def curvature_exterior_period (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (whole : AngularFold quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output))) :
    NamedEquivalent (CoherentNamed.add (positiveCurvature quarter) exterior).name
      Realized.Canonical.canonicalFolds.1.name :=
  (coherentAdd_respects (positiveCurvature quarter) (nativeAngularWhole quarter images scans sources native)
    exterior exterior (positive_curvature_native quarter images scans sources native)
    (NamedEquivalent.refl exterior.name)).trans
      ((angular_grouped quarter images scans sources whole native exterior exteriorOriginal).symm.trans
        (angular_period quarter images scans sources whole native exteriors))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (opposite)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The actual corner keeps its original native mesh vertex and position label. -/
@[expose] public def nativeVertex (quarter : Quadrant) (position : Fin 3) : Point Rational :=
  (Reference.inputs (Cells.primaryFace quarter)).points position

/-- The original phase endpoint lookup reads that same original mesh vertex. -/
public theorem phase_vertex_readback (quarter : Quadrant) (position : Fin 3) :
    (phaseVertices.get quarter).get position =
      (⟨(nativeVertex quarter position).x, (nativeVertex quarter position).y⟩ : Canonical) :=
  (congrArg (fun values : VectorData Canonical 3 => values.get position)
    (DependentVector.ofFn_get (fun selected : Quadrant => vectorOfFn (phaseVertex selected)) quarter)).trans
      (vectorOfFn_apply _ position)

/-- The original native mesh vertices are precisely the origin and the two directed quadrant axes. -/
public theorem native_vertex_values (quarter : Quadrant) (position : Fin 3) :
    nativeVertex quarter position =
      if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then Quadrant.axis quarter
      else Quadrant.axis (Quadrant.next quarter) := by
  have original := (phase_vertex_readback quarter position).symm
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) position with rfl | rfl | rfl
  · have actual := original.trans (phase_endpoint_values quarter).1
    exact Point.ext (congrArg Basic.re actual) (congrArg Basic.im actual)
  · have actual := original.trans (phase_endpoint_values quarter).2.1
    exact Point.ext (congrArg Basic.re actual) (congrArg Basic.im actual)
  · have actual := original.trans (phase_endpoint_values quarter).2.2
    exact Point.ext (congrArg Basic.re actual) (congrArg Basic.im actual)

/-- Every original native positional differential has the same actual affine phase point and velocity. -/
public theorem native_phase_jets (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (nativeSide quarter side).2.1.chartPoint time = phasePoint quarter side time ∧
      (nativeSide quarter side).2.1.chartTangent time = phaseVelocity quarter side := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
  · exact outgoing_phase_jets quarter time
  · exact chord_phase_jets quarter time
  · exact returning_phase_jets quarter time

/-- The proper side start is its original mesh vertex and its stop is the next original mesh vertex. -/
public theorem native_side_vertices (quarter : Quadrant) (side : Fin 3) :
    (nativeSide quarter side).2.1.chartPoint 0 = nativeVertex quarter side ∧
      (nativeSide quarter side).2.1.chartPoint 1 = nativeVertex quarter (Occurrence.nextPosition side) := by
  have first := phase_vertex_readback quarter side
  have last := phase_vertex_readback quarter (Occurrence.nextPosition side)
  constructor
  · apply (native_phase_jets quarter side 0).1.trans
    dsimp only [phasePoint, Affine.line]
    rewrite [first, last]
    apply Point.ext <;> simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  · apply (native_phase_jets quarter side 1).1.trans
    dsimp only [phasePoint, Affine.line]
    rewrite [first, last]
    apply Point.ext <;> simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- The same native side's actual start velocity supplies its outgoing corner ray. -/
@[expose] public def nativeOutgoing (quarter : Quadrant) (position : Fin 3) : Point Rational :=
  (nativeSide quarter position).2.1.chartTangent 0

/-- The actual previous side's opposite terminal velocity supplies the incoming corner ray. -/
@[expose] public def nativeIncoming (quarter : Quadrant) (position : Fin 3) : Point Rational :=
  opposite ((nativeSide quarter (Occurrence.previousPosition position)).2.1.chartTangent 1)

/-- True retained side jets give the three outgoing and negative-incoming native vectors. -/
public theorem native_ray_values (quarter : Quadrant) (position : Fin 3) :
    nativeOutgoing quarter position = Quadrant.rotate quarter
      (if position.val = 0 then ⟨1, 0⟩ else if position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩) ∧
      nativeIncoming quarter position = Quadrant.rotate quarter
        (if position.val = 0 then ⟨0, 1⟩ else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩) := by
  have outgoing := (native_phase_jets quarter position 0).2
  have incoming := congrArg opposite (native_phase_jets quarter (Occurrence.previousPosition position) 1).2
  refine ⟨outgoing.trans ?_, incoming.trans ?_⟩
  all_goals
    dsimp only [phaseVelocity]
    rewrite [phase_vertex_readback, phase_vertex_readback]
    simp only [-eq_self, -iff_self, native_vertex_values]
    clear outgoing incoming
    rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) position with rfl | rfl | rfl
    all_goals
      dsimp only [Occurrence.nextPosition, Occurrence.previousPosition]
      rcases (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3)
        quarter with rfl | rfl | rfl | rfl <;> decide

/-- The native corner rays have their genuine positive unit coordinate determinant. -/
private theorem native_ray_orientation (quarter : Quadrant) (position : Fin 3) :
    0 < positionDeterminant (nativeOutgoing quarter position) (nativeIncoming quarter position) := by
  rewrite [(native_ray_values quarter position).1, (native_ray_values quarter position).2]
  exact (by decide : ∀ (quarter : Quadrant) (position : Fin 3),
    0 < positionDeterminant
      (Quadrant.rotate quarter
        (if position.val = 0 then ⟨1, 0⟩ else if position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩))
      (Quadrant.rotate quarter
        (if position.val = 0 then ⟨0, 1⟩ else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩))) quarter position

/-- Each original native vertex belongs to the actual admitted triangle through its proper side start. -/
public theorem native_vertex_inside (quarter : Quadrant) (position : Fin 3) :
    Sector.Triangle.Contains quarter (nativeVertex quarter position) :=
  Eq.ndrec (motive := fun point => Sector.Triangle.Contains quarter point)
    (native_side_inside quarter position 0 (by decide) (by decide)) (native_side_vertices quarter position).1

/-- The certified compact field is admitted at the original native vertex. -/
public theorem native_vertex_admitted (quarter : Quadrant) (row : Row quarter) (position : Fin 3) :
    (compactMetrics.get quarter).Admitted (nativeVertex quarter position) :=
  compact_admitted quarter row _ (native_vertex_inside quarter position)

set_option genInjectivity false in
/-- Original corner caches retain their actual vertex metric, common-parameter map, frame and two side rays. -/
public structure NativeCorner (quarter : Quadrant) (row : Row quarter) (position : Fin 3) where
  /-- The pointwise differential of the compact metric at the native vertex. -/
  data : Field.Differential (compactMetrics.get quarter) (nativeVertex quarter position)
    (native_vertex_admitted quarter row position)
  /-- The local common-parameter map from the vertex metric determinant to unit parameter. -/
  change : Pair.ParameterMap Rational data.form.determinant 1
  /-- The retained parameter map equals the compact density parameter map at the vertex. -/
  change_eq : change = (compact_density_on quarter).parameterMap data (native_vertex_inside quarter position)
  /-- The Gram frame associated with the vertex metric and retained parameter map. -/
  frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational)
  /-- The metric corner spanned by the outgoing and incoming side rays at the vertex. -/
  corner : Metric.Corner data.form (nativeVertex quarter position)
    ⟨(nativeVertex quarter position).x + (nativeOutgoing quarter position).x,
      (nativeVertex quarter position).y + (nativeOutgoing quarter position).y⟩
    ⟨(nativeVertex quarter position).x + (nativeIncoming quarter position).x,
      (nativeVertex quarter position).y + (nativeIncoming quarter position).y⟩

/-- Adopt a supplied complete native corner before computing only missing point values, frame and metric turn.

The original metric expression bank supplies the vertex differential.
The same local determinant density supplies its parameter map and frame;
no globally positive source density or replacement face metric is used.
-/
public def prepareNativeCorner (quarter : Quadrant) (row : Row quarter) (banks : SourceExpressions quarter row)
    (position : Fin 3) (cached : Option (NativeCorner quarter row position)) : NativeCorner quarter row position :=
  match cached with
  | some retained => retained
  | none =>
    let data := Field.Differential.ofPoint banks.1 _ (native_vertex_admitted quarter row position)
    let change := (compact_density_on quarter).parameterMap data (native_vertex_inside quarter position)
    let frame := (compact_density_on quarter).frameOfMap data (native_vertex_inside quarter position) change
      ((compact_density_on quarter).parameterMap_factor data (native_vertex_inside quarter position))
    let corner := Metric.Corner.ofRays data.form (nativeVertex quarter position)
      (nativeOutgoing quarter position) (nativeIncoming quarter position) (native_ray_orientation quarter position)
    ⟨data, change, rfl, frame, corner⟩

/-- Whole-corner adoption preserves the entire supplied point, parameter, frame and corner tuple. -/
private theorem prepareNativeCorner_saved (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (position : Fin 3) (retained : NativeCorner quarter row position) :
    prepareNativeCorner quarter row banks position (some retained) = retained := by rfl

set_option genInjectivity false in
/-- The three original vertex corners retained separately for each native quadrant.

Each entry delays its complete corner row. Reading a quadrant forces that row
once and preserves its original source-expression and phi-row owners.
-/
public structure NativeCornerRows where
  /-- Each saved thunk owns the three corners in its indexed quadrant. -/
  rows : DependentVector (fun quarter : Quadrant =>
    Thunk (DependentVector (fun position : Fin 3 => NativeCorner quarter (caches.2.get quarter) position)))

constructive_injectivity NativeCornerRows

/-- Read the retained corners for one quadrant, evaluating its saved row at most once. -/
@[expose] public def NativeCornerRows.get (corners : NativeCornerRows) (quarter : Quadrant) :
    DependentVector (fun position : Fin 3 => NativeCorner quarter (caches.2.get quarter) position) :=
  (corners.rows.get quarter).get

/-- Retain the native corner rows before any selected quadrant is evaluated. -/
@[expose] public def nativeCorners : NativeCornerRows :=
  ⟨.ofFn fun quarter => Thunk.mk fun _ => .ofFn fun position =>
    prepareNativeCorner quarter (caches.2.get quarter) (sourceExpressions.get quarter) position none⟩

/-- The sector view adopts the same cached corner with its original native point and affine germ endpoints. -/
@[expose] public def nativeSector (quarter : Quadrant) (position : Fin 3) :
    Metric.Sector ((nativeCorners.get quarter).get position).data.form :=
  Metric.Sector.ofCorner ((nativeCorners.get quarter).get position).corner

/-- The sector getter retains that original complete corner object. -/
private theorem nativeSector_original (quarter : Quadrant) (position : Fin 3) :
    (nativeSector quarter position).corner = ((nativeCorners.get quarter).get position).corner := by rfl

/-- These pointwise Gram values are the original phi pullback's three native vertex readings. -/
@[expose] public def nativeVertexForm (quarter : Quadrant) (position : Fin 3) : Gram Rational :=
  if position.val = 0 then Gram.ofCoefficients 4 0 4
  else if position.val = 1 then
    if quarter.val = 0 ∨ quarter.val = 2 then Gram.ofCoefficients 1 1 5 else Gram.ofCoefficients 5 (-1) 1
  else if quarter.val = 0 ∨ quarter.val = 2 then Gram.ofCoefficients 2 1 1 else Gram.ofCoefficients 1 (-1) 2

/-- The varying source metric, its actual chart and its original vertex retain the pointwise Gram readback. -/
private theorem native_original_vertex_form (quarter : Quadrant) (row : Row quarter) (position : Fin 3) :
    row.pullback.source.formAt (nativeVertex quarter position) = nativeVertexForm quarter position := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  have actual := Sector.Triangle.vertex_forms quarter expressions pullback
  rewrite [native_vertex_values]
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) position with rfl | rfl | rfl
  · exact actual.1
  · exact actual.2.1
  · exact actual.2.2

/-- The compact and original fields have the same Gram form at the retained vertex. -/
private theorem native_vertex_form (quarter : Quadrant) (row : Row quarter) (position : Fin 3) :
    (compactMetrics.get quarter).formAt (nativeVertex quarter position) = nativeVertexForm quarter position := by
  let point := nativeVertex quarter position
  have original := row.pullback.source_admitted
    (RationalMap.Differential.ofPoint row.expressions _
      (row_admitted quarter row _ (native_vertex_inside quarter position)))
    (metric_admitted _)
  have compact := native_vertex_admitted quarter row position
  have identities := compact_identities quarter row
  have forms : row.pullback.source.formAt point = (compactMetrics.get quarter).formAt point := by
    apply Gram.eq_of_matrix_eq
    apply Purelib.LinearAlgebra.Coordinates2.Matrix.ext
    · exact identities.1.eval _ original.1.1 compact.1.1
    · exact identities.2.1.eval _ original.1.2.1 compact.1.2.1
    · exact identities.2.1.eval _ original.1.2.1 compact.1.2.1
    · exact identities.2.2.eval _ original.1.2.2 compact.1.2.2
  exact forms.symm.trans (native_original_vertex_form quarter row position)

/-- The compact vertex Gram reading is the exact form in the same original native corner cache. -/
public theorem nativeCorner_form_eq (quarter : Quadrant) (position : Fin 3) :
    ((nativeCorners.get quarter).get position).data.form = nativeVertexForm quarter position :=
  (((nativeCorners.get quarter).get position).data.form_eq).trans
    (native_vertex_form quarter (caches.2.get quarter) position)

/-- The actual cached native corner still stores its original outgoing and negative-incoming side derivatives. -/
public theorem native_corner_rays (quarter : Quadrant) (row : Row quarter) (position : Fin 3)
    (cached : NativeCorner quarter row position) :
    cached.corner.left = nativeOutgoing quarter position ∧
      cached.corner.right = nativeIncoming quarter position := by
  constructor
  · apply cached.corner.left_eq.trans
    apply Point.ext <;> dsimp only [Point.Vector.displacement] <;> ring1
  · apply cached.corner.right_eq.trans
    apply Point.ext <;> dsimp only [Point.Vector.displacement] <;> ring1

/-- The genuine pointwise pulled Gram forms pair the true native vertex rays orthogonally. -/
private theorem native_vertex_pairing (quarter : Quadrant) (position : Fin 3) :
    (nativeVertexForm quarter position).pairing
      (Quadrant.rotate quarter
        (if position.val = 0 then ⟨1, 0⟩ else if position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩))
      (Quadrant.rotate quarter
        (if position.val = 0 then ⟨0, 1⟩ else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩)) = 0 :=
  (by decide : ∀ (quarter : Quadrant) (position : Fin 3),
    (nativeVertexForm quarter position).pairing
      (Quadrant.rotate quarter
        (if position.val = 0 then ⟨1, 0⟩ else if position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩))
      (Quadrant.rotate quarter
        (if position.val = 0 then ⟨0, 1⟩ else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩)) = 0) quarter position

/-- The same original native corner's actual metric turn has zero real component. -/
private theorem native_corner_real (quarter : Quadrant) (row : Row quarter) (position : Fin 3)
    (cached : NativeCorner quarter row position) : cached.corner.turn.re = 0 := by
  let corner := cached.corner
  have turn := congrArg (fun value : Pair Rational cached.data.form.determinant => value.re) corner.turn_eq
  have rays := native_corner_rays quarter row position cached
  have pairs := congrArg₂ (fun left right : Point Rational => cached.data.form.pairing left right) rays.1 rays.2
  have form := congrArg (fun value : Gram Rational =>
    value.pairing (nativeOutgoing quarter position) (nativeIncoming quarter position))
    (cached.data.form_eq.trans (native_vertex_form quarter row position))
  have coordinates := congrArg₂ (fun left right : Point Rational =>
    (nativeVertexForm quarter position).pairing left right)
    (native_ray_values quarter position).1 (native_ray_values quarter position).2
  exact turn.trans (pairs.trans (form.trans (coordinates.trans (native_vertex_pairing quarter position))))

/-- The retained local common-parameter map keeps its actual positive source density factor. -/
public theorem native_corner_factor_positive (quarter : Quadrant) (row : Row quarter) (position : Fin 3)
    (cached : NativeCorner quarter row position) : 0 < cached.change.factor := by
  rewrite [cached.change_eq, (compact_density_on quarter).parameterMap_factor]
  exact (compact_density_on quarter).density_positive _ (native_vertex_admitted quarter row position)
    (native_vertex_inside quarter position)

/-- A native corner's actual local parameter map carries its full positive lift to the genuine quarter in parameter one.

True source Gram and side-ray readbacks prove orthogonality. The retained
corner orientation and the same local positive density fix the positive
imaginary direction, while its original positive corner lift retains zero
complete-turn winding. No endpoint-only integer inference is used.
-/
private theorem native_corner_quarter (quarter : Quadrant) (row : Row quarter) (position : Fin 3)
    (cached : NativeCorner quarter row position) :
    Lifted.transport cached.change (native_corner_factor_positive quarter row position cached) (by decide)
      (cached.corner.lifted cached.data.positive) =
        Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
  let corner := cached.corner
  let change := cached.change
  let factor := change.factor * corner.turn.im
  have positive : 0 < factor :=
    Arithmetic.mul_pos_direct (native_corner_factor_positive quarter row position cached) corner.oriented
  have actual : change.apply corner.turn = Pair.scale factor (⟨0, 1⟩ : Pair Rational 1) := by
    apply Pair.ext
    · change corner.turn.re = factor * 0
      exact (native_corner_real quarter row position cached).trans (Fraction.Field.mul_zero_direct factor).symm
    · change change.factor * corner.turn.im = factor * 1
      exact (Fraction.Field.mul_one_direct factor).symm
  have normalized := Direction.transport_ofPair change corner.turn corner.turn_ne_zero
  have same : Direction.ofPair (change.apply corner.turn) (change.apply_nonzero corner.turn corner.turn_ne_zero) =
      Direction.ofPair (Pair.scale factor (⟨0, 1⟩ : Pair Rational 1))
        (Direction.scale_nonzero factor positive _ (by decide)) :=
    Direction.ext (congrArg Direction.normalizedPair actual)
  have unit : Direction.ofPair (⟨0, 1⟩ : Pair Rational 1) (by decide) = Direction.imaginary := by decide
  apply Lifted.ext
  · exact normalized.trans (same.trans ((Direction.ofPair_scale factor positive _ (by decide)).trans unit))
  · rfl

set_option genInjectivity false in
/-- The transported native corner lifts, retained in separate quadrant rows. -/
public structure NativeCornerLiftRows where
  /-- Each thunk owns the original ordered three-lift row for its quadrant. -/
  rows : DependentVector (fun _ : Quadrant => Thunk (VectorData (Lifted 1) 3))

constructive_injectivity NativeCornerLiftRows

/-- Read the saved lift row for one quadrant, evaluating it at most once. -/
@[expose] public def NativeCornerLiftRows.get (lifts : NativeCornerLiftRows) (quarter : Quadrant) :
    VectorData (Lifted 1) 3 := (lifts.rows.get quarter).get

/-- Retain the three actual transported native-sector lifts for each selected quadrant. -/
@[expose] public def nativeCornerLifts : NativeCornerLiftRows :=
  ⟨.ofFn fun quarter => Thunk.mk fun _ => vectorOfFn fun position =>
    let cached := (nativeCorners.get quarter).get position
    Lifted.transport cached.change
      (native_corner_factor_positive quarter (caches.2.get quarter) position cached) (by decide)
      (cached.corner.lifted cached.data.positive)⟩

/-- A selected lift row reads the original corners and their actual parameter transports. -/
public theorem nativeCornerLifts_original (quarter : Quadrant) :
    nativeCornerLifts.get quarter = vectorOfFn (fun position =>
      let cached := (nativeCorners.get quarter).get position
      Lifted.transport cached.change
        (native_corner_factor_positive quarter (caches.2.get quarter) position cached) (by decide)
        (cached.corner.lifted cached.data.positive)) := by
  change ((DependentVector.ofFn (fun quarter : Quadrant => Thunk.mk fun _ => vectorOfFn fun position =>
    let cached := (nativeCorners.get quarter).get position
    Lifted.transport cached.change
      (native_corner_factor_positive quarter (caches.2.get quarter) position cached) (by decide)
      (cached.corner.lifted cached.data.positive))).get quarter).get = _
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Each original native vertex reads its actual complete quarter lift from that same retained corner cache. -/
private theorem nativeCornerLifts_quarter (quarter : Quadrant) (position : Fin 3) :
    (nativeCornerLifts.get quarter).get position =
      Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
  have original := congrArg (fun values : VectorData (Lifted 1) 3 => values.get position)
    (nativeCornerLifts_original quarter)
  exact (original.trans (vectorOfFn_apply _ position)).trans
    (native_corner_quarter quarter (caches.2.get quarter) position ((nativeCorners.get quarter).get position))

/-- The same corner-sector cache retains the original mesh incidence, metric and proper endpoint derivatives. -/
public theorem native_corner_assignment (quarter : Quadrant) (position : Fin 3) :
    let cached := (nativeCorners.get quarter).get position
    let sector := nativeSector quarter position
    sector.base = (Reference.inputs (Cells.primaryFace quarter)).points position ∧
      cached.data.form = (caches.2.get quarter).pullback.source.formAt sector.base ∧
      (nativeSide quarter position).2.1.chartPoint 0 = sector.base ∧
      (nativeSide quarter (Occurrence.previousPosition position)).2.1.chartPoint 1 = sector.base ∧
      sector.corner.left = (nativeSide quarter position).2.1.chartTangent 0 ∧
      sector.corner.right = opposite
        ((nativeSide quarter (Occurrence.previousPosition position)).2.1.chartTangent 1) := by
  intro cached sector
  have previous := (native_side_vertices quarter (Occurrence.previousPosition position)).2.trans
    (congrArg (nativeVertex quarter) (Occurrence.next_previous_position position))
  exact ⟨rfl, cached.data.form_eq.trans ((native_vertex_form quarter (caches.2.get quarter) position).trans
    (native_original_vertex_form quarter (caches.2.get quarter) position).symm),
    (native_side_vertices quarter position).1, previous,
    native_corner_rays quarter (caches.2.get quarter) position cached⟩

/-- The chronological stationary exterior is based at the actual following native corner vertex. -/
public theorem native_exterior_incidence (quarter : Quadrant) (side : Fin 3) :
    ((positionMaps quarter).1.get (exteriorSlot side)).eval (⟨0, 0⟩ : Point Rational) =
      nativeVertex quarter (Occurrence.nextPosition side) := by
  have actual := (position_maps quarter (exteriorSlot side) 0).2.2.1
  apply actual.trans
  rewrite [native_vertex_values]
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl <;> rfl

/-- The independently scanned stationary source exterior complements its same true native corner lift. -/
private theorem native_exterior_lift (quarter : Quadrant) (side : Fin 3)
    (actual : Image quarter (exteriorSlot side) false)
    (scan : Path.Winding.Comparison actual.2.edge 1) :
    (nativeCornerLifts.get quarter).get (Occurrence.nextPosition side) =
      Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1)) scan.traversal.turn.inverse := by
  have original : (rayScan quarter (exteriorSlot side)).traversal.turn =
      Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) := by
    have transported := Path.Winding.Comparison.cast_turn (ray_edge quarter (exteriorSlot side)).symm
      (Ordinary.TangentWord.comparison quarter (exteriorSlot side))
    apply transported.trans
    have turns := Ordinary.TangentWord.turns quarter
    rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
    · exact turns.2.1
    · exact turns.2.2.2.1
    · exact turns.2.2.2.2.2
  have exterior := (exterior_readings quarter side actual scan).1.symm.trans original
  rewrite [nativeCornerLifts_quarter, exterior]
  apply Lifted.ext <;> decide

/-- The original cached half and two negative channels pay the same finite corner-complement arithmetic. -/
private def corner_complement_meaning (half quarter exterior negativeExterior negativeQuarter : CoherentNamed)
    (halfOriginal : half = CoherentNamed.add quarter quarter)
    (negativeExteriorOriginal : negativeExterior = CoherentNamed.neg exterior)
    (negativeQuarterOriginal : negativeQuarter = CoherentNamed.neg quarter)
    (read : NamedEquivalent exterior.name quarter.name) :
    NamedEquivalent (CoherentNamed.add half negativeExterior).name quarter.name := by
  have replaced := Congruence.coherentAdd_respects half half negativeExterior negativeQuarter
    (NamedEquivalent.refl _) (coherentNeg_respects_ofCaches exterior quarter negativeExterior negativeQuarter
      negativeExteriorOriginal negativeQuarterOriginal read)
  have zero : NamedEquivalent (CoherentNamed.add quarter negativeQuarter).name
      (CoherentNamed.Coherence.exact 0).name :=
    Neg.coherentAdd_neg_right_ofCaches quarter negativeQuarter negativeQuarterOriginal
  have cancelled := (Add.coherentAdd_assoc quarter quarter negativeQuarter).trans
    (Add.addRightZero quarter (CoherentNamed.add quarter negativeQuarter) zero)
  let retained := Eq.ndrec (a := CoherentNamed.add quarter quarter)
    (motive := fun actualHalf : CoherentNamed => NamedEquivalent
    (CoherentNamed.add actualHalf negativeQuarter).name quarter.name) cancelled halfOriginal.symm
  exact replaced.trans retained

/-- The one original reference quarter supplies the shared actual negative channel for all native corner comparisons. -/
private def nativeNegativeQuarter := CoherentNamed.neg (Realized.Canonical.canonicalHeads 0)

/-- The original half unit minus the same actual exterior output reads its true native quarter source. -/
private def native_corner_source (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Path.Winding.Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (exteriors : DependentVector (fun side : Fin 3 => NamedEquivalent
      (imageAngularObservation quarter images scans sources (exteriorSlot side)).output.name
      (Realized.Canonical.canonicalHeads (exteriorQuarter quarter side)).name))
    (position : Fin 3) :=
  let side := Occurrence.previousPosition position
  let exterior := (imageAngularObservation quarter images scans sources (exteriorSlot side)).output
  let quarterUnit := Realized.Canonical.canonicalHeads 0
  let negativeExterior := CoherentNamed.neg exterior
  let head := CoherentNamed.add Weights.Euler.half negativeExterior
  let read := (exteriors.get side).trans (Weights.quarterMeanings.get (exteriorQuarter quarter side)).symm
  let meaning := corner_complement_meaning Weights.Euler.half quarterUnit exterior negativeExterior
    nativeNegativeQuarter rfl rfl rfl read
  (⟨head, ⟨meaning, rfl⟩⟩ : (head : CoherentNamed) ×
    {_meaning : NamedEquivalent head.name quarterUnit.name //
      head = CoherentNamed.add Weights.Euler.half (CoherentNamed.neg exterior)})

/-- Retain the three genuine corner arithmetic heads and their complete source controllers once in vertex order. -/
private def nativeCornerSources (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Path.Winding.Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (exteriors : DependentVector (fun side : Fin 3 => NamedEquivalent
      (imageAngularObservation quarter images scans sources (exteriorSlot side)).output.name
      (Realized.Canonical.canonicalHeads (exteriorQuarter quarter side)).name)) :=
  DependentVector.ofFn (native_corner_source quarter images scans sources exteriors)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- The actual three corner-source payloads retain their original vertex order and exterior complement identities. -/
public abbrev NativeCornerSourceBank (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  DependentVector (fun position : Fin 3 => (head : CoherentNamed) ×
    {_meaning : NamedEquivalent head.name (Realized.Canonical.canonicalHeads 0).name //
      head = CoherentNamed.add Weights.Euler.half
        (CoherentNamed.neg (imageAngularObservation quarter images scans sources
          (exteriorSlot (Occurrence.previousPosition position))).output)})

/-- Adopt the original whole corner-source bank before invoking only its missing original construction. -/
public def prepareNativeCornerSources (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (cached : Option (NativeCornerSourceBank quarter images scans sources)) :
    NativeCornerSourceBank quarter images scans sources :=
  match cached with
  | some retained => retained
  | none => nativeCornerSources quarter images scans sources exteriors

/-- Whole corner-source adoption retains each original head and complete component controller. -/
private theorem prepareNativeCornerSources_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (retained : NativeCornerSourceBank quarter images scans sources) :
    prepareNativeCornerSources quarter images scans sources exteriors (some retained) = retained := by rfl

/-- The retained half unit has one shared actual negative channel for the genuine face-excess reading. -/
@[expose] public def nativeNegativeHalf : CoherentNamed := CoherentNamed.neg Weights.Euler.half

/-- Retain the three original half-unit operands needed by the actual corner complement fold. -/
private def nativeThreeHalves : CoherentNamed :=
  Sum.sumList [Weights.Euler.half, Weights.Euler.half, Weights.Euler.half]

/-- Removing the same retained half from three copies leaves exactly twice that half unit. -/
private def native_three_halves_reduced :
    NamedEquivalent (CoherentNamed.add nativeThreeHalves nativeNegativeHalf).name
      (CoherentNamed.add Weights.Euler.half Weights.Euler.half).name := by
  let half := Weights.Euler.half
  let zero := CoherentNamed.Coherence.exact 0
  let last := CoherentNamed.add half zero
  let middle := CoherentNamed.add half last
  let trimmed := (Congruence.coherentAdd_respects half half last half
    (NamedEquivalent.refl _) (Add.coherentAdd_zero_right half))
  let trim := Congruence.coherentAdd_respects half half middle (CoherentNamed.add half half)
    (NamedEquivalent.refl _) trimmed
  let associate := (Add.coherentAdd_assoc half half half).symm
  let remove := (Add.coherentAdd_assoc (CoherentNamed.add half half) half nativeNegativeHalf).trans
    (Add.addRightZero (CoherentNamed.add half half) (CoherentNamed.add half nativeNegativeHalf)
      (Neg.coherentAdd_neg_right_ofCaches half nativeNegativeHalf rfl))
  exact (Congruence.coherentAdd_respects nativeThreeHalves
    (CoherentNamed.add (CoherentNamed.add half half) half) nativeNegativeHalf nativeNegativeHalf
    (trim.trans associate) (NamedEquivalent.refl _)).trans remove

/-- The corner-position exterior word is the actual cyclic arithmetic view of the same three exterior sources. -/
public def previous_exterior_whole (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (exterior : CoherentNamed)
    (original : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output))) :
    NamedEquivalent exterior.name
      (Sum.sumList (([0, 1, 2] : List (Fin 3)).map (fun position =>
        (imageAngularObservation quarter images scans sources
          (exteriorSlot (Occurrence.previousPosition position))).output))).name := by
  let heads (side : Fin 3) := (imageAngularObservation quarter images scans sources (exteriorSlot side)).output
  let prefixHead := Sum.sumList (([0, 1] : List (Fin 3)).map heads)
  let suffixHead := Sum.sumList (([2] : List (Fin 3)).map heads)
  exact Sum.cyclic_ofObservations heads [0, 1] [2] prefixHead suffixHead exterior
    (Sum.sumList (([2, 0, 1] : List (Fin 3)).map heads)) rfl rfl original rfl

/-- The actual three cached corner heads have their original half-minus-exterior source fold. -/
private def native_corner_complements (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoherentNamed)
    (original : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (corners.get position).1))) :
    NamedEquivalent cornerWhole.name
      (CoherentNamed.add nativeThreeHalves
        (CoherentNamed.neg (Sum.sumList (([0, 1, 2] : List (Fin 3)).map (fun position =>
          (imageAngularObservation quarter images scans sources
            (exteriorSlot (Occurrence.previousPosition position))).output))))).name := by
  let exterior (position : Fin 3) := (imageAngularObservation quarter images scans sources
    (exteriorSlot (Occurrence.previousPosition position))).output
  let heads (position : Fin 3) := (corners.get position).1
  have compared (position : Fin 3) (half last head : CoherentNamed)
      (halfOriginal : half = Weights.Euler.half) (lastOriginal : last = exterior position)
      (headOriginal : head = heads position) :
      NamedEquivalent head.name (CoherentNamed.add half (CoherentNamed.neg last)).name := by
    cases halfOriginal
    cases lastOriginal
    have read := headOriginal.trans (corners.get position).2.property
    cases read
    exact NamedEquivalent.refl _
  exact Sum.difference_ofObservations (fun _ : Fin 3 => Weights.Euler.half) exterior heads compared [0, 1, 2]
    nativeThreeHalves (Sum.sumList (([0, 1, 2] : List (Fin 3)).map exterior)) cornerWhole rfl rfl original

/-- Genuine corner complements and twice-half arithmetic identify the same face excess with positive native curvature.

The actual cached corner heads are summed in original vertex order before
subtracting the retained half. The original exterior whole, signed area,
six-angular period and independent twice-half comparison supply the finite
complement algebra. No flat-face corner sum or desired excess equality is
assumed.
-/
private def native_face_excess (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (whole : AngularFold quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoherentNamed)
    (cornerOriginal : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (corners.get position).1)))
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output)))
    (excess : CoherentNamed) (excessOriginal : excess = CoherentNamed.add cornerWhole nativeNegativeHalf) :
    NamedEquivalent excess.name (positiveCurvature quarter).name := by
  let previous := Sum.sumList (([0, 1, 2] : List (Fin 3)).map (fun position =>
    (imageAngularObservation quarter images scans sources
      (exteriorSlot (Occurrence.previousPosition position))).output))
  let negativePrevious := CoherentNamed.neg previous
  let negativeExterior := CoherentNamed.neg exterior
  let cornerCompared := native_corner_complements quarter images scans sources corners cornerWhole cornerOriginal
  let replace := Congruence.coherentAdd_respects cornerWhole
    (CoherentNamed.add nativeThreeHalves negativePrevious) nativeNegativeHalf nativeNegativeHalf
    cornerCompared (NamedEquivalent.refl _)
  let swap := (Add.coherentAdd_assoc nativeThreeHalves negativePrevious nativeNegativeHalf).trans
    ((Congruence.coherentAdd_respects nativeThreeHalves nativeThreeHalves
      (CoherentNamed.add negativePrevious nativeNegativeHalf)
      (CoherentNamed.add nativeNegativeHalf negativePrevious) (NamedEquivalent.refl _)
      (Add.coherentAdd_comm negativePrevious nativeNegativeHalf)).trans
        (Add.coherentAdd_assoc nativeThreeHalves nativeNegativeHalf negativePrevious).symm)
  let reduce := Congruence.coherentAdd_respects
    (CoherentNamed.add nativeThreeHalves nativeNegativeHalf)
    (CoherentNamed.add Weights.Euler.half Weights.Euler.half) negativePrevious negativePrevious
    native_three_halves_reduced (NamedEquivalent.refl _)
  let period := Congruence.coherentAdd_respects
    (CoherentNamed.add Weights.Euler.half Weights.Euler.half) Realized.Canonical.canonicalFolds.1
    negativePrevious negativePrevious Weights.Euler.twiceHalf (NamedEquivalent.refl _)
  let cyclic := previous_exterior_whole quarter images scans sources exterior exteriorOriginal
  let reorder := Congruence.coherentAdd_respects Realized.Canonical.canonicalFolds.1
    Realized.Canonical.canonicalFolds.1 negativePrevious negativeExterior (NamedEquivalent.refl _)
    (coherentNeg_respects_ofCaches previous exterior negativePrevious negativeExterior rfl rfl cyclic.symm)
  let geometric := curvature_exterior_period quarter images scans sources whole native exteriors
    exterior exteriorOriginal
  let substitute := Congruence.coherentAdd_respects Realized.Canonical.canonicalFolds.1
    (CoherentNamed.add (positiveCurvature quarter) exterior) negativeExterior negativeExterior
    geometric.symm (NamedEquivalent.refl _)
  let cancel := (Add.coherentAdd_assoc (positiveCurvature quarter) exterior negativeExterior).trans
    (Add.addRightZero (positiveCurvature quarter) (CoherentNamed.add exterior negativeExterior)
      (Neg.coherentAdd_neg_right_ofCaches exterior negativeExterior rfl))
  have result := replace.trans (swap.trans (reduce.trans (period.trans (reorder.trans (substitute.trans cancel)))))
  exact Eq.ndrec (motive := fun head : CoherentNamed =>
    NamedEquivalent head.name (positiveCurvature quarter).name) result excessOriginal.symm

set_option genInjectivity false in
/-- The actual local face retains its original corner sources, ordered sum, excess output and curvature comparison. -/
public structure NativeFaceExcess (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) where
  /-- The three retained corner sources of the local face. -/
  corners : NativeCornerSourceBank quarter images scans sources
  /-- The ordered sum of the three corner heads. -/
  cornerWhole : CoherentNamed
  /-- The local face excess obtained by adding the negative half-turn. -/
  excess : CoherentNamed
  /-- The paid curvature comparison equating the local excess to the positive curvature head. -/
  meaning : NamedEquivalent excess.name (positiveCurvature quarter).name
  /-- The corner whole equals the ordered sum of the three retained corner heads. -/
  cornerWhole_eq : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map
    (fun position => (corners.get position).1))
  /-- The local excess equals the corner whole plus the negative half-turn. -/
  excess_eq : excess = CoherentNamed.add cornerWhole nativeNegativeHalf

/-- Adopt a complete local face excess before constructing only missing original corner sources and arithmetic.

The supplied six-word, native-angular and exterior data remain inputs.
The original corner-source factory runs only when its whole cache is also
absent. New corner and excess wholes are retained once, with both exact
factory equations and the derived physical curvature comparison.
-/
public def prepareNativeFaceExcess (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (whole : AngularFold quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output)))
    (savedCorners : Option (NativeCornerSourceBank quarter images scans sources))
    (cached : Option (NativeFaceExcess quarter images scans sources)) :
    NativeFaceExcess quarter images scans sources :=
  match cached with
  | some completed => completed
  | none =>
    let corners := prepareNativeCornerSources quarter images scans sources exteriors savedCorners
    let cornerWhole := Sum.sumList (([0, 1, 2] : List (Fin 3)).map (fun position => (corners.get position).1))
    let excess := CoherentNamed.add cornerWhole nativeNegativeHalf
    ⟨corners, cornerWhole, excess,
      native_face_excess quarter images scans sources whole native exteriors corners cornerWhole rfl
        exterior exteriorOriginal excess rfl, rfl, rfl⟩

/-- Complete face-excess adoption returns the original corners, arithmetic wholes and paid physical comparison. -/
private theorem prepareNativeFaceExcess_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (whole : AngularFold quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exteriors : ExteriorAngularMeanings quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output)))
    (savedCorners : Option (NativeCornerSourceBank quarter images scans sources))
    (completed : NativeFaceExcess quarter images scans sources) :
    prepareNativeFaceExcess quarter images scans sources whole native exteriors exterior exteriorOriginal
      savedCorners (some completed) = completed := by rfl

/-- Read the same actual cached three-corner source bank of the local face. -/
public def nativeFaceCorners (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeFaceExcess quarter images scans sources) : NativeCornerSourceBank quarter images scans sources :=
  completed.corners

/-- Read the original retained corner whole in native vertex order. -/
public def nativeFaceCornerWhole (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeFaceExcess quarter images scans sources) : CoherentNamed := completed.cornerWhole

/-- Read the same actual native face excess without recomputing any corner or arithmetic fold. -/
@[expose] public def nativeFaceExcess (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeFaceExcess quarter images scans sources) : CoherentNamed := completed.excess

/-- The same retained face excess has its derived actual positive-curvature meaning. -/
public def nativeFaceExcess_curvature (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeFaceExcess quarter images scans sources) :
    NamedEquivalent (nativeFaceExcess quarter images scans sources completed).name (positiveCurvature quarter).name :=
  completed.meaning

/-- The actual corner whole and excess retain their original three cached heads and same retained half unit. -/
public theorem nativeFaceExcess_original (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeFaceExcess quarter images scans sources) :
    nativeFaceCornerWhole quarter images scans sources completed =
        Sum.sumList (([0, 1, 2] : List (Fin 3)).map
          (fun position => ((nativeFaceCorners quarter images scans sources completed).get position).1)) ∧
      nativeFaceExcess quarter images scans sources completed =
        CoherentNamed.add (nativeFaceCornerWhole quarter images scans sources completed)
          (CoherentNamed.neg Weights.Euler.half) := ⟨completed.cornerWhole_eq, completed.excess_eq⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
