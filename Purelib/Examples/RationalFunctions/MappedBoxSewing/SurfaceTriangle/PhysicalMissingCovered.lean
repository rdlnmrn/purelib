module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Integration.Partition.Interval.Bisection
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent.Rows
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.DependentVector (ofFn_ofFn_get)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Integration
open Jacobian.Boundary.PhysicalSources
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Covered

/-- The two remaining source positions retain the original Missing bank indices zero and one. -/
@[expose] public def sourceIndex (root : Fin 2) : Fin 3 := root.castLE (by decide)

/-- A nonzero scalar evaluation witnesses that its sparse table is nonempty. -/
private theorem coordinate_terms_nonempty (polynomial : Sparse Rational 2) (environment : Fin 2 → Rational)
    (nonzero : polynomial.eval environment ≠ 0) : polynomial.terms ≠ [] := by
  intro empty
  have zero : polynomial.eval environment = 0 := by
    change Purelib.Polynomial.Multivariate.Terms.eval environment polynomial.terms = 0
    rewrite [empty]
    rfl
  exact nonzero zero

/-- Every original point lies in the retained slope map domain. -/
private theorem coordinate_domain (point : Point Rational) : slopeMap.Defined point :=
  slope_defined (⟨point.x, point.y⟩ : Canonical)

/-- The original transformed ray retains its computed scalar value. -/
private theorem coordinate_action : Point.Vector.transform baseMatrix
    (JacobianTriangle.ray (realization := reference.realization) 1 2) = ⟨-1, -2⟩ := by
  rewrite [base_matrix_value, ray_two]
  apply Point.ext <;> decide

/-- Negating a zero scalar yields zero. -/
private theorem coordinate_negzero (value : Rational) (zero : -value = 0) : value = 0 :=
  (show value = -(-value) by ring1).trans
    ((congrArg (fun scalar : Rational => -scalar) zero).trans (by decide))

/-- Both original scalar components are nonempty at their common positive-factor image. -/
private theorem coordinate_nonempty (horizontal vertical : Sparse Rational 2) (point : Canonical) (factor : Rational)
    (positive : 0 < factor)
    (value : Grid.image horizontal vertical point = Point.Vector.scale factor ⟨-1, -2⟩) :
    horizontal.terms ≠ [] ∧ vertical.terms ≠ [] := by
  constructor
  · apply coordinate_terms_nonempty _ (Point.environment (⟨point.re, point.im⟩ : Point Rational))
    have scalar := congrArg Point.x value
    change _ = factor * -1 at scalar
    have actual := scalar.trans (show factor * -1 = -factor by ring1)
    intro zero
    exact positive.ne' (coordinate_negzero _ (zero.symm.trans actual).symm)
  · apply coordinate_terms_nonempty _ (Point.environment (⟨point.re, point.im⟩ : Point Rational))
    have scalar := congrArg Point.y value
    change _ = factor * -2 at scalar
    have actual := scalar.trans (show factor * -2 = -(2 * factor) by ring1)
    intro zero
    have product := coordinate_negzero _ (zero.symm.trans actual).symm
    exact (mul_pos_direct (by decide) positive).ne' product

/-- A proposition on three retained indices follows from its three explicit observations. -/
private theorem coordinate_cases {predicate : Fin 3 → Prop}
    (first : predicate 0) (second : predicate 1) (third : predicate 2)
    (index : Fin 3) : predicate index :=
  Fin.cases first (fun remaining => Fin.cases second
    (fun remaining => Fin.cases third (fun empty => Fin.elim0 empty) remaining) remaining) index

/-- Both coordinates of the three retained nonstationary physical occurrences have nonempty sparse tables. -/
private theorem coordinates_nonempty (index : Fin 3) :
    ((JacobianTriangle.coordinates 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
      (codes.get index)).get 0).terms ≠ [] ∧
    ((JacobianTriangle.coordinates 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
      (codes.get index)).get 1).terms ≠ [] := by
  refine coordinate_cases (predicate := fun selected =>
    ((JacobianTriangle.coordinates 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
      (codes.get selected)).get 0).terms ≠ [] ∧
    ((JacobianTriangle.coordinates 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
      (codes.get selected)).get 1).terms ≠ []) ?_ ?_ ?_ index
  · let actual := corners.get 1
    have original := actual.initial_image baseMatrix rfl (slope_defined ⟨0, 0⟩) 1
    have positive := actual.denominator_positive ⟨0, 1⟩ (coordinate_domain _)
    apply coordinate_nonempty _ _ ⟨0, 1⟩ _ positive
    apply original.trans
    apply congrArg (Point.Vector.scale _)
    have endpoint : (let first := Point.Vector.transform baseMatrix (JacobianTriangle.ray
        (realization := reference.realization) 1 1)
      let last := Point.Vector.transform baseMatrix (JacobianTriangle.ray
        (realization := reference.realization) 1 2)
      (⟨first.x + 1 * (last.x - first.x), first.y + 1 * (last.y - first.y)⟩ : Point Rational)) =
        Point.Vector.transform baseMatrix (JacobianTriangle.ray (realization := reference.realization) 1 2) := by
      apply Point.ext <;> dsimp only <;> ring1
    exact endpoint.trans coordinate_action
  · let actual := sides.get 2
    have original := Grid.Jacobian.base_image slopeExpressions (⟨0, 0⟩ : Canonical) _ _ _
      actual.direction actual.points actual.composition.1 actual.direction_original actual.points_original
      actual.parameterSource actual.composition.2 actual.source actual.coordinates actual.coordinates_original
      baseMatrix rfl (slope_defined ⟨0, 0⟩) 0
    have positive := actual.scale_positive ⟨0, 0⟩ (coordinate_domain _)
    exact coordinate_nonempty _ _ ⟨0, 0⟩ _ positive
      (original.trans (congrArg (Point.Vector.scale _) coordinate_action))
  · let actual := corners.get 2
    have original := actual.initial_image baseMatrix rfl (slope_defined ⟨0, 0⟩) 0
    have positive := actual.denominator_positive ⟨0, 0⟩ (coordinate_domain _)
    apply coordinate_nonempty _ _ ⟨0, 0⟩ _ positive
    apply original.trans
    apply congrArg (Point.Vector.scale _)
    have endpoint : (let first := Point.Vector.transform baseMatrix (JacobianTriangle.ray
        (realization := reference.realization) 1 2)
      let last := Point.Vector.transform baseMatrix (JacobianTriangle.ray
        (realization := reference.realization) 1 0)
      (⟨first.x + 0 * (last.x - first.x), first.y + 0 * (last.y - first.y)⟩ : Point Rational)) =
        Point.Vector.transform baseMatrix (JacobianTriangle.ray (realization := reference.realization) 1 2) := by
      apply Point.ext <;> dsimp only <;> ring1
    exact endpoint.trans coordinate_action

/-- The original whole restrictions retain their normalized coordinate tables. -/
private theorem normalized (index : Fin 3) :
    (edges.get index).realPart.normalize = (edges.get index).realPart ∧
      (edges.get index).imagPart.normalize = (edges.get index).imagPart := by
  rewrite [edge_original, (whole.get (codes.get index)).original]
  exact Grid.segment_normalized_of_nonempty _ _ _ _
    (coordinates_nonempty index).1 (coordinates_nonempty index).2

/-- The saved Gaussian preparation adopts the complete original physical edge, including both actual endpoints. -/
public theorem edge_original (index : Fin 3) : (preparations.get index).edge = (edges.get index) := by
  have original := CurvePrepared.polynomialCurve_edge_of_normalized (edges.get index)
    ((preparations.get index).cast (curve_original index))
    (normalized index).1 (normalized index).2 (edge_unit index).1.symm (edge_unit index).2.symm
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- Each original independent physical comparison is adopted at its identical retained prepared edge. -/
@[expose]
public def scans : DependentVector fun index : Fin 2 => Comparison (preparations.get (sourceIndex index)).edge 1 :=
  .ofFn fun index => ((compared.get (codes.get (sourceIndex index))).get 1).cast
    ((edge_original (sourceIndex index)).trans (Missing.edge_original (sourceIndex index))).symm

/-- Every scan remains the original complete comparison with only its proved edge index transported. -/
private theorem scan_original (index : Fin 2) : scans.get index =
    ((compared.get (codes.get (sourceIndex index))).get 1).cast
      ((edge_original (sourceIndex index)).trans (Missing.edge_original (sourceIndex index))).symm :=
  DependentVector.ofFn_get _ index

/-- The adopted count is the same independently computed physical occurrence count. -/
public theorem scan_crossings (index : Fin 2) : (scans.get index).traversal.crossings =
    ((compared.get (codes.get (sourceIndex index))).get 1).traversal.crossings := by
  rewrite [scan_original]
  exact Comparison.cast_crossings _ _

/-- Both original endpoint phases survive complete comparison adoption. -/
public theorem scan_phases (index : Fin 2) :
    (scans.get index).traversal.initial.direction =
      ((compared.get (codes.get (sourceIndex index))).get 1).traversal.initial.direction ∧
    (scans.get index).traversal.terminal.direction =
      ((compared.get (codes.get (sourceIndex index))).get 1).traversal.terminal.direction := by
  rewrite [scan_original]
  exact ⟨Comparison.cast_initial_direction _ _, Comparison.cast_terminal_direction _ _⟩

/-- The saved original strict cover leaves keep their original prepared-edge indices and order. -/
@[expose] public def leaves : DependentVector fun index : Fin 2 =>
    List (Path.Cover.Leaf (preparations.get (sourceIndex index)).edge) :=
  .ofFn fun index => (scans.get index).traversal.cover.leaves

/-- The complete saved leaf list is the original traversal cover's leaf list. -/
private theorem leaves_original (index : Fin 2) : leaves.get index =
    (scans.get index).traversal.cover.leaves := DependentVector.ofFn_get _ index

/-- Store only missing physical intervals of the original retained strict cover leaves. -/
@[expose]
public def intervals : DependentVector fun root : Fin 2 => VectorData Partition.Interval (leaves.get root).length :=
  .ofFn fun root => vectorOfFn fun index => ((leaves.get root)[index.val]'index.isLt).interval

/-- Each physical leaf reads the actual original endpoint pair at its original occurrence index. -/
private theorem interval_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (intervals.get root).get index = ((leaves.get root)[index.val]'index.isLt).interval := by
  dsimp only [intervals]
  rewrite [DependentVector.ofFn_get]
  exact vectorOfFn_apply _ index

/-- Genuine original cover bounds put both saved leaf endpoints in the same actual unit source interval. -/
private theorem endpoints (root : Fin 2) (index : Fin (leaves.get root).length) :
    (⟨0, 1, by decide⟩ : Interval.Bounds).Contains ((intervals.get root).get index).start ∧
      (⟨0, 1, by decide⟩ : Interval.Bounds).Contains ((intervals.get root).get index).finish := by
  let scan := scans.get root
  have member : (leaves.get root)[index.val]'index.isLt ∈ scan.traversal.cover.leaves :=
    Eq.mp (congrArg (fun word => (leaves.get root)[index.val]'index.isLt ∈ word) (leaves_original root))
      (List.getElem_mem index.isLt)
  have bounds := scan.traversal.cover.leaves_bounds _ member
  have first : scan.interval.lower = 0 := scan.start_eq.trans (preparations.get (sourceIndex root)).edge_start
  have last : scan.interval.upper = 1 := scan.stop_eq.trans (preparations.get (sourceIndex root)).edge_stop
  rewrite [first, last] at bounds
  rewrite [interval_original]
  exact ⟨⟨bounds.1, ((leaves.get root)[index.val]'index.isLt).1.valid.trans bounds.2⟩,
    ⟨bounds.1.trans ((leaves.get root)[index.val]'index.isLt).1.valid, bounds.2⟩⟩

/-- The cover source ceiling reads the two already retained coordinate Horner budgets. -/
public def upper (root : Fin 2) : Rational :=
  ((bounds.get (sourceIndex root)).get 0).value + ((bounds.get (sourceIndex root)).get 1).value

/-- The cover numerator budget reads all four original coordinate and derivative Horner budgets. -/
public def numerator (root : Fin 2) : Rational := upper root *
  (((bounds.get (sourceIndex root)).get 2).value + ((bounds.get (sourceIndex root)).get 3).value)

/-- Share only the missing cover-leaf reciprocal once outside every new source callback. -/
private def reciprocals : VectorData Rational 2 := vectorOfFn fun root => (upper root)⁻¹

/-- Share the missing cover-leaf contraction schedules before completing any new sources. -/
private def blocks : VectorData Nat 2 :=
  vectorOfFn fun root => Contraction.block (floors.get (sourceIndex root)) (upper root)

/-- A cover bank retains the actual old prepared edge, independent cover, original raw table and source bounds. -/
@[expose] public def Bank (root : Fin 2) := CoverSources (preparations.get (sourceIndex root)) (scans.get root).interval
  (scans.get root).traversal.cover (leaves.get root) (intervals.get root).get
  (expressions.get (sourceIndex root)) (floors.get (sourceIndex root)) (upper root) (numerator root)

/-- Complete missing leaf data while adopting the original whole source and observed head. -/
public def bankAt (root : Fin 2) : Bank root :=
  CoverSources.prepareOfWhole (preparations.get (sourceIndex root)) (scans.get root).interval
    (scans.get root).traversal.cover (leaves.get root) (leaves_original root)
    (intervals.get root).get (interval_original root) ⟨0, 1, by decide⟩ (partials.get (sourceIndex root))
    ((bounds.get (sourceIndex root)).get 0) ((bounds.get (sourceIndex root)).get 1)
    ((bounds.get (sourceIndex root)).get 2) ((bounds.get (sourceIndex root)).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (fun index => (endpoints root index).1) (fun index => (endpoints root index).2)
    (floors.get (sourceIndex root)) (floor_positive (sourceIndex root)) (norm_lower (sourceIndex root))
    (expressions.get (sourceIndex root)) (expression_original (sourceIndex root))
    (reciprocals.get root) (vectorOfFn_apply _ root) (blocks.get root) (vectorOfFn_apply _ root)
    (sources.get (sourceIndex root)) (observations.get (sourceIndex root)).output
    (observations.get (sourceIndex root)).output_original

/-- Retain each genuinely new leaf bank once beside its exact original whole source. -/
@[expose] public def banks : DependentVector Bank := .ofFn bankAt

/-- Each saved bank has its complete original cache-adopting factory. -/
private theorem bank_original (root : Fin 2) : banks.get root = bankAt root := DependentVector.ofFn_get _ root

/-- Whole programme construction is bypassed by adopting the complete saved original affine source. -/
private theorem whole_original (root : Fin 2) : (banks.get root).whole = sources.get (sourceIndex root) := by
  rewrite [bank_original]
  dsimp only [bankAt]
  apply CoverSources.prepareOfWhole_whole

/-- The complete original whole source head remains the same already observed value. -/
private theorem output_original (root : Fin 2) :
    (banks.get root).output = (observations.get (sourceIndex root)).output := by
  rewrite [bank_original]
  dsimp only [bankAt]
  apply CoverSources.prepareOfWhole_output

/-- Only missing endpoint chord geometry and independent chord comparisons are constructed from the saved leaves. -/
@[expose] public def chords : DependentVector fun root : Fin 2 => CoverSources.Chords (banks.get root) 1 :=
  .ofFn fun root => CoverSources.Chords.prepareQuadratic (banks.get root) 1
      (by decide) (fun _ time _ => defined (sourceIndex root) time)

/-- Every complete chord cache retains its original actual leaf bank and denominator certificate. -/
private theorem chords_original (root : Fin 2) : chords.get root =
    CoverSources.Chords.prepareQuadratic (banks.get root) 1
      (by decide) (fun _ time _ => defined (sourceIndex root) time) :=
  DependentVector.ofFn_get _ root

/-- The new chord word keeps its independently derived count at the same original physical occurrence. -/
private theorem count_original (root : Fin 2) :
    Primitive.wordCrossings
      (chords.get root).comparisons (chords.get root).positions =
        ((compared.get (codes.get (sourceIndex root))).get 1).traversal.crossings :=
  ((chords.get root).canonical_count_ofComparison (scans.get root) rfl rfl (scans.get root)
    (fun _ time _ => defined (sourceIndex root) time)).trans (scan_crossings root)

/-- Read each exact leaf programme from the saved original cover bank. -/
@[expose] public def leafProgram (root : Fin 2) (index : Fin (leaves.get root).length) : RefinementProgram :=
  ((banks.get root).sources.get index).program

/-- Each leaf programme admits the actual saved restriction through its original polynomial domains. -/
private theorem leaf_admitted (root : Fin 2) (index : Fin (leaves.get root).length) :
    (leafProgram root index).Admits (((banks.get root).pieces.get index).turningCoefficient 1) :=
  (banks.get root).admitted (partials.get (sourceIndex root)) (partials_original (sourceIndex root))
    (expression_original (sourceIndex root)) (fun index time _ _ => defined (sourceIndex root)
      (((intervals.get root).get index).start +
        (((intervals.get root).get index).finish - ((intervals.get root).get index).start) * time))
    index (positive := by decide)

/-- Cache only missing geometric views of the same already retained leaf programmes. -/
public def leafViews : DependentVector fun root : Fin 2 =>
    VectorData GeometricApproximation (leaves.get root).length :=
  .ofFn fun root => vectorOfFn fun index => (leafProgram root index).geometric

/-- Each new leaf view belongs to its same exact original saved programme. -/
public theorem leaf_view_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (leafViews.get root).get index = (leafProgram root index).geometric := by
  dsimp only [leafViews]
  rewrite [DependentVector.ofFn_get]
  exact vectorOfFn_apply _ index

/-- Complete leaf observation rows retain their exact original programme indices. -/
@[expose] public def LeafObservations (root : Fin 2) := DependentVector fun index : Fin (leaves.get root).length =>
  (leafProgram root index).Observation

/-- Adopt each already saved leaf head and new view, constructing only its missing original comparison. -/
@[expose] public def leafObservations : DependentVector LeafObservations := .ofFn fun root => .ofFn fun index =>
  let head := (banks.get root).heads index
  let view := (leafViews.get root).get index
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations (leafProgram root index)
    head view ((banks.get root).heads_original index) (leaf_view_original root index)
  RefinementProgram.Observation.ofCaches (leafProgram root index) head view
    ((banks.get root).heads_original index) (leaf_view_original root index) compared rfl

/-- The leaf observations retain the exact original stored output heads without a programme-output factory. -/
private theorem leaf_head_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((leafObservations.get root).get index).output = (banks.get root).heads index := by
  dsimp only [leafObservations]
  refine (congrArg (fun actual : (leafProgram root index).Observation => actual.output)
    (ofFn_ofFn_get (lengthAt := fun row => (leaves.get row).length)
      (family := fun row position => (leafProgram row position).Observation) _ root index)).trans ?_
  exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _

/-- Cache the same exhaustive original strict-leaf occurrence word before every subsequent fold. -/
@[expose] public def positions : DependentVector fun root : Fin 2 => List (Fin (leaves.get root).length) :=
  .ofFn fun root => (chords.get root).positions

/-- Every occurrence index is the actual original bounded exhaustive cover order. -/
private theorem positions_original (root : Fin 2) :
    positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) :=
  (DependentVector.ofFn_get _ root).trans (chords.get root).positions_original

/-- Read the complete saved leaf observation's productive field. -/
@[expose] public def leafHead (root : Fin 2) (index : Fin (leaves.get root).length) : CoherentNamed :=
  ((leafObservations.get root).get index).output

/-- Read the complete saved leaf observation's geometric field. -/
@[expose] public def leafGeometric (root : Fin 2) (index : Fin (leaves.get root).length) : GeometricApproximation :=
  ((leafObservations.get root).get index).geometric

/-- Retain each actual chronological leaf fold and its already completed observation factors once. -/
@[expose] public def leafFolds : DependentVector fun root : Fin 2 =>
    Sum.ObservedFold (leafHead root) (leafGeometric root) (positions.get root) :=
  .ofFn fun root => Sum.observedFold (leafHead root) (leafGeometric root)
    (fun index => ((leafObservations.get root).get index).comparison) (positions.get root)

/-- The physical leaf interval word retains exactly the same original bounded order. -/
private def physicalWords : VectorData (List Partition.Interval) 2 :=
  vectorOfFn fun root => List.ofFn (intervals.get root).get

/-- The retained interval word has exactly the original strict-leaf count. -/
private theorem physical_count (root : Fin 2) :
    (physicalWords.get root).length = (leaves.get root).length :=
  (congrArg List.length (vectorOfFn_apply _ root)).trans length_ofFn

/-- The exact physical interval list keeps its original leaf endpoint table. -/
private theorem physical_original (root : Fin 2) :
    physicalWords.get root = (leaves.get root).map Path.Cover.Leaf.interval :=
  (vectorOfFn_apply _ root).trans ((ofFn_congr (interval_original root)).trans
    (ofFn_map_cast (leaves.get root) rfl Path.Cover.Leaf.interval))

/-- The original cover gives the genuine whole-unit physical interval chain. -/
private theorem chain (root : Fin 2) : Partition.Interval.Chain 0 1
    ((positions.get root).map (intervals.get root).get) := by
  have original := (scans.get root).traversal.cover.leaves_chain
  rewrite [← leaves_original root] at original
  have first := (scans.get root).start_eq.trans (preparations.get (sourceIndex root)).edge_start
  have last := (scans.get root).stop_eq.trans (preparations.get (sourceIndex root)).edge_stop
  rewrite [first, last, ← physical_original root] at original
  have displayed : (List.ofFn (fun index : Fin (leaves.get root).length => index)).map
      (intervals.get root).get = List.ofFn (intervals.get root).get := map_ofFn
  have actual : (positions.get root).map (intervals.get root).get = physicalWords.get root :=
    (congrArg (List.map (intervals.get root).get) (positions_original root)).trans
      (displayed.trans (vectorOfFn_apply (fun root : Fin 2 => List.ofFn (intervals.get root).get) root).symm)
  exact Eq.mp (congrArg (Partition.Interval.Chain 0 1) actual.symm) original

/-- Both actual leaf bounds and its retained orientation give the genuine closed-unit containment. -/
private theorem within (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((intervals.get root).get index).Within 0 1 := by
  have ordered : ((intervals.get root).get index).start ≤ ((intervals.get root).get index).finish := by
    rewrite [interval_original]
    exact ((leaves.get root)[index.val]'index.isLt).1.valid
  exact ⟨(endpoints root index).1.1, ordered, (endpoints root index).2.2⟩

/-- The saved physical interval inventory retains its original bounded occurrence transport. -/
private def occurrences (root : Fin 2) (index : Fin (physicalWords.get root).length) :
    Fin (leaves.get root).length := Fin.cast (physical_count root) index

/-- The exhaustive original leaf word is the same retained interval inventory. -/
private theorem inventory (root : Fin 2) : positions.get root = List.ofFn (occurrences root) :=
  (positions_original root).trans (ofFn_cast (physical_count root) (fun index => index)).symm

/-- The unit source interval normalizes each original physical leaf without changing either endpoint. -/
private theorem normalized_original (root : Fin 2) (index : Fin (physicalWords.get root).length) :
    (physicalWords.get root)[index.val]'index.isLt =
      Partition.Affine.normalize ⟨0, 1⟩ 1 (by decide) ((intervals.get root).get (occurrences root index)) := by
  have read {first last : List Partition.Interval} (same : first = last) (entry : Fin first.length) :
      first[entry.val]'entry.isLt =
        last[entry.val]'(Eq.mp (congrArg (fun word => entry.val < word.length) same) entry.isLt) := by
    cases same
    rfl
  have displayed : physicalWords.get root = List.ofFn (intervals.get root).get := vectorOfFn_apply _ root
  have bounded : index.val < (List.ofFn (intervals.get root).get).length :=
    Eq.mp (congrArg (fun word => index.val < word.length) displayed) index.isLt
  have entry := (read displayed index).trans
    (getElem_ofFn (intervals.get root).get (occurrences root index) bounded)
  have same (first last : Partition.Interval) (start : first.start = last.start)
      (finish : first.finish = last.finish) : first = last := by
    cases first
    cases last
    cases start
    cases finish
    rfl
  have unit (span : Partition.Interval) : Partition.Affine.normalize ⟨0, 1⟩ 1 (by decide) span = span := by
    apply same
    · exact (Partition.Affine.normalize_start _ _ _ _).trans
        ((Partition.Affine.coordinate_eq _ _ _ _).trans (by change 1 * (span.start - 0) = span.start; ring1))
    · exact (Partition.Affine.normalize_finish _ _ _ _).trans
        ((Partition.Affine.coordinate_eq _ _ _ _).trans (by change 1 * (span.finish - 0) = span.finish; ring1))
  exact entry.trans (unit _).symm

/-- Retain the same chronological word of saved leaf programmes without another programme factory. -/
private def leafWords : VectorData (List RefinementProgram) 2 :=
  vectorOfFn fun root => (positions.get root).map (leafProgram root)

/-- The original whole observation pays its genuine interval-chain comparison to the same saved leaf fold. -/
public def leafComparedAt (root : Fin 2) : NamedEquivalent (observations.get (sourceIndex root)).output.name
    (leafFolds.get root).1.name :=
  (preparations.get (sourceIndex root)).interval_chain_output_equivalent_ofObservedFold 1 1 (by decide) (by decide)
    (intervals.get root).get (fun index => (banks.get root).pieces.get index)
    (sources.get (sourceIndex root)).program (admitted (sourceIndex root)) (leafProgram root) (leaf_admitted root)
    (positions.get root) (chain root) (fun index _ => within root index) (physicalWords.get root) (occurrences root)
    (inventory root) (normalized_original root) (leafWords.get root) (vectorOfFn_apply _ root)
    (observations.get (sourceIndex root)) (fun index => (leafObservations.get root).get index) (leafFolds.get root)

/-- Cache the genuine whole-to-leaf factors before subsequent source readers. -/
@[expose] public def leafComparisons : DependentVector fun root : Fin 2 =>
    NamedEquivalent (observations.get (sourceIndex root)).output.name (leafFolds.get root).1.name :=
  .ofFn leafComparedAt

end Covered

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
