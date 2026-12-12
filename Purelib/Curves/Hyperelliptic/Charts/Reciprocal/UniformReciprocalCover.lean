module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedExteriorReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSamples
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInverseModelOverlap
import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh
import Purelib.Data.List.Membership
import Purelib.Algebra.Group.Negation
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.SquareRoot.UniformPrimitiveMesh
import Purelib.Approximation.InverseModelOverlap
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.PreparedSegmentBoundaryGeometry
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Tactic.Ring
import Purelib.Polynomial.ClearSheetContinuation.Subdivision.Dyadic

open Purelib.Polynomial.ClearSheetContinuation.Subdivision (dyadicEdges_width)

open Purelib.Roots.SquareRoot

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Norm

public section

/-!
# Complete reciprocal covers of retained boundary parents

The uniform radius yields a bounded finite mesh of the entire original
parent, not a requested-accuracy-dependent prefix. Every inverted subarc is
contained in its cached reciprocal model box. Synchronized refinements have
the source sheet throughout each subarc, fixed by exact agreement at its cut.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover

open Purelib.Data.List
open Purelib.Algebra.Group
attribute [local instance high] Negation.subNegZeroMonoid

open Purelib

open Purelib.Approximation.Rational

open Purelib.Approximation.Rational.Geometric

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels

open Purelib.Curves.Hyperelliptic.Integration.Observation

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Geometry.Rational.Box.Square

open Purelib.Polynomial.Geometry.ClearPath
open _root_.Purelib.Polynomial.Geometry renaming ClearPath -> ClearPath

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Polynomial.ClearSheetContinuation

open Purelib.Curves.Hyperelliptic.Integration


open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Approximation.InverseModelOverlap

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels (Data)
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments (ParentOnBoundary SameSide)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.PreparedPath (StrictParameterEdges
  dyadicEdges_strictParameterEdges)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (firstEndpoint)
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (lastEndpoint)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (ParameterEdge dyadicEdges)
open Purelib.Approximation.InverseModelOverlap (SignAlignment)
open Purelib.Approximation.InverseRootPolynomial (Model Gaussian Coordinate Box)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {parent : CenteredEdge curve differential} {patch :
    PreparedPatch parent}

/-- A retained finite dyadic cover of the entire original parent with its common reciprocal-radius payment.

The cached depth, edge count and exact dyadic spine share one strict movement bound for the retained parent
displacement. -/
structure Mesh (data : Data patch count) where
  /-- The retained dyadic subdivision depth selected from the original source displacement and common radius. -/ depth :
    Nat
  /-- The cached number of retained dyadic parameter edges. -/ edgeCount : Nat
  /-- The retained edge count is exactly two raised to the subdivision depth. -/ edgeCount_eq : edgeCount = 2 ^ depth
  /-- The retained dyadic parameter edges covering the original unit interval. -/ edges : List ParameterEdge
  /-- The retained edge spine is exactly the original dyadic subdivision between the fixed zero and one endpoints. -/
    edges_eq : edges = dyadicEdges depth firstEndpoint
    lastEndpoint
  /-- The original dyadic source movement bound is strictly below the common reciprocal radius squared. -/ small :
    quarterRadius (Basic.normSq parent.model.displacement) depth <
    data.radius ^ 2

constructive_injectivity Mesh

namespace Mesh

variable {data : Data patch count}

/-- Compute the first dyadic depth whose original source movement fits the shared reciprocal radius, retaining its exact
full edge spine. -/
@[expose] def build (data : Data patch count) :
  Mesh data :=
  let depth := firstQuarterBelow (Basic.normSq parent.model.displacement) 0
    (data.radius ^ 2)
  ⟨depth, 2 ^ depth, rfl, dyadicEdges depth firstEndpoint
    lastEndpoint, rfl,
    firstQuarterBelow_accurate _ (Basic.normSq_nonneg _) 0 _
      (Arithmetic.pow_pos_direct data.radius_positive 2)⟩

/-- The retained edge list length equals its cached dyadic edge count. -/
theorem edges_length (mesh : Mesh data) :
  mesh.edges.length = mesh.edgeCount := by
  rw [mesh.edges_eq, Subdivision.dyadicEdges_length, mesh.edgeCount_eq]

/-- Every edge of the retained strict parameter spine has strictly ordered endpoints. -/
private theorem strict_member {edges : List ParameterEdge}
    (strict : StrictParameterEdges edges)
    {edge : ParameterEdge} (member : edge ∈ edges) : edge.left.parameter < edge.right.parameter := by
  induction edges with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first remaining ih =>
      rcases Membership.mem_cons.mp member with same | member
      · subst edge; exact strict.1
      · exact ih strict.2 member

/-- Every original edge in the retained dyadic cover has strictly increasing parameters. -/
theorem edge_strict (mesh : Mesh data) {edge :
  ParameterEdge} (member : edge ∈ mesh.edges) :
    edge.left.parameter < edge.right.parameter := by
  apply strict_member _ member
  rw [mesh.edges_eq]
  exact dyadicEdges_strictParameterEdges _ _ _ (by decide)

/-- The source movement inside an original dyadic edge is strictly below the common reciprocal radius squared. -/
theorem point_distance (mesh : Mesh data) {edge :
  ParameterEdge} (member : edge ∈ mesh.edges)
    {parameter : InverseRootPolynomial.Coordinate} (between : edge.left.parameter ≤ parameter ∧ parameter ≤
      edge.right.parameter) :
    Basic.normSq (parent.edge.point parameter - parent.edge.point edge.left.parameter) <
      data.radius ^ 2 := by
  have width := dyadicEdges_width mesh.depth firstEndpoint
    lastEndpoint edge
    (mesh.edges_eq ▸ member)
  change (edge.right.parameter - edge.left.parameter) ^ 2 = quarterRadius ((1 - 0 :
    InverseRootPolynomial.Coordinate) ^ 2) mesh.depth at width
  change Basic.normSq (parent.edge.localSegment.pointAt parameter -
    parent.edge.localSegment.pointAt edge.left.parameter) < _
  rw [parent.edge.localSegment.normSq_pointAt_sub_pointAt]
  have displacement : parent.model.displacement =
      parent.edge.segment.pointAt parent.edge.request.endpoint.parameter -
        parent.edge.segment.pointAt parent.edge.left.parameter := by
    change parent.edge.localSegment.pointAt 1 - parent.edge.localSegment.pointAt 0 = _
    rw [ClearSegment.pointAt_one, ClearSegment.pointAt_zero]
  rw [← displacement]
  calc
    _ ≤ (edge.right.parameter - edge.left.parameter) ^ 2 * Basic.normSq
      parent.model.displacement :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct between.1)
          (Arithmetic.sub_le_sub_right_direct between.2 _) 2) (Basic.normSq_nonneg _)
    _ = quarterRadius (Basic.normSq parent.model.displacement) mesh.depth :=
      by
      rw [width, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1
    _ < _ := mesh.small

/-- Every actual inverted point of the original dyadic subarc belongs to the corresponding retained reciprocal box. -/
theorem contains (mesh : Mesh data) {edge :
  ParameterEdge} (member : edge ∈ mesh.edges)
    {parameter : InverseRootPolynomial.Coordinate} (between : edge.left.parameter ≤ parameter ∧ parameter ≤
      edge.right.parameter) :
    (data.box edge.left.parameter).Contains (parent.edge.point parameter)⁻¹ :=
  Centered.centeredBox_contains_of_normSq_sub_le data.radius_positive.le
    ((PreparedReciprocalSamples.inverse_movement_between (data.boundary.point edge.left.inside)
      (data.boundary.point ⟨edge.left.inside.1.trans between.1, between.2.trans edge.right.inside.2⟩)).trans
        (mesh.point_distance member between).le)

/-- Locate an original unit-interval parameter in the retained complete dyadic edge spine. -/
@[expose] def locate (mesh : Mesh data) (parameter :
  InverseRootPolynomial.Coordinate) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    UniformPrimitiveMesh.Located mesh.edges parameter := by
  rw [mesh.edges_eq]
  exact UniformPrimitiveMesh.locateDyadic _ _ _ parameter inside

end Mesh

/-- A materialized model and its entire actual inverted subarc. The model equation ties its executable cache to the
shared source construction.

The cached model is indexed by its retained edge, and the containment certificate covers every parameter between those
endpoints. -/
structure Cell (data : Data patch count) (edge : ParameterEdge) where
  /-- The original covered edge has strictly increasing parameter endpoints. -/ ordered : edge.left.parameter <
    edge.right.parameter
  /-- The cached reciprocal inverse-root model of the exact original edge. -/ model : Model
    (HyperellipticReciprocal.polynomial curve) (data.box edge.left.parameter)
  /-- The cached cell model is exactly the model constructed from the shared source polynomial at its original left
    endpoint. -/ model_eq : model = data.modelAt edge.left.parameter edge.left.inside
  /-- Every actual reciprocal image point between the original edge endpoints belongs to its retained model box. -/
    contains : ∀ parameter, edge.left.parameter ≤ parameter ∧ parameter ≤ edge.right.parameter →
    (data.box edge.left.parameter).Contains (parent.edge.point parameter)⁻¹

constructive_injectivity Cell

namespace Cell

variable {data : Data patch count} {edge :
  ParameterEdge}

/-- Materialize the original edge's reciprocal model from the shared source cache and retain whole-subarc coverage. -/
@[expose] def build (mesh : Mesh data) (edge :
  ParameterEdge) (member : edge ∈ mesh.edges) :
  Cell data edge :=
  ⟨mesh.edge_strict member, data.modelAt edge.left.parameter edge.left.inside, rfl,
    fun _ between => mesh.contains member between⟩

/-- The original parent point is its retained starting point plus the scaled original displacement. -/
theorem point_line (parent : CenteredEdge curve differential) (parameter :
  InverseRootPolynomial.Coordinate) :
    parent.edge.point parameter = Affine.line (parent.edge.point 0) parent.model.displacement parameter := by
  change parent.edge.localSegment.pointAt parameter = Affine.line (parent.edge.localSegment.pointAt 0)
    (parent.edge.localSegment.pointAt 1 - parent.edge.localSegment.pointAt 0) parameter
  rw [ClearSegment.pointAt_zero, ClearSegment.pointAt_one]
  apply Data.Gaussian.Basic.ext <;>
    simp only [ClearSegment.pointAt, Affine.line,
      Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im,
      Data.Gaussian.Scale.scale_re, Data.Gaussian.Scale.scale_im, Data.Gaussian.Basic.add_re,
        Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im] <;> ring1

/-- Every synchronized refinement preserves exact source transport at the retained cell's original starting cut. -/
theorem initial_transport (cell : Cell data edge) (index :
  Nat) :
    ReciprocalInverseModelOverlap.value curve (cell.model.refine index) (parent.edge.point edge.left.parameter) =
      (data.source.refine index).value.eval (parent.edge.point edge.left.parameter) := by
  rw [cell.model_eq]
  exact data.modelAt_refine_transport _ _ index

/-- Exact initial agreement fixes the comparison sign across the whole inverted cell.

Both inverse polynomials may be refined without shrinking it. -/
theorem flip_false (cell : Cell data edge) (index : Nat)
  (parameter : InverseRootPolynomial.Coordinate)
    (between : edge.left.parameter ≤ parameter ∧ parameter ≤ edge.right.parameter) :
    (SignAlignment.build ((data.source.refine index).value.eval
      (parent.edge.point parameter))
      (ReciprocalInverseModelOverlap.value curve (cell.model.refine index) (parent.edge.point parameter))).flip = false
        := by
  let interval : Interval.Bounds := ⟨edge.left.parameter, edge.right.parameter, cell.ordered.le⟩
  have sourceInside (parameter : InverseRootPolynomial.Coordinate) (inside : interval.Contains parameter) :
      (patch.neighborhood count).base.box.Contains (Affine.line (parent.edge.point 0) parent.model.displacement
        parameter) := by
    rw [← point_line]
    exact data.source_inside ⟨edge.left.inside.1.trans inside.1, inside.2.trans edge.right.inside.2⟩
  have reciprocalInside (parameter : InverseRootPolynomial.Coordinate) (inside : interval.Contains parameter) :
      (data.box edge.left.parameter).Contains (Affine.line (parent.edge.point 0) parent.model.displacement parameter)⁻¹
        := by
    rw [← point_line]
    exact cell.contains parameter inside
  have lower (parameter : InverseRootPolynomial.Coordinate) (inside : interval.Contains parameter) :
      1 ≤ Basic.normSq (Affine.line (parent.edge.point 0) parent.model.displacement
        parameter) := by
    rw [← point_line]
    exact PreparedExteriorReciprocal.boundary_norm_lower
      (data.boundary.point ⟨edge.left.inside.1.trans inside.1, inside.2.trans edge.right.inside.2⟩)
  have same := ReciprocalInverseModelOverlap.flip_eq (data.source.refine index) (cell.model.refine index)
    (parent.edge.point 0) parent.model.displacement interval sourceInside reciprocalInside lower
    (first := edge.left.parameter) (last := parameter) ⟨le_rfl, cell.ordered.le⟩ between
  rw [← point_line, ←
    point_line, cell.initial_transport] at same
  rw [← same]
  let value := (data.source.refine index).value.eval (parent.edge.point edge.left.parameter)
  have nearest : normSq (value - value) ≤ normSq (value + value) := by
    rw [Data.Gaussian.Basic.sub_self, normSq_zero]
    exact normSq_nonneg (value + value)
  unfold SignAlignment.build
  rw [dite_eq_left nearest]

/-- Throughout the original covered subarc, synchronized inverse models satisfy the retained residual and
inverse-ceiling discrepancy bound. -/
theorem distance_le (cell : Cell data edge) (index : Nat)
  (parameter : InverseRootPolynomial.Coordinate)
    (between : edge.left.parameter ≤ parameter ∧ parameter ≤ edge.right.parameter) :
    Basic.normSq ((data.source.refine index).value.eval (parent.edge.point parameter) -
      ReciprocalInverseModelOverlap.value curve (cell.model.refine index) (parent.edge.point parameter)) ≤
      6 * ((data.source.refine index).bound + (cell.model.refine index).bound) * data.inverseUpper := by
  have inside : 0 ≤ parameter ∧ parameter ≤ 1 :=
    ⟨edge.left.inside.1.trans between.1, between.2.trans edge.right.inside.2⟩
  let left := data.source.refine index
  let right := cell.model.refine index
  let alignment := SignAlignment.build (left.value.eval (parent.edge.point parameter))
    (ReciprocalInverseModelOverlap.value curve right (parent.edge.point parameter))
  have leftResidual : Basic.normSq (1 - curve.polynomial.eval (parent.edge.point parameter)
    *
      (left.value.eval (parent.edge.point parameter)) ^ 2) ≤ left.bound := by
    rw [← left.residual_eq, Basic.normSq_eq_canonical]
    exact left.residualBound _ (data.source_inside inside)
  have rightResidual := ReciprocalInverseModelOverlap.residual right
    (PreparedExteriorReciprocal.parent_point_nonzero data.boundary inside) (cell.contains parameter between)
  rw [Basic.normSq_eq_canonical] at leftResidual rightResidual
  have bound := alignment.distance_le leftResidual rightResidual left.bound_sixteenth
  simp only [← Basic.normSq_eq_canonical] at bound
  have selected : alignment.value = ReciprocalInverseModelOverlap.value curve right (parent.edge.point parameter) := by
    rw [alignment.value_eq, cell.flip_false index parameter between]
    rfl
  rw [selected] at bound
  exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (data.source_refine_norm_le index inside)
    (Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg left.bound_nonnegative right.bound_nonnegative)))

end Cell

/-- The model bank follows the retained dyadic edge spine.

Each constructor retains the head model and exact tail bank indexed by the same ordered edge list. -/
inductive Cells (data : Data patch count) : List ParameterEdge → Type
  /-- The empty original edge spine has no retained reciprocal models. -/ | nil :
    Cells data []
  /-- Retain the original head edge model and the exact remaining model spine. -/ | cons {edge :
    ParameterEdge} {remaining : List ParameterEdge}
      (head : Cell data edge) (tail :
        Cells data remaining) :
        Cells data (edge :: remaining)

constructive_injectivity Cells

namespace Cells

variable {data : Data patch count}

/-- Materialize the reciprocal models of the original edge list in order from the shared-source mesh. -/
@[expose] def build (mesh : Mesh data) : (edges : List
  ParameterEdge) →
    (∀ edge ∈ edges, edge ∈ mesh.edges) → Cells data edges
  | [], _ => .nil
  | edge :: remaining, member =>
      .cons (Cell.build mesh edge (member edge
        (List.mem_cons_self ..)))
        (build mesh remaining (fun other
          found => member other (List.mem_cons_of_mem _ found)))

/-- A retained original edge and its cached cell covering the requested original source parameter.

Its membership and interval witnesses refer to the selected edge of the supplied cached bank. -/
structure Located (data : Data patch count) (edges : List ParameterEdge) (parameter
  : InverseRootPolynomial.Coordinate) where
  /-- The retained original parameter edge selected from the cached cover. -/ edge : ParameterEdge
  /-- The selected edge belongs to the original retained edge list. -/ member : edge ∈ edges
  /-- The original cached reciprocal model and coverage certificate for the selected edge. -/ cell :
    Cell data edge
  /-- The requested original parameter lies between the retained selected endpoints. -/ between : edge.left.parameter ≤
    parameter ∧ parameter ≤ edge.right.parameter

constructive_injectivity Located

/-- Read a stored cell by finite rational comparisons; the existential coverage proof is used only to certify that the
scan cannot fall off its end. -/
@[expose] def locate (parameter : InverseRootPolynomial.Coordinate) : {edges : List ParameterEdge} → (cells
  : Cells data edges) →
    (∃ edge ∈ edges, edge.left.parameter ≤ parameter ∧ parameter ≤ edge.right.parameter) →
      Located data edges parameter
  | [], .nil, covered => by
      exact False.elim (by
        obtain ⟨edge, member, _⟩ := covered
        exact List.not_mem_nil member)
  | edge :: remaining, .cons head tail, covered =>
      if between : edge.left.parameter ≤ parameter ∧ parameter ≤ edge.right.parameter then
        ⟨edge, List.mem_cons_self .., head, between⟩
      else
        let found := locate parameter tail
          (by
          obtain ⟨other, member, inside⟩ := covered
          rcases Membership.mem_cons.mp member with same | member
          · subst other; exact False.elim (between inside)
          · exact ⟨other, member, inside⟩)
        ⟨found.edge, List.mem_cons_of_mem _ found.member, found.cell, found.between⟩

end Cells

/-- A complete finite dyadic mesh and its retained reciprocal-model bank for the original source parent.

The model bank is indexed by the exact edge spine stored in its retained mesh. -/
structure Cover (data : Data patch count) where
  /-- The retained common-radius dyadic mesh of the whole original source parent. -/ mesh :
    Mesh data
  /-- The cached reciprocal models indexed by the exact retained mesh edge spine. -/ cells :
    Cells data mesh.edges

constructive_injectivity Cover

namespace Cover

variable {data : Data patch count}

/-- Cache the complete original dyadic mesh and its matching reciprocal-model spine. -/
@[expose] def build (data : Data patch count) :
  Cover data :=
  let mesh := Mesh.build data
  ⟨mesh, Cells.build mesh mesh.edges (fun _ member =>
    member)⟩

/-- Every rational parameter of the entire original parent is covered by one of the materialized reciprocal models,
without another owner request. -/
@[expose] def locate (cover : Cover data) (parameter :
  InverseRootPolynomial.Coordinate) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    Cells.Located data cover.mesh.edges parameter :=
  cover.cells.locate parameter (by
    let found := cover.mesh.locate parameter inside
    exact ⟨found.edge, found.member, found.between⟩)

end Cover

/-- Covers of the actual retained parent spine, including each original primitive patch. No replacement period path or
second owner trace is built.

Each retained parent carries its existing patch, common model data and full reciprocal cover in the same source order.
-/
inductive ParentCovers : List (CenteredEdge curve differential) → Type 2
  /-- The empty original source-parent list has no retained reciprocal covers. -/ | nil :
    ParentCovers []
  /-- Retain the original head parent patch, shared model data and complete cover with the exact parent tail. -/ | cons
    {parent : CenteredEdge curve differential} {remaining : List
    (CenteredEdge curve differential)}
      (patch : PreparedPatch parent) (data : Data patch
        genus) (cover : Cover data)
      (tail : ParentCovers remaining) :
        ParentCovers (parent :: remaining)

constructive_injectivity ParentCovers

namespace ParentCovers

universe u

/-- Consume the retained head cover and exact tail of a nonempty original parent bank.

The original patch, genus-indexed model data, complete cover and unchanged
parent tail are passed directly to the supplied consumer. No source model,
cover, mesh or parent is rebuilt.
-/
@[expose] def withCons {parent : CenteredEdge curve differential}
    {remaining : List (CenteredEdge curve differential)}
    (covers : ParentCovers (parent :: remaining)) {Result : Type u}
    (consume : (patch : PreparedPatch parent) → (data : Data patch genus) →
      Cover data → ParentCovers remaining → Result) : Result :=
  match covers with
  | .cons patch data cover tail => consume patch data cover tail

/-- Construct complete reciprocal covers for every original retained source parent from its existing covered primitive
cache. -/
@[expose] def build : (parents : List (CenteredEdge curve differential)) →
    CoveredParents genus parents →
    (∀ parent ∈ parents, ParentOnBoundary parent (Cuts.Ambient curve)) →
      ParentCovers parents
  | [], .nil, _ => .nil
  | parent :: remaining, .cons patch finishInside tail, boundary =>
      let data := Data.build patch genus (boundary parent (List.mem_cons_self ..)) finishInside
      .cons patch data (Cover.build data)
        (build remaining tail (fun
          other member => boundary other (List.mem_cons_of_mem _ member)))

end ParentCovers

namespace Segment

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition (CoveredSegment)
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)

variable {start finish : InverseRootPolynomial.Gaussian} {segment :
  ClearSegment curve.polynomial
  (Ambient curve) start finish}
  {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)} {piece :
    CoveredSegment segment owner} {sheet : Fin 2}

/-- A complete reciprocal model bank for an existing period segment on an ambient side. Every bound and finite mesh is
derived from its retained cache. -/
@[expose] def acquire (cache : ParentCache piece.path differential sheet) (side :
  SameSide (Ambient curve) start finish) :
    ParentCovers cache.parents :=
  ParentCovers.build cache.parents cache.covered (fun _
    member => PreparedSegmentBoundaryGeometry.segment_parent_boundary cache
    (by simpa only [ClearSegment.pointAt_zero] using segment.pointAt_contains piece.within 0 (by decide))
    (by simpa only [ClearSegment.pointAt_one] using segment.pointAt_contains piece.within 1 (by decide)) side member)

end Segment
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
