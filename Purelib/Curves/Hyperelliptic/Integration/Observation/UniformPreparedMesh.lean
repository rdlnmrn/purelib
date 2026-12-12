module
import Purelib.Data.Nat.Order
import Purelib.Data.List.Membership
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Roots.PreparedSheetContinuation
public import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
public import Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinementsCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedDyadicRefinements
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods
import Purelib.Roots.SquareRoot.UniformPrimitiveMesh
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionAutomaticModels
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Power.Gaussian
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootDegree
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.Track.Basic

open Purelib.Roots.SquareRoot

open Purelib.Roots

open Purelib.Roots.SquareRoot.Continuation

/-!
# Covered executable prepared subdivisions

One computed depth pays both primitive coverage and prepared continuation
safety.  The actual dependent subdivision, persisted centers, and ordinary
edge list are cached together with a covered primitive patch for each edge.
Generated subdivisions and centers may enter through the semantic constructor;
the automatic constructor has no successful-check or coverage premise.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Geometry.Path.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Geometry
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Roots.PreparedSheetContinuation
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh

/-- Exact rational coordinates and quantitative bounds. -/
private abbrev Coordinate := Fraction.Rational
/-- Exact Gaussian rational coordinates of the prepared segment. -/
private abbrev Gaussian := Data.Gaussian.Basic.Canonical
/-- A rational box retaining the segment ambient region. -/
private abbrev Box := Rational.Box
/-- The executable Gaussian polynomial defining the curve. -/
private abbrev Polynomial := Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (firstEndpoint lastEndpoint)

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods (Bounds)
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (Mesh)

/-- The retained square-root owner for the polynomial value at an endpoint. -/
abbrev Owner := SquareRootContinuationChain.Owner

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}

/-- Retain a covering patch for every displayed parent and both of its endpoints.

The dependent spine keeps each original parent as its index and stores its exact patch together with the same endpoint
containment and tail association. -/
inductive CoveredParents (count : Nat) : List (CenteredEdge curve differential) → Type
  /-- The empty parent list requires no covering patches. -/ | nil :
    UniformPreparedMesh.CoveredParents count []
  /-- Retain a patch covering the head parent endpoint and the covering certificates for its exact tail. -/ | cons
    {parent : CenteredEdge curve differential} {remaining : List
    (CenteredEdge curve differential)}
      (patch : PreparedPatch parent)
      (finishInside : (patch.neighborhood count).box.Contains (parent.edge.point 1))
      (tail : UniformPreparedMesh.CoveredParents count remaining) :
        UniformPreparedMesh.CoveredParents count (parent ::
        remaining)

constructive_injectivity CoveredParents

namespace CoveredParents

section Fold

universe u

variable {motive : ∀ {parents : List (CenteredEdge curve differential)},
  CoveredParents count parents → Type u}

/-- Fold the original covered-parent spine with an abstract result and its exact delayed tail.

The algebra receives the original head parent, patch and endpoint evidence.
Its tail worker traverses the literal remaining spine only when requested;
no parent, patch, preparation or observation is reconstructed.
-/
@[expose] def fold (empty : motive .nil)
    (step : ∀ {parent : CenteredEdge curve differential} {parents : List (CenteredEdge curve differential)}
      (patch : PreparedPatch parent)
      (finishInside : (patch.neighborhood count).box.Contains (parent.edge.point 1))
      (remaining : CoveredParents count parents),
      (Unit → motive remaining) → motive (.cons patch finishInside remaining)) :
    ∀ {parents : List (CenteredEdge curve differential)} (covered : CoveredParents count parents), motive covered
  | _, .nil => empty
  | _, .cons patch finishInside remaining =>
      step patch finishInside remaining (fun _ => fold empty step remaining)
termination_by structural _ covered => covered

end Fold

/-- Read the actual original parent list stored by this covering spine without rerunning its numerical producer. -/
@[expose] def parentList {parents : List (CenteredEdge curve differential)} (covered : CoveredParents count parents) :
    List (CenteredEdge curve differential) := by
  cases covered with
  | nil => exact []
  | @cons parent remaining _ _ _ => exact parent :: remaining

/-- The covering spine's actual retained parent list is exactly its original index list. -/
theorem parentList_eq {parents : List (CenteredEdge curve differential)} (covered : CoveredParents count parents) :
    covered.parentList = parents := by cases covered <;> rfl

variable {ambient : Rational.Box} {start finish :
  Data.Gaussian.Basic.Canonical}
  {segment : ClearPath.ClearSegment curve.polynomial ambient start finish} {within :
    segment.WithinAmbient}

/-- Attach a covering primitive patch to each edge of the retained subdivision.

The dependent spine preserves the exact edge-to-patch association. One retained segment bound cache supplies every
patch, while the original tail and its centers are passed unchanged to the recursion. -/
@[expose] def ofSubdivision (bounds : Bounds segment) (mesh : Mesh
  bounds) (sheet : Fin 2) (count : Nat)
    {left : PreparedSubdivisionModelCore.Endpoint} {owner :
      Owner (curve.polynomial.eval (segment.pointAt
      left.parameter))} :
    (subdivision : PreparedSheetContinuation.Subdivision segment within left owner) →
    (centers : CenterStates curve differential sheet subdivision) →
    (covered : ∀ edge ∈ subdivision.parameterEdges, edge ∈ mesh.edges) →
    CoveredParents count
      (centeredEdges curve differential sheet subdivision centers)
  | .stop _ _, _, _ => .nil
  | .next left owner request cached ordered small remaining, centers, covered => by
      let parent : CenteredEdge curve differential :=
        ⟨edgeOfStep curve differential segment within left owner request cached ordered small sheet, centers.1⟩
      let patch := PreparedPatch.ofBounds parent bounds
      have headMember : parent.parameterEdge ∈ mesh.edges := covered _ (List.mem_cons_self ..)
      exact .cons patch (patch.finish_inside_of_mesh count mesh headMember)
        (CoveredParents.ofSubdivision bounds
          mesh sheet count remaining centers.2
          (fun edge member => covered edge (List.mem_cons_of_mem _ member)))
termination_by structural subdivision => subdivision

end CoveredParents

namespace Mesh

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
  Rational.Box} {start finish : Data.Gaussian.Basic.Canonical}
  {segment : ClearPath.ClearSegment polynomial ambient start finish}

/-- Combine the primitive covering depth and prepared-safety depth into one retained mesh.

Their natural maximum pays both requirements. Each original depth is computed once, and the returned cache retains its
original power-of-two edge count and covering certificate. -/
@[expose] def prepared (bounds : Bounds segment) : Mesh bounds :=
  let cover := Mesh.build bounds
  let safe := Subdivision.sufficientDyadicDepth segment
    firstEndpoint lastEndpoint bounds.rootDiameter
  let depth := max cover.depth safe
  { depth := depth
    edgeCount := 2 ^ depth
    edgeCount_eq := rfl
    small := (quarterRadius_antitone (normSq_nonneg (finish - start))
      (Data.Nat.Order.le_max_left _ _)).trans_lt cover.small }

/-- The computed mesh depth pays the retained prepared-continuation safety requirement.

The direct natural maximum certificate bounds the cached safety depth by the same displayed mesh depth without replaying
either preparation. -/
theorem prepared_depth_sufficient (bounds : Bounds segment) :
    Subdivision.sufficientDyadicDepth segment firstEndpoint lastEndpoint
      bounds.rootDiameter ≤
      (prepared bounds).depth :=
        Data.Nat.Order.le_max_right _ _

/-- Every dyadic edge of a strictly ordered parameter interval remains strictly ordered.

The original list membership selects a retained half at each subdivision step. Its midpoint inequality preserves the
exact original endpoint order through that same tail. -/
private theorem dyadicEdges_strict (depth : Nat) (left right : PreparedSubdivisionModelCore.Endpoint)
    (ordered : left.parameter < right.parameter)
    {edge : Subdivision.ParameterEdge}
    (member : edge ∈ Subdivision.dyadicEdges depth left right) :
    edge.left.parameter < edge.right.parameter := by
  induction depth generalizing left right with
  | zero =>
      have same := Membership.mem_singleton.mp member
      subst edge
      exact ordered
  | succ depth ih =>
      rcases Membership.mem_append.mp member with member | member
      · exact ih _ _ (ClearSheetContinuation.left_lt_midpoint ordered) member
      · exact ih _ _ (ClearSheetContinuation.midpoint_lt_right ordered) member

/-- Every edge in a uniform primitive mesh has strictly increasing endpoint parameters. -/
theorem edge_strict {bounds : Bounds segment} (mesh : Mesh bounds)
    {edge : Subdivision.ParameterEdge} (member : edge ∈ mesh.edges) :
    edge.left.parameter < edge.right.parameter :=
  dyadicEdges_strict mesh.depth
    firstEndpoint lastEndpoint (by decide) member

end Mesh

/-- A prepared segment with primitive coverage for its persisted centered-edge list.

The mesh, dependent subdivision and center cache remain linked by their exact stored readback equations. Each retained
parent has its own covering patch and endpoint witness. -/
structure CoveredSegment {ambient : Rational.Box} {start finish : Data.Gaussian.Basic.Canonical}
    (segment : ClearPath.ClearSegment curve.polynomial ambient start finish) (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval
      (segment.pointAt UniformPrimitiveMesh.firstEndpoint.parameter)))
    (differential : Differential genus) (sheet : Fin 2) (count : Nat) where
  /-- The retained primitive-neighborhood bounds for the original segment. -/ bounds :
    Bounds segment
  /-- The finite mesh certified against those exact retained bounds. -/ mesh : Mesh bounds
  /-- The actual prepared dependent subdivision beginning at the original square-root owner. -/ subdivision :
    PreparedSheetContinuation.Subdivision segment within firstEndpoint owner
  /-- The subdivision parameter edges are exactly the retained mesh edges. -/ mesh_eq : subdivision.parameterEdges =
    mesh.edges
  /-- The prepared subdivision finishes at the original terminal parameter. -/ endpoint_eq : subdivision.endpoint =
    lastEndpoint
  /-- The persisted differential center states indexed by the exact prepared subdivision. -/ centers :
    CenterStates curve differential sheet subdivision
  /-- The cached ordinary list of prepared centered edges. -/ parents : List (CenteredEdge
    curve differential)
  /-- The cached parent list equals extraction from the retained subdivision and center states. -/ parents_eq : parents
    = centeredEdges curve differential sheet subdivision centers
  /-- Each cached parent has its corresponding primitive patch and endpoint coverage. -/ covered :
    CoveredParents count parents

constructive_injectivity CoveredSegment

namespace CoveredSegment

variable {ambient : Rational.Box} {start finish :
  Data.Gaussian.Basic.Canonical}
  {segment : ClearPath.ClearSegment curve.polynomial ambient start finish} {within :
    segment.WithinAmbient}
  {owner : Owner (curve.polynomial.eval
    (segment.pointAt UniformPrimitiveMesh.firstEndpoint.parameter))} {sheet : Fin 2}

/-- Retain a covered segment from supplied subdivision and center caches.

The supplied mesh and endpoint equations identify the exact original geometry. The constructor extracts its ordered
parents once and associates each with its covering patch. -/
@[expose] def ofSubdivision (bounds : Bounds segment) (mesh : Mesh
  bounds)
    (subdivision : PreparedSheetContinuation.Subdivision segment within firstEndpoint owner)
    (meshEq : subdivision.parameterEdges = mesh.edges) (endpointEq : subdivision.endpoint =
      lastEndpoint)
    (centers : CenterStates curve differential sheet subdivision) (count : Nat) :
    CoveredSegment segment within owner differential
      sheet count where
  bounds := bounds
  mesh := mesh
  subdivision := subdivision
  mesh_eq := meshEq
  endpoint_eq := endpointEq
  centers := centers
  parents := centeredEdges curve differential sheet subdivision centers
  parents_eq := rfl
  covered := CoveredParents.ofSubdivision bounds mesh
    sheet count subdivision centers (by
    intro edge member
    rw [meshEq] at member
    exact member)

/-- Execute a sufficiently fine safe mesh with persisted center states.

The cached primitive bounds determine a covering depth and safety depth. The original checked dyadic procedure and
canonical centers then provide the retained subdivision, endpoint and complete parent cover. -/
@[expose] def ofBounds (bounds : Bounds segment) (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval
      (segment.pointAt UniformPrimitiveMesh.firstEndpoint.parameter)))
    (differential : Differential genus) (sheet : Fin 2) (count : Nat) :
    CoveredSegment segment within owner differential
      sheet count := by
  let mesh := Mesh.prepared bounds
  have safe := Subdivision.dyadicMeshSafe_of_sufficientDepth_le segment
    firstEndpoint lastEndpoint owner mesh.depth bounds.rootDiameter
      bounds.rootDiameter_positive
    (by decide) (Mesh.prepared_depth_sufficient bounds)
  let subdivision := Subdivision.checkedDyadic segment within firstEndpoint
    lastEndpoint owner
    mesh.depth bounds.rootDiameter bounds.rootDiameter_positive safe
  have success := Subdivision.tryDyadic_eq_some_checkedDyadic segment within
    firstEndpoint lastEndpoint owner mesh.depth bounds.rootDiameter
      bounds.rootDiameter_positive safe
  have meshEq : subdivision.parameterEdges = mesh.edges :=
    Subdivision.tryDyadic_parameterEdges segment within firstEndpoint
      lastEndpoint owner
      mesh.depth bounds.rootDiameter bounds.rootDiameter_positive success
  have endpointEq := Subdivision.tryDyadic_endpoint segment within firstEndpoint
    lastEndpoint owner
    mesh.depth bounds.rootDiameter bounds.rootDiameter_positive success
  let centers := PreparedSubdivisionAutomaticModels.canonicalCenterStates curve differential sheet subdivision
  exact ofSubdivision bounds mesh
    subdivision meshEq endpointEq centers count

/-- Construct a covered prepared segment from its clear geometry and retained starting owner.

Primitive bounds, a sufficient safe mesh and its persisted center states are computed together, and the resulting
ordinary parent list remains tied to that exact dependent subdivision. -/
@[expose] def build (segment : ClearPath.ClearSegment curve.polynomial ambient start finish) (within :
  segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval
      (segment.pointAt UniformPrimitiveMesh.firstEndpoint.parameter)))
    (differential : Differential genus) (sheet : Fin 2) (count : Nat) :
    CoveredSegment segment within owner differential
      sheet count :=
  ofBounds
    (Bounds.build segment) within owner differential sheet count

/-- The cached ordinary parent list has exactly the computed mesh size. -/
theorem parents_length (covered : CoveredSegment
  segment within owner differential sheet count) :
    covered.parents.length = covered.mesh.edgeCount := by
  have geometry : covered.parents.map CenteredEdge.parameterEdge = covered.mesh.edges := by
    rw [covered.parents_eq, centeredEdges_parameterEdges, covered.mesh_eq]
  have sizes := congrArg List.length geometry
  rw [Map.length_map, covered.mesh.edges_length] at sizes
  exact sizes

/-- Every retained parent in a covered segment has strictly increasing parameter endpoints. -/
theorem parent_proper (covered : CoveredSegment segment
  within owner differential sheet count)
    {parent : CenteredEdge curve differential} (member : parent ∈ covered.parents) :
    parent.edge.left.parameter < parent.edge.request.endpoint.parameter := by
  have geometry : covered.parents.map CenteredEdge.parameterEdge = covered.mesh.edges := by
    rw [covered.parents_eq, centeredEdges_parameterEdges, covered.mesh_eq]
  have edgeMember : parent.parameterEdge ∈ covered.mesh.edges := by
    rw [← geometry]
    exact Map.mem_map.mpr ⟨parent, member, rfl⟩
  exact Mesh.edge_strict covered.mesh edgeMember

/-- Pointwise strictness of a finite parent list gives its dependent all-parents-proper certificate. -/
private theorem allParentsProper_of_members (parents : List (CenteredEdge curve
  differential))
    (proper : ∀ parent ∈ parents, parent.edge.left.parameter < parent.edge.request.endpoint.parameter) :
    PreparedDyadicRefinements.AllParentsProper parents := by
  induction parents with
  | nil => trivial
  | cons parent remaining ih =>
      exact ⟨proper parent (List.mem_cons_self ..), ih (fun child member => proper child (List.mem_cons_of_mem _
        member))⟩

/-- The complete cached parent list of a covered segment is proper. -/
theorem parents_proper (covered : CoveredSegment
  segment within owner differential sheet count) :
    PreparedDyadicRefinements.AllParentsProper covered.parents :=
  allParentsProper_of_members
    covered.parents (fun _ member => covered.parent_proper member)

/-- The covered samples are an actual connected prepared path with the original lifted endpoints, not merely an
unordered collection of cells. -/
@[expose] def chain (covered : CoveredSegment segment
  within owner differential sheet count) :
    CenteredPathChain covered.parents
      (start := { coordinate := start, sheet := sheet })
      (finish := { coordinate := finish, sheet := sheet }) := by
  rw [covered.parents_eq]
  let original := CenteredPathChain.ofCenteredSubdivision
    curve differential sheet covered.subdivision covered.centers
  have first : segment.pointAt UniformPrimitiveMesh.firstEndpoint.parameter = start := segment.pointAt_zero
  have last : segment.pointAt covered.subdivision.endpoint.parameter = finish := by
    rw [covered.endpoint_eq]
    exact segment.pointAt_one
  exact (original.castStart (congrArg
    (fun coordinate : Data.Gaussian.Basic.Canonical => ({ coordinate := coordinate, sheet := sheet } :
      Lifted.Basic.LiftedPoint 2)) first)).castFinish
    (congrArg (fun coordinate : Data.Gaussian.Basic.Canonical => ({ coordinate := coordinate, sheet := sheet } :
      Lifted.Basic.LiftedPoint 2)) last)

/-- Enter the existing executable refinement pipeline with constructed nondegeneracy and connectivity, while retaining
the separately cached cover. -/
@[expose] def refinementState (covered : CoveredSegment
  segment within owner differential sheet count) :
    DirectRefinementState curve differential :=
  covered.chain.toDirectRefinementState covered.parents_proper

end CoveredSegment

end Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh

end
