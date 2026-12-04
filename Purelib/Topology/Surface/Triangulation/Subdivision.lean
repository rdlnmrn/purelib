module

public import Purelib.Topology.Surface.Triangulation.Insertion
public import Purelib.Topology.Surface.Triangulation.EdgeSplit
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Euler

/-! # Common subdivisions of original occurrence triangulations -/

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon

set_option genInjectivity false in
/-- A finite chain of subdivisions from an original triangulation to its actual endpoint.

Each step keeps its original face or edge occurrence. Edge splits use
the input's checked incidence, and the full six-child move uses the
original occurrence table.
-/
public inductive Subdivision {vertices faces : Nat} (original : Stokes.Triangulation vertices faces) :
    {nextVertices nextFaces : Nat} → Stokes.Triangulation nextVertices nextFaces → Type where
  /-- Keep the original triangulation as the zero-step endpoint. -/
  | retain : Subdivision original original
  /-- Insert a vertex at the selected actual face of the previous endpoint. -/
  | insertFace {v f : Nat} {owner : Stokes.Triangulation v (f + 1)}
      (previous : Subdivision original owner) (face : Fin (f + 1)) :
      Subdivision original (Insertion.ofFace owner face)
  /-- Split the selected original boundary-edge occurrence of the previous endpoint. -/
  | splitBoundary {v f : Nat} {owner : Stokes.Triangulation v (f + 1)} {gluing : Gluing owner}
      (previous : Subdivision original owner) (checked : Incidence gluing) (edge : Fin owner.boundary.length) :
      Subdivision original (EdgeSplit.ofBoundary checked edge)
  /-- Split the selected paired internal-edge occurrence of the previous endpoint. -/
  | splitInterior {v f : Nat} {owner : Stokes.Triangulation v (f + 1)} {gluing : Gluing owner}
      (previous : Subdivision original owner) (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
      Subdivision original (EdgeSplit.Interior.ofEdge checked edge)
  /-- Subdivide every previous face using the original corner and half-edge inventory. -/
  | refineOccurrences {v f : Nat} {owner : Stokes.Triangulation v f} {gluing : Gluing owner}
      (previous : Subdivision original owner) (checked : OccurrenceIncidence gluing) :
      Subdivision original (OccurrenceRefinement.triangulation checked)

namespace Subdivision

variable {vertices faces nextVertices nextFaces : Nat}
variable {original : Stokes.Triangulation vertices faces}
variable {target : Stokes.Triangulation nextVertices nextFaces}

/-- Concatenate two finite subdivision paths through the same retained intermediate triangulation. -/
public def append {middleVertices middleFaces : Nat}
    {middle : Stokes.Triangulation middleVertices middleFaces} (first : Subdivision original middle) :
    {lastVertices lastFaces : Nat} → {last : Stokes.Triangulation lastVertices lastFaces} →
      Subdivision middle last → Subdivision original last
  | _, _, _, .retain => first
  | _, _, _, .insertFace previous face => .insertFace (append first previous) face
  | _, _, _, .splitBoundary previous checked edge => .splitBoundary (append first previous) checked edge
  | _, _, _, .splitInterior previous checked edge => .splitInterior (append first previous) checked edge
  | _, _, _, .refineOccurrences previous checked => .refineOccurrences (append first previous) checked

/-- The actual endpoint's Euler count equals its original triangulation's independent count. -/
public theorem euler_eq (path : Subdivision original target) :
    target.eulerCharacteristic = original.eulerCharacteristic := by
  induction path with
  | retain => rfl
  | insertFace previous face retained => exact (Insertion.euler_preserved _ face).trans retained
  | splitBoundary previous checked edge retained => exact (EdgeSplit.euler_preserved checked edge).trans retained
  | splitInterior previous checked edge retained =>
      exact (EdgeSplit.Interior.euler_preserved checked edge).trans retained
  | refineOccurrences previous checked retained => exact (OccurrenceRefinement.euler_preserved checked).trans retained

/-- Two original triangulations have equal Euler counts when their actual subdivisions reach one common endpoint. -/
public theorem euler_eq_of_common {firstVertices firstFaces lastVertices lastFaces : Nat}
    {first : Stokes.Triangulation firstVertices firstFaces} {last : Stokes.Triangulation lastVertices lastFaces}
    (left : Subdivision first target) (right : Subdivision last target) :
    first.eulerCharacteristic = last.eulerCharacteristic :=
  left.euler_eq.symm.trans right.euler_eq

end Subdivision

end Purelib.Topology.Surface.Triangulation
