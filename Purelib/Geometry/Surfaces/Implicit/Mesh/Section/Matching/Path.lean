module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Matching
public import Purelib.Topology.Surface.Triangulation.Link.Path

/-! # Transport of actual vertex-link paths by a checked physical mesh matching -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.Incidence (Path Crossing)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}

/-- Crossing an original edge and advancing to the next corner commutes with the checked occurrence match. -/
public theorem matchingCorner_successor (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalIncidenceMatches leftMesh rightMesh faces slots code)
    (corner : Corner leftMesh.owner) :
    let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
    (leftMesh.manifold.incidence.successor corner).map move =
      rightMesh.manifold.incidence.successor (move corner) := by
  let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
  let first := leftMesh.manifold.incidence
  let last := rightMesh.manifold.incidence
  have mates := (matchingCorner_incidence leftMesh rightMesh faces slots matched corner).2
  change (first.mate corner |>.map Corner.next |>.map move) = (last.mate (move corner)).map Corner.next
  change (first.mate corner).map move = last.mate (move corner) at mates
  rw [← mates]
  cases first.mate corner with
  | none => rfl
  | some paired => exact congrArg some (matchingCorner_incidence leftMesh rightMesh faces slots matched paired).1

/-- Move the original ordered vertex-link path through the matched actual destination slots.

Each source step determines a target successor by the checked cyclic and
edge pairing laws. The output reads its own original slot and preserves
the displayed corner endpoints and order.
-/
public def matchingCorner_path (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalIncidenceMatches leftMesh rightMesh faces slots code) :
    {first last : Corner leftMesh.owner} → Path leftMesh.manifold.incidence first last →
      let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
      Path rightMesh.manifold.incidence (move first) (move last)
  | _, _, .nil corner => .nil (matchingCorner faces slots corner)
  | _, _, .cons (first := first) (next := next) crossing tail => by
    let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
    let incidence := leftMesh.manifold.incidence
    have stepped : incidence.successor first = some next := by
      change (incidence.mate first).map Corner.next = some next
      rw [incidence.mate_of_internal first crossing.cell crossing.reversed crossing.slot_eq]
      exact congrArg some crossing.target_eq
    have carried := (matchingCorner_successor leftMesh rightMesh faces slots matched first).symm.trans
      (congrArg (fun corner : Option (Corner leftMesh.owner) => corner.map move) stepped)
    exact .cons (Crossing.ofSuccessor rightMesh.manifold.incidence carried)
      (matchingCorner_path leftMesh rightMesh faces slots matched tail)

/-- The transported path has exactly the original target corners in mapped order. -/
public theorem matchingCorner_path_targets (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalIncidenceMatches leftMesh rightMesh faces slots code)
    {first last : Corner leftMesh.owner} (path : Path leftMesh.manifold.incidence first last) :
    let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
    (matchingCorner_path leftMesh rightMesh faces slots matched path).targets = path.targets.map move := by
  induction path with
  | nil _ => rfl
  | cons crossing tail retained =>
    rw [matchingCorner_path]
    exact congrArg (List.cons _) retained

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
