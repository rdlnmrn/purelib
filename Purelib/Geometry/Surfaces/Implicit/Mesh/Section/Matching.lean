module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
public import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Cardinality
import Purelib.Tactic.QuotientFreeOmega

/-! # Comparing checked implicit meshes with matching physical triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Bijection Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Fin.Cardinality (fin_card_le_of_injective_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}

/-- The selected original corner has the same exact physical linear point in the two meshes. -/
@[expose] public def PhysicalCornerMatches
    (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) (code : Fin (left.flat.faceCount * 3)) : Prop :=
  let face := divNat code
  let slot := modNat code
  (left.flat.source face slot).position left.ambient.proposal.positions =
    (right.flat.source (faces.forward face) ((slots face).forward slot)).position right.ambient.proposal.positions

/-- Decide the submitted correspondence by comparing its three actual spatial coordinates. -/
public instance (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) (code : Fin (left.flat.faceCount * 3)) :
    Decidable (PhysicalCornerMatches left right faces slots code) := by
  unfold PhysicalCornerMatches
  infer_instance

/-- Check a proposed triangle matching at each of its actual original corner occurrences.

A failed row gives an original face and slot by the packed index. A
successful check certifies exact physical equality at every matched
corner, using the original source geometry of each of the two meshes.
-/
public def checkPhysicalFaces (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) :
    Check (PhysicalCornerMatches left right faces slots) :=
  Check.check (PhysicalCornerMatches left right faces slots)

/-- Read the verified equality at one displayed original face and slot. -/
private theorem matchedCorner (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalCornerMatches left right faces slots code)
    (face : Fin left.flat.faceCount) (slot : Fin 3) :
    (left.flat.source face slot).position left.ambient.proposal.positions =
      (right.flat.source (faces.forward face) ((slots face).forward slot)).position
        right.ambient.proposal.positions := by
  have original := matched (Fin.mkDivMod face slot)
  unfold PhysicalCornerMatches at original
  rw [divNat_mkDivMod, modNat_mkDivMod] at original
  exact original

variable {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}

/-- Read a proposed matching corner in the original target mesh. -/
@[expose] public def matchingCorner {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) (corner : Corner leftMesh.owner) : Corner rightMesh.owner :=
  ⟨faces.forward corner.face, (slots corner.face).forward corner.position⟩

/-- The proposed matching is injective on original corner occurrences. -/
public theorem matchingCorner_injective {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) :
    Function.Injective (matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots) := by
  intro first last same
  have face := faces.forward_injective (congrArg Corner.face same)
  apply Corner.ext face
  have slot := congrArg Corner.position same
  change (slots first.face).forward first.position = (slots last.face).forward last.position at slot
  rw [← face] at slot
  exact (slots first.face).forward_injective slot

/-- Every original target corner is obtained from an explicit matched source corner. -/
public theorem matchingCorner_surjective {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) :
    Function.Surjective (matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots) := by
  intro target
  let face := faces.backward target.face
  refine ⟨⟨face, (slots face).backward target.position⟩, ?_⟩
  exact Corner.ext (faces.forward_backward _) ((slots face).forward_backward _)

/-- The proposed map preserves the actual cyclic successor and actual edge crossing of this corner. -/
@[expose] public def PhysicalIncidenceMatches (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) (code : Fin (left.flat.faceCount * 3)) : Prop :=
  let corner := Corner.ofCode leftMesh.owner code
  let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
  move corner.next = (move corner).next ∧
    (leftMesh.manifold.incidence.mate corner).map move = rightMesh.manifold.incidence.mate (move corner)

/-- Exact cyclic and edge mates are decidable on the actual bounded corners. -/
public instance (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) (code : Fin (left.flat.faceCount * 3)) :
    Decidable (PhysicalIncidenceMatches leftMesh rightMesh faces slots code) := by
  unfold PhysicalIncidenceMatches
  infer_instance

/-- Check the same geometric correspondence against the original directed edge occurrence data.

Both physical positions and the actual cyclic and opposite-corner
transitions are checked at every original source corner.
-/
public def checkPhysicalMesh (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3) :
    Check (fun code => PhysicalCornerMatches left right faces slots code ∧
      PhysicalIncidenceMatches leftMesh rightMesh faces slots code) :=
  Check.check _

/-- A successful comparison carries original cyclic and crossing steps through the actual target incidence. -/
public theorem matchingCorner_incidence (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalIncidenceMatches leftMesh rightMesh faces slots code)
    (corner : Corner leftMesh.owner) :
    let move := matchingCorner (leftMesh := leftMesh) (rightMesh := rightMesh) faces slots
    move corner.next = (move corner).next ∧
      (leftMesh.manifold.incidence.mate corner).map move = rightMesh.manifold.incidence.mate (move corner) := by
  have original := matched corner.code
  unfold PhysicalIncidenceMatches at original
  rw [Corner.ofCode_code] at original
  exact original

/-- A checked physical triangle match identifies the original indexed vertices in both directions.

Each vertex is sent through an actual incident triangle corner. The
original edge readback and physical separation prove inverse laws.
-/
public def physicalVertexBijection (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalCornerMatches left right faces slots code) :
    Bijection leftProposal.vertexCount rightProposal.vertexCount := by
  let targetCorner (vertex : Fin leftProposal.vertexCount) : Corner rightMesh.owner :=
    let original := (leftMesh.locateKey vertex).val
    ⟨faces.forward original.face, (slots original.face).forward original.position⟩
  let sourceCorner (vertex : Fin rightProposal.vertexCount) : Corner leftMesh.owner :=
    let original := (rightMesh.locateKey vertex).val
    let face := faces.backward original.face
    ⟨face, (slots face).backward original.position⟩
  let forward := fun vertex => (targetCorner vertex).vertex
  let backward := fun vertex => (sourceCorner vertex).vertex
  have forwardPosition (vertex : Fin leftProposal.vertexCount) :
      right.meshVertexPosition rightProposal (forward vertex) = left.meshVertexPosition leftProposal vertex := by
    let original := leftMesh.locateKey vertex
    have key := MeshProposal.sameKey_eq original.property
    have position := congrArg (fun edge => edge.position left.ambient.proposal.positions) key
    exact (right.meshVertexPosition_of_corner rightMesh (targetCorner vertex)).trans
      ((matchedCorner faces slots matched original.val.face original.val.position).symm.trans
        (position.symm.trans (left.meshVertexPosition_eq leftProposal vertex).symm))
  have backwardPosition (vertex : Fin rightProposal.vertexCount) :
      left.meshVertexPosition leftProposal (backward vertex) = right.meshVertexPosition rightProposal vertex := by
    let original := rightMesh.locateKey vertex
    let face := faces.backward original.val.face
    let slot := (slots face).backward original.val.position
    have selected := matchedCorner faces slots matched face slot
    rw [show faces.forward face = original.val.face from faces.forward_backward _,
      show (slots face).forward slot = original.val.position from (slots face).forward_backward _] at selected
    have key := MeshProposal.sameKey_eq original.property
    have position := congrArg (fun edge => edge.position right.ambient.proposal.positions) key
    exact (left.meshVertexPosition_of_corner leftMesh (sourceCorner vertex)).trans
      (selected.trans (position.symm.trans (right.meshVertexPosition_eq rightProposal vertex).symm))
  exact ⟨forward, backward, fun vertex =>
    left.meshVertexPosition_injective leftMesh
      ((backwardPosition (forward vertex)).trans (forwardPosition vertex)), fun vertex =>
    right.meshVertexPosition_injective rightMesh
      ((forwardPosition (backward vertex)).trans (backwardPosition vertex))⟩

/-- Matching actual physical triangles imply equality of the independent closed-mesh Euler counts.

The face matching and derived physical vertex bijection give equality
of both original cell counts. Closed incidence in each mesh supplies
its own edge count, without a count comparison hypothesis.
-/
public theorem euler_eq_of_physicalFaces (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (faces : Bijection left.flat.faceCount right.flat.faceCount)
    (slots : Fin left.flat.faceCount → Bijection 3 3)
    (matched : ∀ code, PhysicalCornerMatches left right faces slots code) :
    leftMesh.owner.eulerCharacteristic = rightMesh.owner.eulerCharacteristic := by
  let vertices := physicalVertexBijection leftMesh rightMesh faces slots matched
  have sameVertices : leftProposal.vertexCount = rightProposal.vertexCount :=
    Nat.le_antisymm (fin_card_le_of_injective_direct vertices.forward vertices.forward_injective)
      (fin_card_le_of_injective_direct vertices.backward vertices.reverse.forward_injective)
  have sameFaces : left.flat.faceCount = right.flat.faceCount :=
    Nat.le_antisymm (fin_card_le_of_injective_direct faces.forward faces.forward_injective)
      (fin_card_le_of_injective_direct faces.backward faces.reverse.forward_injective)
  have first := leftMesh.manifold.closed_vertex_face_count leftMesh.closed
  have last := rightMesh.manifold.closed_vertex_face_count rightMesh.closed
  omega0

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
