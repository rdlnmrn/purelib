module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common
import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.Tactic.Ring

/-! # Exact initial coordinates and regular faces of a common cut -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (referenceDeterminant_normal)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

/-- The initial labelled mesh reads the same positions as the original affine section faces. -/
public theorem originalPosition_eq (mesh : SectionMesh proposal)
    (parent : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational) :
    prepared.linearPosition parent weights = AffineCut.trianglePosition
      (AffineCut.faceCorners mesh.owner (AffineFaceCut.oldPosition prepared proposal) parent) weights := by
  rw [prepared.linearPosition_coordinates]
  have corner (slot : Fin 3) :
      AffineCut.faceCorners mesh.owner (AffineFaceCut.oldPosition prepared proposal) parent slot =
        (prepared.flat.source parent slot).position prepared.ambient.proposal.positions :=
    mesh.corner_position prepared.ambient.proposal.positions (⟨parent, slot⟩ : Corner mesh.owner)
  have component (read : Vector3 Rational → Rational) :
      sumFin (fun slot => weights slot * read
        ((prepared.flat.source parent slot).position prepared.ambient.proposal.positions)) =
      sumFin (fun slot => weights slot * read
        (AffineCut.faceCorners mesh.owner (AffineFaceCut.oldPosition prepared proposal) parent slot)) :=
    sumFin_congr (fun slot => congrArg (fun point => weights slot * read point) (corner slot).symm)
  exact Vector3.ext (component Vector3.t) (component Vector3.r) (component Vector3.s)

/-- Every initial mesh triangle has a nonzero physical normal.

The original tetrahedral section supplied a reference vertex with
strict outward orientation for this same ordered triangle. A zero
normal would make that retained signed determinant zero.
-/
public theorem originalFace_normal_ne_zero (mesh : SectionMesh proposal)
    (face : Fin prepared.flat.faceCount) :
    let points := AffineCut.faceCorners mesh.owner (AffineFaceCut.oldPosition prepared proposal) face
    Vector3.cross (AffineCut.triangleEdge points 1) (AffineCut.triangleEdge points 2) ≠ ⟨0, 0, 0⟩ := by
  let indexed := prepared.flat.locate face
  let inventory := prepared.inventories.get indexed.1
  let positions := prepared.ambient.proposal.positions
  let keys := inventory.keys indexed.2.val
  let points := AffineCut.faceCorners mesh.owner (AffineFaceCut.oldPosition prepared proposal) face
  obtain ⟨index, signed⟩ := inventory.outward indexed.2.val
  let reference := positions (prepared.ambient.proposal.corner indexed.1 (inventory.order.forward index))
  change Vector3.cross (AffineCut.triangleEdge points 1) (AffineCut.triangleEdge points 2) ≠ ⟨0, 0, 0⟩
  intro vanishes
  have corner (slot : Fin 3) : points slot = (keys slot).position positions :=
    (mesh.corner_position positions (⟨face, slot⟩ : Corner mesh.owner)).trans
      (congrArg (fun source => (source slot).position positions) indexed.2.property.1)
  have zero : EdgeRoot.faceOrientation positions reference keys = 0 := by
    unfold EdgeRoot.faceOrientation
    rw [← corner 0, ← corner 1, ← corner 2, referenceDeterminant_normal]
    change Vector3.dot (Vector3.cross (AffineCut.triangleEdge points 1) (AffineCut.triangleEdge points 2)) _ = 0
    rw [vanishes]
    unfold Vector3.dot
    ring1
  rcases signed with below | above
  · exact below.2.ne zero.symm
  · exact above.2.ne zero

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
