module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Data.Rat.Fraction

/-! # Original sheet lifts of a base triangle in the same compact closure -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- Read one actual ordinary face from its original leaf, sheet and half. -/
@[expose] public def compactLiftedFace (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (sheet : Fin sheets) :
    Fin closed.2.val.attachment.triangles.length :=
  compactOrdinaryFace closed (attached.1.val.assembly.encode cell
    (Mesh.Coordinates.encode (fine.2.val.mesh cell) (coordinates.get cell) ⟨leaf, sheet, half⟩))

/-- A retained base half has distinct compact face occurrences on its different original sheets. -/
public theorem compactLiftedFace_injective (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) :
    Function.Injective (compactLiftedFace closed coordinates cell leaf half) := by
  intro first last same
  let ordinary := attached.1.val.assembly
  let mesh := fine.2.val.mesh cell
  let localCoordinates := coordinates.get cell
  let native (sheet : Fin sheets) := Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩
  have index : ordinary.encode cell (native first) = ordinary.encode cell (native last) :=
    compactOrdinaryFace_injective closed same
  have position := (ordinary.decode_encode cell (native first)).symm.trans
    ((congrArg ordinary.decode index).trans (ordinary.decode_encode cell (native last)))
  have localIndex : native first = native last :=
    Fin.ext (congrArg (fun value => value.2.val) position)
  have localPosition := (Mesh.Coordinates.decode_encode mesh localCoordinates ⟨leaf, first, half⟩).symm.trans
    ((congrArg (Mesh.Coordinates.decode mesh localCoordinates) localIndex).trans
      (Mesh.Coordinates.decode_encode mesh localCoordinates ⟨leaf, last, half⟩))
  exact congrArg (fun (value : Mesh.Coordinates.FaceIndex localCoordinates) => value.2.1) localPosition

/-- Every ordinary compact face is one of the original retained sheet lifts. -/
public theorem compactLiftedFace_mem_iff (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (face : Fin closed.2.val.attachment.triangles.length) :
    (∃ (cell : Fin prepared.faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
      (half : Fin 2) (sheet : Fin sheets), compactLiftedFace closed coordinates cell leaf half sheet = face) ↔
      face.val < attached.1.val.assembly.count := by
  constructor
  · rintro ⟨cell, leaf, half, sheet, read⟩
    apply (compactOrdinaryFace_mem_iff closed face).mp
    exact ⟨_, read⟩
  · intro bound
    obtain ⟨index, read⟩ := (compactOrdinaryFace_mem_iff closed face).mpr bound
    let ordinary := attached.1.val.assembly
    let cell := (ordinary.decode index).1
    let mesh := fine.2.val.mesh cell
    let localCoordinates := coordinates.get cell
    let position := Mesh.Coordinates.decode mesh localCoordinates (ordinary.localIndex index)
    have recover := (congrArg (ordinary.encode cell)
      (Mesh.Coordinates.encode_decode mesh localCoordinates (ordinary.localIndex index))).trans
        (Coordinates.recover_source fine.2.val ordinary index)
    exact ⟨cell, position.1, position.2.2, position.2.1,
      (congrArg (compactOrdinaryFace closed) recover).trans read⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
