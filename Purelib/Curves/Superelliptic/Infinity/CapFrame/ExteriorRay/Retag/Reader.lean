module

public import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Retag
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent

/-! # Read the original fine ray inputs through an indexed caller -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (RefinesSides)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

universe u

/-- Consume the exact retained fine ray inputs without reconstructing the dependent source records. -/
@[expose] public def RefinedRayReader
    (ordinary : OrdinaryRealization neighborhoods higher) (extra : Nat) (query : Canonical)
    (seed : Fin sheets) (Output : Type u) : Type _ :=
  let prepared := ordinary.2.1
  let depth := prepared.cells.depth + extra
  ∀ (fine : {value : Refinement prepared.cells depth // RefinesSides prepared.refined value})
    (realized : prepared.VertexPreparation ⟨depth, fine.val⟩)
    (assembly : Incidence realized.meshes)
    (sides : realized.SidePreparation)
    (boundary : assembly.BoundaryPreparation sides.sides)
    (sources : boundary.FrameSources ordinary.1.2.frame ordinary.1.2.exterior)
    (occurrences : sources.SourceOccurrences)
    (regulars : DependentVector (fun row : Fin sources.entries.length =>
      {face : Fin prepared.faces.regulars.length //
        (prepared.faces.regularAt face).cell = (sources.entries[row.val]'row.isLt).1}))
    (words : DependentVector (fun row => sources.Word (2 ^ depth) rfl row (regulars.get row)))
    (actions : sources.Actions regulars)
    (prefixes : FrameSources.Prefixes actions)
    (native : DependentVector (fun row => (words.get row).Prefixes))
    (_incoming : FrameSources.Incoming words prefixes native)
    (_position : {value : Position prefixes.components // prefixes.components.read value = seed})
    (_ray : occurrences.ExteriorRay query), Output

/-- Read the same fine payload through a caller on all of its exact original indices. -/
public def RefinedRaySource.read
    {ordinary : OrdinaryRealization neighborhoods higher} {extra : Nat} {query : Canonical}
    {seed : Fin sheets} {Output : Type u} (source : RefinedRaySource ordinary extra query seed)
    (read : RefinedRayReader ordinary extra query seed Output) : Output :=
  read source.fine source.realized source.assembly source.sides source.boundary source.sources source.occurrences
    source.regulars source.words source.actions source.prefixes source.native source.incoming source.position source.ray

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
