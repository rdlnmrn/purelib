module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.DiskClosure.Dual
public import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Cut.Connectivity
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction

/-! # Paths from the retained finite cut through the original infinity disks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The actual finite cut's first face reaches every native face of the retained closed mesh.

The capped source paths use the original sole finite patch's exact
assembly and saved coverage. Each appended disk face crosses its own
original rim in the same closed face table.
-/
public theorem closed_dual_paths (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {forest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon forest) :
    ∀ target, Nonempty (DualWalk closed.2.val.attachment.indexed.triangulation.faces
      (closed.sourceIndex (SewingConnected.SewingTree.firstFace finite.patch.tree)) target) := by
  let patch := finite.patch
  let root := SewingConnected.SewingTree.firstFace patch.tree
  have rootMember := SewingConnected.SewnPatch.firstFace_mem patch
  have sourcePaths : ∀ index, Nonempty (DualWalk
      attached.1.val.family.attachment.indexed.triangulation.faces root index) := by
    intro index
    have member := (Permutation.mem_iff finite.coverage index).mpr (Permutation.ofFn_mem _ index)
    exact patch.assembly.paths_between root rootMember index member
  exact closed.dual_paths perimeter.componentWordAt_reordering root sourcePaths

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
