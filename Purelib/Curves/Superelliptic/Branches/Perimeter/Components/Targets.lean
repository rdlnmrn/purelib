module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # Target label uniqueness across the same retained infinity rim words -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin.Cyclic.Successor
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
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

/-- The original cyclic successor reflects equal positions under a retained row equality. -/
private theorem of_successor_eq {count : Nat} (sizes : Fin count → Nat) (positive : ∀ row, 0 < sizes row)
    {first last : Fin count} (owner : first = last) (left : Fin (sizes first)) (right : Fin (sizes last))
    (read : (cyclicSuccessor (positive first) left).val = (cyclicSuccessor (positive last) right).val) :
    left.val = right.val := by
  cases owner
  exact congrArg Fin.val ((bijection (positive first)).forward_injective (Fin.ext read))

/-- A retained rim target identifies its original return component and bounded position.

The retained closed path identifies each target with its exact cyclic
successor's start. The original finite successor is bijective, so that
start's owner identifies the original target occurrence as well.
-/
public theorem componentWordAt_finish_owner (perimeter : attached.Perimeter)
    {first last : Fin perimeter.decomposition.components.length}
    {before : Fin (perimeter.componentWordAt first).length} {after : Fin (perimeter.componentWordAt last).length}
    (same : ((perimeter.componentWordAt first).get before).finish =
      ((perimeter.componentWordAt last).get after).finish) :
    first = last ∧ before.val = after.val := by
  let positive (row : Fin perimeter.decomposition.components.length) :=
    perimeter.componentWord_positive (perimeter.decomposition.components.get row)
  have read (row : Fin perimeter.decomposition.components.length)
      (index : Fin (perimeter.componentWordAt row).length) :
      ((perimeter.componentWordAt row).get index).finish =
        ((perimeter.componentWordAt row).get (cyclicSuccessor (positive row) index)).start := by
    obtain ⟨_, path⟩ := perimeter.componentWord_endpoints (perimeter.decomposition.components.get row)
    exact path.cyclic_get (positive row) index
  have starts := (read first before).symm.trans (same.trans (read last after))
  have owner := perimeter.componentWordAt_start_owner starts
  exact ⟨owner.1, of_successor_eq (fun row => (perimeter.componentWordAt row).length)
    positive owner.1 before after owner.2⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
