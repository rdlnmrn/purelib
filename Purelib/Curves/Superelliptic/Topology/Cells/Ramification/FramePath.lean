module

public import Purelib.Curves.Superelliptic.Topology.Cells.Components
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath

/-! # The original finite start of a retained hemisphere edge and its branch-frame walk -/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Topology.BranchedCover

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {original : BranchGrid neighborhoods higher}

/-- The actual lifted hemisphere edge at a finite base starts at that original branch label.

The selected hemisphere and lower-sheet map determine the actual edge.
Its initial finite vertex keeps the same bounded polynomial branch.
-/
public theorem faceBoundary_finite_start (cells : curve.CellPreparation) (face : Attachment.Face sheets)
    (branch : Fin curve.polynomial.natDegree) :
    cells.components.edgeStart cells.positions ((cells.complex.faceBoundary face).edgeAt branch.succ) =
      Sum.inl branch :=
  (congrArg (cells.components.edgeStart cells.positions) (cells.faceBoundary_edgeAt face branch.succ)).trans rfl

/-- Prepare the original framed branch path at the finite start of an actual lifted hemisphere edge.

The result retains the bounded finite branch used by the selected edge.
The frame walk ends at the same original branch cell's stored anchor.
-/
public def finiteStartFramePath (cells : curve.CellPreparation) (framed : BranchGrid.Framed original)
    (face : Attachment.Face sheets) (branch : Fin curve.polynomial.natDegree) :
    {_path : framed.BranchFramePath branch //
      cells.components.edgeStart cells.positions ((cells.complex.faceBoundary face).edgeAt branch.succ) =
        Sum.inl branch} :=
  ⟨framed.prepareBranchFramePath branch, cells.faceBoundary_finite_start face branch⟩

end Purelib.Curves.Superelliptic.Curve.CellPreparation
