module

public import Purelib.Curves.Superelliptic.Branches.Perimeter
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.BottomActions
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
import Purelib.Data.List.Append
import Purelib.Data.List.Membership

/-! # The original native bottom source sheet at the vertical branch approach -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid.Walks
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
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The exact clipped bottom source reads the grid sheet entering the original vertical branch approach.

The first child begins its original coarse bottom row. The frame's saved
native incoming action therefore uses its original corner classification
at the sheet reached by the backwards horizontal branch leg.
-/
public theorem bottomJunction_source (perimeter : attached.Perimeter)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (seed bottomRight : Fin sheets)
    (paid : (prepared.edges.along (domains.val.frame.axes.horizontal domains.val.bank.ambient.yLower
      domains.val.frame.yLower)).forward seed = bottomRight) :
    let depth := prepared.cells.depth + fine.1
    let width := 2 ^ depth
    let sources := attached.2.1
    ∃ row : Fin sources.entries.length,
      let source := sources.sourceIndex width rfl row ⟨0, Nat.two_pow_pos depth⟩
      source.val = width * domains.val.bank.grid.xIntervals.length - (path.1.reverse.refinedKeys depth).length ∧
      (sources.entries[row.val]'row.isLt).2 = .bottom ∧
      (perimeter.incoming.values source).forward seed =
        (sources.firstCorner perimeter.regulars row).label ((prepared.edges.along path.1).forward bottomRight) := by
  let sources := attached.2.1
  let actions := perimeter.actions
  let incoming := perimeter.incoming
  let depth := prepared.cells.depth + fine.1
  let width := 2 ^ depth
  let bank := domains.val.bank
  obtain ⟨before, after, split, positive, offset, transport⟩ :=
    domains.val.prepareBranchFramePath_bottom_prefix branch path path_eq depth prepared.edges
      sources.endpoints.2.2.1 seed bottomRight paid
  have beforeBound : before.length < bank.grid.xIntervals.length :=
    (Nat.add_lt_add_left positive before.length).trans_eq
      ((Append.length_append before after).symm.trans (congrArg List.length split).symm)
  have entriesBound : bank.grid.xIntervals.length ≤ sources.entries.length :=
    sources.locateBottomRight.last_bottom ▸ (Nat.succ_le_of_lt sources.locateBottomRight.val.isLt)
  let row : Fin sources.entries.length := ⟨before.length, beforeBound.trans_le entriesBound⟩
  let child : Fin width := ⟨0, Nat.two_pow_pos depth⟩
  let source := sources.sourceIndex width rfl row child
  have first : source.val = width * before.length :=
    (Nat.add_zero (before.length * width)).trans (Nat.mul_comm _ _)
  have included (interval) (member : interval ∈ before) : interval ∈ bank.grid.xIntervals :=
    split.symm ▸ Membership.mem_append.mpr (.inl member)
  have sheet := (actions.bottom_prefix before after split included seed).trans (transport included)
  have sourceSheet := incoming.source_forward row child seed
  have read : (incoming.values source).forward seed =
      (sources.firstCorner perimeter.regulars row).label
      ((Bijection.along id (actions.values.take row.val)).forward seed) :=
    sourceSheet
  exact ⟨row, first.trans offset.symm, sources.row_bottom_of_lt row beforeBound,
    read.trans (congrArg (sources.firstCorner perimeter.regulars row).label sheet)⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
