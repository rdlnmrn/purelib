module

import Purelib.Curves.Superelliptic.Branches.Perimeter.BottomVertex
public import Purelib.Curves.Superelliptic.Branches.Perimeter
import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical.Start
public import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.RightCofaces
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Topology.Surface.Sewing.SewingProjection

/-! # The common native vertex of the original bottom and vertical branch walks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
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

/-- The actual first vertical ordinary side begins at the saved native bottom source's mapped vertex.

The selected west cell belongs to the bottom band. Strict interiority of
every removed cell makes its original location ordinary. The two original
corner classifications are sewn at the exact sheet from the horizontal
branch approach, preserving the complete directed native first side.
-/
public theorem bottomVertical_commonVertex (perimeter : attached.Perimeter)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (seed bottomRight : Fin sheets)
    (paid : (prepared.edges.along (domains.val.frame.axes.horizontal domains.val.bank.ambient.yLower
      domains.val.frame.yLower)).forward seed = bottomRight) :
    let bank := domains.val.bank
    let depth := prepared.cells.depth + fine.1
    let width := 2 ^ depth
    let sources := attached.2.1
    let arriving := (prepared.edges.along path.1).forward bottomRight
    let column := domains.val.prepareVerticalSideColumn branch path path_eq depth
    ∃ (row : Fin sources.entries.length) (face : Fin prepared.faces.regulars.length)
      (tail : List (ClearGrid.Cell curve.polynomial bank.ambient)),
      let source := sources.sourceIndex width rfl row ⟨0, Nat.two_pow_pos depth⟩
      let bottom := fineRealized.identified.occurrenceEdge (attached.2.2.get source)
        ((perimeter.incoming.values source).forward seed)
      let first := Side.startCorner fine.2.val face .right
      let last := Side.finishCorner fine.2.val face .right
      let word := Side.prepareRightCofaces fine.2.val fineRealized.sewn.1 face arriving
      column.val = (prepared.faces.regularAt face).cell :: tail ∧
      source.val = width * bank.grid.xIntervals.length - (path.1.reverse.refinedKeys depth).length ∧
      bottom.start = fineRealized.identified.cellMap face (first.index arriving) ∧
      PathEndpoints OrientedEdge.start OrientedEdge.finish
        (word.1.edges.map (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap face)))
        bottom.start (fineRealized.identified.cellMap face
          (last.index ((Side.matching fine.2.val face .right).forward arriving))) := by
  let bank := domains.val.bank
  let depth := prepared.cells.depth + fine.1
  let column := domains.val.prepareVerticalSideColumn branch path path_eq depth
  let arriving := (prepared.edges.along path.1).forward bottomRight
  let identified := fineRealized.identified
  obtain ⟨first, tail, shape, pointRead⟩ := domains.val.prepareVerticalSideColumn_start branch path path_eq depth
  have firstMember : first ∈ bank.grid.cells :=
    column.property.1 first (shape.symm ▸ List.mem_cons_self)
  let selected := prepared.faces.locate first firstMember
  cases selected with
  | hole hole exactCell =>
      let original := prepared.faces.holes[hole.val]'hole.isLt
      have earlier : (bank.cell original.index).box.yLower = first.box.yLower :=
        congrArg (fun cell : ClearGrid.Cell curve.polynomial bank.ambient => cell.box.yLower)
          (original.cell_eq.symm.trans exactCell)
      have atBottom : (bank.cell original.index).box.yLower = bank.ambient.yLower :=
        earlier.trans (congrArg Canonical.im pointRead)
      exact ((domains.val.hole_interior original.index).bottom.2 atBottom.le).elim
  | regular face exactCell =>
      obtain ⟨row, address, bottomPoint, bottomStart⟩ :=
        perimeter.bottomJunction_vertex branch path path_eq seed bottomRight paid
      let original := attached.2.1.firstCorner perimeter.regulars row
      let firstCorner := Side.startCorner fine.2.val face .right
      let shapeRead := congrArg (fun cell : ClearGrid.Cell curve.polynomial bank.ambient =>
        GridSide.right.start cell.box) exactCell
      have rightPoint := (Side.startCorner_point fine.2.val face .right).trans (shapeRead.trans pointRead)
      have common := identified.corner_eq original firstCorner (bottomPoint.trans rightPoint.symm) arriving
      have joined := bottomStart.trans common
      let word := Side.prepareRightCofaces fine.2.val fineRealized.sewn.1 face arriving
      have whole := SewingProjection.pathEndpoints_map (identified.cellMap face) word.endpoints
      exact ⟨row, face, tail, shape.trans (congrArg (fun first => first :: tail) exactCell.symm), address, joined,
        whole.castStart joined.symm⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
