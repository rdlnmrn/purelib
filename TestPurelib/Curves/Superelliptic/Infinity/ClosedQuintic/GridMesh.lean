module

import TestPurelib.Curves.Superelliptic.Grid
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
import Purelib.Polynomial.Geometry.Grid.Extension
-- The paid fixture bodies identify its original source and retained chart-domain bank.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Fixture

/-! # Original grid and local lifted meshes of the three-sheet quintic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic

open TestPurelib.Curves.Superelliptic.Inputs
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid (RegularFace)
open Purelib.RootIsolation.Power
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Geometry.Grid.FromStates (ContainsVertex)

/-- Retain the directed grid traces from the original quintic vertex frames. -/
private def gridEdges := Grid.EdgeBank.ofFrames quintic_grid_frames.2 (by decide)

/-- Compare the exact original quintic cell mesh with its four original grid sides. -/
private def gridCellComparison (face : RegularFace quintic_grid_frames.1.val.bank) :=
  Grid.EdgeBank.CellComparison.ofMesh quintic_grid_frames.2 (by decide) gridEdges rfl
    face.cell face.member face.clearance
    (Region.Budget.ofCell face.cell face.clearance ⟨3, by decide⟩) (quintic_lifted_mesh face)

/-- Transport around a regular face agrees on the original grid and the refined cell mesh. -/
private theorem grid_cell_boundary (face : RegularFace quintic_grid_frames.1.val.bank) (sheet : Fin 3) :
    let compared := gridCellComparison face
    compared.moves.boundary.forward ((compared.corners false false).target sheet) =
      (compared.corners false false).target ((gridEdges.boundary face.cell face.member).forward sheet) :=
  (gridCellComparison face).boundary_comparison sheet

/-- Each original quintic cell leaf contributes two positive triangles for each of its three sheets. -/
private theorem grid_cell_triangles (face : RegularFace quintic_grid_frames.1.val.bank) :
    let budget := Region.Budget.ofCell face.cell face.clearance ⟨3, by decide⟩
    let mesh := quintic_lifted_mesh face
    mesh.triangles.length = 4 ^ budget.depth * 6 ∧
      ∀ index : Fin mesh.triangles.length, 0 < mesh.vertices.triangleArea (mesh.triangulation.faces index) :=
  ⟨(quintic_lifted_mesh face).triangleCount, (quintic_lifted_mesh face).triangle_positive⟩

/-- Both actual quintic grids retain the same original source-grid vertices. -/
private theorem source_vertex_retained (point : Canonical)
    (member : ContainsVertex (neighborhoods.sourceGrid higher) point) :
    ContainsVertex quintic_grid_frames.1.val.bank.grid point ∧
      ContainsVertex frame.2.2.val.val.bank.grid point :=
  ⟨quintic_grid_frames.1.val.bank.baseIncluded.vertex member,
    frame.2.2.val.val.bank.baseIncluded.vertex member⟩

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic
