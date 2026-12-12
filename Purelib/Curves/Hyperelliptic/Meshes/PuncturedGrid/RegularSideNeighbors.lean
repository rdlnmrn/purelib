module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
public import Purelib.Data.Vector.Dependent
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SplitLocations
public import Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Neighbors
public import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps
import Init.Prelude
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Tactic.QuotientFreeOmega

open Purelib

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Data.List

open Purelib.Data.Vector

open Purelib.Geometry

open Purelib.Polynomial.Geometry.Grid

open Purelib.Polynomial.Geometry.Grid.CellBoundary

open Purelib.Polynomial.Geometry.Grid.ClearGrid
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid

open Purelib.Polynomial.Geometry.Grid.FramedAxisNeighbors

open Purelib.Polynomial.Geometry.Grid.FramedClearGrid

open Purelib.Curves.Hyperelliptic.Meshes

public section

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

/-! Every regular side has a retained regular/hole neighbor or an exact
ambient-boundary certificate. -/
section
open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularFace BranchHole)
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell Interval VerticalLine HorizontalLine)

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces

/-- The original regular-face side has a retained adjacent cell location or an exact ambient-boundary certificate. -/
inductive SideNeighbor (faces :
  PuncturedFaces bank) (face : RegularFace bank) (side :
  GridSide) where
  /-- Retain the actual adjacent grid cell, exact side matching and original regular/hole location. -/ | neighbor (cell
    : Grid.Cell curve.polynomial (Ambient curve)) (member : cell ∈ bank.grid.cells)
      (matching : side.Matches face.cell.box cell.box) (location : faces.Location cell)
  /-- Retain equality of the original face side with its exact ambient boundary. -/ | exterior (equal : side.Exterior
    face.cell.box (Ambient curve))

constructive_injectivity SideNeighbor

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces (SideNeighbor)

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces.SideNeighbor

/-- Inspect the original framed grid's adjacent axis interval and retain its exact cell location or ambient-boundary
equality. -/
@[expose] def build (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid)
    (face : RegularFace bank) (side : GridSide) : SideNeighbor faces face side :=
  match Cell.Neighbor.build frame face.cell face.member side with
  | .adjacent cell member matching => .neighbor cell member matching (faces.locate cell member)
  | .exterior equal => .exterior equal

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces.SideNeighbor

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces

/-- The four retained neighboring-cell or ambient-boundary certificates of one original regular face. -/
structure FaceNeighbors (faces :
  PuncturedFaces bank) (face : RegularFace bank) where
  /-- The retained neighbor or ambient boundary at the original lower face side. -/ bottom :
    SideNeighbor faces face .bottom
  /-- The retained neighbor or ambient boundary at the original right face side. -/ right :
    SideNeighbor faces face .right
  /-- The retained neighbor or ambient boundary at the original upper face side. -/ top :
    SideNeighbor faces face .top
  /-- The retained neighbor or ambient boundary at the original left face side. -/ left :
    SideNeighbor faces face .left

constructive_injectivity FaceNeighbors

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces (FaceNeighbors)

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces.FaceNeighbors

/-- Construct and cache the four side certificates of the original regular face. -/
@[expose] def build (faces :
  PuncturedFaces bank) (frame : AmbientFrame bank.grid)
    (face : RegularFace bank) : FaceNeighbors faces
      face :=
  ⟨SideNeighbor.build faces frame face .bottom, SideNeighbor.build
    faces frame face .right,
    SideNeighbor.build faces frame face .top,
      SideNeighbor.build faces frame face .left⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces.FaceNeighbors

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces

/-- A cached dependent vector of all four side certificates for every original regular face. -/
structure NeighborBank (faces :
  PuncturedFaces bank) where
  /-- The retained four-side neighbor certificates indexed by the exact original regular-face list. -/ entries :
    DependentVector (fun position : Fin faces.regulars.length =>
    FaceNeighbors faces faces.regulars[position.val])

constructive_injectivity NeighborBank

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces (NeighborBank)

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank

/-- Cache the four-side neighbor certificates in original regular-face order. -/
@[expose] def build (faces :
  PuncturedFaces bank) (frame : AmbientFrame bank.grid) :
  NeighborBank faces :=
  ⟨DependentVector.ofFn (fun position => FaceNeighbors.build faces
    frame faces.regulars[position.val])⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank

end
