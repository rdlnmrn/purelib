module

public import Purelib.Curves.Superelliptic.Branches.Punctures.Location
public import Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Neighbors
public import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Geometry.Rational.Box.Separation

/-! Every retained ordinary face caches its four actual geometric side
neighbors and their original analytic-cache locations. The complete grid
frame certifies exterior sides; no root preparation is repeated.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

open Purelib
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

/-- One original geometric side-neighbor certificate and its same retained regular or branch-hole location.

An adjacent side keeps the complete original geometric neighbor and its
actual bounded analytic-cache occurrence. An exterior side keeps its exact
ambient equality; the second component then contains no further data.
-/
@[expose] def SideNeighbor (faces : PuncturedFaces bank) (face : RegularFace bank) (side : GridSide) : Type :=
  (neighbor : ClearGrid.Cell.Neighbor bank.grid face.cell side) ×
    match neighbor with
    | .adjacent cell _ _ => faces.Location cell
    | .exterior _ => PUnit

namespace SideNeighbor

/-- Construct the actual geometric neighbor and locate that same complete cell in the retained analytic partition. -/
def build (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid)
    (face : RegularFace bank) (side : GridSide) : faces.SideNeighbor face side :=
  let neighbor := ClearGrid.Cell.Neighbor.build frame face.cell face.member side
  match neighbor with
  | .adjacent cell member matching => ⟨.adjacent cell member matching, faces.locate cell member⟩
  | .exterior equal => ⟨.exterior equal, ⟨⟩⟩

/-- Read the same original geometric side-neighbor certificate. -/
@[expose] def geometry {faces : PuncturedFaces bank} {face : RegularFace bank} {side : GridSide}
    (neighbor : faces.SideNeighbor face side) := neighbor.1

/-- Read the original bounded regular/hole occurrence belonging to the same actual geometric neighbor. -/
@[expose] def location {faces : PuncturedFaces bank} {face : RegularFace bank} {side : GridSide}
    (neighbor : faces.SideNeighbor face side) :
    match neighbor.geometry with
    | .adjacent cell _ _ => faces.Location cell
    | .exterior _ => PUnit := neighbor.2

end SideNeighbor

set_option genInjectivity false in
/-- The four retained typed side classifications of the same original ordinary face. -/
structure FaceNeighbors (faces : PuncturedFaces bank) (face : RegularFace bank) : Type where
  /-- The retained bottom side neighbor classification. -/
  bottom : faces.SideNeighbor face .bottom
  /-- The retained right side neighbor classification. -/
  right : faces.SideNeighbor face .right
  /-- The retained top side neighbor classification. -/
  top : faces.SideNeighbor face .top
  /-- The retained left side neighbor classification. -/
  left : faces.SideNeighbor face .left

namespace FaceNeighbors

/-- Materialize all four original side classifications before exposing their finite selector.

Each geometric neighbor and analytic-cache location is constructed once.
Selecting a side reads its same retained result, including the original
regular or branch-hole position and the actual shared-side geometry.
-/
def ofFace (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid) (face : RegularFace bank) :
    faces.FaceNeighbors face :=
  let bottom := SideNeighbor.build faces frame face .bottom
  let right := SideNeighbor.build faces frame face .right
  let top := SideNeighbor.build faces frame face .top
  let left := SideNeighbor.build faces frame face .left
  ⟨bottom, right, top, left⟩

/-- Select one of the four same stored side results without reconstructing any geometry or analytic location. -/
@[expose] def get {faces : PuncturedFaces bank} {face : RegularFace bank}
    (neighbors : faces.FaceNeighbors face) : (side : GridSide) → faces.SideNeighbor face side
  | .bottom => neighbors.bottom
  | .right => neighbors.right
  | .top => neighbors.top
  | .left => neighbors.left

end FaceNeighbors

/-- Every original ordinary face's materialized four-side classification on the same retained analytic cache. -/
@[expose] def NeighborBank (faces : PuncturedFaces bank) : Type 1 :=
  DependentVector fun position => faces.FaceNeighbors (faces.regulars[position.val]'position.isLt)

namespace NeighborBank

/-- Construct each original face's four neighbor or exterior certificates once in retained ordinary-face order. -/
def ofFaces (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid) : faces.NeighborBank :=
  DependentVector.ofFn fun position => FaceNeighbors.ofFace faces frame (faces.regulars[position.val]'position.isLt)

/-- Read one original ordinary face's same cached four-side classification. -/
@[expose] def get {faces : PuncturedFaces bank} (neighbors : faces.NeighborBank)
    (position : Fin faces.regulars.length) : faces.FaceNeighbors (faces.regulars[position.val]'position.isLt) :=
  DependentVector.get neighbors position

end NeighborBank

/-- The original bounded ordinary-face occurrence meeting one selected side of the same retained branch hole.

The certificate retains the complete three-coordinate side matching of the
original cells. Its target is an index into the same materialized ordinary
face cache; no analytic face or branch owner is copied or reconstructed.
-/
@[expose] def HoleNeighbor (faces : PuncturedFaces bank) (hole : Fin faces.holes.length) (side : GridSide) : Type :=
  {position : Fin faces.regulars.length // side.Matches (faces.holes[hole.val]'hole.isLt).cell.box
    (faces.regulars[position.val]'position.isLt).cell.box}

namespace HoleNeighbor

/-- Locate the actual ordinary face beside an interior branch hole using its same framed grid and analytic cache.

Strict interiority excludes an ambient side. A positively separated other
branch hole cannot share the side, and properness excludes the original
hole itself. The remaining original geometric neighbor is therefore an
ordinary face at its retained bounded cache position.
-/
def build (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid) (hole : Fin faces.holes.length)
    (inside : (faces.holes[hole.val]'hole.isLt).cell.box.StrictInterior
      (bank.ambient)) (side : GridSide) :
    faces.HoleNeighbor hole side :=
  let source := faces.holes[hole.val]'hole.isLt
  match ClearGrid.Cell.Neighbor.build frame source.cell source.member side with
  | .exterior equal => (side.strictInterior_not_exterior inside equal).elim
  | .adjacent other member matching =>
      match faces.locate other member with
      | .regular position equal => ⟨position, by rewrite [equal]; exact matching⟩
      | .hole position equal => by
          let target := faces.holes[position.val]'position.isLt
          by_cases same : source.index = target.index
          · have sameCell : other = source.cell := equal.symm.trans
              (target.cell_eq.trans ((congrArg bank.cell same.symm).trans source.cell_eq.symm))
            exact (side.matches_not_self source.cell.box_proper (sameCell ▸ matching)).elim
          · have separated : source.cell.box.Separated other.box := by
              rewrite [← equal, source.cell_eq, target.cell_eq]
              exact bank.cells_separated source.index target.index same
            exact (side.matches_not_separated matching separated).elim

end HoleNeighbor

set_option genInjectivity false in
/-- The four original ordinary neighbors around one retained branch-hole occurrence in positive side order. -/
structure HoleNeighbors (faces : PuncturedFaces bank) (hole : Fin faces.holes.length) : Type where
  /-- The retained bottom ordinary neighbor of the branch hole. -/
  bottom : faces.HoleNeighbor hole .bottom
  /-- The retained right ordinary neighbor of the branch hole. -/
  right : faces.HoleNeighbor hole .right
  /-- The retained top ordinary neighbor of the branch hole. -/
  top : faces.HoleNeighbor hole .top
  /-- The retained left ordinary neighbor of the branch hole. -/
  left : faces.HoleNeighbor hole .left

namespace HoleNeighbors

/-- Materialize each of an interior branch hole's four original ordinary neighbors exactly once. -/
def ofHole (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid) (hole : Fin faces.holes.length)
    (inside : (faces.holes[hole.val]'hole.isLt).cell.box.StrictInterior
      (bank.ambient)) : faces.HoleNeighbors hole :=
  let bottom := HoleNeighbor.build faces frame hole inside .bottom
  let right := HoleNeighbor.build faces frame hole inside .right
  let top := HoleNeighbor.build faces frame hole inside .top
  let left := HoleNeighbor.build faces frame hole inside .left
  ⟨bottom, right, top, left⟩

/-- Read one of the same four stored ordinary-neighbor occurrences without another grid or analytic lookup. -/
@[expose] def get {faces : PuncturedFaces bank} {hole : Fin faces.holes.length}
    (neighbors : faces.HoleNeighbors hole) : (side : GridSide) → faces.HoleNeighbor hole side
  | .bottom => neighbors.bottom
  | .right => neighbors.right
  | .top => neighbors.top
  | .left => neighbors.left

end HoleNeighbors

/-- The same complete branch-hole cache with each hole's four actual ordinary neighbors retained once. -/
@[expose] def HoleNeighborBank (faces : PuncturedFaces bank) : Type 1 :=
  DependentVector fun hole => faces.HoleNeighbors hole

namespace HoleNeighborBank

/-- Construct the original branch holes' ordinary-neighbor rows using their same frame and strict interiority. -/
def ofFaces (faces : PuncturedFaces bank) (frame : AmbientFrame bank.grid)
    (inside : ∀ hole : Fin faces.holes.length, (faces.holes[hole.val]'hole.isLt).cell.box.StrictInterior
      (bank.ambient)) : faces.HoleNeighborBank :=
  DependentVector.ofFn fun hole => HoleNeighbors.ofHole faces frame hole (inside hole)

/-- Read one branch hole's same retained four-neighbor row at its original bounded cache position. -/
@[expose] def get {faces : PuncturedFaces bank} (neighbors : faces.HoleNeighborBank)
    (hole : Fin faces.holes.length) : faces.HoleNeighbors hole := DependentVector.get neighbors hole

/-- Read the saved ordinary neighbor below the first original branch-hole occurrence.

Completeness supplies the first hole's bound. Both the original ordinary-face
index and its complete side-matching certificate are the stored neighbor;
no geometric neighbor search, frame or inverse construction is repeated.
-/
@[expose] def firstBottom {faces : PuncturedFaces bank} (neighbors : faces.HoleNeighborBank) :
    faces.HoleNeighbor ⟨0, faces.holes_positive⟩ .bottom :=
  (neighbors.get ⟨0, faces.holes_positive⟩).get .bottom

end HoleNeighborBank

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
