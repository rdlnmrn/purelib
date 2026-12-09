module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Directed side positions of a cyclic annular mesh -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement

open Purelib.Data.Fin.Cyclic
open Successor (cyclicSuccessor successor_predecessor)
open Predecessor (cyclicPredecessor)

set_option genInjectivity false in
/-- A directed side in an original annular row, retaining the original pair that owns it.

Contact positions keep the first row or fan of their pair even when
the queried side belongs to its second face. Boundary positions
retain the actual side in the same original row.
-/
public inductive SidePosition (count interior : Nat) where
  /-- The positive outer side of one fan face. -/
  | outerBoundary (row : Fin count) (fan : Fin (interior + 1))
  /-- The positive inner side of an unchanged second triangle. -/
  | innerBoundary (row : Fin count)
  /-- The unchanged face's outgoing side to the next row. -/
  | rowExit (row : Fin count)
  /-- The next row's incoming side from the unchanged face. -/
  | rowEntry (row : Fin count)
  /-- The outgoing side of the first fan in a consecutive pair. -/
  | fanExit (row : Fin count) (fan : Fin interior)
  /-- The incoming side of the second fan in a consecutive pair. -/
  | fanEntry (row : Fin count) (fan : Fin interior)
  /-- The first fan's side on its original diagonal. -/
  | diagonalFan (row : Fin count)
  /-- The unchanged second triangle's side on its original diagonal. -/
  | diagonalSecond (row : Fin count)

constructive_injectivity SidePosition

namespace SidePosition

variable {count interior : Nat}

/-- Read the original bounded row, child face and directed side of each position. -/
@[expose] public def coordinates (positive : 0 < count) :
    SidePosition count interior → Fin count × Fin (interior + 2) × Fin 3
  | .outerBoundary row fan => (row, fan.castSucc, 0)
  | .innerBoundary row => (row, Fin.last (interior + 1), 1)
  | .rowExit row => (row, Fin.last (interior + 1), 2)
  | .rowEntry row => (cyclicSuccessor positive row, (Fin.last interior).castSucc, 1)
  | .fanExit row fan => (row, fan.castSucc.castSucc, 1)
  | .fanEntry row fan => (row, fan.succ.castSucc, 2)
  | .diagonalFan row => (row, (0 : Fin (interior + 1)).castSucc, 2)
  | .diagonalSecond row => (row, Fin.last (interior + 1), 0)

/-- Locate one positive native fan side and preserve its full original index. -/
private def locateFan (positive : 0 < count) (row : Fin count) (fan : Fin (interior + 1))
    (side : Fin 3) : {position : SidePosition count interior // position.coordinates positive =
      (row, fan.castSucc, side)} := by
  have sideBound := side.isLt
  have fanBound := fan.isLt
  if outer : side.val = 0 then
    exact ⟨.outerBoundary row fan, congrArg (fun atSide => (row, fan.castSucc, atSide)) (Fin.ext outer.symm)⟩
  else if finish : side.val = 1 then
    have direction : (1 : Fin 3) = side := Fin.ext finish.symm
    if before : fan.val < interior then
      let first : Fin interior := ⟨fan.val, before⟩
      exact ⟨.fanExit row first, congrArg (fun atSide => (row, fan.castSucc, atSide)) direction⟩
    else
      let previous := cyclicPredecessor positive row
      have sameRow := successor_predecessor positive row
      have sameFan : (Fin.last interior).castSucc = fan.castSucc := Fin.ext (by
        change interior = fan.val
        omega0)
      exact ⟨.rowEntry previous, congrArg₂ Prod.mk sameRow (congrArg₂ Prod.mk sameFan direction)⟩
  else
    have direction : (2 : Fin 3) = side := Fin.ext (by omega0)
    if first : fan.val = 0 then
      have sameFan : (0 : Fin (interior + 1)).castSucc = fan.castSucc := Fin.ext first.symm
      exact ⟨.diagonalFan row, congrArg (Prod.mk row) (congrArg₂ Prod.mk sameFan direction)⟩
    else
      let previous : Fin interior := ⟨fan.val - 1, by omega0⟩
      have sameFan : previous.succ.castSucc = fan.castSucc := Fin.ext (by
        change fan.val - 1 + 1 = fan.val
        omega0)
      exact ⟨.fanEntry row previous, congrArg (Prod.mk row) (congrArg₂ Prod.mk sameFan direction)⟩

/-- Locate the original side of a saved annular face, including the unchanged second triangle. -/
public def locate (positive : 0 < count) (row : Fin count) (face : Fin (interior + 2))
    (side : Fin 3) : {position : SidePosition count interior // position.coordinates positive =
      (row, face, side)} := by
  have faceBound := face.isLt
  have sideBound := side.isLt
  if front : face.val < interior + 1 then
    let fan : Fin (interior + 1) := ⟨face.val, front⟩
    let located := locateFan positive row fan side
    have same : fan.castSucc = face := Fin.ext rfl
    exact ⟨located.val, located.property.trans (congrArg (fun child => (row, child, side)) same)⟩
  else
    have same : Fin.last (interior + 1) = face := Fin.ext (by
      change interior + 1 = face.val
      omega0)
    if diagonal : side.val = 0 then
      exact ⟨.diagonalSecond row, congrArg (Prod.mk row) (congrArg₂ Prod.mk same (Fin.ext diagonal.symm))⟩
    else if inside : side.val = 1 then
      exact ⟨.innerBoundary row, congrArg (Prod.mk row) (congrArg₂ Prod.mk same (Fin.ext inside.symm))⟩
    else
      have direction : (2 : Fin 3) = side := Fin.ext (by omega0)
      exact ⟨.rowExit row, congrArg (Prod.mk row) (congrArg₂ Prod.mk same direction)⟩

end SidePosition
end Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement
