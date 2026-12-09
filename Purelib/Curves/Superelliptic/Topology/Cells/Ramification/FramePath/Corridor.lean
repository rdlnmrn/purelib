module

import Purelib.Curves.Superelliptic.Topology.Cells.Ramification.FramePath
public import Purelib.Curves.Superelliptic.Topology.Cells.Components
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
public import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
public import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Frame
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Iteration

/-!
# Signed corridors between the original finite branch anchors

An original lifted hemisphere edge fixes the sheet at the retained
lower-right frame. The reverse of the first saved framed path and the
second saved framed path give an exact corridor at that sheet. Its ordered
dyadic word retains both actual anchor endpoints and all original signs.
-/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Data.Fin.Cyclic.Successor
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation.Power.Grid
open Purelib.Topology.BranchedCover
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {original : BranchGrid neighborhoods higher} {framed : BranchGrid.Framed original}
  {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}

/-- The actual lifted edge between consecutive finite branches finishes at the original next branch. -/
public theorem faceBoundary_finite_finish (cells : curve.CellPreparation) (face : Attachment.Face sheets)
    (branch : Fin curve.polynomial.natDegree) (next : branch.val + 1 < curve.polynomial.natDegree) :
    cells.components.edgeFinish cells.positions ((cells.complex.faceBoundary face).edgeAt branch.succ) =
      Sum.inl ⟨branch.val + 1, next⟩ := by
  let boundary := cells.complex.faceBoundary face
  let successor := cyclicSuccessor (Nat.zero_lt_succ curve.polynomial.natDegree)
  let finish : Fin curve.polynomial.natDegree := ⟨branch.val + 1, next⟩
  have index : successor branch.succ = finish.succ :=
    (cyclicSuccessor_of_lt _ _ (Nat.succ_lt_succ next)).trans (Fin.ext rfl)
  have endpoint := (congrArg successor (boundary.followsBase branch.succ)).trans index
  exact congrArg (fun base => cells.components.vertexAbove cells.positions base (boundary.edgeAt branch.succ).sheet)
    endpoint

set_option genInjectivity false in
/-- The original coarse edge, the signed anchor walk, its two lifted sheets and its same ordered refinement. -/
public structure FiniteEdgeCorridor (cells : curve.CellPreparation) (edges : EdgeBank frames)
    (face : Attachment.Face sheets) (branch : Fin curve.polynomial.natDegree)
    (next : branch.val + 1 < curve.polynomial.natDegree)
    (first : framed.BranchFramePath branch)
    (last : framed.BranchFramePath ⟨branch.val + 1, next⟩) (depth : Nat) : Type where
  /-- Coarse lifted hemisphere edge paired with its defining and endpoint identities. -/
  edge : {value : Attachment.Edge sheets (curve.polynomial.natDegree + 1) //
    value = (cells.complex.faceBoundary face).edgeAt branch.succ ∧
      cells.components.edgeStart cells.positions value = Sum.inl branch ∧
      cells.components.edgeFinish cells.positions value = Sum.inl ⟨branch.val + 1, next⟩}
  /-- Signed grid walk between the two finite branch anchors paired with its path identity. -/
  route : {walk : Walks.Walk framed.bank.grid (framed.bank.cell branch).box.anchor
      (framed.bank.cell ⟨branch.val + 1, next⟩).box.anchor //
    walk = (first.1.append first.2).reverse.append (last.1.append last.2)}
  /-- Departing sheet label at the first branch anchor. -/
  depart : {label : Fin sheets // label = (first.matching edges).forward edge.val.sheet}
  /-- Arriving sheet label at the second branch anchor with walk-action agreement. -/
  arrive : {label : Fin sheets // label = (last.matching edges).forward edge.val.sheet ∧
    (edges.along route.val).forward depart.val = label}
  /-- Refined dyadic corridor edge keys paired with their decomposition and endpoints. -/
  keys : {keys : List PreparedBoxBoundary.Edge // keys = route.val.refinedKeys depth ∧
    keys = PreparedBoxBoundary.reverseEdges ((first.1.append first.2).refinedKeys depth) ++
      (last.1.append last.2).refinedKeys depth ∧
    PathEndpoints Prod.fst Prod.snd keys (framed.bank.cell branch).box.anchor
      (framed.bank.cell ⟨branch.val + 1, next⟩).box.anchor}

/-- Join the actual saved framed paths for one original lifted edge at its saved lower-right sheet.

The first stored path contributes its reversed original grid edges. The
second contributes its original forward edges. The retained refinement
reads that signed word at the requested depth with both exact endpoints.
-/
public def prepareFiniteEdgeCorridor (cells : curve.CellPreparation) (edges : EdgeBank frames)
    (face : Attachment.Face sheets) (branch : Fin curve.polynomial.natDegree)
    (next : branch.val + 1 < curve.polynomial.natDegree)
    (first : framed.BranchFramePath branch)
    (last : framed.BranchFramePath ⟨branch.val + 1, next⟩) (depth : Nat) :
    cells.FiniteEdgeCorridor edges face branch next first last depth := by
  let edge := (cells.complex.faceBoundary face).edgeAt branch.succ
  let towardFrame := first.1.append first.2
  let towardBranch := last.1.append last.2
  let walk := towardFrame.reverse.append towardBranch
  let firstAction := edges.along towardFrame
  let lastAction := edges.along towardBranch
  let depart := firstAction.forward edge.sheet
  let arrive := lastAction.forward edge.sheet
  have back : (edges.along towardFrame.reverse).forward depart = edge.sheet :=
    (edges.along_reverse towardFrame depart).trans (firstAction.backward_forward edge.sheet)
  have arrival : (edges.along walk).forward depart = arrive :=
    (edges.along_append towardFrame.reverse towardBranch depart).trans (congrArg lastAction.forward back)
  let keys := walk.refinedKeys depth
  have word : keys = PreparedBoxBoundary.reverseEdges (towardFrame.refinedKeys depth) ++
      towardBranch.refinedKeys depth :=
    (towardFrame.reverse.refinedKeys_append depth towardBranch).trans
      (congrArg (fun front => front ++ towardBranch.refinedKeys depth) (towardFrame.refinedKeys_reverse depth))
  let select (action : Purelib.Data.Fin.Bijection sheets sheets) := action.forward edge.sheet
  have departRead := congrArg select (BranchGrid.Framed.BranchFramePath.matching_eq edges first).symm
  have arriveRead := congrArg select (BranchGrid.Framed.BranchFramePath.matching_eq edges last).symm
  exact ⟨⟨edge, rfl, cells.faceBoundary_finite_start face branch, cells.faceBoundary_finite_finish face branch next⟩,
    ⟨walk, rfl⟩, ⟨depart, departRead⟩, ⟨arrive, arriveRead, arrival⟩,
    ⟨keys, rfl, word, walk.refinedKeys_endpoints depth⟩⟩

end Purelib.Curves.Superelliptic.Curve.CellPreparation
