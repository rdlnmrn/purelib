module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Cases
import Purelib.Data.List.GetD
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Original directed side occurrences of retained cyclic outer refinements.
The actual row patches determine every face. Distinct old layers and the
original row-major new labels distinguish all directed occurrences. -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Topology.Polygon

namespace IndexedQuadrilateral

/-- The two outer corners of a saved fan face read adjacent coordinates of its original node list. -/
private theorem outerFaces_read {count : Nat} (first last inner : Fin count) :
    (middle : List (Fin count)) → (face : Fin (middle.length + 1)) →
      outerFaces first last inner middle face =
        ⟨getD (first :: middle) face.val last, getD middle face.val last, inner⟩ := by
  intro middle
  induction middle generalizing first with
  | nil =>
      exact Fin.cases rfl (fun impossible => (Nat.not_lt_zero _ impossible.isLt).elim)
  | cons next remaining ih =>
      exact Fin.cases rfl (fun index => ih next index)

end IndexedQuadrilateral

namespace CyclicOuterRefinement

variable {count : Nat} {positive : 0 < count} {interior : Nat}

/-- The complete refined row bank has its original row count times the common refined face width. -/
public theorem faceCount_eq (count interior : Nat) :
    Fin.Family.total count (fun _ => interior + 2) = count * (interior + 2) := by
  induction count with
  | zero => exact (Nat.zero_mul (interior + 2)).symm
  | succ count ih =>
      change (interior + 2) + Fin.Family.total count (fun _ => interior + 2) =
        (count + 1) * (interior + 2)
      exact (congrArg (fun tail => (interior + 2) + tail) ih).trans
        ((Nat.add_comm (interior + 2) (count * (interior + 2))).trans
          (Nat.succ_mul count (interior + 2)).symm)

/-- A bounded read of the saved middle list retains the same original reversed native label. -/
private theorem middle_read {index : Fin count} (row : RefinedCyclicRow positive interior index)
    (position : Fin interior) (fallback : Fin (refinedVertexCount count interior)) :
    getD row.middle position.val fallback = outerMiddle index position.rev :=
  (congrArg (fun values => getD values position.val fallback) row.middle_eq).trans
    (OfFn.Basic.getD_ofFn (fun position : Fin interior => outerMiddle index position.rev) position fallback)

/-- Every actual row face reads its original fan interval or unchanged second triangle. -/
public theorem row_face_read {index : Fin count} (row : RefinedCyclicRow positive interior index)
    (face : Fin (interior + 2)) :
    row.patch.1 (Fin.cast row.faceCount.symm face) =
      if front : face.val < interior + 1 then
        ⟨if zero : face.val = 0 then
            retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))
          else outerMiddle index ⟨interior - face.val, by omega0⟩,
          if before : face.val < interior then
            outerMiddle index ⟨interior - (face.val + 1), by omega0⟩
          else retainVertex interior (outerIndex index),
          retainVertex interior (innerIndex index)⟩
      else
        ⟨retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)),
          retainVertex interior (innerIndex index),
          retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩ := by
  have lengthRead : row.middle.length = interior :=
    (congrArg List.length row.middle_eq).trans (outerMiddleWord_length interior index)
  by_cases front : face.val < interior + 1
  · rewrite [dite_eq_left front]
    let localFace : Fin (row.middle.length + 1) := ⟨face.val, by omega0⟩
    have indexRead : Fin.cast row.faceCount.symm face = localFace.castSucc := Fin.ext rfl
    have triangleRead := (congrArg row.patch.1 indexRead).trans (row.patch.2.property.1 localFace)
    have cornersRead := IndexedQuadrilateral.outerFaces_read
      (refinedQuadrilateral positive interior index).first
      (refinedQuadrilateral positive interior index).second
      (refinedQuadrilateral positive interior index).third row.middle localFace
    apply triangleRead.trans (cornersRead.trans ?_)
    have sourceRead :
        getD ((refinedQuadrilateral positive interior index).first :: row.middle) face.val
            (refinedQuadrilateral positive interior index).second =
          if zero : face.val = 0 then
            retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))
          else outerMiddle index ⟨interior - face.val, by omega0⟩ := by
      by_cases zero : face.val = 0
      · rewrite [dite_eq_left zero, zero]
        rfl
      · rewrite [dite_eq_right zero]
        have consumed : face.val = (face.val - 1) + 1 := by omega0
        have tailRead :
            getD ((refinedQuadrilateral positive interior index).first :: row.middle) face.val
                (refinedQuadrilateral positive interior index).second =
              getD row.middle (face.val - 1) (refinedQuadrilateral positive interior index).second :=
          (congrArg (fun coordinate => getD
            ((refinedQuadrilateral positive interior index).first :: row.middle) coordinate
            (refinedQuadrilateral positive interior index).second) consumed).trans rfl
        apply tailRead.trans ((middle_read row ⟨face.val - 1, by omega0⟩ _).trans ?_)
        apply congrArg (outerMiddle index)
        apply Fin.ext
        change interior - ((face.val - 1) + 1) = interior - face.val
        omega0
    have targetRead :
        getD row.middle face.val (refinedQuadrilateral positive interior index).second =
          if before : face.val < interior then
            outerMiddle index ⟨interior - (face.val + 1), by omega0⟩
          else retainVertex interior (outerIndex index) := by
      by_cases before : face.val < interior
      · rewrite [dite_eq_left before]
        exact middle_read row ⟨face.val, before⟩ _
      · rewrite [dite_eq_right before]
        exact getD_eq_default_of_length_le row.middle face.val _ (by omega0)
    exact (congrArg (fun vertex =>
      (⟨vertex, getD row.middle face.val (refinedQuadrilateral positive interior index).second,
        retainVertex interior (innerIndex index)⟩ : Stokes.OrientedTriangle _)) sourceRead).trans
      (congrArg (fun vertex =>
        (⟨if zero : face.val = 0 then
            retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))
          else outerMiddle index ⟨interior - face.val, by omega0⟩,
          vertex, retainVertex interior (innerIndex index)⟩ : Stokes.OrientedTriangle _)) targetRead)
  · rewrite [dite_eq_right front]
    have lastRead : Fin.cast row.faceCount.symm face = Fin.last (row.middle.length + 1) := by
      apply Fin.ext
      have bound := face.isLt
      change face.val = row.middle.length + 1
      omega0
    exact (congrArg row.patch.1 lastRead).trans row.patch.2.property.2.1

/-- The same actual saved fan side reads its original reversed native interval endpoints.

The child coordinate is the original interior count minus the retained fan
position. Both endpoints are read from the same saved row and encoded face;
no new row, triangulation or boundary cancellation is constructed.
-/
public theorem mesh_outer_edge (annular : CyclicOuterRefinement positive interior)
    (index : Fin count) (fan : Fin (interior + 1)) :
    let native : Fin (interior + 1) := ⟨interior - fan.val, by have bound := fan.isLt; omega0⟩
    (annular.mesh.faces
      (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0 =
      ⟨if final : native.val = interior then
          retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))
        else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩,
        if zero : native.val = 0 then retainVertex interior (outerIndex index)
        else outerMiddle index ⟨native.val - 1, by have bound := native.isLt; omega0⟩⟩ := by
  intro native
  let face := annular.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)
  have front : fan.castSucc.val < interior + 1 := fan.isLt
  have face_read := (annular.mesh_encoded_face index fan.castSucc).trans
    (CyclicOuterRefinement.row_face_read (annular.row index) fan.castSucc)
  have right_label : (face.edge 0).start =
      (if final : native.val = interior then
        retainVertex interior
          (outerIndex (Successor.cyclicSuccessor positive index))
      else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩) := by
    have sourceRead := congrArg (fun triangle : Stokes.OrientedTriangle
        (refinedVertexCount count interior) => triangle.first) face_read
    rewrite [dite_eq_left front] at sourceRead
    change face.first =
      (if zero : fan.val = 0 then
        retainVertex interior
          (outerIndex (Successor.cyclicSuccessor positive index))
      else outerMiddle index ⟨interior - fan.val, by omega0⟩) at sourceRead
    by_cases zero : fan.val = 0
    · have final : native.val = interior := by change interior - fan.val = interior; omega0
      rewrite [dite_eq_left zero] at sourceRead
      rewrite [dite_eq_left final]
      exact sourceRead
    · have final : ¬ native.val = interior := by
        have bound := fan.isLt
        change ¬ interior - fan.val = interior
        omega0
      rewrite [dite_eq_right zero] at sourceRead
      rewrite [dite_eq_right final]
      exact sourceRead
  have left_label : (face.edge 0).finish =
      (if zero : native.val = 0 then
        retainVertex interior (outerIndex index)
      else outerMiddle index
        ⟨native.val - 1, by have bound := native.isLt; omega0⟩) := by
    have targetRead := congrArg (fun triangle : Stokes.OrientedTriangle
        (refinedVertexCount count interior) => triangle.second) face_read
    rewrite [dite_eq_left front] at targetRead
    change face.second =
      (if before : fan.val < interior then
        outerMiddle index ⟨interior - (fan.val + 1), by omega0⟩
      else retainVertex interior (outerIndex index)) at targetRead
    by_cases before : fan.val < interior
    · have nonzero : ¬ native.val = 0 := by change ¬ interior - fan.val = 0; omega0
      rewrite [dite_eq_left before] at targetRead
      apply targetRead.trans
      rewrite [dite_eq_right nonzero]
      apply congrArg (outerMiddle index)
      apply Fin.ext
      change interior - (fan.val + 1) = interior - fan.val - 1
      omega0
    · have zero : native.val = 0 := by
        have bound := fan.isLt
        change interior - fan.val = 0
        omega0
      rewrite [dite_eq_right before] at targetRead
      rewrite [dite_eq_left zero]
      exact targetRead
  exact congrArg₂ Stokes.OrientedEdge.mk right_label left_label

/-- The original first outer label of a bounded fan interval. -/
private def fanSource (row : Fin count) (face : Fin (interior + 1)) :
    Fin (refinedVertexCount count interior) :=
  if zero : face.val = 0 then retainVertex interior (outerIndex (Successor.cyclicSuccessor positive row))
  else outerMiddle (interior := interior) row ⟨interior - face.val, by have bound := face.isLt; omega0⟩

/-- The original last outer label of the same bounded fan interval. -/
private def fanTarget (row : Fin count) (face : Fin (interior + 1)) :
    Fin (refinedVertexCount count interior) :=
  if before : face.val < interior then outerMiddle (interior := interior) row ⟨interior - (face.val + 1), by omega0⟩
  else retainVertex interior (outerIndex row)

/-- Retained outer labels preserve their original coordinate. -/
private theorem outer_injective {first last : Fin count}
    (same : retainVertex interior (outerIndex first) = retainVertex interior (outerIndex last)) : first = last := by
  have values := congrArg Fin.val same
  exact Fin.ext values

/-- Retained inner labels preserve their original coordinate. -/
private theorem inner_injective {first last : Fin count}
    (same : retainVertex interior (innerIndex first) = retainVertex interior (innerIndex last)) : first = last := by
  have values := congrArg Fin.val same
  change count + first.val = count + last.val at values
  exact Fin.ext (Nat.add_left_cancel values)

/-- The two original retained layers have disjoint label ranges. -/
private theorem outer_ne_inner (first last : Fin count) :
    retainVertex interior (outerIndex first) ≠ retainVertex interior (innerIndex last) := by
  intro same
  have values := congrArg Fin.val same
  have bound := first.isLt
  change first.val = count + last.val at values
  omega0

/-- A proper original cyclic successor differs from its original coordinate. -/
private theorem successor_ne (large : 3 ≤ count) (row : Fin count) :
    Successor.cyclicSuccessor positive row ≠ row := by
  intro same
  have values := congrArg Fin.val same
  have bound := row.isLt
  dsimp only [Successor.cyclicSuccessor] at values
  split at values <;> dsimp only at values <;> omega0

/-- Every original fan source remains outside the retained inner layer. -/
private theorem source_ne_inner (row : Fin count) (face : Fin (interior + 1)) (inner : Fin count) :
    fanSource (positive := positive) row face ≠ retainVertex interior (innerIndex inner) := by
  unfold fanSource
  split
  · exact outer_ne_inner _ _
  · exact outerMiddle_ne_retained _ _ _

/-- Every original fan target remains outside the retained inner layer. -/
private theorem target_ne_inner (row : Fin count) (face : Fin (interior + 1)) (inner : Fin count) :
    fanTarget row face ≠ retainVertex interior (innerIndex inner) := by
  unfold fanTarget
  split
  · exact outerMiddle_ne_retained _ _ _
  · exact outer_ne_inner _ _

/-- Fan sources identify both their original row and original bounded interval. -/
private theorem source_injective (firstRow lastRow : Fin count) (first last : Fin (interior + 1))
    (same : fanSource (positive := positive) firstRow first = fanSource (positive := positive) lastRow last) :
    firstRow = lastRow ∧ first = last := by
  have firstBound := first.isLt
  have lastBound := last.isLt
  by_cases firstZero : first.val = 0
  · by_cases lastZero : last.val = 0
    · have endpoints : retainVertex interior (outerIndex (Successor.cyclicSuccessor positive firstRow)) =
          retainVertex interior (outerIndex (Successor.cyclicSuccessor positive lastRow)) :=
        (dite_eq_left firstZero).symm.trans (same.trans (dite_eq_left lastZero))
      exact ⟨(Successor.bijection positive).forward_injective (outer_injective endpoints), Fin.ext (by omega0)⟩
    · have impossible : retainVertex interior (outerIndex (Successor.cyclicSuccessor positive firstRow)) =
          outerMiddle (interior := interior) lastRow ⟨interior - last.val, by omega0⟩ :=
        (dite_eq_left firstZero).symm.trans (same.trans (dite_eq_right lastZero))
      exact (outerMiddle_ne_retained _ _ _ impossible.symm).elim
  · by_cases lastZero : last.val = 0
    · have impossible : outerMiddle (interior := interior) firstRow ⟨interior - first.val, by omega0⟩ =
          retainVertex interior (outerIndex (Successor.cyclicSuccessor positive lastRow)) :=
        (dite_eq_right firstZero).symm.trans (same.trans (dite_eq_left lastZero))
      exact (outerMiddle_ne_retained _ _ _ impossible).elim
    · have nodes : outerMiddle (interior := interior) firstRow ⟨interior - first.val, by omega0⟩ =
          outerMiddle (interior := interior) lastRow ⟨interior - last.val, by omega0⟩ :=
        (dite_eq_right firstZero).symm.trans (same.trans (dite_eq_right lastZero))
      have indices := middle_indices nodes
      have values := congrArg Fin.val indices.2
      exact ⟨indices.1, Fin.ext (by change interior - first.val = interior - last.val at values; omega0)⟩

/-- Fan targets identify both their original row and original bounded interval. -/
private theorem target_injective (firstRow lastRow : Fin count) (first last : Fin (interior + 1))
    (same : fanTarget firstRow first = fanTarget lastRow last) : firstRow = lastRow ∧ first = last := by
  have firstBound := first.isLt
  have lastBound := last.isLt
  by_cases firstBefore : first.val < interior
  · by_cases lastBefore : last.val < interior
    · have nodes : outerMiddle (interior := interior) firstRow ⟨interior - (first.val + 1), by omega0⟩ =
          outerMiddle (interior := interior) lastRow ⟨interior - (last.val + 1), by omega0⟩ :=
        (dite_eq_left firstBefore).symm.trans (same.trans (dite_eq_left lastBefore))
      have indices := middle_indices nodes
      have values := congrArg Fin.val indices.2
      exact ⟨indices.1, Fin.ext (by
        change interior - (first.val + 1) = interior - (last.val + 1) at values
        omega0)⟩
    · have impossible : outerMiddle (interior := interior) firstRow ⟨interior - (first.val + 1), by omega0⟩ =
          retainVertex interior (outerIndex lastRow) :=
        (dite_eq_left firstBefore).symm.trans (same.trans (dite_eq_right lastBefore))
      exact (outerMiddle_ne_retained _ _ _ impossible).elim
  · by_cases lastBefore : last.val < interior
    · have impossible : retainVertex interior (outerIndex firstRow) =
          outerMiddle (interior := interior) lastRow ⟨interior - (last.val + 1), by omega0⟩ :=
        (dite_eq_right firstBefore).symm.trans (same.trans (dite_eq_left lastBefore))
      exact (outerMiddle_ne_retained _ _ _ impossible.symm).elim
    · have endpoints : retainVertex interior (outerIndex firstRow) = retainVertex interior (outerIndex lastRow) :=
        (dite_eq_right firstBefore).symm.trans (same.trans (dite_eq_right lastBefore))
      exact ⟨outer_injective endpoints, Fin.ext (by omega0)⟩

/-- A fan target never returns to the retained first outer corner of its own row. -/
private theorem target_ne_next (large : 3 ≤ count) (row : Fin count) (face : Fin (interior + 1)) :
    fanTarget row face ≠ retainVertex interior (outerIndex (Successor.cyclicSuccessor positive row)) := by
  unfold fanTarget
  split
  · exact outerMiddle_ne_retained _ _ _
  · intro same
    exact successor_ne large row (outer_injective same).symm

/-- A fan source never reaches the retained last outer corner of its own row. -/
private theorem source_ne_own (large : 3 ≤ count) (row : Fin count) (face : Fin (interior + 1)) :
    fanSource (positive := positive) row face ≠ retainVertex interior (outerIndex row) := by
  unfold fanSource
  split
  · intro same
    exact successor_ne large row (outer_injective same)
  · exact outerMiddle_ne_retained _ _ _

/-- The two successive outer corners of every actual fan interval are distinct. -/
private theorem source_ne_target (large : 3 ≤ count) (row : Fin count) (face : Fin (interior + 1)) :
    fanSource (positive := positive) row face ≠ fanTarget row face := by
  intro same
  have bound := face.isLt
  by_cases zero : face.val = 0
  · by_cases before : face.val < interior
    · have impossible : retainVertex interior (outerIndex (Successor.cyclicSuccessor positive row)) =
          outerMiddle (interior := interior) row ⟨interior - (face.val + 1), by omega0⟩ :=
        (dite_eq_left zero).symm.trans (same.trans (dite_eq_left before))
      exact outerMiddle_ne_retained _ _ _ impossible.symm
    · have endpoints : retainVertex interior (outerIndex (Successor.cyclicSuccessor positive row)) =
          retainVertex interior (outerIndex row) :=
        (dite_eq_left zero).symm.trans (same.trans (dite_eq_right before))
      exact successor_ne large row (outer_injective endpoints)
  · by_cases before : face.val < interior
    · have nodes : outerMiddle (interior := interior) row ⟨interior - face.val, by omega0⟩ =
          outerMiddle (interior := interior) row ⟨interior - (face.val + 1), by omega0⟩ :=
        (dite_eq_right zero).symm.trans (same.trans (dite_eq_left before))
      have indices := middle_indices nodes
      have values := congrArg Fin.val indices.2
      change interior - face.val = interior - (face.val + 1) at values
      omega0
    · have impossible : outerMiddle (interior := interior) row ⟨interior - face.val, by omega0⟩ =
          retainVertex interior (outerIndex row) :=
        (dite_eq_right zero).symm.trans (same.trans (dite_eq_right before))
      exact outerMiddle_ne_retained _ _ _ impossible

/-- A saved front face reads the same two original fan endpoints and its unchanged inner corner. -/
private theorem front_face_read {index : Fin count} (row : RefinedCyclicRow positive interior index)
    (face : Fin (interior + 1)) :
    row.patch.1 (Fin.cast row.faceCount.symm face.castSucc) =
      ⟨fanSource (positive := positive) index face, fanTarget index face, retainVertex interior (innerIndex index)⟩ :=
  (row_face_read row face.castSucc).trans (dite_eq_left face.isLt)

/-- A saved last face is the unchanged original second triangle of its row. -/
private theorem second_face_read {index : Fin count} (row : RefinedCyclicRow positive interior index) :
    row.patch.1 (Fin.cast row.faceCount.symm (Fin.last (interior + 1))) =
      ⟨retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)),
        retainVertex interior (innerIndex index),
        retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩ :=
  (row_face_read row (Fin.last (interior + 1))).trans (dite_eq_right (Nat.lt_irrefl (interior + 1)))

/-- Equality of two original fan side readings identifies their row, interval and side. -/
private theorem front_edge_injective (firstRow lastRow : Fin count)
    (firstFace lastFace : Fin (interior + 1)) (firstSide lastSide : Fin 3)
    (same : (⟨fanSource (positive := positive) firstRow firstFace, fanTarget firstRow firstFace,
        retainVertex interior (innerIndex firstRow)⟩ : Stokes.OrientedTriangle _).edge firstSide =
      (⟨fanSource (positive := positive) lastRow lastFace, fanTarget lastRow lastFace,
        retainVertex interior (innerIndex lastRow)⟩ : Stokes.OrientedTriangle _).edge lastSide) :
    firstRow = lastRow ∧ firstFace = lastFace ∧ firstSide = lastSide := by
  rcases Fin.Cases.three firstSide with firstZero | firstOne | firstTwo
  · cases firstZero
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      have identified := target_injective firstRow lastRow firstFace lastFace
        (congrArg Stokes.OrientedEdge.finish same)
      exact ⟨identified.1, identified.2, rfl⟩
    · cases lastOne
      exact (target_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.finish same)).elim
    · cases lastTwo
      exact (source_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.start same)).elim
  · cases firstOne
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact (target_ne_inner lastRow lastFace firstRow (congrArg Stokes.OrientedEdge.finish same).symm).elim
    · cases lastOne
      have identified := target_injective firstRow lastRow firstFace lastFace
        (congrArg Stokes.OrientedEdge.start same)
      exact ⟨identified.1, identified.2, rfl⟩
    · cases lastTwo
      exact (target_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.start same)).elim
  · cases firstTwo
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact (source_ne_inner lastRow lastFace firstRow (congrArg Stokes.OrientedEdge.start same).symm).elim
    · cases lastOne
      exact (source_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.finish same)).elim
    · cases lastTwo
      have identified := source_injective firstRow lastRow firstFace lastFace
        (congrArg Stokes.OrientedEdge.finish same)
      exact ⟨identified.1, identified.2, rfl⟩

/-- No directed side of an original fan face repeats a side of an unchanged second triangle. -/
private theorem front_second_disjoint (large : 3 ≤ count) (firstRow lastRow : Fin count)
    (firstFace : Fin (interior + 1)) (firstSide lastSide : Fin 3) :
    (⟨fanSource (positive := positive) firstRow firstFace, fanTarget firstRow firstFace,
        retainVertex interior (innerIndex firstRow)⟩ : Stokes.OrientedTriangle _).edge firstSide ≠
      (refinedQuadrilateral positive interior lastRow).secondTriangle.edge lastSide := by
  intro same
  rcases Fin.Cases.three firstSide with firstZero | firstOne | firstTwo
  · cases firstZero
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact target_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.finish same)
    · cases lastOne
      exact source_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.start same)
    · cases lastTwo
      exact source_ne_inner firstRow firstFace (Successor.cyclicSuccessor positive lastRow)
        (congrArg Stokes.OrientedEdge.start same)
  · cases firstOne
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      have rows : firstRow = lastRow := inner_injective (congrArg Stokes.OrientedEdge.finish same)
      have outerRead := congrArg
        (fun row => retainVertex interior (outerIndex (Successor.cyclicSuccessor positive row))) rows
      exact target_ne_next large firstRow firstFace
        ((congrArg Stokes.OrientedEdge.start same).trans outerRead.symm)
    · cases lastOne
      exact target_ne_inner firstRow firstFace lastRow (congrArg Stokes.OrientedEdge.start same)
    · cases lastTwo
      exact target_ne_inner firstRow firstFace (Successor.cyclicSuccessor positive lastRow)
        (congrArg Stokes.OrientedEdge.start same)
  · cases firstTwo
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact outer_ne_inner (Successor.cyclicSuccessor positive lastRow) firstRow
        (congrArg Stokes.OrientedEdge.start same).symm
    · cases lastOne
      exact source_ne_inner firstRow firstFace (Successor.cyclicSuccessor positive lastRow)
        (congrArg Stokes.OrientedEdge.finish same)
    · cases lastTwo
      have rows : firstRow = Successor.cyclicSuccessor positive lastRow :=
        inner_injective (congrArg Stokes.OrientedEdge.start same)
      have outerRead := congrArg (fun row => retainVertex interior (outerIndex row)) rows
      exact source_ne_own large firstRow firstFace
        ((congrArg Stokes.OrientedEdge.finish same).trans outerRead.symm)

/-- Unchanged second-triangle sides retain their original row and side identities. -/
private theorem second_edge_injective (firstRow lastRow : Fin count) (firstSide lastSide : Fin 3)
    (same : (refinedQuadrilateral positive interior firstRow).secondTriangle.edge firstSide =
      (refinedQuadrilateral positive interior lastRow).secondTriangle.edge lastSide) :
    firstRow = lastRow ∧ firstSide = lastSide := by
  rcases Fin.Cases.three firstSide with firstZero | firstOne | firstTwo
  · cases firstZero
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact ⟨inner_injective (congrArg Stokes.OrientedEdge.finish same), rfl⟩
    · cases lastOne
      exact (outer_ne_inner (Successor.cyclicSuccessor positive firstRow) lastRow
        (congrArg Stokes.OrientedEdge.start same)).elim
    · cases lastTwo
      exact (outer_ne_inner (Successor.cyclicSuccessor positive firstRow)
        (Successor.cyclicSuccessor positive lastRow) (congrArg Stokes.OrientedEdge.start same)).elim
  · cases firstOne
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact (outer_ne_inner (Successor.cyclicSuccessor positive lastRow) firstRow
        (congrArg Stokes.OrientedEdge.start same).symm).elim
    · cases lastOne
      exact ⟨inner_injective (congrArg Stokes.OrientedEdge.start same), rfl⟩
    · cases lastTwo
      exact (outer_ne_inner (Successor.cyclicSuccessor positive lastRow)
        (Successor.cyclicSuccessor positive firstRow) (congrArg Stokes.OrientedEdge.finish same).symm).elim
  · cases firstTwo
    rcases Fin.Cases.three lastSide with lastZero | lastOne | lastTwo
    · cases lastZero
      exact (outer_ne_inner (Successor.cyclicSuccessor positive lastRow)
        (Successor.cyclicSuccessor positive firstRow) (congrArg Stokes.OrientedEdge.start same).symm).elim
    · cases lastOne
      exact (outer_ne_inner (Successor.cyclicSuccessor positive firstRow)
        (Successor.cyclicSuccessor positive lastRow) (congrArg Stokes.OrientedEdge.finish same)).elim
    · cases lastTwo
      have next := outer_injective (congrArg Stokes.OrientedEdge.finish same)
      exact ⟨(Successor.bijection positive).forward_injective next, rfl⟩

/-- Every original fan side has distinct original endpoint labels. -/
private theorem front_edge_nonloop (large : 3 ≤ count) (row : Fin count)
    (face : Fin (interior + 1)) (side : Fin 3) :
    ((⟨fanSource (positive := positive) row face, fanTarget row face, retainVertex interior (innerIndex row)⟩ :
      Stokes.OrientedTriangle _).edge side).start ≠
    ((⟨fanSource (positive := positive) row face, fanTarget row face, retainVertex interior (innerIndex row)⟩ :
      Stokes.OrientedTriangle _).edge side).finish := by
  rcases Fin.Cases.three side with zero | one | two
  · cases zero
    exact source_ne_target large row face
  · cases one
    exact target_ne_inner row face row
  · cases two
    intro same
    exact source_ne_inner row face row same.symm

/-- Every unchanged second-triangle side has distinct original endpoint labels. -/
private theorem second_edge_nonloop (large : 3 ≤ count) (row : Fin count) (side : Fin 3) :
    ((refinedQuadrilateral positive interior row).secondTriangle.edge side).start ≠
      ((refinedQuadrilateral positive interior row).secondTriangle.edge side).finish := by
  rcases Fin.Cases.three side with zero | one | two
  · cases zero
    exact outer_ne_inner _ _
  · cases one
    intro same
    exact successor_ne large row (inner_injective same).symm
  · cases two
    intro same
    exact outer_ne_inner _ _ same.symm

/-- The actual original face bound specializes the front-face readback without changing its saved row. -/
private theorem face_front_read {index : Fin count} (row : RefinedCyclicRow positive interior index)
    (face : Fin (interior + 2)) (front : face.val < interior + 1) :
    row.patch.1 (Fin.cast row.faceCount.symm face) =
      ⟨fanSource (positive := positive) index ⟨face.val, front⟩, fanTarget index ⟨face.val, front⟩,
        retainVertex interior (innerIndex index)⟩ := by
  have same : face = (⟨face.val, front⟩ : Fin (interior + 1)).castSucc := Fin.ext rfl
  exact (congrArg (fun position => row.patch.1 (Fin.cast row.faceCount.symm position)) same).trans
    (front_face_read row ⟨face.val, front⟩)

/-- The actual original last-face bound specializes the unchanged second-triangle readback. -/
private theorem face_second_read {index : Fin count} (row : RefinedCyclicRow positive interior index)
    (face : Fin (interior + 2)) (last : ¬face.val < interior + 1) :
    row.patch.1 (Fin.cast row.faceCount.symm face) =
      (refinedQuadrilateral positive interior index).secondTriangle := by
  have same : face = Fin.last (interior + 1) := by
    apply Fin.ext
    have bound := face.isLt
    change face.val = interior + 1
    omega0
  exact (congrArg (fun position => row.patch.1 (Fin.cast row.faceCount.symm position)) same).trans
    (second_face_read row)

/-- Equality of two actual refined row-side readings identifies both original row and local positions. -/
private theorem row_edge_injective (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (firstRow lastRow : Fin count) (firstFace lastFace : Fin (interior + 2))
    (firstSide lastSide : Fin 3)
    (same : ((retained.row firstRow).patch.1
        (Fin.cast (retained.row firstRow).faceCount.symm firstFace)).edge firstSide =
      ((retained.row lastRow).patch.1
        (Fin.cast (retained.row lastRow).faceCount.symm lastFace)).edge lastSide) :
    firstRow = lastRow ∧ firstFace = lastFace ∧ firstSide = lastSide := by
  by_cases firstFront : firstFace.val < interior + 1
  · have firstRead := face_front_read (retained.row firstRow) firstFace firstFront
    by_cases lastFront : lastFace.val < interior + 1
    · have lastRead := face_front_read (retained.row lastRow) lastFace lastFront
      have original := (congrArg (fun triangle => triangle.edge firstSide) firstRead).symm.trans
        (same.trans (congrArg (fun triangle => triangle.edge lastSide) lastRead))
      have identified := front_edge_injective firstRow lastRow ⟨firstFace.val, firstFront⟩
        ⟨lastFace.val, lastFront⟩ firstSide lastSide original
      have coordinates := congrArg Fin.val identified.2.1
      exact ⟨identified.1, Fin.ext coordinates, identified.2.2⟩
    · have lastRead := face_second_read (retained.row lastRow) lastFace lastFront
      exact (front_second_disjoint large firstRow lastRow ⟨firstFace.val, firstFront⟩ firstSide lastSide
        ((congrArg (fun triangle => triangle.edge firstSide) firstRead).symm.trans
          (same.trans (congrArg (fun triangle => triangle.edge lastSide) lastRead)))).elim
  · have firstRead := face_second_read (retained.row firstRow) firstFace firstFront
    by_cases lastFront : lastFace.val < interior + 1
    · have lastRead := face_front_read (retained.row lastRow) lastFace lastFront
      exact (front_second_disjoint large lastRow firstRow ⟨lastFace.val, lastFront⟩ lastSide firstSide
        ((congrArg (fun triangle => triangle.edge lastSide) lastRead).symm.trans
          (same.symm.trans (congrArg (fun triangle => triangle.edge firstSide) firstRead)))).elim
    · have lastRead := face_second_read (retained.row lastRow) lastFace lastFront
      have original := (congrArg (fun triangle => triangle.edge firstSide) firstRead).symm.trans
        (same.trans (congrArg (fun triangle => triangle.edge lastSide) lastRead))
      have identified := second_edge_injective firstRow lastRow firstSide lastSide original
      have firstBound := firstFace.isLt
      have lastBound := lastFace.isLt
      exact ⟨identified.1, Fin.ext (by omega0), identified.2⟩

/-- Equality of saved directed face sides identifies their original face and side positions. -/
public theorem face_edge_injective (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (first : Fin (Fin.Family.total count (fun _ => interior + 2))) (firstSide : Fin 3)
    (last : Fin (Fin.Family.total count (fun _ => interior + 2))) (lastSide : Fin 3)
    (same : (retained.mesh.faces first).edge firstSide = (retained.mesh.faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let firstPosition := Fin.Family.decode count (fun _ => interior + 2) first
  let lastPosition := Fin.Family.decode count (fun _ => interior + 2) last
  have firstRead := (congrArg retained.mesh.faces
    (Fin.Family.encode_decode count (fun _ => interior + 2) first).symm).trans
      (retained.mesh_encoded_face firstPosition.1 firstPosition.2)
  have lastRead := (congrArg retained.mesh.faces
    (Fin.Family.encode_decode count (fun _ => interior + 2) last).symm).trans
      (retained.mesh_encoded_face lastPosition.1 lastPosition.2)
  have rows := row_edge_injective retained large firstPosition.1 lastPosition.1 firstPosition.2 lastPosition.2
    firstSide lastSide ((congrArg (fun triangle => triangle.edge firstSide) firstRead).symm.trans
      (same.trans (congrArg (fun triangle => triangle.edge lastSide) lastRead)))
  have positions : firstPosition = lastPosition := by
    rcases firstPosition with ⟨firstRow, firstFace⟩
    rcases lastPosition with ⟨lastRow, lastFace⟩
    cases rows.1
    cases rows.2.1
    rfl
  exact ⟨(Fin.Family.encode_decode count (fun _ => interior + 2) first).symm.trans
    ((congrArg (Fin.Family.encode count (fun _ => interior + 2)) positions).trans
      (Fin.Family.encode_decode count (fun _ => interior + 2) last)), rows.2.2⟩

/-- The complete original directed edge-occurrence spine of the saved refined annulus has no repeats. -/
public theorem edgeOccurrences_nodup (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count) :
    (Stokes.triangleEdgeOccurrences retained.mesh.faces).Nodup :=
  Stokes.triangleEdgeOccurrences_nodup retained.mesh.faces (retained.face_edge_injective large)

/-- Every saved refined face-side occurrence has distinct original endpoint labels. -/
private theorem row_edge_nonloop (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (row : Fin count) (face : Fin (interior + 2)) (side : Fin 3) :
    (((retained.row row).patch.1 (Fin.cast (retained.row row).faceCount.symm face)).edge side).start ≠
      (((retained.row row).patch.1 (Fin.cast (retained.row row).faceCount.symm face)).edge side).finish := by
  intro same
  by_cases front : face.val < interior + 1
  · have edgeRead := congrArg (fun triangle => triangle.edge side)
      (face_front_read (retained.row row) face front)
    exact front_edge_nonloop large row ⟨face.val, front⟩ side
      ((congrArg Stokes.OrientedEdge.start edgeRead).symm.trans
        (same.trans (congrArg Stokes.OrientedEdge.finish edgeRead)))
  · have edgeRead := congrArg (fun triangle => triangle.edge side)
      (face_second_read (retained.row row) face front)
    exact second_edge_nonloop large row side
      ((congrArg Stokes.OrientedEdge.start edgeRead).symm.trans
        (same.trans (congrArg Stokes.OrientedEdge.finish edgeRead)))

/-- No original directed occurrence of the saved refined annulus is a loop. -/
public theorem edgeOccurrences_nonloop (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (edge : Stokes.OrientedEdge (refinedVertexCount count interior))
    (member : edge ∈ Stokes.triangleEdgeOccurrences retained.mesh.faces) : edge.start ≠ edge.finish := by
  rcases (Stokes.triangleEdgeOccurrences_mem_iff retained.mesh.faces edge).mp member with ⟨face, side, same⟩
  let position := Fin.Family.decode count (fun _ => interior + 2) face
  have faceRead := (congrArg retained.mesh.faces
    (Fin.Family.encode_decode count (fun _ => interior + 2) face).symm).trans
      (retained.mesh_encoded_face position.1 position.2)
  have edgeRead := (congrArg (fun triangle => triangle.edge side) faceRead).symm.trans same
  intro loop
  exact row_edge_nonloop retained large position.1 position.2 side
    ((congrArg Stokes.OrientedEdge.start edgeRead).trans
      (loop.trans (congrArg Stokes.OrientedEdge.finish edgeRead).symm))

/-- An all-inner saved row side is exactly the original forward cyclic inner boundary occurrence. -/
public theorem inner_edge_of_occurrence (retained : CyclicOuterRefinement positive interior)
    (first last : Fin count)
    (member : (⟨retainVertex interior (innerIndex first), retainVertex interior (innerIndex last)⟩ :
      Stokes.OrientedEdge (refinedVertexCount count interior)) ∈
        Stokes.triangleEdgeOccurrences retained.mesh.faces) :
    last = Successor.cyclicSuccessor positive first := by
  rcases (Stokes.triangleEdgeOccurrences_mem_iff _ _).mp member with ⟨face, side, same⟩
  let position := Fin.Family.decode count (fun _ => interior + 2) face
  have faceRead := (congrArg retained.mesh.faces
    (Fin.Family.encode_decode count (fun _ => interior + 2) face).symm).trans
      (retained.mesh_encoded_face position.1 position.2)
  have displayed := (congrArg (fun triangle => triangle.edge side)
      (row_face_read (retained.row position.1) position.2)).symm.trans
    ((congrArg (fun triangle => triangle.edge side) faceRead).symm.trans same)
  have rowBound := position.1.isLt
  have nextBound := (Successor.cyclicSuccessor positive position.1).isLt
  have faceBound := position.2.isLt
  have sideBound := side.isLt
  have firstBound := first.isLt
  have lastBound := last.isLt
  dsimp only [Stokes.OrientedTriangle.edge] at displayed
  repeat' split at displayed
  all_goals
    have starts := congrArg (fun edge => edge.start.val) displayed
    have finishes := congrArg (fun edge => edge.finish.val) displayed
    dsimp only [retainVertex, outerMiddle, outerIndex, innerIndex, Code.encode] at starts finishes
    have sameRow : position.1 = first := by apply Fin.ext; omega0
    have sameNext : last = Successor.cyclicSuccessor positive position.1 := by apply Fin.ext; omega0
    exact sameNext.trans (congrArg (Successor.cyclicSuccessor positive) sameRow)

end CyclicOuterRefinement

end Purelib.Topology.Mesh.IndexedQuadrilaterals
