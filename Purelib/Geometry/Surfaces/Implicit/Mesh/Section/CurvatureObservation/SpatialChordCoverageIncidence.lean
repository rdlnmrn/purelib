module
public import Purelib.Geometry.Triangles.BoxRefinement.EdgeRecovery
public import Purelib.Geometry.Triangles.BoxRefinement.EdgePairing

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordCoverageBank
import Purelib.Geometry.Triangles.BoxRefinement.EdgePairing.Indexed
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
public import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
public import Purelib.Geometry.Triangles.BoxRefinement.Incidence

/-! # Original indexed seam and boundary occurrences of the projected section grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.ProjectedFanBank

open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter} {depth rowSkip : Nat}

/-- A face address retains the row-major order of its original radial cell and perimeter slot. -/
private theorem address_value (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (slot : Fin 4) :
    (address row column slot).val = 4 * (original.cells.length * row.val + column.val) + slot.val := rfl

/-- The later cell in a row has a strictly later original face occurrence. -/
private theorem horizontal_order (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (adjacent : row.val + 1 < original.cells.length - rowSkip) :
    (address row column 1).val < (address ⟨row.val + 1, adjacent⟩ column 3).val := by
  rw [address_value, address_value]
  change 4 * (original.cells.length * row.val + column.val) + 1 <
    4 * (original.cells.length * (row.val + 1) + column.val) + 3
  rw [Nat.mul_add original.cells.length row.val 1, Nat.mul_one]
  omega0

/-- The later cell in a column has a strictly later original face occurrence. -/
private theorem vertical_order (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (adjacent : column.val + 1 < original.cells.length) :
    (address row column 2).val < (address row ⟨column.val + 1, adjacent⟩ 0).val := by
  rw [address_value, address_value]
  change 4 * (original.cells.length * row.val + column.val) + 2 <
    4 * (original.cells.length * row.val + (column.val + 1)) + 0
  omega0

/-- Consecutive original slots within the fixed fan retain their displayed order. -/
private theorem spoke_order (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (slot : Fin 3) :
    (address row column slot.castSucc).val < (address row column slot.succ).val := by
  rw [address_value, address_value]
  exact Nat.add_lt_add_left (Nat.lt_succ_self _) _

/-- The three nonclosing spokes join consecutive original slots. -/
private theorem next_castSucc (slot : Fin 3) : CornerCrossings.next slot.castSucc = slot.succ :=
  Fin.ext (Nat.mod_eq_of_lt slot.succ.isLt)

/-- Build the original spokes and grid seams once, from geometric endpoint reversal at their retained addresses.

The bank includes all cells in the retained radial rows. Selection and clipping against a target
rectangle may retain original triangles that straddle its boundary.
-/
public def seams (saved : ProjectedFanBank original depth rowSkip) :
    List (IndexedSeamPair (List.ofFn saved.triangle)) := by
  let faces := List.ofFn saved.triangle
  let pair (first last : IndexedSide faces) (ordered : first.val.source.val < last.val.source.val)
      (reversed : sourceCoordinates faces first.val = (sourceCoordinates faces last.val).swap) :=
    IndexedSeamPair.ofOrderedSides first last ordered reversed
  let cell (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length) :
      List (IndexedSeamPair faces) := by
    let spoke := fun slot : Fin 3 => pair (saved.side (address row column slot.castSucc) 2)
      (saved.side (address row column slot.succ) 0) (by
        rw [(saved.side_index _ _).1, (saved.side_index _ _).1]
        exact spoke_order row column slot) (by
          have reversed := saved.spoke_reversed row column slot.castSucc
          rw [next_castSucc] at reversed
          exact reversed)
    let closing := pair (saved.side (address row column 0) 0) (saved.side (address row column 3) 2) (by
      rw [(saved.side_index _ _).1, (saved.side_index _ _).1, address_value, address_value]
      exact Nat.add_lt_add_left (by decide +kernel : (0 : Nat) < 3) _) (by
        have reversed := congrArg Prod.swap (saved.spoke_reversed row column 3)
        exact reversed.symm)
    let horizontal : List (IndexedSeamPair faces) :=
      if adjacent : row.val + 1 < original.cells.length - rowSkip then
        [pair (saved.side (address row column 1) 1) (saved.side (address ⟨row.val + 1, adjacent⟩ column 3) 1) (by
          rw [(saved.side_index _ _).1, (saved.side_index _ _).1]
          exact horizontal_order row column adjacent) (saved.horizontal_reversed row column adjacent)]
      else []
    let vertical : List (IndexedSeamPair faces) :=
      if adjacent : column.val + 1 < original.cells.length then
        [pair (saved.side (address row column 2) 1) (saved.side (address row ⟨column.val + 1, adjacent⟩ 0) 1) (by
          rw [(saved.side_index _ _).1, (saved.side_index _ _).1]
          exact vertical_order row column adjacent) (saved.vertical_reversed row column adjacent)]
      else []
    exact (List.ofFn spoke) ++ (closing :: (horizontal ++ vertical))
  exact (List.ofFn fun address : Fin ((original.cells.length - rowSkip) * original.cells.length) => address).flatMap
    (fun address => cell (divNat address) (modNat address))

set_option genInjectivity false in
/-- The exact original source boundary and seam banks required by planar clipping.

Every triangle occurrence is an original index of the retained projected grid.
The banks cover each original cyclic side once and use the identical seam
occurrences computed by the exposed original-grid constructor.
-/
public structure Incidence (saved : ProjectedFanBank original depth rowSkip) where
  /-- The original unmatched sides in their original face-index order. -/
  outer : List (IndexedSide (List.ofFn saved.triangle))
  /-- The two original opposite sides of each interior seam. -/
  seams : List (IndexedSeamPair (List.ofFn saved.triangle))
  /-- The retained list is the actual original radial-grid seam traversal. -/
  seams_eq : seams = saved.seams
  /-- No unmatched original side occurs twice. -/
  outerDistinct : outer.Nodup
  /-- No matched original side occurs twice. -/
  pairedDistinct : (IndexedSeamPair.sideBank seams []).Nodup
  /-- The original matched and unmatched occurrences are disjoint. -/
  separated : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams []
  /-- Each original side appears in the matched or unmatched bank. -/
  exhaustive : ∀ side : IndexedSide (List.ofFn saved.triangle), side.CoveredBy outer seams []

set_option genInjectivity false in
/-- Checking the original incidence either supplies the exact clipping bank or proves a repeated side. -/
public inductive IncidenceInspection (saved : ProjectedFanBank original depth rowSkip) where
  /-- The actual complete checked original incidence. -/
  | checked (receipt : Incidence saved)
  /-- The finite original paired bank fails to distinguish all of its side occurrences. -/
  | repeated (seams : List (IndexedSeamPair (List.ofFn saved.triangle)))
      (original : seams = saved.seams) (duplicated : ¬ (IndexedSeamPair.sideBank seams []).Nodup)

/-- Decide membership by the displayed original side indices. -/
private def sideMem {faces} (side : IndexedSide faces) : (bank : List (IndexedSide faces)) → Decidable (side ∈ bank)
  | [] => .isFalse (fun impossible => nomatch impossible)
  | next :: rest =>
    match IndexedSide.eqDecision side next with
    | .isTrue same => .isTrue (same.symm ▸ List.Mem.head rest)
    | .isFalse different =>
      match sideMem side rest with
      | .isTrue present => .isTrue (List.Mem.tail _ present)
      | .isFalse absent => .isFalse (fun present => (Membership.mem_cons.mp present).elim different absent)

/-- Decide repeated occurrences without comparing any geometry values. -/
private def sidesDistinct {faces} : (bank : List (IndexedSide faces)) → Decidable bank.Nodup
  | [] => .isTrue List.Pairwise.nil
  | next :: rest =>
    match sideMem next rest with
    | .isTrue duplicated => .isFalse (fun distinct => (List.pairwise_cons.mp distinct).1 next duplicated rfl)
    | .isFalse fresh =>
      match sidesDistinct rest with
      | .isTrue tail => .isTrue (List.pairwise_cons.mpr ⟨fun _side member same => fresh (same.symm ▸ member), tail⟩)
      | .isFalse duplicated => .isFalse (fun distinct => duplicated (List.pairwise_cons.mp distinct).2)

/-- Verify the complete incidence table, retaining every actual triangle even if it straddles a target edge. -/
public def inspectIncidence (saved : ProjectedFanBank original depth rowSkip) : IncidenceInspection saved := by
  let faces := List.ofFn saved.triangle
  let ordered := saved.seams
  let matched := IndexedSeamPair.sideBank ordered []
  letI : Decidable matched.Nodup := sidesDistinct matched
  letI (side : IndexedSide faces) : Decidable (side ∈ matched) := sideMem side matched
  if distinct : matched.Nodup then
    let unmatched (side : IndexedSide faces) := if side ∈ matched then false else true
    let boundary := (IncidenceBoundary.faceSides faces).filter unmatched
    have excluded (side : IndexedSide faces) : unmatched side = true ↔ side ∉ matched := by
      unfold unmatched
      by_cases present : side ∈ matched
      · rw [ite_eq_left present]
        exact ⟨fun impossible => Bool.noConfusion impossible, fun absent => False.elim (absent present)⟩
      · rw [ite_eq_right present]
        exact ⟨fun _ => present, fun _ => rfl⟩
    refine .checked ⟨boundary, ordered, rfl,
      Filter.pairwise_filter unmatched (IncidenceBoundary.faceSides_nodup faces), distinct, ?_, ?_⟩
    · intro side member
      exact (excluded side).mp (Filter.mem_filter.mp member).2
    · intro side
      apply (IndexedSide.coveredBy_iff _ _ _ _).mpr
      by_cases present : side ∈ matched
      · exact Or.inr (IndexedSeamPair.sideBank_origin ordered [] side present)
      · exact Or.inl (Filter.mem_filter.mpr
          ⟨IncidenceBoundary.faceSides_complete side, (excluded side).mpr present⟩)
  else
    exact .repeated ordered rfl distinct

/-- The checked projected boundary side is on one of the four actual exterior edges of the retained radial rows. -/
@[expose] public def ExteriorPosition (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (slot : Fin 4) : Prop :=
  (slot = 0 ∧ column.val = 0) ∨
    (slot = 1 ∧ row.val + 1 = original.cells.length - rowSkip) ∨
    (slot = 2 ∧ column.val + 1 = original.cells.length) ∨
    (slot = 3 ∧ row.val = 0)

/-- Decode the exact original radial face index of a retained side occurrence. -/
@[expose] public def sideAddress (saved : ProjectedFanBank original depth rowSkip)
    (side : IndexedSide (List.ofFn saved.triangle)) :
    Fin (((original.cells.length - rowSkip) * original.cells.length) * 4) :=
  ⟨side.val.source.val, Nat.lt_of_lt_of_eq side.val.source.isLt OfFn.Basic.length_ofFn⟩

/-- An original side is the perimeter edge of an exterior radial slot. -/
@[expose] public def ExteriorSide (saved : ProjectedFanBank original depth rowSkip)
    (side : IndexedSide (List.ofFn saved.triangle)) : Prop :=
  let position := saved.sideAddress side
  let cell := divNat position
  side.val.first = 1 ∧ ExteriorPosition (divNat cell) (modNat cell) (modNat position)

/-- Decode an actual exterior side as its original indexed radial perimeter occurrence. -/
public theorem side_eq_exterior (saved : ProjectedFanBank original depth rowSkip)
    (side : IndexedSide (List.ofFn saved.triangle)) (outside : saved.ExteriorSide side) :
    side = saved.side (saved.sideAddress side) 1 := by
  apply Subtype.ext
  apply indexedSide_eq_of_indices
  · apply Fin.ext
    exact ((saved.side_index (saved.sideAddress side) 1).1).symm
  · exact outside.1.trans ((saved.side_index (saved.sideAddress side) 1).2).symm

/-- The retained outer side reads the corresponding original, uncut projected perimeter segment. -/
public theorem exterior_coordinates (saved : ProjectedFanBank original depth rowSkip)
    (side : IndexedSide (List.ofFn saved.triangle)) (outside : saved.ExteriorSide side) :
    let face := saved.sideAddress side
    let cell := divNat face
    let corners := CornerCrossings.build original (originalRow rowSkip (divNat cell)) (modNat cell) depth
    sourceCoordinates (List.ofFn saved.triangle) side.val =
      coordinateSide (corners.projectedTriangle (modNat face)) 1 := by
  let face := saved.sideAddress side
  let cell := divNat face
  have decode : address (divNat cell) (modNat cell) (modNat face) = face :=
    (congrArg (fun value => Fin.mkDivMod value (modNat face)) (mkDivMod_divNat_modNat cell)).trans
      (mkDivMod_divNat_modNat face)
  exact (congrArg (fun entry : IndexedSide (List.ofFn saved.triangle) =>
      sourceCoordinates (List.ofFn saved.triangle) entry.val) (saved.side_eq_exterior side outside)).trans
    ((saved.side_coordinates face 1).trans (congrArg (fun triangle => coordinateSide triangle 1)
      ((congrArg saved.triangle decode.symm).trans (saved.triangle_at (divNat cell) (modNat cell) (modNat face)))))

/-- A finite check verifies that each original unmatched side is from a true exterior radial edge. -/
public def Incidence.inspectExterior {saved : ProjectedFanBank original depth rowSkip} (checked : Incidence saved) :
    FiniteCheck (fun index : Fin checked.outer.length => saved.ExteriorSide (checked.outer.get index)) := by
  letI (index : Fin checked.outer.length) : Decidable (saved.ExteriorSide (checked.outer.get index)) := by
    unfold ExteriorSide ExteriorPosition
    infer_instance
  exact FiniteCheck.check _

/-- A successful exterior check reads the predicate on every retained original boundary occurrence. -/
public theorem Incidence.exterior_of_verified {saved : ProjectedFanBank original depth rowSkip}
    (checked : Incidence saved)
    (verified : ∀ index : Fin checked.outer.length, saved.ExteriorSide (checked.outer.get index))
    {side : IndexedSide (List.ofFn saved.triangle)} (member : side ∈ checked.outer) :
    saved.ExteriorSide side := by
  obtain ⟨index, same⟩ := List.mem_iff_get.mp member
  exact same ▸ verified index

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.ProjectedFanBank
