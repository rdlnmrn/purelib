module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.EventRegion
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check
import Purelib.Tactic.Ring

/-! # Finite selections of the original common tetrahedra supporting an event -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared} {time : Rational}

set_option genInjectivity false in
/-- A selection of actual common tetrahedra includes the complete support of the original event group. -/
public structure EventCells (saved : Samples source target shared) (time : Rational) where
  /-- One actual retained original event from the nonempty simultaneous group. -/
  anchor : Fin saved.ambient.proposal.count
  /-- The original group includes the anchor at this clock. -/
  member : anchor ∈ saved.eventsAt time
  /-- Selection of the actual original common tetrahedral indices. -/
  keeps : Index shared.partition → Bool
  /-- Every common tetrahedron meeting a vertex of the original event group is selected. -/
  covers : ∀ cell, saved.eventSlots cell time ≠ [] → keeps cell = true

/-- A certified axial region supplies the same original common-cell selection. -/
public def EventRegion.cells {axis : Fin 3} (region : EventRegion saved time axis) : EventCells saved time :=
  ⟨region.candidate.anchor, region.candidate.member, fun cell => decide (region.candidate.Includes cell),
    fun cell incident => decide_eq_true (region.covers cell incident)⟩

set_option genInjectivity false in
/-- A finite original cell-selection check retains the source mask and any missed event support. -/
public inductive CellInspection (saved : Samples source target shared) (time : Rational)
    (keeps : Index shared.partition → Bool) where
  /-- The supplied time has no actual original isolated events. -/
  | noEvent (missing : saved.eventsAt time = [])
  /-- An original cell meeting an original event vertex was omitted. -/
  | omitted (cell : Index shared.partition) (incident : saved.eventSlots cell time ≠ []) (missing : keeps cell = false)
  /-- The submitted original selection covers the whole simultaneous event group. -/
  | ready (cells : EventCells saved time) (original : cells.keeps = keeps)

/-- Check all actual common cells before allowing a nominated geometric region to represent an event. -/
public def inspectEventCells (saved : Samples source target shared) (time : Rational)
    (keeps : Index shared.partition → Bool) : CellInspection saved time keeps := by
  match original : saved.eventsAt time with
  | [] => exact .noEvent original
  | anchor :: tail =>
    let covers (cell : Index shared.partition) := saved.eventSlots cell time ≠ [] → keeps cell = true
    letI : DecidablePred covers := fun cell => inferInstanceAs
      (Decidable (saved.eventSlots cell time ≠ [] → keeps cell = true))
    match Check.check covers with
    | .valid accepted =>
      exact .ready ⟨anchor, original.symm ▸ List.Mem.head tail, keeps, accepted⟩ rfl
    | .invalid cell excluded =>
      if incident : saved.eventSlots cell time ≠ [] then
        have missing : keeps cell = false := by
          cases stored : keeps cell
          · exact rfl
          · exact (excluded (fun _ => stored)).elim
        exact .omitted cell incident missing
      else exact (excluded (fun support => (incident support).elim)).elim

/-- Propose every and only the actual original tetrahedra incident to the simultaneous event vertices. -/
public def originalEventCells (saved : Samples source target shared) (time : Rational) :
    CellInspection saved time (fun cell => decide (saved.eventSlots cell time ≠ [])) :=
  inspectEventCells saved time (fun cell => decide (saved.eventSlots cell time ≠ []))

/-- Equality of the endpoint samples at one exact common tetrahedral corner. -/
private def SameCellCorner (saved : Samples source target shared) (cell : Index shared.partition) (slot : Fin 4) :
    Prop :=
  let row := saved.readings.get (saved.ambient.proposal.corner cell slot)
  row.firstValue = row.lastValue

/-- Decide the two stored rational readings of a specified original common corner. -/
private instance (saved : Samples source target shared) (cell : Index shared.partition) (slot : Fin 4) :
    Decidable (SameCellCorner saved cell slot) := by
  unfold SameCellCorner
  infer_instance

/-- Inspect the four exact original corner sample pairs. -/
private def inspectCellChange (saved : Samples source target shared) (cell : Index shared.partition) :
    Check (SameCellCorner saved cell) :=
  Check.check (SameCellCorner saved cell)

/-- Select the original common tetrahedron when any original corner sample changes. -/
public def changedCell (saved : Samples source target shared) (cell : Index shared.partition) : Bool :=
  match inspectCellChange saved cell with
  | .valid _ => false
  | .invalid _ _ => true

/-- Every exact original corner of an unselected cell has equal first and last readings. -/
public theorem unchanged_cellEndpoints (saved : Samples source target shared) (cell : Index shared.partition)
    (outside : saved.changedCell cell = false) (slot : Fin 4) :
    let row := saved.readings.get (saved.ambient.proposal.corner cell slot)
    row.firstValue = row.lastValue := by
  unfold changedCell at outside
  cases original : inspectCellChange saved cell with
  | valid same => exact same slot
  | invalid index failure =>
    rw [original] at outside
    cases outside

/-- Every incident original event cell is selected by its changed endpoint readings. -/
public theorem changedCell_of_eventSlots (saved : Samples source target shared) (time : Rational)
    (cell : Index shared.partition) (incident : saved.eventSlots cell time ≠ []) : saved.changedCell cell = true := by
  cases selected : saved.changedCell cell with
  | true => rfl
  | false =>
    match original : saved.eventSlots cell time with
    | [] => exact (incident original).elim
    | first :: tail =>
      let vertex := saved.ambient.proposal.corner cell first
      have present : first ∈ saved.eventSlots cell time := original.symm ▸ List.Mem.head tail
      have grouped := (saved.mem_eventSlots cell time first).mp present
      have stored := (saved.mem_eventsAt time vertex).mp grouped
      have clock := saved.event_bounds vertex stored
      have notFixed := ((saved.mem_eventsAt_iff time clock vertex).mp grouped).1
      have fixed := saved.unchanged_cellEndpoints cell selected first
      exact (notFixed (by rw [fixed, sub_self])).elim

/-- All cells with changing original readings supply an automatic candidate region for an actual event. -/
public def changedEventCells (saved : Samples source target shared) (time : Rational) :
    CellInspection saved time saved.changedCell :=
  match original : saved.eventsAt time with
  | [] => .noEvent original
  | anchor :: tail =>
    .ready ⟨anchor, original.symm ▸ List.Mem.head tail, saved.changedCell,
      saved.changedCell_of_eventSlots time⟩ rfl

/-- Every unselected original corner has the same exact sampled level at both supplied times. -/
public theorem unchanged_cellValue (saved : Samples source target shared) (cell : Index shared.partition)
    (outside : saved.changedCell cell = false) (slot : Fin 4) (early late : Rational) :
    saved.valueAt early (saved.ambient.proposal.corner cell slot) =
      saved.valueAt late (saved.ambient.proposal.corner cell slot) := by
  let vertex := saved.ambient.proposal.corner cell slot
  let row := saved.readings.get vertex
  have fixed : row.firstValue = row.lastValue := saved.unchanged_cellEndpoints cell outside slot
  rw [saved.valueAt_eq early vertex, saved.valueAt_eq late vertex]
  change value row.firstValue row.lastValue early = value row.firstValue row.lastValue late
  rw [fixed]
  unfold value
  ring1

/-- The entire affine field outside the selected support is constant through all times. -/
public theorem unchanged_cellAffine (saved : Samples source target shared) (cell : Index shared.partition)
    (outside : saved.changedCell cell = false) (weights : Barycentric) (early late : Rational) :
    weights.affine (fun slot => saved.valueAt early (saved.ambient.proposal.corner cell slot)) =
      weights.affine (fun slot => saved.valueAt late (saved.ambient.proposal.corner cell slot)) :=
  sumFin_congr (fun slot => congrArg (fun reading : Rational => weights.weight slot * reading)
    (saved.unchanged_cellValue cell outside slot early late))

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
