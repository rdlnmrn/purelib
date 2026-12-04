module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy
import Purelib.Data.Fin.Check
import Purelib.Data.Fin

/-! # A common axial region anchored at an original simultaneous event -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Data.Fin (Check divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last}

set_option genInjectivity false in
/-- A candidate common axial region retains the seed event and the actual original source leaf interval. -/
public structure RegionCandidate (saved : Samples source target shared) (time : Rational) (axis : Fin 3) where
  /-- The retained common vertex at the nominated simultaneous event. -/
  anchor : Fin saved.ambient.proposal.count
  /-- The actual seed belongs to this original simultaneous group. -/
  member : anchor ∈ saved.eventsAt time
  /-- The retained axial interval of the already located source leaf. -/
  extent : Bounds
  /-- The endpoints are those of the original source parent of the same event anchor. -/
  reads : extent = (first.leaves.get (saved.readings.get anchor).firstLocation.1).axis axis

namespace RegionCandidate

variable {saved : Samples source target shared} {time : Rational} {axis : Fin 3}

/-- A selected common tetrahedron retains its actual contained axial leaf interval. -/
@[expose] public def Includes (candidate : RegionCandidate saved time axis) (cell : Index shared.partition) : Prop :=
  ((shared.partition.leaves.get (divNat cell)).axis axis).Refines candidate.extent

/-- Test the actual bounded common leaf of this tetrahedron. -/
public instance (candidate : RegionCandidate saved time axis) (cell : Index shared.partition) :
    Decidable (candidate.Includes cell) := inferInstanceAs
  (Decidable (((shared.partition.leaves.get (divNat cell)).axis axis).Refines candidate.extent))

/-- A common original leaf is contained in the selected extent or lies beyond one axial endpoint. -/
@[expose] public def LeafAligned (candidate : RegionCandidate saved time axis)
    (leaf : Fin shared.partition.leaves.length) : Prop :=
  let interval := (shared.partition.leaves.get leaf).axis axis
  interval.Refines candidate.extent ∨ interval.upper ≤ candidate.extent.lower ∨ candidate.extent.upper ≤ interval.lower

/-- Test the two original axial endpoints against the retained candidate extent. -/
public instance (candidate : RegionCandidate saved time axis) (leaf : Fin shared.partition.leaves.length) :
    Decidable (candidate.LeafAligned leaf) := by
  unfold LeafAligned
  infer_instance

/-- Every event in the actual retained group is strictly inside the candidate axial interval. -/
@[expose] public def EventInterior (candidate : RegionCandidate saved time axis)
    (vertex : Fin saved.ambient.proposal.count) : Prop :=
  let height := spatialCoordinate (saved.ambient.proposal.positions vertex) axis
  saved.event vertex = some time → candidate.extent.lower < height ∧ height < candidate.extent.upper

/-- The strict event-interior test reads the original event clock and actual common position. -/
public instance (candidate : RegionCandidate saved time axis) (vertex : Fin saved.ambient.proposal.count) :
    Decidable (candidate.EventInterior vertex) := by
  unfold EventInterior
  infer_instance

/-- Every original common cell incident to a member of this event group is selected. -/
@[expose] public def EventCell (candidate : RegionCandidate saved time axis) (cell : Index shared.partition) : Prop :=
  saved.eventSlots cell time ≠ [] → candidate.Includes cell

/-- Test whether an actual incident common cell was included among the retained region cells. -/
public instance (candidate : RegionCandidate saved time axis) (cell : Index shared.partition) :
    Decidable (candidate.EventCell cell) := by
  unfold EventCell
  letI : Decidable (saved.eventSlots cell time ≠ []) :=
    match saved.eventSlots cell time with
    | [] => isFalse (fun bad => bad rfl)
    | anchor :: tail => isTrue (List.cons_ne_nil anchor tail)
  infer_instance

end RegionCandidate

set_option genInjectivity false in
/-- One common selectable region aligned with original leaves and containing the entire simultaneous event support. -/
public structure EventRegion (saved : Samples source target shared) (time : Rational) (axis : Fin 3) where
  /-- The actual selected original interval and its seed event. -/
  candidate : RegionCandidate saved time axis
  /-- No common leaf straddles the proposed original region boundary. -/
  aligned : ∀ leaf, candidate.LeafAligned leaf
  /-- Every simultaneous original event vertex lies in the strict axial interior. -/
  interior : ∀ vertex, candidate.EventInterior vertex
  /-- Every original common cell incident to this event is selected. -/
  covers : ∀ cell, candidate.EventCell cell

set_option genInjectivity false in
/-- A finite regional attempt reports the actual first unaligned leaf, event vertex or incident tetrahedron. -/
public inductive RegionInspection (saved : Samples source target shared) (time : Rational) (axis : Fin 3) where
  /-- There is no actual isolated event group at the supplied clock. -/
  | noEvent (original : saved.eventsAt time = [])
  /-- One actual common leaf crosses a proposed axial boundary. -/
  | unaligned (candidate : RegionCandidate saved time axis) (leaf : Fin shared.partition.leaves.length)
      (failure : ¬ candidate.LeafAligned leaf)
  /-- One original event vertex is not strictly interior to the proposed axial bounds. -/
  | outsideEvent (candidate : RegionCandidate saved time axis) (vertex : Fin saved.ambient.proposal.count)
      (failure : ¬ candidate.EventInterior vertex)
  /-- One original tetrahedron incident to a simultaneous event is omitted by the candidate. -/
  | outsideCell (candidate : RegionCandidate saved time axis) (cell : Index shared.partition)
      (failure : ¬ candidate.EventCell cell)
  /-- The actual region contains all simultaneous event support at this clock. -/
  | ready (region : EventRegion saved time axis)

/-- Propose the original first event anchor's axial interval and check the entire original support.

The finite attempt uses the original common vertex order. It certifies
every common leaf and every incident cell at the same event clock, including
the other simultaneous events and both boundaries of the original interval.
-/
public def inspectEventRegion (saved : Samples source target shared) (time : Rational) (axis : Fin 3) :
    RegionInspection saved time axis := by
  match original : saved.eventsAt time with
  | [] => exact .noEvent original
  | anchor :: rest =>
    have member : anchor ∈ saved.eventsAt time := original.symm ▸ List.Mem.head rest
    let candidate : RegionCandidate saved time axis :=
      ⟨anchor, member, (first.leaves.get (saved.readings.get anchor).firstLocation.1).axis axis, rfl⟩
    match Check.check candidate.LeafAligned with
    | .invalid leaf failed => exact .unaligned candidate leaf failed
    | .valid aligned =>
      match Check.check candidate.EventInterior with
      | .invalid vertex failed => exact .outsideEvent candidate vertex failed
      | .valid interior =>
        match Check.check candidate.EventCell with
        | .invalid cell failed => exact .outsideCell candidate cell failed
        | .valid covered => exact .ready ⟨candidate, aligned, interior, covered⟩

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
