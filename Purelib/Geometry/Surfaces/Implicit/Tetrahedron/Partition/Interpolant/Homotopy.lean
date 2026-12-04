module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Clock
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Ambient
public import Purelib.Geometry.Space.Box.Partition.Common
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin
import Purelib.Data.List.Filter
import Purelib.Data.List.FilterMap
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants

/-! # Original endpoint readings and vertex events on the common ambient partition -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy

open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.List.Filter (mem_filter)
open Purelib.Data.List.FilterMap (mem_filterMap)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Basic (sign)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last}

set_option genInjectivity false in
/-- The two actual original affine readings of one common ambient vertex.

Both original locations retain their tetrahedra and exact barycentric
weights. The signed clock calculation consumes the same two cached
interpolant values.
-/
public structure Vertex (source : SectionVolume equation first) (target : SectionVolume equation last)
    (point : Vector3 Rational) where
  /-- Exact point in an original source tetrahedron. -/
  firstLocation : Location first (spatialCoordinate point)
  /-- Exact point in an original target tetrahedron. -/
  lastLocation : Location last (spatialCoordinate point)
  /-- The sampled source interpolant at the stored original point. -/
  firstValue : Rational
  /-- The sampled target interpolant at the stored original point. -/
  lastValue : Rational
  /-- The first reading uses its retained original tetrahedron. -/
  first_eq : firstValue = source.affineValue firstLocation
  /-- The last reading uses its retained original tetrahedron. -/
  last_eq : lastValue = target.affineValue lastLocation
  /-- The exact zero behavior of the blend of these two original readings. -/
  track : Track firstValue lastValue

namespace Vertex

variable {point : Vector3 Rational}

/-- Read the two original interpolants once at the same exact displayed position. -/
private def read (source : SectionVolume equation first) (target : SectionVolume equation last)
    (proper : box.Proper) (point : Vector3 Rational) (inside : box.Contains (spatialCoordinate point)) :
    Vertex source target point :=
  let firstLocation := locate first proper (spatialCoordinate point) inside
  let lastLocation := locate last proper (spatialCoordinate point) inside
  let firstValue := source.affineValue firstLocation
  let lastValue := target.affineValue lastLocation
  ⟨firstLocation, lastLocation, firstValue, lastValue, rfl, rfl, Track.inspect firstValue lastValue⟩

/-- Any other checked source tetrahedron presentation reads the same original sample. -/
public theorem firstValue_eq_at (reading : Vertex source target point) (proper : box.Proper)
    (faces : CheckedFaces first) (location : Location first (spatialCoordinate point)) :
    reading.firstValue = source.affineValue location :=
  reading.first_eq.trans (source.affineValue_agrees faces proper reading.firstLocation location)

/-- Any other checked target tetrahedron presentation reads the same original sample. -/
public theorem lastValue_eq_at (reading : Vertex source target point) (proper : box.Proper)
    (faces : CheckedFaces last) (location : Location last (spatialCoordinate point)) :
    reading.lastValue = target.affineValue location :=
  reading.last_eq.trans (target.affineValue_agrees faces proper reading.lastLocation location)

end Vertex

/-- Each generated common ambient position lies in the full original box. -/
private theorem generated_inside (partition : box.Partition)
    (vertex : Fin (AmbientVertices.ofPartition partition).proposal.count) :
    box.Contains (spatialCoordinate ((AmbientVertices.ofPartition partition).proposal.positions vertex)) := by
  let ambient := AmbientVertices.ofPartition partition
  obtain ⟨cell, slot, selected⟩ := AmbientVertices.ofPartition_corner_surjective partition vertex
  let leaf := partition.leaves.get (divNat cell)
  have exactVertex : vertices partition cell slot = leaf.tetrahedronVertices (modNat cell) slot := by
    exact congrFun ((congrArg (vertices partition) (mkDivMod_divNat_modNat cell)).symm.trans
      (vertices_mkDivMod partition (divNat cell) (modNat cell))) slot
  apply (partition.leaf_refines (List.getElem_mem (divNat cell).isLt)).contains
  intro axis
  have read : ambient.proposal.positions vertex = leaf.tetrahedronVertices (modNat cell) slot :=
    (congrArg ambient.proposal.positions selected.symm).trans ((ambient.vertex_eq cell slot).trans exactVertex)
  let coordinate := fun axis => leaf.tetrahedronCoordinate (modNat cell) axis slot
  change (leaf.axis axis).Contains (spatialCoordinate (ambient.proposal.positions vertex) axis)
  rw [read, leaf.tetrahedronVertices_eq, spatialCoordinate_assembled coordinate axis]
  exact leaf.tetrahedronCoordinate_contains (modNat cell) axis slot

set_option genInjectivity false in
/-- The finite original endpoint samples indexed by one checked common ambient vertex bank.

The common box refinement retains both original leaf parents. Its
ambient bank identifies exactly equal corner positions. The two
original sampled affine readings remain separately accessible at
each common vertex.
-/
public structure Samples (source : SectionVolume equation first) (target : SectionVolume equation last)
    (shared : CommonRefinement first last) where
  /-- The single actual ambient bank of the common partition. -/
  ambient : AmbientVertices shared.partition
  /-- Each actual original ambient index has its own exact paired reading. -/
  readings : DependentVector (fun index : Fin ambient.proposal.count =>
    Vertex source target (ambient.proposal.positions index))

namespace Samples

/-- Build the checked common ambient vertex readings from the actual two sampled endpoint sections. -/
public def build (source : SectionVolume equation first) (target : SectionVolume equation last)
    (shared : CommonRefinement first last) (proper : box.Proper) : Samples source target shared :=
  let ambient := AmbientVertices.ofPartition shared.partition
  ⟨ambient, DependentVector.ofFn fun vertex => Vertex.read source target proper (ambient.proposal.positions vertex)
    (generated_inside shared.partition vertex)⟩

/-- Read the actual event at the displayed original common vertex, if it is isolated. -/
public def event (saved : Samples source target shared) (vertex : Fin saved.ambient.proposal.count) :
    Option Rational :=
  (saved.readings.get vertex).track.event

/-- The retained clock of an original isolated event lies in the unit interval. -/
public theorem event_bounds (saved : Samples source target shared) (vertex : Fin saved.ambient.proposal.count)
    {time : Rational} (event : saved.event vertex = some time) : 0 ≤ time ∧ time ≤ 1 :=
  ((saved.readings.get vertex).track.event_reads event).1

/-- The isolated event clocks in original ambient order, including repeats. -/
public def events (saved : Samples source target shared) : List Rational :=
  (List.ofFn fun vertex : Fin saved.ambient.proposal.count => vertex).filterMap saved.event

/-- Membership in the complete clock word reads a genuine isolated original vertex event. -/
public theorem mem_events (saved : Samples source target shared) (time : Rational) :
    time ∈ saved.events ↔ ∃ vertex, saved.event vertex = some time := by
  unfold events
  constructor
  · intro present
    obtain ⟨vertex, _, same⟩ := mem_filterMap.mp present
    exact ⟨vertex, same⟩
  · rintro ⟨vertex, same⟩
    exact mem_filterMap.mpr ⟨vertex, mem_ofFn.mpr ⟨vertex, rfl⟩, same⟩

/-- Read all original vertices at the same exact isolated time, retaining simultaneous events. -/
public def eventsAt (saved : Samples source target shared) (time : Rational) :
    List (Fin saved.ambient.proposal.count) :=
  (List.ofFn fun vertex : Fin saved.ambient.proposal.count => vertex).filter
    (fun vertex => decide (saved.event vertex = some time))

/-- The actual event group contains precisely the original vertices with this isolated clock. -/
public theorem mem_eventsAt (saved : Samples source target shared) (time : Rational)
    (vertex : Fin saved.ambient.proposal.count) :
    vertex ∈ saved.eventsAt time ↔ saved.event vertex = some time := by
  unfold eventsAt
  exact ⟨fun present => of_decide_eq_true (mem_filter.mp present).2,
    fun same => mem_filter.mpr ⟨mem_ofFn.mpr ⟨vertex, rfl⟩, decide_eq_true same⟩⟩

/-- An event member has exactly zero original interpolant blend at its actual common vertex. -/
public theorem zero_of_event (saved : Samples source target shared) (time : Rational)
    (vertex : Fin saved.ambient.proposal.count) (member : vertex ∈ saved.eventsAt time) :
    let reading := saved.readings.get vertex
    value reading.firstValue reading.lastValue time = 0 :=
  ((saved.readings.get vertex).track.event_reads ((saved.mem_eventsAt time vertex).mp member)).2

/-- In-range isolated event membership is equivalent to a nonconstant retained vertex reading that vanishes. -/
public theorem mem_eventsAt_iff (saved : Samples source target shared) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) (vertex : Fin saved.ambient.proposal.count) :
    let reading := saved.readings.get vertex
    vertex ∈ saved.eventsAt time ↔ reading.lastValue - reading.firstValue ≠ 0 ∧
      value reading.firstValue reading.lastValue time = 0 :=
  (saved.mem_eventsAt time vertex).trans ((saved.readings.get vertex).track.event_iff inside)

/-- Mark the actual corner slots of a common tetrahedron at the selected isolated time. -/
public def eventSlots (saved : Samples source target shared) (cell : Index shared.partition) (time : Rational) :
    List (Fin 4) :=
  (List.ofFn fun slot : Fin 4 => slot).filter
    (fun slot => decide (saved.event (saved.ambient.proposal.corner cell slot) = some time))

/-- A common cell event slot reads exactly the indexed original vertex in the same simultaneous group. -/
public theorem mem_eventSlots (saved : Samples source target shared) (cell : Index shared.partition)
    (time : Rational) (slot : Fin 4) :
    slot ∈ saved.eventSlots cell time ↔ saved.ambient.proposal.corner cell slot ∈ saved.eventsAt time := by
  unfold eventSlots
  refine Iff.trans ?_ (saved.mem_eventsAt time (saved.ambient.proposal.corner cell slot)).symm
  exact ⟨fun present => of_decide_eq_true (mem_filter.mp present).2,
    fun same => mem_filter.mpr ⟨mem_ofFn.mpr ⟨slot, rfl⟩, decide_eq_true same⟩⟩

/-- Order the distinct isolated times while retaining the original separate event groups. -/
public def clocks (saved : Samples source target shared) : AxisPartition 0 1 saved.events :=
  AxisPartition.build 0 1 (by decide +kernel) saved.events

/-- Read the blend of the two retained original samples at one common ambient vertex. -/
public def valueAt (saved : Samples source target shared) (time : Rational)
    (vertex : Fin saved.ambient.proposal.count) : Rational :=
  let reading := saved.readings.get vertex
  value reading.firstValue reading.lastValue time

/-- Read the sampled value as the blend of this same original vertex's two retained readings. -/
public theorem valueAt_eq (saved : Samples source target shared) (time : Rational)
    (vertex : Fin saved.ambient.proposal.count) :
    saved.valueAt time vertex =
      value (saved.readings.get vertex).firstValue (saved.readings.get vertex).lastValue time :=
  (rfl)

/-- Read the signed blend at an exact original indexed common ambient vertex. -/
public def signAt (saved : Samples source target shared) (time : Rational)
    (vertex : Fin saved.ambient.proposal.count) : Int :=
  sign (saved.valueAt time vertex)

/-- The stored original vertex sign is the sign of its exact blend at the given time. -/
public theorem signAt_eq (saved : Samples source target shared) (time : Rational)
    (vertex : Fin saved.ambient.proposal.count) :
    saved.signAt time vertex = sign (saved.valueAt time vertex) :=
  (rfl)

/-- Every original vertex in a simultaneous event group reverses signed values across that time. -/
public theorem signAt_flip (saved : Samples source target shared) (vertex : Fin saved.ambient.proposal.count)
    {early time late : Rational} (member : vertex ∈ saved.eventsAt time)
    (before : early < time) (after : time < late) :
    saved.signAt early vertex = -saved.signAt late vertex :=
  (saved.readings.get vertex).track.sign_flip ((saved.mem_eventsAt time vertex).mp member) before after

/-- The entire original vertex sign table is stable in each open interval between genuine events. -/
public theorem signAt_eq_on (saved : Samples source target shared)
    {interval : ClockCell}
    (member : interval ∈ saved.clocks.intervals) {early late : Rational} (ordered : early ≤ late)
    (begins : interval.lower < early) (ends : late < interval.upper) :
    ∀ vertex, saved.signAt early vertex = saved.signAt late vertex := by
  intro vertex
  have bounded := saved.clocks.interval_bounds member
  apply (saved.readings.get vertex).track.sign_eq ordered
    ⟨bounded.1.trans begins.le, (ordered.trans ends.le).trans bounded.2⟩
    ⟨(bounded.1.trans begins.le).trans ordered, ends.le.trans bounded.2⟩
  intro clock event
  have present := (saved.mem_events clock).mpr ⟨vertex, event⟩
  exact (saved.clocks.cut_outside member present).elim
    (fun before => .inl (before.trans_lt begins)) (fun after => .inr (ends.trans_le after))

/-- Original signs are constant between nonzero samples in the same closed clock cell.

An isolated event may lie at either cell boundary. A nonzero original
sample cannot equal that event clock, so the comparison also applies
at time zero and one when those endpoint samples are nonzero.
-/
public theorem signAt_eq_on_closed (saved : Samples source target shared)
    {interval : ClockCell} (member : interval ∈ saved.clocks.intervals) {early late : Rational}
    (ordered : early ≤ late) (begins : interval.lower ≤ early) (ends : late ≤ interval.upper)
    (earlyNonzero : ∀ vertex, saved.valueAt early vertex ≠ 0)
    (lateNonzero : ∀ vertex, saved.valueAt late vertex ≠ 0) :
    ∀ vertex, saved.signAt early vertex = saved.signAt late vertex := by
  intro vertex
  have bounded := saved.clocks.interval_bounds member
  let reading := saved.readings.get vertex
  apply reading.track.sign_eq ordered
    ⟨bounded.1.trans begins, (ordered.trans ends).trans bounded.2⟩
    ⟨(bounded.1.trans begins).trans ordered, ends.trans bounded.2⟩
  intro clock event
  have present := (saved.mem_events clock).mpr ⟨vertex, event⟩
  have zero : saved.valueAt clock vertex = 0 := (reading.track.event_reads event).2
  rcases saved.clocks.cut_outside member present with before | after
  · exact .inl (lt_of_le_of_ne (before.trans begins) (fun same => earlyNonzero vertex (same ▸ zero)))
  · exact .inr (lt_of_le_of_ne (ends.trans after) (fun same => lateNonzero vertex (same.symm ▸ zero)))

end Samples

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
