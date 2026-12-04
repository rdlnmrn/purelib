module

public import Purelib.Topology.Surface.Triangulation.Edge
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Fin.Check
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Pairwise
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checked original face-edge incidence

Two retained bounded lookup tables pair each original face-edge occurrence
with one original boundary or internal-cell slot. Checking both inverse laws
preserves every occurrence, including parallel endpoint pairs. The endpoint
check binds that correspondence to the original triangle and edge banks.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List

variable {vertexCount faceCount : Nat}

set_option genInjectivity false in
/-- Two retained bounded occurrence tables on one original triangulation, before their inverse and endpoint checks. -/
structure Gluing (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- The actual original slot assigned to each bounded face-edge occurrence. -/
  slots : VectorData (Fin (slotCount owner)) (faceCount * 3)
  /-- The actual original face-edge occurrence assigned to each bounded slot. -/
  corners : VectorData (Fin (faceCount * 3)) (slotCount owner)

constructive_injectivity Gluing

namespace Gluing

variable {owner : Stokes.Triangulation vertexCount faceCount}

/-- Materialize the supplied bounded occurrence maps once as the two retained lookup tables. -/
@[expose] def ofMaps (toSlot : Fin (faceCount * 3) → Fin (slotCount owner))
    (toCorner : Fin (slotCount owner) → Fin (faceCount * 3)) : Gluing owner :=
  ⟨vectorOfFn toSlot, vectorOfFn toCorner⟩

/-- The cached forward lookup keeps the original supplied occurrence map pointwise. -/
theorem ofMaps_slots (toSlot : Fin (faceCount * 3) → Fin (slotCount owner))
    (toCorner : Fin (slotCount owner) → Fin (faceCount * 3)) (index : Fin (faceCount * 3)) :
    (ofMaps toSlot toCorner).slots index = toSlot index := vectorOfFn_apply toSlot index

/-- The cached backward lookup keeps the original supplied slot map pointwise. -/
theorem ofMaps_corners (toSlot : Fin (faceCount * 3) → Fin (slotCount owner))
    (toCorner : Fin (slotCount owner) → Fin (faceCount * 3)) (index : Fin (slotCount owner)) :
    (ofMaps toSlot toCorner).corners index = toCorner index := vectorOfFn_apply toCorner index

/-- The two actual cached tables recover this original face-edge occurrence. -/
@[expose] def CornerInverse (gluing : Gluing owner) (index : Fin (faceCount * 3)) : Prop :=
  gluing.corners (gluing.slots index) = index

/-- The two actual cached tables recover this original edge-cell slot. -/
@[expose] def SlotInverse (gluing : Gluing owner) (index : Fin (slotCount owner)) : Prop :=
  gluing.slots (gluing.corners index) = index

/-- The retained correspondence preserves both actual oriented endpoints at this original occurrence. -/
@[expose] def CorrectEndpoints (gluing : Gluing owner) (index : Fin (faceCount * 3)) : Prop :=
  (Corner.ofCode owner index).edge.start = (Slot.ofCode owner (gluing.slots index)).edge.start ∧
    (Corner.ofCode owner index).edge.finish = (Slot.ofCode owner (gluing.slots index)).edge.finish

/-- Decide recovery of the original corner using the cached bounded tables. -/
instance cornerInverseDecidable (gluing : Gluing owner) (index : Fin (faceCount * 3)) :
    Decidable (gluing.CornerInverse index) := inferInstanceAs (Decidable (gluing.corners (gluing.slots index) = index))

/-- Decide recovery of the original slot using the same two cached bounded tables. -/
instance slotInverseDecidable (gluing : Gluing owner) (index : Fin (slotCount owner)) :
    Decidable (gluing.SlotInverse index) := inferInstanceAs (Decidable (gluing.slots (gluing.corners index) = index))

/-- Decide preservation of the two original oriented vertex endpoints. -/
instance correctEndpointsDecidable (gluing : Gluing owner) (index : Fin (faceCount * 3)) :
    Decidable (gluing.CorrectEndpoints index) := inferInstanceAs
  (Decidable ((Corner.ofCode owner index).edge.start = (Slot.ofCode owner (gluing.slots index)).edge.start ∧
    (Corner.ofCode owner index).edge.finish = (Slot.ofCode owner (gluing.slots index)).edge.finish))

/-- The original face at this bounded index has three distinct vertex labels. -/
@[expose] def DistinctFace (owner : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) : Prop :=
  (owner.faces face).first ≠ (owner.faces face).second ∧
    (owner.faces face).second ≠ (owner.faces face).third ∧ (owner.faces face).third ≠ (owner.faces face).first

/-- Decide distinctness of the three actual original face vertices. -/
instance distinctFaceDecidable (owner : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) :
    Decidable (DistinctFace owner face) := inferInstanceAs
  (Decidable ((owner.faces face).first ≠ (owner.faces face).second ∧
    (owner.faces face).second ≠ (owner.faces face).third ∧ (owner.faces face).third ≠ (owner.faces face).first))

end Gluing

set_option genInjectivity false in
/-- The two original occurrence tables are inverse and preserve oriented endpoints. -/
structure OccurrenceIncidence {owner : Stokes.Triangulation vertexCount faceCount} (gluing : Gluing owner) : Prop where
  /-- Every original face-edge position is recovered from its assigned slot. -/
  cornerInverse : ∀ index, gluing.CornerInverse index
  /-- Every original edge-cell slot is recovered from its assigned face-edge position. -/
  slotInverse : ∀ index, gluing.SlotInverse index
  /-- The correspondence preserves both actual original oriented endpoints. -/
  endpoints : ∀ index, gluing.CorrectEndpoints index

namespace OccurrenceIncidence

variable {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}

/-- Regard the same retained lookup tables as the original constructive finite-bijection owner. -/
@[expose] def bijection (checked : OccurrenceIncidence gluing) : Bijection (faceCount * 3) (slotCount owner) :=
  { forward := gluing.slots
    backward := gluing.corners
    backward_forward := checked.cornerInverse
    forward_backward := checked.slotInverse }

/-- The actual paired occurrence reads the same original oriented edge in both retained banks. -/
theorem edge_eq (checked : OccurrenceIncidence gluing) (index : Fin (faceCount * 3)) :
    (Corner.ofCode owner index).edge = (Slot.ofCode owner (gluing.slots index)).edge :=
  EdgeCancellation.edge_eq_of_endpoints (checked.endpoints index).1 (checked.endpoints index).2

/-- Map an original corner occurrence to its exact retained original edge-cell slot. -/
@[expose] def slot (_checked : OccurrenceIncidence gluing) (corner : Corner owner) : Slot owner :=
  Slot.ofCode owner (gluing.slots corner.code)

/-- Map an original edge-cell slot back to its exact retained original corner occurrence. -/
@[expose] def corner (_checked : OccurrenceIncidence gluing) (slot : Slot owner) : Corner owner :=
  Corner.ofCode owner (gluing.corners slot.code)

/-- The original corner is recovered from its matched slot without identifying equal endpoint occurrences. -/
theorem corner_slot (checked : OccurrenceIncidence gluing) (original : Corner owner) :
    checked.corner (checked.slot original) = original := by
  unfold corner slot
  rewrite [Slot.code_ofCode, checked.cornerInverse, Corner.ofCode_code]
  rfl

/-- The original slot is recovered from its matched corner, retaining the original cell and orientation. -/
theorem slot_corner (checked : OccurrenceIncidence gluing) (original : Slot owner) :
    checked.slot (checked.corner original) = original := by
  unfold corner slot
  rewrite [Corner.code_ofCode, checked.slotInverse, Slot.ofCode_code]
  rfl

/-- The projected edge of the matched slot equals the actual outgoing edge of the original corner. -/
theorem slot_edge (checked : OccurrenceIncidence gluing) (original : Corner owner) :
    (checked.slot original).edge = original.edge := by
  have preserved := checked.edge_eq original.code
  rewrite [Corner.ofCode_code] at preserved
  exact preserved.symm

/-- The inverse-matched corner retains the same actual oriented edge as its original supplied slot. -/
theorem corner_edge (checked : OccurrenceIncidence gluing) (original : Slot owner) :
    (checked.corner original).edge = original.edge := by
  have actual := checked.slot_edge (checked.corner original)
  rewrite [slot_corner] at actual
  exact actual.symm

/-- Read the same actual boundary index when no original face occurrence can reverse this corner's edge. -/
def boundaryOfNoOpposite (checked : OccurrenceIncidence gluing) (corner : Corner owner)
    (noOpposite : ∀ other : Corner owner, other.edge ≠ corner.edge.reverse) :
    {index : Fin owner.boundary.length // checked.slot corner = .boundary index} :=
  match same : checked.slot corner with
  | .boundary index => ⟨index, rfl⟩
  | .interior index reversed =>
      have edge := (congrArg (fun selected : Slot owner => selected.edge) same.symm).trans (checked.slot_edge corner)
      have opposite := (checked.corner_edge (.interior index (!reversed))).trans
        ((Slot.opposite_edge index reversed).trans (congrArg (fun selected => selected.reverse) edge))
      False.elim (noOpposite (checked.corner (.interior index (!reversed))) opposite)

/-- The original face-edge bank and original cell-slot bank have equal finite sizes by their checked bijection. -/
theorem occurrence_count (checked : OccurrenceIncidence gluing) : faceCount * 3 = slotCount owner := by
  have forward := Purelib.Data.Fin.Cardinality.fin_card_le_of_injective_direct checked.bijection.forward
    checked.bijection.forward_injective
  have backward := Purelib.Data.Fin.Cardinality.fin_card_le_of_injective_direct checked.bijection.backward (by
    intro first second same
    have recovered := congrArg checked.bijection.forward same
    rewrite [checked.bijection.forward_backward, checked.bijection.forward_backward] at recovered
    exact recovered)
  exact Nat.le_antisymm forward backward

/-- The actual original three face edges count once for each boundary slot and twice for each internal cell. -/
theorem cell_count (checked : OccurrenceIncidence gluing) :
    3 * faceCount = owner.boundary.length + 2 * owner.internalEdges.length := by
  have count := checked.occurrence_count
  unfold slotCount at count
  omega0

end OccurrenceIncidence

set_option genInjectivity false in
/-- The original cached occurrence tables are mutual inverses and preserve the distinct original face endpoints. -/
structure Incidence {owner : Stokes.Triangulation vertexCount faceCount} (gluing : Gluing owner) : Prop
    extends OccurrenceIncidence gluing where
  /-- Every original face has three pairwise distinct vertex labels. -/
  distinctFaces : Corner.DistinctFaces owner

namespace Incidence

variable {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}

/-- Construct the incidence refinement from exact pointwise checks on the same original face and occurrence tables. -/
theorem ofConditions (distinctFaces : Corner.DistinctFaces owner)
    (cornerInverse : ∀ index, gluing.CornerInverse index) (slotInverse : ∀ index, gluing.SlotInverse index)
    (endpoints : ∀ index, gluing.CorrectEndpoints index) : Incidence gluing :=
  ⟨⟨cornerInverse, slotInverse, endpoints⟩, distinctFaces⟩

/-- Regard the same retained lookup tables as the original constructive finite-bijection owner. -/
abbrev bijection (checked : Incidence gluing) : Bijection (faceCount * 3) (slotCount owner) :=
  checked.toOccurrenceIncidence.bijection

/-- The actual paired occurrence reads the same original oriented edge in both retained banks. -/
theorem edge_eq (checked : Incidence gluing) (index : Fin (faceCount * 3)) :
    (Corner.ofCode owner index).edge = (Slot.ofCode owner (gluing.slots index)).edge :=
  checked.toOccurrenceIncidence.edge_eq index

/-- Map an original corner occurrence to its exact retained original edge-cell slot. -/
abbrev slot (checked : Incidence gluing) (corner : Corner owner) : Slot owner :=
  checked.toOccurrenceIncidence.slot corner

/-- Map an original edge-cell slot back to its exact retained original corner occurrence. -/
abbrev corner (checked : Incidence gluing) (slot : Slot owner) : Corner owner :=
  checked.toOccurrenceIncidence.corner slot

/-- The original corner is recovered from its matched slot without identifying equal endpoint occurrences. -/
theorem corner_slot (checked : Incidence gluing) (original : Corner owner) :
    checked.corner (checked.slot original) = original :=
  checked.toOccurrenceIncidence.corner_slot original

/-- The original slot is recovered from its matched corner, retaining the original cell and orientation. -/
theorem slot_corner (checked : Incidence gluing) (original : Slot owner) :
    checked.slot (checked.corner original) = original :=
  checked.toOccurrenceIncidence.slot_corner original

/-- The projected edge of the matched slot equals the actual outgoing edge of the original corner. -/
theorem slot_edge (checked : Incidence gluing) (original : Corner owner) :
    (checked.slot original).edge = original.edge :=
  checked.toOccurrenceIncidence.slot_edge original

/-- The inverse-matched corner retains the same actual oriented edge as its original supplied slot. -/
theorem corner_edge (checked : Incidence gluing) (original : Slot owner) :
    (checked.corner original).edge = original.edge :=
  checked.toOccurrenceIncidence.corner_edge original

/-- Read the same actual boundary index when no original face occurrence can reverse this corner's edge. -/
def boundaryOfNoOpposite (checked : Incidence gluing) (corner : Corner owner)
    (noOpposite : ∀ other : Corner owner, other.edge ≠ corner.edge.reverse) :
    {index : Fin owner.boundary.length // checked.slot corner = .boundary index} :=
  checked.toOccurrenceIncidence.boundaryOfNoOpposite corner noOpposite

/-- Recover the same original internal cell and both orientations from genuine opposite corner occurrences.

The actual boundary has no reversed pair, and the supplied geometric
edge-injectivity law identifies equal directed occurrences. These facts
rule out a boundary slot; its same retained internal index and orientation
are returned with exact readbacks for both original corners.
-/
def internalOfOpposite (checked : Incidence gluing)
    (reduced : owner.boundary.Pairwise (fun first second => first ≠ second.reverse))
    (unique : ∀ first second : Corner owner, first.edge = second.edge → first = second)
    (first second : Corner owner) (opposite : first.edge = second.edge.reverse) :
    {entry : Fin owner.internalEdges.length × Bool //
      checked.slot first = .interior entry.1 entry.2 ∧ checked.slot second = .interior entry.1 (!entry.2)} :=
  match selected : checked.slot first with
  | .interior index reversed =>
      have firstEdge := (congrArg (fun slot : Slot owner => slot.edge) selected.symm).trans
        (checked.slot_edge first)
      have pairedEdge := (checked.corner_edge (.interior index (!reversed))).trans
        ((Slot.opposite_edge index reversed).trans
          ((congrArg (fun edge => edge.reverse) firstEdge).trans
            ((congrArg (fun edge => edge.reverse) opposite).trans (Stokes.OrientedEdge.reverse_reverse second.edge))))
      have sameCorner := unique (checked.corner (.interior index (!reversed))) second pairedEdge
      have secondSlot := (checked.slot_corner (.interior index (!reversed))).symm.trans
        (congrArg checked.slot sameCorner)
      ⟨(index, reversed), rfl, secondSlot.symm⟩
  | .boundary index =>
      have firstEdge := (congrArg (fun slot : Slot owner => slot.edge) selected.symm).trans
        (checked.slot_edge first)
      have impossible : False := by
        cases secondSelected : checked.slot second with
        | boundary other =>
            have secondEdge := (congrArg (fun slot : Slot owner => slot.edge) secondSelected.symm).trans
              (checked.slot_edge second)
            have oppositeBoundary := firstEdge.trans
              (opposite.trans (congrArg (fun edge => edge.reverse) secondEdge.symm))
            have different : index ≠ other := by
              intro equal
              have sameSlots := selected.trans ((congrArg (fun position => Slot.boundary position) equal).trans
                secondSelected.symm)
              have sameCorners := (checked.corner_slot first).symm.trans
                ((congrArg checked.corner sameSlots).trans (checked.corner_slot second))
              have reverseSelf := opposite.trans
                (congrArg (fun corner : Corner owner => corner.edge.reverse) sameCorners.symm)
              exact Corner.edge_nonloop checked.distinctFaces first
                (congrArg Stokes.OrientedEdge.start reverseSelf)
            by_cases ordered : index.val < other.val
            · exact (Pairwise.pairwise_get_of_val_lt reduced index other ordered) oppositeBoundary
            · have unequal : index.val ≠ other.val := fun same => different (Fin.ext same)
              have reverseOrdered : other.val < index.val := by omega0
              exact (Pairwise.pairwise_get_of_val_lt reduced other index reverseOrdered)
                ((congrArg (fun edge => edge.reverse) oppositeBoundary).trans
                  (Stokes.OrientedEdge.reverse_reverse _)).symm
        | interior other reversed =>
            have secondEdge := (congrArg (fun slot : Slot owner => slot.edge) secondSelected.symm).trans
              (checked.slot_edge second)
            have pairedEdge := (checked.corner_edge (.interior other (!reversed))).trans
              ((Slot.opposite_edge other reversed).trans
                ((congrArg (fun edge => edge.reverse) secondEdge).trans opposite.symm))
            have sameCorners := unique (checked.corner (.interior other (!reversed))) first pairedEdge
            have sameSlots := congrArg checked.slot sameCorners
            rewrite [checked.slot_corner, selected] at sameSlots
            cases sameSlots
      False.elim impossible

/-- The original face-edge bank and original cell-slot bank have equal finite sizes by their checked bijection. -/
theorem occurrence_count (checked : Incidence gluing) : faceCount * 3 = slotCount owner :=
  checked.toOccurrenceIncidence.occurrence_count

/-- The actual original three face edges count once for each boundary slot and twice for each internal cell. -/
theorem cell_count (checked : Incidence gluing) :
    3 * faceCount = owner.boundary.length + 2 * owner.internalEdges.length :=
  checked.toOccurrenceIncidence.cell_count

end Incidence

set_option genInjectivity false in
/-- Preparation of the original cached gluing retains success or a bounded witness of its exact failed condition. -/
inductive Preparation {owner : Stokes.Triangulation vertexCount faceCount} (gluing : Gluing owner) where
  /-- Every original occurrence is paired correctly and every original face has distinct corners. -/
  | incidence (checked : Incidence gluing)
  /-- The supplied original face violates pairwise distinctness of its vertices. -/
  | repeatedFace (face : Fin faceCount) (violation : ¬ Gluing.DistinctFace owner face)
  /-- The original cached tables fail recovery at this bounded face-edge occurrence. -/
  | cornerInverse (index : Fin (faceCount * 3)) (violation : ¬ gluing.CornerInverse index)
  /-- The original cached tables fail recovery at this bounded edge-cell slot. -/
  | slotInverse (index : Fin (slotCount owner)) (violation : ¬ gluing.SlotInverse index)
  /-- The supplied original correspondence fails its actual oriented endpoint condition here. -/
  | endpoints (index : Fin (faceCount * 3)) (violation : ¬ gluing.CorrectEndpoints index)

constructive_injectivity Preparation

namespace Preparation

/-- The retained incidence outcome identifies a violated original input condition. -/
@[expose] def Rejected {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner} :
    Preparation gluing → Prop
  | .incidence _ => False
  | _ => True

end Preparation

/-- Check distinct faces, both cached inverse maps and all actual original endpoints without recomputing the tables. -/
@[expose] def prepare {owner : Stokes.Triangulation vertexCount faceCount} (gluing : Gluing owner) :
    Preparation gluing :=
  match Purelib.Data.Fin.Check.check (Gluing.DistinctFace owner) with
  | .invalid face violation => .repeatedFace face violation
  | .valid distinct =>
      match Purelib.Data.Fin.Check.check gluing.CornerInverse with
      | .invalid index violation => .cornerInverse index violation
      | .valid cornerInverse =>
          match Purelib.Data.Fin.Check.check gluing.SlotInverse with
          | .invalid index violation => .slotInverse index violation
          | .valid slotInverse =>
              match Purelib.Data.Fin.Check.check gluing.CorrectEndpoints with
              | .invalid index violation => .endpoints index violation
              | .valid endpoints => .incidence (Incidence.ofConditions distinct cornerInverse slotInverse endpoints)

/-- Certified original incidence determines the same successful original preparation result.

Every rejected branch contradicts the corresponding retained pointwise
condition. The original cached tables are reused by the executable checker.
-/
theorem prepare_of_incidence {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
    (checked : Incidence gluing) : prepare gluing = .incidence checked := by
  unfold prepare
  split
  · rename_i face violation checking
    exact False.elim (violation (checked.distinctFaces face))
  · split
    · rename_i index violation checking
      exact False.elim (violation (checked.cornerInverse index))
    · split
      · rename_i index violation checking
        exact False.elim (violation (checked.slotInverse index))
      · split
        · rename_i index violation checking
          exact False.elim (violation (checked.endpoints index))
        · rfl

end Purelib.Topology.Surface.Triangulation
