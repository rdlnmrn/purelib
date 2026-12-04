module

public import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Polygon.Stokes

/-! # Checked original occurrence incidence

The original gluing tables can be checked independently of whether a face
has repeated vertex labels. Slots still retain their original cell positions.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

namespace OccurrenceIncidence

variable {gluing : Gluing owner}

/-- Forget only the distinct-face condition of the existing simplicial incidence. -/
theorem ofIncidence (checked : Incidence gluing) : OccurrenceIncidence gluing :=
  checked.toOccurrenceIncidence

/-- A checked incidence retains an original occurrence incidence on the same gluing. -/
class Source (gluing : outParam (Gluing owner)) (certificate : Prop) where
  /-- Read the original occurrence incidence from the supplied certificate. -/
  occurrence : certificate → OccurrenceIncidence gluing

/-- An occurrence incidence already is its own original certificate. -/
instance : Source gluing (OccurrenceIncidence gluing) := ⟨id⟩

/-- A simplicial incidence supplies its original occurrence certificate. -/
instance : Source gluing (Incidence gluing) := ⟨ofIncidence⟩

/-- Crossing uses the opposite slot of the same original internal cell. -/
@[expose] def mate (checked : OccurrenceIncidence gluing) (original : Corner owner) : Option (Corner owner) :=
  match (checked.slot original).opposite with
  | none => none
  | some opposite => some (checked.corner opposite)

/-- An original boundary slot explains the absence of an opposite incident face occurrence. -/
theorem mate_of_boundary (checked : OccurrenceIncidence gluing) (original : Corner owner)
    (index : Fin owner.boundary.length) (boundary : checked.slot original = .boundary index) :
    checked.mate original = none := by
  unfold mate
  rewrite [boundary]
  rfl

/-- An original internal slot crosses to the opposite occurrence of that same retained cell. -/
theorem mate_of_internal (checked : OccurrenceIncidence gluing) (original : Corner owner)
    (index : Fin owner.internalEdges.length) (reversed : Bool)
    (internal : checked.slot original = .interior index reversed) :
    checked.mate original = some (checked.corner (.interior index (!reversed))) := by
  unfold mate
  rewrite [internal]
  rfl

/-- The corner of an original internal slot is paired with the corner of its retained opposite slot. -/
theorem mate_internal_corner (checked : OccurrenceIncidence gluing) (index : Fin owner.internalEdges.length)
    (reversed : Bool) :
    checked.mate (checked.corner (.interior index reversed)) = some (checked.corner (.interior index (!reversed))) :=
  checked.mate_of_internal _ index reversed (checked.slot_corner (.interior index reversed))

/-- Crossing an internal cell reverses the actual original oriented edge. -/
theorem mate_edge (checked : OccurrenceIncidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : paired.edge = original.edge.reverse := by
  cases slotEq : checked.slot original with
  | boundary index =>
      have absent := checked.mate_of_boundary original index slotEq
      rewrite [absent] at matched
      cases matched
  | interior index reversed =>
      have matchedEq := checked.mate_of_internal original index reversed slotEq
      have pairedEq := Option.some.inj (matchedEq.symm.trans matched)
      have first := checked.slot_edge original
      have last := checked.slot_edge (checked.corner (.interior index (!reversed)))
      rewrite [checked.slot_corner] at last
      rewrite [slotEq] at first
      calc
        paired.edge = (checked.corner (.interior index (!reversed))).edge := congrArg Corner.edge pairedEq.symm
        _ = (Slot.interior index (!reversed) : Slot owner).edge := last.symm
        _ = (Slot.interior index reversed : Slot owner).edge.reverse := Slot.opposite_edge index reversed
        _ = original.edge.reverse := congrArg Stokes.OrientedEdge.reverse first

/-- The internal-cell mate returns the original corner when crossed back through the same cell. -/
theorem mate_twice (checked : OccurrenceIncidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : checked.mate paired = some original := by
  cases slotEq : checked.slot original with
  | boundary index =>
      have absent := checked.mate_of_boundary original index slotEq
      rewrite [absent] at matched
      cases matched
  | interior index reversed =>
      have matchedEq := checked.mate_of_internal original index reversed slotEq
      have pairedEq := Option.some.inj (matchedEq.symm.trans matched)
      have recovered := checked.corner_slot original
      rewrite [slotEq] at recovered
      rewrite [← pairedEq, checked.mate_internal_corner, Slot.opposite_twice, recovered]
      rfl

/-- The next vertex of the opposite oriented occurrence is the original corner's retained vertex. -/
theorem mate_next_vertex (checked : OccurrenceIncidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : paired.next.vertex = original.vertex :=
  congrArg Stokes.OrientedEdge.finish (checked.mate_edge original paired matched)

/-- Advance from the actual mate to the next original face corner. -/
@[expose] def successor (checked : OccurrenceIncidence gluing) (original : Corner owner) : Option (Corner owner) :=
  (checked.mate original).map Corner.next

/-- Cross the incoming edge of the original corner. -/
@[expose] def predecessor (checked : OccurrenceIncidence gluing) (original : Corner owner) : Option (Corner owner) :=
  checked.mate original.previous

/-- Every actual successor link step keeps the same original retained surface vertex. -/
theorem successor_vertex (checked : OccurrenceIncidence gluing) (original next : Corner owner)
    (stepped : checked.successor original = some next) : next.vertex = original.vertex := by
  cases matched : checked.mate original with
  | none =>
      change (checked.mate original).map Corner.next = some next at stepped
      rewrite [matched] at stepped
      cases stepped
  | some paired =>
      change (checked.mate original).map Corner.next = some next at stepped
      rewrite [matched] at stepped
      have same := Option.some.inj stepped
      exact (congrArg Corner.vertex same.symm).trans (checked.mate_next_vertex original paired matched)

/-- Every actual predecessor link step keeps the same original retained surface vertex. -/
theorem predecessor_vertex (checked : OccurrenceIncidence gluing) (original previous : Corner owner)
    (stepped : checked.predecessor original = some previous) : previous.vertex = original.vertex := by
  have reversed := checked.mate_edge original.previous previous stepped
  have endpoints := congrArg Stokes.OrientedEdge.start reversed
  change previous.vertex = original.previous.next.vertex at endpoints
  rewrite [Corner.next_previous] at endpoints
  exact endpoints

/-- A successor step is reversed by the actual incoming-edge predecessor step. -/
theorem predecessor_successor (checked : OccurrenceIncidence gluing) (original next : Corner owner)
    (stepped : checked.successor original = some next) : checked.predecessor next = some original := by
  cases matched : checked.mate original with
  | none =>
      change (checked.mate original).map Corner.next = some next at stepped
      rewrite [matched] at stepped
      cases stepped
  | some paired =>
      change (checked.mate original).map Corner.next = some next at stepped
      rewrite [matched] at stepped
      have same := Option.some.inj stepped
      rewrite [← same]
      change checked.mate paired.next.previous = some original
      rewrite [Corner.previous_next]
      exact checked.mate_twice original paired matched

/-- A predecessor step is reversed by the actual outgoing-edge successor step. -/
theorem successor_predecessor (checked : OccurrenceIncidence gluing) (original previous : Corner owner)
    (stepped : checked.predecessor original = some previous) : checked.successor previous = some original := by
  have recovered := checked.mate_twice original.previous previous stepped
  unfold successor
  rewrite [recovered]
  change some original.previous.next = some original
  rewrite [Corner.next_previous]
  rfl

end OccurrenceIncidence

set_option genInjectivity false in
/-- Checking retains either the occurrence incidence or the precise failed original table condition. -/
inductive OccurrencePreparation (gluing : Gluing owner) where
  /-- The original tables satisfy both inverse laws and their endpoint check. -/
  | incidence (checked : OccurrenceIncidence gluing)
  /-- This original corner is not recovered. -/
  | cornerInverse (index : Fin (faceCount * 3)) (violation : ¬ gluing.CornerInverse index)
  /-- This original slot is not recovered. -/
  | slotInverse (index : Fin (slotCount owner)) (violation : ¬ gluing.SlotInverse index)
  /-- This original pair has mismatched endpoints. -/
  | endpoints (index : Fin (faceCount * 3)) (violation : ¬ gluing.CorrectEndpoints index)

namespace OccurrencePreparation

/-- The occurrence check succeeded on the original tables. -/
@[expose] def Accepted {gluing : Gluing owner} : OccurrencePreparation gluing → Prop
  | .incidence _ => True
  | _ => False

/-- Recover the original-table certificate from a successful check. -/
theorem value {gluing : Gluing owner} (result : OccurrencePreparation gluing)
    (accepted : result.Accepted) : OccurrenceIncidence gluing := by
  cases result with
  | incidence checked => exact checked
  | cornerInverse => exact False.elim accepted
  | slotInverse => exact False.elim accepted
  | endpoints => exact False.elim accepted

end OccurrencePreparation

/-- Check both original cached maps and all original oriented endpoints. -/
@[expose] def prepareOccurrence (gluing : Gluing owner) : OccurrencePreparation gluing :=
  match Purelib.Data.Fin.Check.check gluing.CornerInverse with
  | .invalid index violation => .cornerInverse index violation
  | .valid cornerInverse =>
      match Purelib.Data.Fin.Check.check gluing.SlotInverse with
      | .invalid index violation => .slotInverse index violation
      | .valid slotInverse =>
          match Purelib.Data.Fin.Check.check gluing.CorrectEndpoints with
          | .invalid index violation => .endpoints index violation
          | .valid endpoints => .incidence ⟨cornerInverse, slotInverse, endpoints⟩

end Purelib.Topology.Surface.Triangulation
