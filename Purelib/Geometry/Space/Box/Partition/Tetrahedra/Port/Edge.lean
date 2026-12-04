module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Assembly
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Exact reciprocal ownership of ports on multiply incident original edges -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin.Check (Unique Reciprocal)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Tetrahedron.CommonFace (PortAttempt PortMatch)

variable {box : Box} {partition : Partition box}
  {faces : CheckedFaces partition} {ports : List (PortOccurrence partition)}

namespace PortOccurrence

set_option genInjectivity false in
/-- The two actual active vertices of an original port on a sign-changing edge. -/
public structure EdgeSupport (original : PortOccurrence partition) (labels : Index partition → Fin 4 → Bool) where
  /-- The original vertex on the negative side. -/
  negative : Fin 4
  /-- The original vertex on the positive side. -/
  positive : Fin 4
  /-- The first original vertex has retained negative label and positive barycentric weight. -/
  negative_active : 0 < original.port.point.weight negative ∧ labels original.cell negative = false
  /-- The second original vertex has retained positive label and positive barycentric weight. -/
  positive_active : 0 < original.port.point.weight positive ∧ labels original.cell positive = true
  /-- Every original vertex outside that actual edge has zero barycentric weight. -/
  outside : ∀ slot, slot ≠ negative → slot ≠ positive → original.port.point.weight slot = 0

namespace EdgeSupport

variable {original : PortOccurrence partition} {labels : Index partition → Fin 4 → Bool}

/-- An active negative slot is the exact retained first endpoint of the edge. -/
public theorem negative_eq (support : EdgeSupport original labels) (slot : Fin 4)
    (active : 0 < original.port.point.weight slot) (label : labels original.cell slot = false) :
    slot = support.negative := by
  by_cases same : slot = support.negative
  · exact same
  · by_cases other : slot = support.positive
    · exact (Bool.false_ne_true (label.symm.trans
        ((congrArg (labels original.cell) other).trans support.positive_active.2))).elim
    · exact (active.ne' (support.outside slot same other)).elim

/-- An active positive slot is the exact retained last endpoint of the edge. -/
public theorem positive_eq (support : EdgeSupport original labels) (slot : Fin 4)
    (active : 0 < original.port.point.weight slot) (label : labels original.cell slot = true) :
    slot = support.positive := by
  by_cases same : slot = support.positive
  · exact same
  · by_cases other : slot = support.negative
    · exact (Bool.false_ne_true (support.negative_active.2.symm.trans
        ((congrArg (labels original.cell) other).symm.trans label))).elim
    · exact (active.ne' (support.outside slot other same)).elim

end EdgeSupport

/-- Find the two exact supporting slots, with the original weights exhausted by their support. -/
public def edgeSupport (original : PortOccurrence partition) (labels : Index partition → Fin 4 → Bool) :
    Option (EdgeSupport original labels) := by
  let active (side : Bool) (slot : Fin 4) : Prop :=
    0 < original.port.point.weight slot ∧ labels original.cell slot = side
  letI (side : Bool) : DecidablePred (active side) := fun slot => by unfold active; infer_instance
  match Unique.inspect (active false), Unique.inspect (active true) with
  | .one negative first onlyNegative, .one positive last onlyPositive =>
    refine some ⟨negative, positive, first, last, fun slot offNegative offPositive => ?_⟩
    apply Basic.le_antisymm _ _ _ (original.port.point.nonnegative slot)
    apply Arithmetic.le_of_not_gt_direct
    intro weight
    cases side : labels original.cell slot
    · exact offNegative (onlyNegative slot ⟨weight, side⟩)
    · exact offPositive (onlyPositive slot ⟨weight, side⟩)
  | _, _ => exact none

end PortOccurrence

namespace PortRouting

/-- Read whether the original triangular-interface inspection retained distinct competing neighbors. -/
public def hasCompetingFaces (routing : PortRouting faces ports) (index : Fin ports.length) : Bool :=
  match routing.claims.get index with
  | .many .. => true
  | .absent _ | .one .. => false

/-- An edge occurrence has competing facet owners and two exact original supporting vertices. -/
@[expose] public def EdgeOffered (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (index : Fin ports.length) (exit : Bool) : Prop :=
  routing.hasCompetingFaces index = true ∧ (ports.get index).port.exit = exit ∧
    ((ports.get index).edgeSupport labels).isSome = true

/-- Decide whether an original occurrence can enter the selected directed edge search. -/
public instance (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (index : Fin ports.length) (exit : Bool) : Decidable (routing.EdgeOffered labels index exit) := by
  change Decidable (routing.hasCompetingFaces index = true ∧ (ports.get index).port.exit = exit ∧
    ((ports.get index).edgeSupport labels).isSome = true)
  infer_instance

/-- Read the exact two original supporting vertices responsible for the eligibility of this port. -/
public def EdgeOffered.support {routing : PortRouting faces ports} {labels : Index partition → Fin 4 → Bool}
    {index : Fin ports.length} {exit : Bool} (offered : routing.EdgeOffered labels index exit) :
    PortOccurrence.EdgeSupport (ports.get index) labels :=
  ((ports.get index).edgeSupport labels).get offered.2.2

/-- Both directions consume the same exact outgoing-to-incoming common-face attempt. -/
public def edgeAttempt (faces : CheckedFaces partition) (ports : List (PortOccurrence partition))
    (labels : Index partition → Fin 4 → Bool) (outgoing incoming : Fin ports.length) :
    PortAttempt (faces (ports.get outgoing).cell (ports.get incoming).cell)
      (ports.get outgoing).port (ports.get incoming).port
      (labels (ports.get outgoing).cell) (labels (ports.get incoming).cell) :=
  let first := ports.get outgoing
  let last := ports.get incoming
  PortAttempt.inspect (faces first.cell last.cell) first.port last.port (labels first.cell) (labels last.cell)

/-- A candidate joins actual opposite edge occurrences in different original cells with exact shared support.

The same checked face can contain just the two active edge vertices.
The candidate retains its own original tetrahedron and port indices.
-/
public abbrev EdgeFeasible (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (outgoing incoming : Fin ports.length) : Prop :=
  routing.EdgeOffered labels outgoing true ∧ routing.EdgeOffered labels incoming false ∧
    (ports.get outgoing).cell ≠ (ports.get incoming).cell ∧
    (edgeAttempt faces ports labels outgoing incoming).Accepted

/-- The finite test reads the geometry only for supported opposite occurrences in different original cells. -/
public instance (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (outgoing incoming : Fin ports.length) : Decidable (routing.EdgeFeasible labels outgoing incoming) :=
  if out : routing.EdgeOffered labels outgoing true then
    if entering : routing.EdgeOffered labels incoming false then
      if different : (ports.get outgoing).cell ≠ (ports.get incoming).cell then
        if verified : (edgeAttempt faces ports labels outgoing incoming).Accepted then
          isTrue ⟨out, entering, different, verified⟩
        else isFalse (fun prepared => verified prepared.2.2.2)
      else isFalse (fun prepared => different prepared.2.2.1)
    else isFalse (fun prepared => entering prepared.2.1)
  else isFalse (fun prepared => out prepared.1)

/-- A feasible pair carries the exact original common-face weight and sign correspondence. -/
public theorem edgeMatch {routing : PortRouting faces ports} {labels : Index partition → Fin 4 → Bool}
    {outgoing incoming : Fin ports.length} (selected : routing.EdgeFeasible labels outgoing incoming) :
    PortMatch (faces (ports.get outgoing).cell (ports.get incoming).cell)
      (ports.get outgoing).port.point (ports.get incoming).port.point
      (labels (ports.get outgoing).cell) (labels (ports.get incoming).cell) :=
  ((edgeAttempt faces ports labels outgoing incoming).evidence selected.2.2.2).2

/-- A feasible pair identifies both signed edge slots through the checked original vertex bijection. -/
public theorem edgeMatch_slots {routing : PortRouting faces ports} {labels : Index partition → Fin 4 → Bool}
    {outgoing incoming : Fin ports.length} (selected : routing.EdgeFeasible labels outgoing incoming) :
    let face := faces (ports.get outgoing).cell (ports.get incoming).cell
    let first := selected.1.support
    let last := selected.2.1.support
    face.order.forward first.negative = last.negative ∧ face.order.forward first.positive = last.positive := by
  dsimp only
  let support := selected.1.support
  let target := selected.2.1.support
  let matched := edgeMatch selected
  refine ⟨target.negative_eq _ ?_ ?_, target.positive_eq _ ?_ ?_⟩
  · exact support.negative_active.1.trans_eq (matched.weights support.negative)
  · exact (matched.labels support.negative support.negative_active.1.ne').symm.trans support.negative_active.2
  · exact support.positive_active.1.trans_eq (matched.weights support.positive)
  · exact (matched.labels support.positive support.positive_active.1.ne').symm.trans support.positive_active.2

/-- Inspect the actual opposite original arcs for an outgoing edge port.

A different shape remains in its original facet ownership report. An
ambiguous return retains the two actual original candidates in the
same finite occurrence list.
-/
public def edgeOutgoing (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (index : Fin ports.length) :
    Except (PLift (¬ routing.EdgeOffered labels index true)) (Reciprocal (routing.EdgeFeasible labels) index) :=
  if offered : routing.EdgeOffered labels index true then
    .ok (Reciprocal.resolve index (Unique.inspect (routing.EdgeFeasible labels index)) fun other =>
      Unique.inspect (fun source => routing.EdgeFeasible labels source other))
  else .error ⟨offered⟩

/-- Inspect the incoming occurrence by transposing the same feasible relation on the original indices. -/
public def edgeIncoming (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (index : Fin ports.length) :
    Except (PLift (¬ routing.EdgeOffered labels index false))
      (Reciprocal (fun target source => routing.EdgeFeasible labels source target) index) :=
  if offered : routing.EdgeOffered labels index false then
    .ok (Reciprocal.resolve index (Unique.inspect (fun source => routing.EdgeFeasible labels source index))
      (fun source => Unique.inspect (routing.EdgeFeasible labels source)))
  else .error ⟨offered⟩

end PortRouting

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
