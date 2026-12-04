module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Edge.Sector
import Purelib.Data.List.Sort.Basic
public import Purelib.Data.List.Membership

/-! # A checked cyclic order of the actual tetrahedral sectors around an original edge -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence.EdgeSupport

open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Edge (Transverse)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {box : Box} {partition : Partition box} {original : PortOccurrence partition}
  {labels : Index partition → Fin 4 → Bool}

set_option genInjectivity false in
/-- Every original tetrahedron retains its exact disposition around the signed edge. -/
public structure Star (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (chart : Transverse support.edge) where
  /-- The complete original-cell bank, including off-edge and flat attempts. -/
  checks : DependentVector (fun cell : Index partition => SectorCheck support faces chart cell)
  /-- Each stored result was computed for that exact original cell. -/
  checks_eq : ∀ cell, checks.get cell = support.inspectSector faces chart cell

namespace Star

variable {support : EdgeSupport original labels} {faces : CheckedFaces partition}
  {chart : Transverse support.edge}

/-- Inspect the original packed tetrahedra once and retain their exact dispositions. -/
public def build (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (chart : Transverse support.edge) : Star support faces chart :=
  ⟨DependentVector.ofFn (support.inspectSector faces chart), DependentVector.ofFn_get _⟩

/-- A sector occurrence is indexed by the original cell and the exact result in the retained star. -/
public abbrev Entry (star : Star support faces chart) :=
  Σ cell : Index partition, { saved : Sector support faces chart cell // star.checks.get cell = .sector saved }

/-- Propose ordering the exact retained sectors by their rational entry rays. -/
public def order (star : Star support faces chart) : List star.Entry :=
  let accepted := (List.ofFn fun cell : Index partition =>
    match saved : star.checks.get cell with
    | .sector sector => some (⟨cell, ⟨sector, saved⟩⟩ : star.Entry)
    | .offEdge _ | .flat .. => none).filterMap id
  Purelib.Data.List.Sort.mergeSort accepted fun left right =>
    decide (Direction.Before (left.2.val.direction false) (right.2.val.direction false))

/-- The earlier occurrence uses a different original cell and a strictly earlier exact ray. -/
@[expose] public def Strict {star : Star support faces chart} (ordered : List star.Entry)
    (first last : Fin ordered.length) : Prop :=
  first.val < last.val → (ordered.get first).1 ≠ (ordered.get last).1 ∧
    Direction.Before ((ordered.get first).2.val.direction false) ((ordered.get last).2.val.direction false)

/-- Decide the exact original index and direction comparison at every proposed pair of slots. -/
public instance {star : Star support faces chart} (ordered : List star.Entry) (first last : Fin ordered.length) :
    Decidable (Strict ordered first last) := by
  change Decidable (first.val < last.val → (ordered.get first).1 ≠ (ordered.get last).1 ∧
    Direction.Before ((ordered.get first).2.val.direction false) ((ordered.get last).2.val.direction false))
  infer_instance

/-- Advance to the next original ordered occurrence, returning the last one to the start. -/
public def successor {count : Nat} (row : Fin count) : Fin count :=
  ⟨(row.val + 1) % count, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le row.val) row.isLt)⟩

/-- The exit and next entry are the same checked original triangular facet.

The two signed edge endpoints and the same original off-edge vertex
are all selected by the actual admitted intersection and mapped by its
retained vertex bijection. The transverse directions also agree exactly.
-/
@[expose] public def Joins {star : Star support faces chart} (first last : star.Entry) : Prop :=
  let meet := faces first.1 last.1
  let before := first.2.val
  let after := last.2.val
  let a := before.original.order.forward 0
  let b := before.original.order.forward 1
  let c := before.flank true
  first.1 ≠ last.1 ∧ (List.ofFn meet.shared).count true = 3 ∧
    (meet.shared a = true ∧ meet.order.forward a = after.original.order.forward 0) ∧
    (meet.shared b = true ∧ meet.order.forward b = after.original.order.forward 1) ∧
    (meet.shared c = true ∧ meet.order.forward c = after.flank false) ∧
    before.direction true = after.direction false

/-- Check the exact adjacent original facet and transverse-ray agreement. -/
public instance {star : Star support faces chart} (first last : star.Entry) :
    Decidable (Joins first last) := by
  unfold Joins
  infer_instance

/-- The supplied order covers an original cell whenever it contains both original edge endpoints. -/
@[expose] public def Covers {star : Star support faces chart} (order : List star.Entry)
    (cell : Index partition) : Prop :=
  support.Incident faces cell → cell ∈ order.map Sigma.fst

/-- Decide original coverage from the actual checked edge membership and proposed order. -/
public instance {star : Star support faces chart} (order : List star.Entry) (cell : Index partition) :
    Decidable (Covers order cell) := by
  change Decidable (support.Incident faces cell → cell ∈ order.map Sigma.fst)
  letI : Decidable (cell ∈ order.map Sigma.fst) :=
    Purelib.Data.List.Membership.decideEq cell (order.map Sigma.fst)
  infer_instance

set_option genInjectivity false in
/-- A single checked cyclic order around the exact original signed edge. -/
public structure Cycle (star : Star support faces chart) where
  /-- The exact indexed sector occurrences sorted at the fixed positive-real ray. -/
  entries : List star.Entry
  /-- The cyclic order has a first sector. -/
  nonempty : 0 < entries.length
  /-- Every actual incident tetrahedron contributes its exact original sector. -/
  covers : ∀ cell, Covers entries cell
  /-- No two occurrences repeat an original cell or lie on the same entry ray. -/
  ordered : ∀ first last, Strict entries first last
  /-- Every successive pair reads a shared original facet, including the closing pair. -/
  joins : ∀ row, Joins (entries.get row) (entries.get (successor row))

set_option genInjectivity false in
/-- The checked cycle or the first exact retained ownership or orientation obstruction. -/
public inductive Inspection (star : Star support faces chart) where
  /-- No incident sector was produced in the exact original proposal. -/
  | empty (ordered : List star.Entry) (reads : ordered = star.order) (zero : ¬ 0 < ordered.length)
  /-- The proposed order fails to cover this actual original incident cell. -/
  | missing (ordered : List star.Entry) (reads : ordered = star.order)
      (cell : Index partition) (failed : ¬ Covers ordered cell)
  /-- Two actual slots fail the strict original orientation order. -/
  | unordered (ordered : List star.Entry) (reads : ordered = star.order)
      (first last : Fin ordered.length) (failed : ¬ Strict ordered first last)
  /-- The actual original outgoing facet does not certify the proposed next entry. -/
  | gap (ordered : List star.Entry) (reads : ordered = star.order)
      (row : Fin ordered.length) (failed : ¬ Joins (ordered.get row) (ordered.get (successor row)))
  /-- The exact original sorted proposal yields one checked closed cycle. -/
  | closed (cycle : Cycle star) (reads : cycle.entries = star.order)

/-- Verify the complete geometric cyclic word and retain the exact original first failure. -/
public def inspect (star : Star support faces chart) : Inspection star := by
  let ordered := star.order
  if nonempty : 0 < ordered.length then
    match Check.check (Covers ordered) with
    | .invalid cell failed => exact .missing ordered rfl cell failed
    | .valid covered =>
      let pairs := fun pair : Fin (ordered.length * ordered.length) => Strict ordered (divNat pair) (modNat pair)
      match Check.check pairs with
      | .invalid pair failed => exact .unordered ordered rfl (divNat pair) (modNat pair) failed
      | .valid sorted =>
        match Check.check (fun row => Joins (ordered.get row) (ordered.get (successor row))) with
        | .invalid row failed => exact .gap ordered rfl row failed
        | .valid joins =>
          have strict (first last : Fin ordered.length) : Strict ordered first last := by
            have checked := sorted (Fin.mkDivMod first last)
            change Strict ordered (divNat (Fin.mkDivMod first last)) (modNat (Fin.mkDivMod first last)) at checked
            rw [divNat_mkDivMod, modNat_mkDivMod] at checked
            exact checked
          exact .closed ⟨ordered, nonempty, covered, strict, joins⟩ rfl
  else exact .empty ordered rfl nonempty

end Star

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence.EdgeSupport
