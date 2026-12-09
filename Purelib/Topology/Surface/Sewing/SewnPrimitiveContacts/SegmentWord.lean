module

public import Purelib.Geometry.Rational.Triangulation.DualWalk
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.ContactLookup
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # Exact cyclic junctions of a finite face-carried affine path -/

namespace Purelib.Geometry.Rational.Triangulation.SegmentWord

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)

variable {vertexCount faceCount : Nat} {coordinates : Fin vertexCount → Canonical}
  {mesh : Triangulation vertexCount faceCount} {start finish : Canonical}

/-- The next occurrence of the original finite closed word, including its final return. -/
public def next (word : SegmentWord coordinates mesh start finish) (index : Fin word.val.length) :
    Fin word.val.length :=
  cyclicSuccessor (Nat.zero_lt_of_lt index.isLt) index

/-- The original closed path identifies every junction at exactly those two occurrences. -/
public theorem join_eq (word : SegmentWord coordinates mesh start start) (index : Fin word.val.length) :
    (word.val.get index).2.2 = (word.val.get (word.next index)).2.1 :=
  word.property.1.cyclic_get (Nat.zero_lt_of_lt index.isLt) index

variable {Entry : Type} (sourceOf : Entry → SourceContact mesh.faces)
  (word : SegmentWord coordinates mesh start start) (entries : List Entry)

/-- An original join is internal to one original face, or reads an actual indexed side contact.

Both choices refer to the same exact two adjacent source pieces. A
crossing retains its face order and its clock on the original contact.
-/
public abbrev Join (index : Fin word.val.length) :=
  let before := word.val.get index
  let after := word.val.get (word.next index)
  PSum (before.1 = after.1)
    ((entry : {value : Entry // value ∈ entries}) ×
      (sourceOf entry.val).AtPoint coordinates before.1 after.1 before.2.2)

/-- An unsuccessful join rejects every contact in the examined bank at this exact original junction.

The failed result retains the two original face indices and the junction
point in its word index. Other contacts or a vertex-star route may exist.
-/
public abbrev JoinAttempt (index : Fin word.val.length) :=
  let before := word.val.get index
  let after := word.val.get (word.next index)
  PSum (Join sourceOf word entries index)
    (before.1 ≠ after.1 ∧
      ∀ entry ∈ entries, ∀ _ : (sourceOf entry).AtPoint coordinates before.1 after.1 before.2.2, False)

/-- Resolve one original cyclic join in the displayed finite contact bank. -/
private def checkJoin (index : Fin word.val.length) : JoinAttempt sourceOf word entries index :=
  let before := word.val.get index
  let after := word.val.get (word.next index)
  if same : before.1 = after.1 then .inl (.inl same)
  else
    match SourceContact.locateFirst sourceOf coordinates before.1 after.1 before.2.2 entries with
    | .inl accepted => .inl (.inr accepted)
    | .inr exhausted => .inr ⟨same, exhausted⟩

/-- Check every join in the original cyclic occurrence order exactly once.

Every unresolved junction remains in its original table slot. The
original list contains the last-to-first junction even for a one-piece
loop. The empty loop produces the empty table.
-/
public def checkJoins : DependentVector (JoinAttempt sourceOf word entries) :=
  DependentVector.ofFn (checkJoin sourceOf word entries)

/-- Tell whether this same saved original join returned a certified route. -/
@[expose] public def JoinAttempt.ready {index : Fin word.val.length} :
    JoinAttempt sourceOf word entries index → Bool
  | .inl _ => true
  | .inr _ => false

/-- Extract the original successful route from that same retained checked join. -/
public def JoinAttempt.read {index : Fin word.val.length} :
    (checked : JoinAttempt sourceOf word entries index) →
      JoinAttempt.ready sourceOf word entries checked = true → Join sourceOf word entries index
  | .inl found, _ => found
  | .inr _, impossible => Bool.noConfusion impossible

/-- A tested unresolved flag selects the negative readiness case. -/
private theorem unresolved_eq {ready : Bool} (checked : (!ready) = true) : ready = false := by
  cases ready with
  | false => rfl
  | true => exact Bool.noConfusion checked

/-- A tested absence of an unresolved flag selects the positive readiness case. -/
private theorem resolved_eq {ready : Bool} (checked : (!ready) = false) : ready = true := by
  cases ready with
  | false => exact Bool.noConfusion checked
  | true => rfl

/-- Certify a complete ordered cyclic partition, or name one unresolved original slot.

Only already checked rows are examined. The failed outcome does not
discard any of the unresolved rows retained by the supplied table.
-/
public def certifyJoins (rows : DependentVector (JoinAttempt sourceOf word entries)) :
    PSum (DependentVector (Join sourceOf word entries))
      {index : Fin word.val.length // JoinAttempt.ready sourceOf word entries (rows.get index) = false} := by
  let indices := List.ofFn (fun index : Fin word.val.length => index)
  let unresolved (index : Fin word.val.length) := !(JoinAttempt.ready sourceOf word entries (rows.get index))
  cases found : indices.find? unresolved with
  | some index =>
      have rejected := Search.find?_eq_some_accepts_certificate found
      exact .inr ⟨index, unresolved_eq rejected⟩
  | none =>
      have rejected := Search.find?_eq_none.mp found
      exact .inl (DependentVector.ofFn fun index =>
        let member : index ∈ indices := OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
        JoinAttempt.read sourceOf word entries (rows.get index) (resolved_eq (rejected index member)))

end Purelib.Geometry.Rational.Triangulation.SegmentWord
