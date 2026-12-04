module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Enclosure
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic

/-! # Inspect and enclose the actual graph banks of a sewn region -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop}

/-- Each original bank has its checked chart, seam request and actual inspection depth. -/
abbrev CheckedBanks (_layout : Sewing strips cuts points) :=
  (bank : Fin bankCount) → (depth : Nat) × Prepared (strips bank) (cuts bank) depth

/-- The hull of the original checked bank enclosures covers all original regions.

Each constituent box is derived from its bank's original quotient tables
and retained denominator floors. The empty bank has the unit fallback.
-/
@[noinline] def CheckedBanks.enclosure (banks : CheckedBanks layout) :
    {box : Box // ∀ bank point, (strips bank).Contains point → box.Contains ⟨point.x, point.y⟩} := by
  let original := DependentVector.ofFn fun bank : Fin bankCount => (banks bank).2.enclosingBox
  let boxes := List.ofFn fun bank => (original.get bank).box
  refine ⟨Box.Hull.hullList Box.unit boxes, ?_⟩
  intro bank point inside
  let saved := original.get bank
  have belonged : saved.box ∈ boxes := OfFn.Basic.mem_ofFn.mpr ⟨bank, rfl⟩
  exact Box.Hull.hullList_contains_of_mem belonged
    (contains_in_rect saved.across saved.encloses ⟨point.x, point.y⟩ inside)

set_option genInjectivity false in
/-- The finite geometry inspection retains every original bank result at one requested depth. -/
structure BankInspection (layout : Sewing strips cuts points) (depth : Nat) where
  /-- Entries belong to the original strip and its original seam request. -/
  entries : DependentVector fun bank : Fin bankCount => Check (strips bank) (cuts bank) depth
  /-- The stored entries are the original checked computations. -/
  entries_eq : ∀ bank, entries.get bank = Slabs.prepare (strips bank) (cuts bank) depth

namespace BankInspection

variable {depth : Nat}

/-- Accept precisely the successful geometry inspection of one original bank. -/
def Paid {strip : GraphStrip} {cuts : List Rational} : Check strip cuts depth → Prop
  | .ready _ => True
  | .zeroWidth .. => False
  | .invalid .. => False
  | .inconclusive .. => False

/-- The successful tag is visible on the already observed original result. -/
private instance paidAtDecidable {strip : GraphStrip} {cuts : List Rational} (entry : Check strip cuts depth) :
    Decidable (Paid entry) :=
  match entry with
  | .ready _ => .isTrue True.intro
  | .zeroWidth .. => .isFalse id
  | .invalid .. => .isFalse id
  | .inconclusive .. => .isFalse id

/-- All exact original bank checks retained their certified chart data. -/
def Certified (saved : BankInspection layout depth) : Prop :=
  ∀ bank, Paid (saved.entries.get bank)

/-- Adopt the original successful preparation directly from its stored geometry outcome. -/
private def readAt {strip : GraphStrip} {cuts : List Rational} :
    (entry : Check strip cuts depth) → Paid entry → {checked : Prepared strip cuts depth // entry = .ready checked}
  | .ready checked, _ => ⟨checked, rfl⟩
  | .zeroWidth .., bad => False.elim bad
  | .invalid .., bad => False.elim bad
  | .inconclusive .., bad => False.elim bad

/-- Read the exact successful preparation at its original typed depth. -/
def checkedAt (saved : BankInspection layout depth) (paid : saved.Certified) (bank : Fin bankCount) :
    Prepared (strips bank) (cuts bank) depth :=
  (readAt (saved.entries.get bank) (paid bank)).val

/-- The checked bank is exactly the chart returned by its original finite inspection. -/
theorem checked_entry (saved : BankInspection layout depth) (paid : saved.Certified) (bank : Fin bankCount) :
    saved.entries.get bank = .ready (saved.checkedAt paid bank) :=
  (readAt (saved.entries.get bank) (paid bank)).property

/-- Retain the exact successful preparations with their original inspection depth. -/
def checked (saved : BankInspection layout depth) (paid : saved.Certified) : CheckedBanks layout :=
  fun bank => ⟨depth, saved.checkedAt paid bank⟩

/-- The ordered list of all banks whose original charts are still unconfirmed. -/
def unresolved (saved : BankInspection layout depth) : List (Fin bankCount) :=
  (List.ofFn (fun bank : Fin bankCount => bank)).filter fun bank =>
    decide (¬ Paid (saved.entries.get bank))

/-- The saved list covers exactly the original unsuccessful checks. -/
theorem mem_unresolved (saved : BankInspection layout depth) (bank : Fin bankCount) :
    bank ∈ saved.unresolved ↔ ¬ Paid (saved.entries.get bank) := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro notPaid
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨bank, rfl⟩, decide_eq_true notPaid⟩

set_option genInjectivity false in
/-- The finite bank inspection either certifies every chart or retains all unsuccessful ones. -/
inductive Outcome (saved : BankInspection layout depth)
  /-- Each saved original chart is certified. -/
  | certified (paid : saved.Certified)
  /-- These original entries contain their exact causes and unresolved margins. -/
  | unresolved (banks : List (Fin bankCount)) (original : banks = saved.unresolved) (nonempty : 0 < banks.length)

/-- Read success or the complete unresolved list from exactly the retained original entries. -/
def outcome (saved : BankInspection layout depth) : saved.Outcome :=
  match kept : saved.unresolved with
  | [] => .certified (by
    intro bank
    match paidAtDecidable (saved.entries.get bank) with
    | .isTrue paid => exact paid
    | .isFalse notPaid =>
      have member := (saved.mem_unresolved bank).mpr notPaid
      rw [kept] at member
      cases member)
  | head :: tail => .unresolved (head :: tail) kept.symm (Nat.zero_lt_succ _)

end BankInspection

/-- Reuse the ordinary strip checker on each original bank of the certified region. -/
def Region.inspectBanks (_region : Region prepared inside) (depth : Nat) :
    (saved : BankInspection layout depth) × saved.Outcome :=
  let observe := fun bank : Fin bankCount => Slabs.prepare (strips bank) (cuts bank) depth
  let saved : BankInspection layout depth := ⟨DependentVector.ofFn observe, DependentVector.ofFn_get observe⟩
  ⟨saved, saved.outcome⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

end
