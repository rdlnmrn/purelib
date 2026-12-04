module

public import Purelib.Geometry.Plane.Metric.Field.Admission.BoxCheck
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check
import Purelib.Data.List.FilterMap
import Purelib.Data.List.OfFn.Basic

/-! # Exact finite inventories of bounded rational metric checks -/

public section

namespace Purelib.Geometry.Plane.Metric.Field.Admission

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {count depth : Nat} {metric : Field}
variable {domains : Fin count → Point Rational → Prop}
variable {boxes : Fin count → Box}
variable {pullbacks : Fin count → Obligation → RationalFunction 2}
variable {metrics : Fin count → Field}
variable {inspect : (index : Fin count) →
  Admission.Check (domains index) (boxes index) (pullbacks index) (metrics index) depth}

set_option genInjectivity false in
/-- The exact finite inventory of original indexed metric checks.

Each bank retains its original domain, parameter box, rational field, and
finite depth. The stored entry equation keeps the actual original test result
under the same bounded index.
-/
structure CheckInventory {count : Nat}
    (domains : Fin count → Point Rational → Prop)
    (boxes : Fin count → Box)
    (pullbacks : Fin count → Obligation → RationalFunction 2)
    (metrics : Fin count → Field)
    (depth : Nat)
    (inspect : (index : Fin count) →
      Admission.Check (domains index) (boxes index) (pullbacks index) (metrics index) depth) where
  /-- All original bounded test results in their original finite order. -/
  entries : DependentVector fun index : Fin count =>
    Admission.Check (domains index) (boxes index) (pullbacks index) (metrics index) depth
  /-- Each cached result is the same displayed original inspection. -/
  entries_eq : ∀ index, entries.get index = inspect index

/-- One recorded unresolved result keeps its original bank and attempt report. -/
abbrev CheckReport (boxes : Fin count → Box)
    (pullbacks : Fin count → Obligation → RationalFunction 2) (depth : Nat) :=
  (bank : Fin count) × Attempt (boxes bank) (pullbacks bank) depth

namespace CheckInventory

/-- Determine whether one stored metric result retained its positive floors. -/
private def paidAt {domain : Point Rational → Prop} {box : Box}
    {pullback : Obligation → RationalFunction 2} :
    Admission.Check domain box pullback metric depth → Prop
  | .certified _ => True
  | .invalid _ => False
  | .inconclusive _ => False

/-- Inspect the constructor of the saved result to decide payment. -/
private instance paidAtDecidable {domain : Point Rational → Prop} {box : Box}
    {pullback : Obligation → RationalFunction 2}
    (entry : Admission.Check domain box pullback metric depth) : Decidable (paidAt entry) :=
  match entry with
  | .certified _ => .isTrue True.intro
  | .invalid _ => .isFalse id
  | .inconclusive _ => .isFalse id

/-- Determine whether one stored result found no physical exclusion. -/
private def noInvalidAt {domain : Point Rational → Prop} {box : Box}
    {pullback : Obligation → RationalFunction 2} :
    Admission.Check domain box pullback metric depth → Prop
  | .invalid _ => False
  | .certified _ => True
  | .inconclusive _ => True

/-- Inspect the constructor of the saved result to decide exclusion. -/
private instance noInvalidAtDecidable {domain : Point Rational → Prop} {box : Box}
    {pullback : Obligation → RationalFunction 2}
    (entry : Admission.Check domain box pullback metric depth) : Decidable (noInvalidAt entry) :=
  match entry with
  | .invalid _ => .isFalse id
  | .certified _ => .isTrue True.intro
  | .inconclusive _ => .isTrue True.intro

/-- Every original row in the retained inspection certified uniform positive floors. -/
def Certified (saved : CheckInventory domains boxes pullbacks metrics depth inspect) : Prop :=
  ∀ bank, paidAt (saved.entries.get bank)

/-- Extract the exact certified bank result, preserving its original constructor readback. -/
private def paidEntry {domain : Point Rational → Prop} {box : Box}
    {pullback : Obligation → RationalFunction 2} :
    (entry : Admission.Check domain box pullback metric depth) →
    paidAt entry → {admission : metric.Admission domain // entry = .certified admission}
  | .certified admission, _ => ⟨admission, rfl⟩
  | .invalid _, impossible => False.elim impossible
  | .inconclusive _, impossible => False.elim impossible

/-- Read an original bank's uniform positive floors directly from the retained inspection. -/
def admission (saved : CheckInventory domains boxes pullbacks metrics depth inspect)
    (paid : saved.Certified) (bank : Fin count) : (metrics bank).Admission (domains bank) :=
  (paidEntry (saved.entries.get bank) (paid bank)).val

/-- The admitted floors are exactly those of the recorded original test. -/
theorem admission_eq (saved : CheckInventory domains boxes pullbacks metrics depth inspect)
    (paid : saved.Certified) (bank : Fin count) :
    saved.entries.get bank = .certified (saved.admission paid bank) :=
  (paidEntry (saved.entries.get bank) (paid bank)).property

/-- Record a bank only when that same stored original test was inconclusive. -/
private def unresolvedAt (saved : CheckInventory domains boxes pullbacks metrics depth inspect)
    (bank : Fin count) : Option (CheckReport boxes pullbacks depth) :=
  match saved.entries.get bank with
  | .inconclusive report => some ⟨bank, report⟩
  | .certified _ => none
  | .invalid _ => none

/-- List the original unresolved reports in increasing bank order. -/
def unresolved (saved : CheckInventory domains boxes pullbacks metrics depth inspect) :
    List (CheckReport boxes pullbacks depth) :=
  (List.ofFn (fun bank : Fin count => bank)).filterMap saved.unresolvedAt

/-- A report occurs precisely when its original bank retained that exact unresolved result. -/
theorem mem_unresolved (saved : CheckInventory domains boxes pullbacks metrics depth inspect)
    {bank : Fin count} {report : Attempt (boxes bank) (pullbacks bank) depth} :
    (⟨bank, report⟩ : CheckReport boxes pullbacks depth) ∈ saved.unresolved ↔
      saved.entries.get bank = .inconclusive report := by
  unfold unresolved
  constructor
  · intro member
    obtain ⟨source, _, original⟩ := FilterMap.mem_filterMap.mp member
    cases readback : saved.entries.get source with
    | certified _ =>
        rw [unresolvedAt, readback] at original
        nomatch original
    | invalid _ =>
        rw [unresolvedAt, readback] at original
        nomatch original
    | inconclusive pending =>
        rw [unresolvedAt, readback] at original
        have same := Option.some.inj original
        have bank_eq := congrArg Sigma.fst same
        cases bank_eq
        have report_eq := eq_of_heq (Sigma.mk.inj same).2
        exact readback.trans (congrArg Admission.Check.inconclusive report_eq)
  · intro original
    apply FilterMap.mem_filterMap.mpr
    refine ⟨bank, OfFn.Basic.mem_ofFn.mpr ⟨bank, rfl⟩, ?_⟩
    rw [unresolvedAt, original]

set_option genInjectivity false in
/-- The bounded whole-region result identifies the same saved bank of original inspections.

An invalid result carries an actual original witness. A depth-exhausted
result retains every unresolved original bank, with no excluded point found
by any of the saved checks.
-/
inductive Outcome (saved : CheckInventory domains boxes pullbacks metrics depth inspect) where
  /-- Each stored original test has paid all of its original metric obligations. -/
  | certified (paid : saved.Certified)
  /-- One original bank's saved result excludes the selected original metric at a physical point. -/
  | invalid (bank : Fin count) (witness : Violation (domains bank) (metrics bank))
      (original : saved.entries.get bank = .invalid witness)
  /-- The bounded depth leaves the complete nonempty list of unresolved original bank reports. -/
  | inconclusive (reports : List (CheckReport boxes pullbacks depth))
      (original : reports = saved.unresolved) (remaining : reports ≠ [])
      (noInvalid : ∀ bank witness, saved.entries.get bank ≠ .invalid witness)

/-- Read the aggregate outcome from the materialized results.

The finite search first checks for an actual invalid result. If all
banks lack such a witness, it either certifies every bank or retains the
complete ordered unresolved report at the same bound.
-/
def outcome (saved : CheckInventory domains boxes pullbacks metrics depth inspect) : saved.Outcome := by
  match Check.check (fun bank => noInvalidAt (saved.entries.get bank)) with
  | .invalid bank failed =>
      cases original : saved.entries.get bank with
      | invalid witness => exact .invalid bank witness original
      | certified _ => exact False.elim (failed (Eq.mpr (congrArg noInvalidAt original) True.intro))
      | inconclusive _ => exact False.elim (failed (Eq.mpr (congrArg noInvalidAt original) True.intro))
  | .valid noInvalid =>
      have excludes (bank : Fin count) (witness : Violation (domains bank) (metrics bank)) :
          saved.entries.get bank ≠ .invalid witness :=
        fun original => Eq.mp (congrArg noInvalidAt original) (noInvalid bank)
      match Check.check (fun bank => paidAt (saved.entries.get bank)) with
      | .valid paid => exact .certified paid
      | .invalid bank unpaid =>
          let reports := saved.unresolved
          have remaining : reports ≠ [] := by
            intro empty
            cases readback : saved.entries.get bank with
            | certified _ => exact unpaid (Eq.mpr (congrArg paidAt readback) True.intro)
            | invalid witness => exact excludes bank witness readback
            | inconclusive attempt =>
                have member := saved.mem_unresolved.mpr readback
                change (⟨bank, attempt⟩ : CheckReport boxes pullbacks depth) ∈ reports at member
                rw [empty] at member
                nomatch member
          exact .inconclusive reports rfl remaining excludes

/-- A stored bank is certified when its actual producer returned a certificate at every index. -/
theorem certified_of_entries (saved : CheckInventory domains boxes pullbacks metrics depth inspect)
    (admitted : (index : Fin count) → (metrics index).Admission (domains index))
    (entries : ∀ index, saved.entries.get index = .certified (admitted index)) : saved.Certified :=
  fun index => (entries index).symm ▸ (show paidAt (Admission.Check.certified (admitted index)) from True.intro)

/-- Compute and retain every indexed original check once. -/
def ofChecks (inspect : (index : Fin count) →
      Admission.Check (domains index) (boxes index) (pullbacks index) (metrics index) depth) :
    CheckInventory domains boxes pullbacks metrics depth inspect :=
  ⟨DependentVector.ofFn inspect, DependentVector.ofFn_get inspect⟩

end CheckInventory

/-- The exact finite inventory of bounded box metric inspections. -/
abbrev BoxInventory {count : Nat} (boxes : Fin count → Box) (metrics : Fin count → Field) (depth : Nat)
    (inspect : (index : Fin count) → BoxCheck (boxes index) (metrics index) depth) :=
  CheckInventory (fun index => BoxDomain (boxes index)) boxes (fun index => Obligation.expression (metrics index))
    metrics depth inspect

end Purelib.Geometry.Plane.Metric.Field.Admission

end
