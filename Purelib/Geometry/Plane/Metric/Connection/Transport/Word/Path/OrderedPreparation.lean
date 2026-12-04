module

public import Purelib.RationalFunctions.Ascending.Rational.Primitive
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Secant
public import Purelib.Polynomial.Geometry.PolynomialClearanceDiagnostics
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic

/-! # Checked preparation of ordered physical coefficient and ray occurrences -/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.OrderedPreparation

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Interval (Bounds)
open Data.List
open Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial
open Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

/-- Read the closed interval from the actual ordered angular edge. -/
@[expose] def rayBounds (edge : PolynomialEdge) (proper : edge.start < edge.stop) : Bounds :=
  ⟨edge.start, edge.stop, proper.le⟩

set_option genInjectivity false in
/-- The actual angular edge retains a positive cover or the complete bounded failure. -/
inductive RayOutcome (edge : PolynomialEdge) (proper : edge.start < edge.stop) where
  /-- The returned finite cover has a strictly positive norm floor. -/
  | cleared (attempt : Clearance.Pair.Cover.Retained edge.realPart edge.imagPart (rayBounds edge proper))
      (positive : 0 < attempt.result.normFloor)
  /-- The original nonpositive cover retains every unresolved leaf in order. -/
  | inconclusive (report : Polynomial.Geometry.PolynomialClearanceCover.Inconclusive edge.realPart
      edge.imagPart (rayBounds edge proper))

namespace RayOutcome

variable {edge : PolynomialEdge} {proper : edge.start < edge.stop}

/-- Read acceptance directly from the retained angular classifier. -/
@[expose] def accepted : RayOutcome edge proper → Bool
  | .cleared _ _ => true
  | .inconclusive _ => false

/-- Read the finite depth of the same bounded angular attempt. -/
@[expose] def budget : RayOutcome edge proper → Nat
  | .cleared attempt _ => attempt.budget
  | .inconclusive report => report.attempted.budget

/-- Classify the angular edge using one bounded original clearance preparation. -/
def check (edge : PolynomialEdge) (proper : edge.start < edge.stop) (depth : Nat) : RayOutcome edge proper :=
  let attempted := Clearance.Pair.Cover.Retained.prepare edge.realPart edge.imagPart (rayBounds edge proper) depth
  if positive : 0 < attempted.result.normFloor then .cleared attempted positive
  else .inconclusive (.ofAttempt attempted (le_of_not_gt positive))

/-- Both clearance outcomes retain the supplied bounded depth. -/
theorem check_budget (edge : PolynomialEdge) (proper : edge.start < edge.stop) (depth : Nat) :
    (check edge proper depth).budget = depth := by
  unfold check
  dsimp only
  split <;> rfl

/-- Scan the actual original angular edge using its retained positive clearance. -/
def scan {parameter : Rational} (positive : 0 < parameter) :
    (clearance : RayOutcome edge proper) → clearance.accepted = true → Comparison edge parameter
  | .cleared attempt floor, _ =>
      Comparison.scan edge positive proper
        ⟨attempt.result.normFloor, floor, fun _ inside => attempt.result.cover.norm_le inside⟩
  | .inconclusive _, impossible => nomatch impossible

end RayOutcome

set_option genInjectivity false in
/-- An original physical occurrence retains its primitive, denominator and independent angular clearance checks. -/
structure Occurrence (coefficient candidate : RationalPolynomial) (interval : Bounds)
    (edge : PolynomialEdge) (proper : edge.start < edge.stop) where
  /-- The actual coefficient identity or mismatch against the supplied primitive. -/
  primitive : Primitive.Preparation coefficient candidate
  /-- The actual denominator tables and finite secant classification for that primitive. -/
  denominator : SecantAttempt candidate interval
  /-- The independently attempted bounded clearance of the given original ray. -/
  clearance : RayOutcome edge proper

namespace Occurrence

variable {coefficient candidate : RationalPolynomial} {interval : Bounds}
  {edge : PolynomialEdge} {proper : edge.start < edge.stop}

/-- Compute the three exact original checks at this one occurrence. -/
def check (coefficient candidate : RationalPolynomial) (interval : Bounds)
    (edge : PolynomialEdge) (proper : edge.start < edge.stop) (depth : Nat) :
    Occurrence coefficient candidate interval edge proper :=
  ⟨Primitive.prepare coefficient candidate, candidate.prepareSecant interval, RayOutcome.check edge proper depth⟩

/-- All three retained checks of the original occurrence succeeded. -/
@[expose] def Accepted (checked : Occurrence coefficient candidate interval edge proper) : Prop :=
  checked.primitive.Accepted ∧ checked.denominator.classification.isLeft = true ∧
    checked.clearance.accepted = true

/-- Each exact retained outcome decides acceptance. -/
instance (checked : Occurrence coefficient candidate interval edge proper) : Decidable checked.Accepted := by
  unfold Accepted
  infer_instance

/-- Project the actual successful branch of a retained classifier. -/
private def selectedLeft {α β : Type} : (branch : α ⊕ β) → branch.isLeft = true → α
  | .inl success, _ => success
  | .inr _, impossible => nomatch impossible

/-- Read the original interval's positive sign certificate from the same retained quotient tables. -/
def denominatorSign (checked : Occurrence coefficient candidate interval edge proper)
    (accepted : checked.Accepted) :=
  (selectedLeft checked.denominator.classification accepted.2.1).val

/-- The retained sign certificate proves the original candidate's denominator on its requested interval. -/
theorem denominator_defined (checked : Occurrence coefficient candidate interval edge proper)
    (accepted : checked.Accepted) (time : Rational) (inside : interval.Contains time) :
    candidate.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  let selected := checked.denominatorSign accepted
  let denominator := checked.denominator.denominator
  have original := denominator.property.trans (congrArg (fun expression => Ascending.Rational.Dense.toDense
    expression.denominator) checked.denominator.original.property)
  candidate.defined_ofFloor original selected.squaredFloor selected.squaredFloor_pos time
    (selected.squaredFloor_le_eval_sq inside)

/-- Use the same coefficient certificate and denominator floor to read the actual original derivative. -/
theorem derivative_reads (checked : Occurrence coefficient candidate interval edge proper)
    (accepted : checked.Accepted) (time : Rational) (inside : interval.Contains time)
    (defined : coefficient.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    candidate.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      coefficient.eval (Gaussian.Cast.Path.ofCoordinate time) :=
  (checked.primitive.certificate accepted.1).sound _ defined (checked.denominator_defined accepted time inside)

/-- Scan from the retained original ray clearance. -/
def scan {parameter : Rational} (checked : Occurrence coefficient candidate interval edge proper)
    (accepted : checked.Accepted) (positive : 0 < parameter) : Comparison edge parameter :=
  checked.clearance.scan positive accepted.2.2

end Occurrence

variable {size : Nat}
variable (coefficient candidate : Fin size → RationalPolynomial) (interval : Fin size → Bounds)
  (edge : Fin size → PolynomialEdge) (proper : ∀ i, (edge i).start < (edge i).stop)

/-- A bank retains every occurrence of the same ordered physical word, with its exact source indices. -/
abbrev Checked := DependentVector fun index =>
  Occurrence (coefficient index) (candidate index) (interval index) (edge index) (proper index)

/-- Traverse every original position once, retaining the actual local checks even after a failure. -/
def check (depth : Nat) : Checked coefficient candidate interval edge proper :=
  DependentVector.ofFn fun index =>
    Occurrence.check (coefficient index) (candidate index) (interval index) (edge index) (proper index) depth

/-- Each original index reads its actual retained check and its supplied bounded clearance depth. -/
theorem check_budget (depth : Nat) (index : Fin size) :
    ((check coefficient candidate interval edge proper depth).get index).clearance.budget = depth := by
  unfold check
  rw [DependentVector.ofFn_get]
  exact RayOutcome.check_budget (edge index) (proper index) depth

variable {coefficient candidate interval edge proper}

/-- Collect the failed bounded indices in their original order. -/
private def rejected (accepted : Fin size → Prop) [∀ index, Decidable (accepted index)] : List (Fin size) :=
  (List.ofFn fun index : Fin size => index).filter (fun index => decide (¬ accepted index))

/-- Membership in the retained filter identifies one failed original position. -/
private theorem mem_rejected (accepted : Fin size → Prop) [∀ index, Decidable (accepted index)]
    (index : Fin size) : index ∈ rejected accepted ↔ ¬ accepted index := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro failed
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true failed⟩

/-- Classify a retained finite word and keep its exhaustive ordered failures. -/
private def resolvePositions (accepted : Fin size → Prop) [∀ index, Decidable (accepted index)] :
    {_success : Unit // ∀ index, accepted index} ⊕
      {positions : List (Fin size) // positions = rejected accepted ∧ positions ≠ []} :=
  if all : ∀ index, accepted index then .inl ⟨(), all⟩
  else
    have nonempty : rejected accepted ≠ [] := by
      intro empty
      apply all
      intro index
      by_cases passes : accepted index
      · exact passes
      · have member := (mem_rejected accepted index).mpr passes
        rw [empty] at member
        nomatch member
    .inr ⟨rejected accepted, rfl, nonempty⟩

/-- Read every rejected occurrence in the exact original order. -/
def unresolved (checked : Checked coefficient candidate interval edge proper) : List (Fin size) :=
  rejected (fun index => (checked.get index).Accepted)

/-- The unresolved list contains precisely every failed original occurrence. -/
theorem mem_unresolved (checked : Checked coefficient candidate interval edge proper) (index : Fin size) :
    index ∈ unresolved checked ↔ ¬ (checked.get index).Accepted :=
  mem_rejected (fun index => (checked.get index).Accepted) index

/-- Classify the same bank by all successes or its complete nonempty ordered failure list. -/
def resolve (checked : Checked coefficient candidate interval edge proper) :
    {_success : Unit // ∀ index, (checked.get index).Accepted} ⊕
      {positions : List (Fin size) // positions = unresolved checked ∧ positions ≠ []} :=
  resolvePositions (fun index => (checked.get index).Accepted)

/-- The independent angular preparation retains the bounded outcome at each original edge. -/
abbrev RayChecks (edge : Fin size → PolynomialEdge) (proper : ∀ index, (edge index).start < (edge index).stop) :=
  DependentVector fun index => RayOutcome (edge index) (proper index)

/-- Check the original rays of a word whose coefficient programs are already admitted. -/
def checkRays (edge : Fin size → PolynomialEdge) (proper : ∀ index, (edge index).start < (edge index).stop)
    (depth : Nat) : RayChecks edge proper :=
  DependentVector.ofFn fun index => RayOutcome.check (edge index) (proper index) depth

/-- Every exact original ray outcome retains the requested finite depth. -/
theorem checkRays_budget (edge : Fin size → PolynomialEdge) (proper : ∀ index, (edge index).start < (edge index).stop)
    (depth : Nat) (index : Fin size) : ((checkRays edge proper depth).get index).budget = depth := by
  unfold checkRays
  rw [DependentVector.ofFn_get]
  exact RayOutcome.check_budget (edge index) (proper index) depth

/-- Read the failed original ray positions from their retained bounded attempts. -/
def unresolvedRays (checked : RayChecks edge proper) : List (Fin size) :=
  rejected (fun index => (checked.get index).accepted = true)

/-- The list contains exactly the unresolved original rays. -/
theorem mem_unresolvedRays (checked : RayChecks edge proper) (index : Fin size) :
    index ∈ unresolvedRays checked ↔ (checked.get index).accepted ≠ true :=
  mem_rejected (fun position => (checked.get position).accepted = true) index

/-- Resolve the ordered ray checks of a word with independently admitted coefficient programs. -/
def resolveRays (checked : RayChecks edge proper) :
    {_success : Unit // ∀ index, (checked.get index).accepted = true} ⊕
      {positions : List (Fin size) // positions = unresolvedRays checked ∧ positions ≠ []} :=
  resolvePositions (fun index => (checked.get index).accepted = true)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.OrderedPreparation

end
