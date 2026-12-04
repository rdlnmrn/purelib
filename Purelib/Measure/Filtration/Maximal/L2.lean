module
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Measure.Distribution.AlmostEverywhere
import Purelib.Measure.Distribution.Basic
import Purelib.Measure.Distribution.Conditioning.Mean
import Purelib.Measure.Distribution.Expectation
import Purelib.Measure.Distribution.Maximal.FirstCrossing
import Purelib.Measure.Distribution.Stability
import Purelib.Measure.Distribution.Partition.ConditionalExpectation
import Purelib.Measure.Distribution.Partition.Jensen
import Purelib.Measure.Distribution.Partition.Positive
import Purelib.Measure.Distribution.Partition.Refinement
import Purelib.Measure.Event.Family
import Purelib.Measure.Filtration.Basic
public import Purelib.Measure.Filtration.ConditionalExpectation
public import Purelib.Measure.Filtration.Martingale.Basic
public import Purelib.Measure.Filtration.Maximal.L1
import Purelib.Measure.Weighted.Basic
import Purelib.Measure.Weighted.Event
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Measure.Event.RationalOrder
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Order.Basic

section
public section

/-!
# Finite first-crossing maximal inequality

A displayed list of rational observables has explicit first-crossing events
at every positive threshold.  These events are disjoint.  If each crossing
value transfers its restricted integral to one nonnegative terminal
observable, finite subadditivity and disjoint additivity give the sharp
Doob-style L1 maximal inequality.  The transfer property is explicit data;
there is no unbounded time, stopping-time space, or optional-limit theorem.
-/

namespace Purelib.Measure

open Purelib Purelib.Data.Rat Purelib.Data.List
open Fraction.Order

namespace Filtration

/-- Select items where some retained partition-conditional expectation has square at least the threshold. -/
@[expose]
def conditionalSquareMaximumEvent {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    (filtration : Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) : α → Bool :=
  unionEvents (filtration.partitions.map fun partition =>
    Measure.atLeastEvent threshold (fun item =>
      partition.conditionalExpectation terminal item ^ 2))

/-- Select items where some retained partition-conditional second moment reaches the threshold. -/
@[expose]
def conditionalSecondMomentMaximumEvent {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    (filtration : Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) : α → Bool :=
  unionEvents (filtration.partitions.map fun partition =>
    Measure.atLeastEvent threshold
      (partition.conditionalExpectation fun item => terminal item ^ 2))

/-- On every original atom, a conditional-square threshold crossing implies a conditional-second-moment crossing for the
same partition list. -/
private theorem conditionalSquareEvents_implySecondMomentEvents
    {α : Type} (distribution : Distribution α)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) :
    ∀ partitions : List (PositiveEventPartition distribution),
      EventImpliesOn distribution.atoms
        (unionEvents (partitions.map fun partition =>
          Measure.atLeastEvent threshold (fun item =>
            partition.conditionalExpectation terminal item ^ 2)))
        (unionEvents (partitions.map fun partition =>
          Measure.atLeastEvent threshold
            (partition.conditionalExpectation fun item =>
              terminal item ^ 2)))
  | [] => by
      intro atom member selected
      exact Bool.noConfusion selected
  | partition :: remaining => by
      intro atom member selected
      cases headSelected : Measure.atLeastEvent threshold (fun item =>
          partition.conditionalExpectation terminal item ^ 2) atom.item
      · have tailSelected : unionEvents (remaining.map fun candidate =>
            Measure.atLeastEvent threshold (fun item =>
              candidate.conditionalExpectation terminal item ^ 2))
            atom.item = true := by
          simpa only [-eq_self, -iff_self, List.map_cons, unionEvents, unionEvent, headSelected,
            Bool.false_or] using selected
        have tailUpper :=
          conditionalSquareEvents_implySecondMomentEvents distribution
            terminal threshold remaining atom member tailSelected
        simp only [-eq_self, -iff_self, List.map_cons, unionEvents, unionEvent, tailUpper,
          Bool.or_true]; rfl
      · have thresholdLower : threshold ≤
            partition.conditionalExpectation terminal atom.item ^ 2 :=
          of_decide_eq_true headSelected
        have squareJensen :=
          partition.conditionalExpectation_sq_le terminal atom member
        have upperSelected : Measure.atLeastEvent threshold
            (partition.conditionalExpectation fun item => terminal item ^ 2)
              atom.item = true :=
          decide_eq_true (thresholdLower.trans squareJensen)
        simp only [-eq_self, -iff_self, List.map_cons, unionEvents, unionEvent, upperSelected,
          Bool.true_or]; rfl

/-- The exact filtration's conditional-square maximum event implies its conditional-second-moment maximum event on every
original atom. -/
theorem conditionalSquareMaximumEvent_implies_secondMoment {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    (filtration : Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) :
    EventImpliesOn distribution.atoms
      (filtration.conditionalSquareMaximumEvent terminal threshold)
      (filtration.conditionalSecondMomentMaximumEvent terminal threshold) :=
  conditionalSquareEvents_implySecondMomentEvents distribution terminal
    threshold filtration.partitions

/-- A positive squared-value threshold times its conditional-square maximum probability is at most the original second
moment.

The bound uses the exact finite filtration and the original terminal observable, with no square-root choice.
-/
theorem conditionalExpectation_poweredL2_maximal {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    (filtration : Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational)
    (positive : 0 < threshold) :
    threshold * distribution.probability
        (filtration.conditionalSquareMaximumEvent terminal threshold) ≤
      distribution.expectation (fun item => terminal item ^ 2) := by
  have probabilityBound : distribution.probability
        (filtration.conditionalSquareMaximumEvent terminal threshold) ≤
      distribution.probability
        (filtration.conditionalSecondMomentMaximumEvent terminal threshold) :=
    eventWeight_mono
      (filtration.conditionalSquareMaximumEvent_implies_secondMoment
        terminal threshold)
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      probabilityBound positive.le
  have doob := filtration.conditionalExpectation_l1_maximal
    (fun item => terminal item ^ 2) threshold positive (by
      intro atom member
      exact Arithmetic.sq_nonneg_direct (terminal atom.item))
  have doobNamed : threshold * distribution.probability
        (filtration.conditionalSecondMomentMaximumEvent terminal threshold) ≤
      distribution.expectation (fun item => terminal item ^ 2) := by
    simpa only [-eq_self, -iff_self, conditionalSecondMomentMaximumEvent,
      conditionalExpectationValues, Map.map_map, Function.comp_def]
      using doob
  exact scaled.trans doobNamed

/-- Running nonnegative maximum of a finite list of rational observables, floored at zero. -/
@[expose] def runningMax {α : Type} :
    List (α → Fraction.Rational) → α → Fraction.Rational
  | [], _ => 0
  | value :: remaining, item => max (value item) (runningMax remaining item)

/-- Running maximum of the pointwise absolute values of a finite list of rational observables. -/
@[expose] def runningMaxAbs {α : Type} (values : List (α → Fraction.Rational)) :
    α → Fraction.Rational :=
  runningMax (values.map absObservable)

/-- The running maximum of any finite observable list is nonnegative everywhere. -/
theorem runningMax_nonneg {α : Type} :
    ∀ (values : List (α → Fraction.Rational)) (item : α),
      0 ≤ runningMax values item
  | [], _ => Basic.le_refl 0
  | _ :: remaining, item =>
      (runningMax_nonneg remaining item).trans (Basic.le_max_right _ _)

/-- The running maximum dominates every observable in the list pointwise. -/
theorem le_runningMax_of_mem {α : Type} {value : α → Fraction.Rational} :
    ∀ {values : List (α → Fraction.Rational)},
      value ∈ values → ∀ item, value item ≤ runningMax values item
  | [], h, _ => nomatch h
  | head :: tail, h, item => by
      cases h with
      | head => exact Basic.le_max_left _ _
      | tail _ hTail =>
          exact (le_runningMax_of_mem hTail item).trans
            (Basic.le_max_right _ _)

/-- For any positive threshold, the running maximum crosses the threshold iff some stage crosses it. -/
theorem atLeastEvent_runningMax_eq_unionEvents {α : Type}
    (threshold : Fraction.Rational) (positive : 0 < threshold) :
    ∀ (values : List (α → Fraction.Rational)) (item : α),
      Measure.atLeastEvent threshold (runningMax values) item =
        unionEvents (values.map (Measure.atLeastEvent threshold)) item
  | [], item => by
      have hNotLe : ¬ (threshold ≤ 0) := positive.2
      exact decide_eq_false hNotLe
  | value :: remaining, item => by
      have ih := atLeastEvent_runningMax_eq_unionEvents threshold positive remaining item
      change decide (threshold ≤ max (value item) (runningMax remaining item)) =
        (decide (threshold ≤ value item) ||
          unionEvents (remaining.map (Measure.atLeastEvent threshold)) item)
      rw [← ih]
      change decide (threshold ≤ max (value item) (runningMax remaining item)) =
        (decide (threshold ≤ value item) || decide (threshold ≤ runningMax remaining item))
      by_cases hLeft : threshold ≤ value item
      · have hMax : threshold ≤ max (value item) (runningMax remaining item) :=
          hLeft.trans (Basic.le_max_left _ _)
        rw [decide_eq_true hMax, decide_eq_true hLeft]
        rfl
      · by_cases hRight : threshold ≤ runningMax remaining item
        · have hMax : threshold ≤ max (value item) (runningMax remaining item) :=
            hRight.trans (Basic.le_max_right _ _)
          rw [decide_eq_true hMax, decide_eq_false hLeft, decide_eq_true hRight]
          rfl
        · have hNotMax : ¬ (threshold ≤ max (value item) (runningMax remaining item)) := by
            intro hLe
            cases Basic.le_total (value item) (runningMax remaining item) with
            | inl hOrd =>
                rw [Basic.max_eq_right hOrd] at hLe
                exact hRight hLe
            | inr hOrd =>
                rw [Basic.max_eq_left hOrd] at hLe
                exact hLeft hLe
          rw [decide_eq_false hNotMax, decide_eq_false hLeft, decide_eq_false hRight]
          rfl

private theorem rat_lt_trans {a b c : Fraction.Rational} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨h1.1.trans h2.1, fun h3 => h1.2 (h2.1.trans h3)⟩

private theorem rat_lt_of_not_lt_of_ne {a b : Fraction.Rational}
    (hNotLt : ¬ (a < b)) (hNe : a ≠ b) : b < a := by
  cases Basic.le_total a b with
  | inl hLe =>
      cases Basic.le_total b a with
      | inl hGe => exact False.elim (hNe (Basic.le_antisymm a b hLe hGe))
      | inr _ =>
          have hNotGe : ¬ (b ≤ a) := fun hGe =>
            hNe (Basic.le_antisymm a b hLe hGe)
          exact False.elim (hNotLt ⟨hLe, hNotGe⟩)
  | inr hGe =>
      exact ⟨hGe, fun hLe => hNe (Basic.le_antisymm a b hLe hGe)⟩

private def insertSortedUnique (x : Fraction.Rational) :
    List Fraction.Rational → List Fraction.Rational
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertSortedUnique x ys

private def positiveThresholds {α : Type} (observable : α → Fraction.Rational) :
    List (Weighted α) → List Fraction.Rational
  | [] => []
  | atom :: rest =>
      if 0 < observable atom.item then
        insertSortedUnique (observable atom.item) (positiveThresholds observable rest)
      else
        positiveThresholds observable rest

private def StrictlyIncreasingFrom (prev : Fraction.Rational) :
    List Fraction.Rational → Prop
  | [] => True
  | t :: ts => prev < t ∧ StrictlyIncreasingFrom t ts

private theorem strictlyIncreasingFrom_insertSortedUnique
    (prev x : Fraction.Rational) (hPrevX : prev < x) :
    ∀ ts : List Fraction.Rational,
      StrictlyIncreasingFrom prev ts →
      StrictlyIncreasingFrom prev (insertSortedUnique x ts)
  | [], _ => ⟨hPrevX, trivial⟩
  | y :: ys, ⟨hPrevY, hRest⟩ => by
      by_cases hLt : x < y
      · change StrictlyIncreasingFrom prev
            (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
        rw [ite_eq_left hLt]
        exact ⟨hPrevX, hLt, hRest⟩
      · by_cases hEq : x = y
        · change StrictlyIncreasingFrom prev
              (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
          rw [ite_eq_right hLt, ite_eq_left hEq]
          exact ⟨hPrevY, hRest⟩
        · change StrictlyIncreasingFrom prev
              (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
          rw [ite_eq_right hLt, ite_eq_right hEq]
          exact ⟨hPrevY,
            strictlyIncreasingFrom_insertSortedUnique y x (rat_lt_of_not_lt_of_ne hLt hEq) ys hRest⟩

private theorem strictlyIncreasingFrom_positiveThresholds {α : Type}
    (observable : α → Fraction.Rational) :
    ∀ atoms : List (Weighted α),
      StrictlyIncreasingFrom 0 (positiveThresholds observable atoms)
  | [] => trivial
  | atom :: rest => by
      by_cases hPos : 0 < observable atom.item
      · change StrictlyIncreasingFrom 0
            (if 0 < observable atom.item then
              insertSortedUnique (observable atom.item) (positiveThresholds observable rest)
            else positiveThresholds observable rest)
        rw [ite_eq_left hPos]
        exact strictlyIncreasingFrom_insertSortedUnique 0 (observable atom.item) hPos
          (positiveThresholds observable rest) (strictlyIncreasingFrom_positiveThresholds observable rest)
      · change StrictlyIncreasingFrom 0
            (if 0 < observable atom.item then
              insertSortedUnique (observable atom.item) (positiveThresholds observable rest)
            else positiveThresholds observable rest)
        rw [ite_eq_right hPos]
        exact strictlyIncreasingFrom_positiveThresholds observable rest

private theorem mem_insertSortedUnique_self (x : Fraction.Rational) :
    ∀ ts : List Fraction.Rational, x ∈ insertSortedUnique x ts
  | [] => .head _
  | y :: ys => by
      by_cases hLt : x < y
      · change x ∈ (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
        rw [ite_eq_left hLt]
        exact .head _
      · by_cases hEq : x = y
        · change x ∈ (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
          rw [ite_eq_right hLt, ite_eq_left hEq, hEq]
          exact .head _
        · change x ∈ (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
          rw [ite_eq_right hLt, ite_eq_right hEq]
          exact .tail _ (mem_insertSortedUnique_self x ys)

private theorem mem_insertSortedUnique_of_mem (x z : Fraction.Rational) :
    ∀ {ts : List Fraction.Rational}, z ∈ ts → z ∈ insertSortedUnique x ts
  | [], h => nomatch h
  | y :: ys, h => by
      by_cases hLt : x < y
      · change z ∈ (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
        rw [ite_eq_left hLt]
        exact .tail _ h
      · by_cases hEq : x = y
        · change z ∈ (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
          rw [ite_eq_right hLt, ite_eq_left hEq]
          exact h
        · change z ∈ (if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys)
          rw [ite_eq_right hLt, ite_eq_right hEq]
          cases h with
          | head => exact .head _
          | tail _ hTail => exact .tail _ (mem_insertSortedUnique_of_mem x z hTail)

private theorem mem_positiveThresholds_of_mem {α : Type}
    (observable : α → Fraction.Rational) {atom : Weighted α} :
    ∀ {atoms : List (Weighted α)},
      atom ∈ atoms → 0 < observable atom.item →
      observable atom.item ∈ positiveThresholds observable atoms
  | [], h, _ => nomatch h
  | head :: tail, h, hPos => by
      cases h with
      | head =>
          change observable atom.item ∈
            (if 0 < observable atom.item then
              insertSortedUnique (observable atom.item) (positiveThresholds observable tail)
            else positiveThresholds observable tail)
          rw [ite_eq_left hPos]
          exact mem_insertSortedUnique_self _ _
      | tail _ hTail =>
          have ih := mem_positiveThresholds_of_mem observable hTail hPos
          by_cases hHead : 0 < observable head.item
          · change observable atom.item ∈
              (if 0 < observable head.item then
                insertSortedUnique (observable head.item) (positiveThresholds observable tail)
              else positiveThresholds observable tail)
            rw [ite_eq_left hHead]
            exact mem_insertSortedUnique_of_mem _ _ ih
          · change observable atom.item ∈
              (if 0 < observable head.item then
                insertSortedUnique (observable head.item) (positiveThresholds observable tail)
              else positiveThresholds observable tail)
            rw [ite_eq_right hHead]
            exact ih

private theorem lt_of_strictlyIncreasingFrom_of_mem {prev z : Fraction.Rational} :
    ∀ {ts : List Fraction.Rational},
      StrictlyIncreasingFrom prev ts → z ∈ ts → prev < z
  | [], _, h => nomatch h
  | t :: rest, ⟨hPrevT, hRest⟩, hMem => by
      cases hMem with
      | head => exact hPrevT
      | tail _ hTail => exact rat_lt_trans hPrevT (lt_of_strictlyIncreasingFrom_of_mem hRest hTail)

private def layerSum1 {α : Type} (prev : Fraction.Rational) :
    List Fraction.Rational → (α → Fraction.Rational) → α → Fraction.Rational
  | [], _, _ => 0
  | t :: ts, observable, item =>
      (t - prev) * Distribution.indicator (Measure.atLeastEvent t observable) item +
        layerSum1 t ts observable item

private def layerSum2 {α : Type} (prev : Fraction.Rational) :
    List Fraction.Rational → (α → Fraction.Rational) → α → Fraction.Rational
  | [], _, _ => 0
  | t :: ts, observable, item =>
      (t ^ 2 - prev ^ 2) * Distribution.indicator (Measure.atLeastEvent t observable) item +
        layerSum2 t ts observable item

private theorem layerSum1_eq_zero_of_le {α : Type}
    (observable : α → Fraction.Rational) (item : α) :
    ∀ {prev : Fraction.Rational} {ts : List Fraction.Rational},
      StrictlyIncreasingFrom prev ts →
      observable item ≤ prev →
      layerSum1 prev ts observable item = 0
  | _, [], _, _ => rfl
  | prev, t :: rest, ⟨hPrevT, hRest⟩, hLe => by
      have hNotLe : ¬ (t ≤ observable item) := fun hT => hPrevT.2 (hT.trans hLe)
      have hEv : Measure.atLeastEvent t observable item = false := decide_eq_false hNotLe
      have hInd : Distribution.indicator (Measure.atLeastEvent t observable) item = 0 := by
        simp only [-eq_self, -iff_self, Distribution.indicator, hEv]; rfl
      have hTail := layerSum1_eq_zero_of_le observable item hRest (hLe.trans hPrevT.1)
      change (t - prev) * Distribution.indicator (Measure.atLeastEvent t observable) item +
          layerSum1 t rest observable item = 0
      rw [hInd, hTail]
      ring1

private theorem layerSum2_eq_zero_of_le {α : Type}
    (observable : α → Fraction.Rational) (item : α) :
    ∀ {prev : Fraction.Rational} {ts : List Fraction.Rational},
      StrictlyIncreasingFrom prev ts →
      observable item ≤ prev →
      layerSum2 prev ts observable item = 0
  | _, [], _, _ => rfl
  | prev, t :: rest, ⟨hPrevT, hRest⟩, hLe => by
      have hNotLe : ¬ (t ≤ observable item) := fun hT => hPrevT.2 (hT.trans hLe)
      have hEv : Measure.atLeastEvent t observable item = false := decide_eq_false hNotLe
      have hInd : Distribution.indicator (Measure.atLeastEvent t observable) item = 0 := by
        simp only [-eq_self, -iff_self, Distribution.indicator, hEv]; rfl
      have hTail := layerSum2_eq_zero_of_le observable item hRest (hLe.trans hPrevT.1)
      change (t ^ 2 - prev ^ 2) * Distribution.indicator (Measure.atLeastEvent t observable) item +
          layerSum2 t rest observable item = 0
      rw [hInd, hTail]
      ring1

private theorem layerSum1_eq_sub {α : Type}
    (observable : α → Fraction.Rational) (item : α) :
    ∀ {prev : Fraction.Rational} {ts : List Fraction.Rational},
      StrictlyIncreasingFrom prev ts →
      (observable item = prev ∨ observable item ∈ ts) →
      layerSum1 prev ts observable item = observable item - prev
  | prev, [], _, hMem => by
      cases hMem with
      | inl hEq => rw [hEq]; change (0 : Fraction.Rational) = prev - prev; ring1
      | inr hIn => exact nomatch hIn
  | prev, t :: rest, ⟨hPrevT, hRest⟩, hMem => by
      have hIncAll : StrictlyIncreasingFrom prev (t :: rest) := ⟨hPrevT, hRest⟩
      cases hMem with
      | inl hEq =>
          rw [layerSum1_eq_zero_of_le observable item hIncAll (by rw [hEq]), hEq]
          ring1
      | inr hIn =>
          cases hIn with
          | head =>
              have hEv : Measure.atLeastEvent (observable item) observable item = true :=
                decide_eq_true le_rfl
              have hInd : Distribution.indicator
                  (Measure.atLeastEvent (observable item) observable) item = 1 := by
                simp only [-eq_self, -iff_self, Distribution.indicator, hEv]; rfl
              have hTail := layerSum1_eq_zero_of_le observable item hRest le_rfl
              change (observable item - prev) *
                  Distribution.indicator (Measure.atLeastEvent (observable item) observable) item +
                  layerSum1 (observable item) rest observable item = observable item - prev
              rw [hInd, hTail]
              ring1
          | tail _ hTail =>
              have hGt : t < observable item := lt_of_strictlyIncreasingFrom_of_mem hRest hTail
              have hEv : Measure.atLeastEvent t observable item = true := decide_eq_true hGt.1
              have hInd : Distribution.indicator (Measure.atLeastEvent t observable) item = 1 := by
                simp only [-eq_self, -iff_self, Distribution.indicator, hEv]; rfl
              have ih := layerSum1_eq_sub observable item hRest (Or.inr hTail)
              change (t - prev) * Distribution.indicator (Measure.atLeastEvent t observable) item +
                  layerSum1 t rest observable item = observable item - prev
              rw [hInd, ih]
              ring1

private theorem layerSum2_eq_sub_sq {α : Type}
    (observable : α → Fraction.Rational) (item : α) :
    ∀ {prev : Fraction.Rational} {ts : List Fraction.Rational},
      StrictlyIncreasingFrom prev ts →
      (observable item = prev ∨ observable item ∈ ts) →
      layerSum2 prev ts observable item = observable item ^ 2 - prev ^ 2
  | prev, [], _, hMem => by
      cases hMem with
      | inl hEq => rw [hEq]; change (0 : Fraction.Rational) = prev ^ 2 - prev ^ 2; ring1
      | inr hIn => exact nomatch hIn
  | prev, t :: rest, ⟨hPrevT, hRest⟩, hMem => by
      have hIncAll : StrictlyIncreasingFrom prev (t :: rest) := ⟨hPrevT, hRest⟩
      cases hMem with
      | inl hEq =>
          rw [layerSum2_eq_zero_of_le observable item hIncAll (by rw [hEq]), hEq]
          ring1
      | inr hIn =>
          cases hIn with
          | head =>
              have hEv : Measure.atLeastEvent (observable item) observable item = true :=
                decide_eq_true le_rfl
              have hInd : Distribution.indicator
                  (Measure.atLeastEvent (observable item) observable) item = 1 := by
                simp only [-eq_self, -iff_self, Distribution.indicator, hEv]; rfl
              have hTail := layerSum2_eq_zero_of_le observable item hRest le_rfl
              change (observable item ^ 2 - prev ^ 2) *
                  Distribution.indicator (Measure.atLeastEvent (observable item) observable) item +
                  layerSum2 (observable item) rest observable item = observable item ^ 2 - prev ^ 2
              rw [hInd, hTail]
              ring1
          | tail _ hTail =>
              have hGt : t < observable item := lt_of_strictlyIncreasingFrom_of_mem hRest hTail
              have hEv : Measure.atLeastEvent t observable item = true := decide_eq_true hGt.1
              have hInd : Distribution.indicator (Measure.atLeastEvent t observable) item = 1 := by
                simp only [-eq_self, -iff_self, Distribution.indicator, hEv]; rfl
              have ih := layerSum2_eq_sub_sq observable item hRest (Or.inr hTail)
              change (t ^ 2 - prev ^ 2) *
                  Distribution.indicator (Measure.atLeastEvent t observable) item +
                  layerSum2 t rest observable item = observable item ^ 2 - prev ^ 2
              rw [hInd, ih]
              ring1

private theorem expectation_layerSum2_le_two_mul_layerSum1 {α : Type}
    (distribution : Distribution α)
    (values : List (α → Fraction.Rational)) (terminal : α → Fraction.Rational)
    (transfer : ∀ threshold, 0 < threshold →
      distribution.CrossingTransferFrom (fun _ => true) threshold terminal values) :
    ∀ {prev : Fraction.Rational} (ts : List Fraction.Rational),
      0 ≤ prev →
      StrictlyIncreasingFrom prev ts →
      distribution.expectation (layerSum2 prev ts (runningMax values)) ≤
        2 * distribution.expectation (fun item =>
          layerSum1 prev ts (runningMax values) item * terminal item)
  | prev, [], _, _ => by
      have hLeft : distribution.expectation (layerSum2 prev [] (runningMax values)) = 0 :=
        distribution.expectation_constant 0
      have hRight : distribution.expectation (fun item =>
          layerSum1 prev [] (runningMax values) item * terminal item) = 0 := by
        calc
          distribution.expectation (fun item => (0 : Fraction.Rational) * terminal item) =
              distribution.expectation (fun _ => 0) :=
            distribution.expectation_congr _ _ (fun _ => by ring1)
          _ = 0 := distribution.expectation_constant 0
      rw [hLeft, hRight]
      have hZero : (2 : Fraction.Rational) * 0 = 0 := by decide
      rw [hZero]
  | prev, t :: rest, hPrevNonneg, ⟨hPrevT, hRest⟩ => by
      have hTPos : 0 < t := ⟨hPrevNonneg.trans hPrevT.1, fun hT0 => hPrevT.2 (hT0.trans hPrevNonneg)⟩
      have hDiffNonneg : 0 ≤ t - prev := Arithmetic.sub_nonneg_direct hPrevT.1
      have hTwoDiffNonneg : 0 ≤ 2 * (t - prev) :=
        Arithmetic.mul_nonneg_direct (by decide) hDiffNonneg
      have hSumLe : t + prev ≤ 2 * t := by
        have hAdd : t + prev ≤ t + t := add_le_add le_rfl hPrevT.1
        have hTwoT : t + t = 2 * t := by ring1
        rw [← hTwoT]
        exact hAdd
      have hSqStepLe : t ^ 2 - prev ^ 2 ≤ 2 * (t - prev) * t := by
        have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hSumLe hDiffNonneg
        have hL : (t - prev) * (t + prev) = t ^ 2 - prev ^ 2 := by ring1
        have hR : (t - prev) * (2 * t) = 2 * (t - prev) * t := by ring1
        rw [← hL, ← hR]
        exact hMul
      have hProbNonneg : 0 ≤ distribution.probability (Measure.atLeastEvent t (runningMax values)) := by
        have hEvNonneg := distribution.eventIntegral_nonneg
          (Measure.atLeastEvent t (runningMax values)) (fun _ => 1) (fun _ _ => by decide)
        rw [distribution.eventIntegral_constant] at hEvNonneg
        have hMulOne : distribution.probability (Measure.atLeastEvent t (runningMax values)) * 1 =
            distribution.probability (Measure.atLeastEvent t (runningMax values)) := by ring1
        rw [← hMulOne]
        exact hEvNonneg
      have hRestricted :
          t * distribution.probability (Measure.atLeastEvent t (runningMax values)) ≤
            distribution.eventIntegral (Measure.atLeastEvent t (runningMax values)) terminal := by
        have hRaw := distribution.firstCrossing_restricted_l1 t values terminal (transfer t hTPos)
        have hEvEq := atLeastEvent_runningMax_eq_unionEvents t hTPos values
        have hProbEq :
            distribution.probability (Measure.atLeastEvent t (runningMax values)) =
              distribution.probability (unionEvents (values.map (Measure.atLeastEvent t))) :=
          distribution.probability_congr _ _ hEvEq
        have hIntEq :
            distribution.eventIntegral (Measure.atLeastEvent t (runningMax values)) terminal =
              distribution.eventIntegral (unionEvents (values.map (Measure.atLeastEvent t))) terminal := by
          unfold Distribution.eventIntegral
          exact distribution.expectation_congr _ _ (fun item => by
            unfold Distribution.indicator
            rw [hEvEq item])
        rw [hProbEq, hIntEq]
        exact hRaw
      have hHeadBound :
          (t ^ 2 - prev ^ 2) *
              distribution.probability (Measure.atLeastEvent t (runningMax values)) ≤
            2 * (t - prev) *
              distribution.eventIntegral (Measure.atLeastEvent t (runningMax values)) terminal := by
        have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hSqStepLe hProbNonneg
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hRestricted hTwoDiffNonneg
        have hAssoc : (2 * (t - prev) * t) *
            distribution.probability (Measure.atLeastEvent t (runningMax values)) =
            2 * (t - prev) *
              (t * distribution.probability (Measure.atLeastEvent t (runningMax values))) := by ring1
        rw [hAssoc] at h1
        exact h1.trans h2
      have ih := expectation_layerSum2_le_two_mul_layerSum1 distribution values terminal
        transfer rest hTPos.1 hRest
      have hLeftSplit :
          distribution.expectation (layerSum2 prev (t :: rest) (runningMax values)) =
            (t ^ 2 - prev ^ 2) *
                distribution.probability (Measure.atLeastEvent t (runningMax values)) +
              distribution.expectation (layerSum2 t rest (runningMax values)) := by
        change distribution.expectation (fun item =>
            (t ^ 2 - prev ^ 2) *
              Distribution.indicator (Measure.atLeastEvent t (runningMax values)) item +
              layerSum2 t rest (runningMax values) item) = _
        rw [distribution.expectation_add, distribution.expectation_scale]
        have hIndProb :
            distribution.expectation
                (Distribution.indicator (Measure.atLeastEvent t (runningMax values))) =
              distribution.probability (Measure.atLeastEvent t (runningMax values)) := by
          have hC := distribution.expectation_indicator_mul_constant
            (Measure.atLeastEvent t (runningMax values)) 1
          have hL : distribution.expectation (fun item =>
              Distribution.indicator (Measure.atLeastEvent t (runningMax values)) item * 1) =
              distribution.expectation
                (Distribution.indicator (Measure.atLeastEvent t (runningMax values))) :=
            distribution.expectation_congr _ _ (fun _ => by ring1)
          have hR : distribution.probability (Measure.atLeastEvent t (runningMax values)) * 1 =
              distribution.probability (Measure.atLeastEvent t (runningMax values)) := by ring1
          rw [← hL, hC, hR]
        rw [hIndProb]
      have hRightSplit :
          2 * distribution.expectation (fun item =>
              layerSum1 prev (t :: rest) (runningMax values) item * terminal item) =
            2 * (t - prev) *
                distribution.eventIntegral (Measure.atLeastEvent t (runningMax values)) terminal +
              2 * distribution.expectation (fun item =>
                layerSum1 t rest (runningMax values) item * terminal item) := by
        have hExpand :
            distribution.expectation (fun item =>
                layerSum1 prev (t :: rest) (runningMax values) item * terminal item) =
              (t - prev) *
                  distribution.eventIntegral (Measure.atLeastEvent t (runningMax values)) terminal +
                distribution.expectation (fun item =>
                  layerSum1 t rest (runningMax values) item * terminal item) := by
          calc
            distribution.expectation (fun item =>
                ((t - prev) *
                  Distribution.indicator (Measure.atLeastEvent t (runningMax values)) item +
                  layerSum1 t rest (runningMax values) item) * terminal item) =
                distribution.expectation (fun item =>
                  (t - prev) *
                    (Distribution.indicator (Measure.atLeastEvent t (runningMax values)) item *
                      terminal item) +
                  layerSum1 t rest (runningMax values) item * terminal item) :=
              distribution.expectation_congr _ _ (fun _ => by ring1)
            _ = distribution.expectation (fun item =>
                  (t - prev) *
                    (Distribution.indicator (Measure.atLeastEvent t (runningMax values)) item *
                      terminal item)) +
                distribution.expectation (fun item =>
                  layerSum1 t rest (runningMax values) item * terminal item) :=
              distribution.expectation_add _ _
            _ = (t - prev) *
                  distribution.eventIntegral (Measure.atLeastEvent t (runningMax values)) terminal +
                distribution.expectation (fun item =>
                  layerSum1 t rest (runningMax values) item * terminal item) := by
              rw [distribution.expectation_scale]
              rfl
        rw [hExpand]
        ring1
      rw [hLeftSplit, hRightSplit]
      exact add_le_add hHeadBound ih

/-- Doob's strong L2 maximal inequality for any finite observable list satisfying first-crossing integral transfer
at every positive threshold: `E[(runningMax values)^2] ≤ 4 * E[terminal^2]`.

The proof is entirely rational and constructive via a finite positive threshold grid, exact layer-cake telescoping,
restricted Doob L1 bounds, and nonnegativity of `E[(runningMax values - 2 * terminal)^2]`, requiring no square roots. -/
theorem firstCrossing_strong_l2_maximal {α : Type}
    (distribution : Distribution α)
    (values : List (α → Fraction.Rational)) (terminal : α → Fraction.Rational)
    (transfer : ∀ threshold, 0 < threshold →
      distribution.CrossingTransferFrom (fun _ => true) threshold terminal values) :
    distribution.expectation (fun item => runningMax values item ^ 2) ≤
      4 * distribution.expectation (fun item => terminal item ^ 2) := by
  let M := runningMax values
  let ts := positiveThresholds M distribution.atoms
  have hInc : StrictlyIncreasingFrom 0 ts :=
    strictlyIncreasingFrom_positiveThresholds M distribution.atoms
  have hAtomMem : ∀ atom, atom ∈ distribution.atoms → M atom.item = 0 ∨ M atom.item ∈ ts := by
    intro atom hMem
    have hNonneg : 0 ≤ M atom.item := runningMax_nonneg values atom.item
    by_cases hZero : M atom.item = 0
    · exact Or.inl hZero
    · have hPos : 0 < M atom.item :=
        ⟨hNonneg, fun hLe => hZero (Basic.le_antisymm _ _ hLe hNonneg)⟩
      exact Or.inr (mem_positiveThresholds_of_mem M hMem hPos)
  have hExpSqEq :
      distribution.expectation (fun item => M item ^ 2) =
        distribution.expectation (layerSum2 0 ts M) := by
    apply distribution.expectation_congr_off_zero
    intro atom hMem
    apply Or.inr
    have hEq := layerSum2_eq_sub_sq M atom.item hInc (hAtomMem atom hMem)
    rw [hEq]
    ring1
  have hExpProdEq :
      distribution.expectation (fun item => M item * terminal item) =
        distribution.expectation (fun item => layerSum1 0 ts M item * terminal item) := by
    apply distribution.expectation_congr_off_zero
    intro atom hMem
    apply Or.inr
    have hEq := layerSum1_eq_sub M atom.item hInc (hAtomMem atom hMem)
    dsimp only
    rw [hEq]
    ring1
  have hCrossBound :
      distribution.expectation (fun item => M item ^ 2) ≤
        2 * distribution.expectation (fun item => M item * terminal item) := by
    rw [hExpSqEq, hExpProdEq]
    exact expectation_layerSum2_le_two_mul_layerSum1 distribution values terminal transfer ts
      (Basic.le_refl 0) hInc
  have hSqNonneg :
      0 ≤ distribution.expectation (fun item => (M item - 2 * terminal item) ^ 2) :=
    distribution.expectation_nonneg _ (fun atom _ =>
      Arithmetic.sq_nonneg_direct _)
  have hSqExpand :
      distribution.expectation (fun item => (M item - 2 * terminal item) ^ 2) =
        distribution.expectation (fun item => M item ^ 2) -
          4 * distribution.expectation (fun item => M item * terminal item) +
          4 * distribution.expectation (fun item => terminal item ^ 2) := by
    calc
      distribution.expectation (fun item => (M item - 2 * terminal item) ^ 2) =
          distribution.expectation (fun item =>
            (M item ^ 2 - 4 * (M item * terminal item)) + 4 * terminal item ^ 2) :=
        distribution.expectation_congr _ _ (fun _ => by ring1)
      _ = distribution.expectation (fun item => M item ^ 2 - 4 * (M item * terminal item)) +
          distribution.expectation (fun item => 4 * terminal item ^ 2) :=
        distribution.expectation_add _ _
      _ = (distribution.expectation (fun item => M item ^ 2) -
            distribution.expectation (fun item => 4 * (M item * terminal item))) +
          distribution.expectation (fun item => 4 * terminal item ^ 2) := by
        rw [distribution.expectation_sub]
      _ = distribution.expectation (fun item => M item ^ 2) -
          4 * distribution.expectation (fun item => M item * terminal item) +
          4 * distribution.expectation (fun item => terminal item ^ 2) := by
        rw [distribution.expectation_scale, distribution.expectation_scale]
  rw [hSqExpand] at hSqNonneg
  let A := distribution.expectation (fun item => M item ^ 2)
  let B := distribution.expectation (fun item => M item * terminal item)
  let C := distribution.expectation (fun item => terminal item ^ 2)
  have hTwoA : 2 * A ≤ 4 * B := by
    have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hCrossBound (by decide : (0 : Fraction.Rational) ≤ 2)
    have hR : (2 : Fraction.Rational) * (2 * B) = 4 * B := by ring1
    rw [hR] at hMul
    exact hMul
  have hAdd := add_le_add hTwoA hSqNonneg
  have hL : 2 * A + 0 = 2 * A := by ring1
  have hR : 4 * B + (A - 4 * B + 4 * C) = A + 4 * C := by ring1
  rw [hL, hR] at hAdd
  have hSub := add_le_add hAdd (Basic.le_refl (-A))
  have hL2 : 2 * A + -A = A := by ring1
  have hR2 : (A + 4 * C) + -A = 4 * C := by ring1
  rw [hL2, hR2] at hSub
  exact hSub

/-- Doob's strong L2 maximal inequality for the canonical conditional-expectation martingale of any observable:
`E[(runningMaxAbs (filtration.conditionalExpectationValues terminal))^2] ≤ 4 * E[terminal^2]`. -/
theorem conditionalExpectation_strong_l2_maximal {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    (filtration : Filtration distribution finest)
    (terminal : α → Fraction.Rational) :
    distribution.expectation (fun item =>
        runningMaxAbs (filtration.conditionalExpectationValues terminal) item ^ 2) ≤
      4 * distribution.expectation (fun item => terminal item ^ 2) := by
  have hBound := firstCrossing_strong_l2_maximal distribution
    ((filtration.conditionalExpectationValues terminal).map absObservable)
    (absObservable terminal)
    (fun threshold _ => filtration.canonicalAbsCrossingTransfer terminal threshold)
  have hSqEq :
      distribution.expectation (fun item => absObservable terminal item ^ 2) =
        distribution.expectation (fun item => terminal item ^ 2) :=
    distribution.expectation_congr _ _ (fun item => absObservable_sq terminal item)
  rw [hSqEq] at hBound
  exact hBound

/-- Doob's strong L2 maximal inequality for the running nonnegative maximum of the canonical conditional-expectation
martingale. -/
theorem conditionalExpectation_nonneg_strong_l2_maximal {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    (filtration : Filtration distribution finest)
    (terminal : α → Fraction.Rational) :
    distribution.expectation (fun item =>
        runningMax (filtration.conditionalExpectationValues terminal) item ^ 2) ≤
      4 * distribution.expectation (fun item => terminal item ^ 2) :=
  firstCrossing_strong_l2_maximal distribution
    (filtration.conditionalExpectationValues terminal) terminal
    (fun threshold _ => filtration.canonicalCrossingTransfer terminal threshold)

namespace Martingale

/-- Doob's strong L2 maximal inequality for any finite martingale:
`E[(runningMaxAbs martingale.values)^2] ≤ 4 * E[terminalValue^2]`, with no sign or cellwise hypothesis on the
terminal observable. -/
theorem strong_l2_maximal {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    {filtration : Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue) :
    distribution.expectation (fun item => runningMaxAbs martingale.values item ^ 2) ≤
      4 * distribution.expectation (fun item => terminalValue item ^ 2) := by
  have hBound := firstCrossing_strong_l2_maximal distribution
    (martingale.values.map absObservable)
    (absObservable terminalValue)
    (fun threshold _ => martingale.absCrossingTransfer threshold)
  have hSqEq :
      distribution.expectation (fun item => absObservable terminalValue item ^ 2) =
        distribution.expectation (fun item => terminalValue item ^ 2) :=
    distribution.expectation_congr _ _ (fun item => absObservable_sq terminalValue item)
  rw [hSqEq] at hBound
  exact hBound

/-- Doob's strong L2 maximal inequality for the running nonnegative maximum of any finite martingale. -/
theorem nonneg_strong_l2_maximal {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    {filtration : Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue) :
    distribution.expectation (fun item => runningMax martingale.values item ^ 2) ≤
      4 * distribution.expectation (fun item => terminalValue item ^ 2) :=
  firstCrossing_strong_l2_maximal distribution martingale.values terminalValue
    (fun threshold _ => martingale.crossingTransfer threshold)

private theorem unionEvents_append {α : Type} :
    ∀ (left right : List (α → Bool)) (item : α),
      unionEvents (left ++ right) item = (unionEvents left item || unionEvents right item)
  | [], right, item => by
      simp only [-eq_self, -iff_self, List.nil_append, unionEvents, Bool.false_or]; rfl
  | head :: tail, right, item => by
      simp only [-eq_self, -iff_self, List.cons_append, unionEvents, unionEvent,
        unionEvents_append tail right item, Bool.or_assoc]; rfl

private theorem martingale_values_sq_implies_secondMoment {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    {filtration : Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue) :
    ∀ (upper : α → Fraction.Rational),
      (∀ item, finest.conditionalExpectation upper item = terminalValue item) →
      ∀ (threshold : Fraction.Rational),
        EventImpliesOn distribution.atoms
          (unionEvents (martingale.values.map fun value =>
            Measure.atLeastEvent threshold (fun item => value item ^ 2)))
          (unionEvents
            ((filtration.conditionalExpectationValues (fun item => upper item ^ 2)).map
              (Measure.atLeastEvent threshold))) := by
  induction martingale with
  | base partition value =>
      intro upper hStep threshold atom member selected
      have hSq : threshold ≤ value atom.item ^ 2 := by
        have hTrue : Measure.atLeastEvent threshold (fun item => value item ^ 2) atom.item = true := by
          simpa only [-eq_self, -iff_self, values, List.map_cons, List.map_nil,
            unionEvents, unionEvent, Bool.or_false] using selected
        exact of_decide_eq_true hTrue
      rw [← hStep atom.item] at hSq
      have hUpper : threshold ≤
          partition.conditionalExpectation (fun item => upper item ^ 2) atom.item :=
        hSq.trans (partition.conditionalExpectation_sq_le upper atom member)
      have hDec : Measure.atLeastEvent threshold
          (partition.conditionalExpectation (fun item => upper item ^ 2)) atom.item = true :=
        decide_eq_true hUpper
      simp only [-eq_self, -iff_self, conditionalExpectationValues, Filtration.partitions,
        List.map_cons, List.map_nil, unionEvents, unionEvent, hDec, Bool.true_or]; rfl
  | @extend coarse earlier coarseValue past fine refinement fineValue step ih =>
      intro upper hStep threshold atom member selected
      have hCoarseStep : ∀ item, coarse.conditionalExpectation upper item = coarseValue item := by
        intro item
        calc
          coarse.conditionalExpectation upper item =
              coarse.conditionalExpectation (fine.conditionalExpectation upper) item :=
            (refinement.conditionalExpectation_tower upper item).symm
          _ = coarse.conditionalExpectation fineValue item :=
            coarse.conditionalExpectation_congr _ _ hStep item
          _ = coarseValue item := step item
      have hSelectedSplit :
          unionEvents (past.values.map fun value =>
              Measure.atLeastEvent threshold (fun item => value item ^ 2)) atom.item = true ∨
            Measure.atLeastEvent threshold (fun item => fineValue item ^ 2) atom.item = true := by
        change unionEvents ((past.values ++ [fineValue]).map fun value =>
            Measure.atLeastEvent threshold (fun item => value item ^ 2)) atom.item = true at selected
        rw [Map.map_append, unionEvents_append] at selected
        cases hLeft : unionEvents (past.values.map fun value =>
            Measure.atLeastEvent threshold (fun item => value item ^ 2)) atom.item
        · have hRight : unionEvents ([fineValue].map fun value =>
              Measure.atLeastEvent threshold (fun item => value item ^ 2)) atom.item = true := by
            simpa only [-eq_self, -iff_self, hLeft, Bool.false_or] using selected
          exact Or.inr (by
            simpa only [-eq_self, -iff_self, List.map_cons, List.map_nil, unionEvents,
              unionEvent, Bool.or_false] using hRight)
        · exact Or.inl rfl
      rw [conditionalExpectationValues_extend, Map.map_append, unionEvents_append]
      cases hSelectedSplit with
      | inl hPast =>
          have hPastUpper := ih upper hCoarseStep threshold atom member hPast
          rw [hPastUpper]
          rfl
      | inr hFine =>
          have hSq : threshold ≤ fineValue atom.item ^ 2 := of_decide_eq_true hFine
          rw [← hStep atom.item] at hSq
          have hUpper : threshold ≤
              fine.conditionalExpectation (fun item => upper item ^ 2) atom.item :=
            hSq.trans (fine.conditionalExpectation_sq_le upper atom member)
          have hDec : Measure.atLeastEvent threshold
              (fine.conditionalExpectation (fun item => upper item ^ 2)) atom.item = true :=
            decide_eq_true hUpper
          have hTailTrue :
              unionEvents ([fine.conditionalExpectation (fun item => upper item ^ 2)].map
                (Measure.atLeastEvent threshold)) atom.item = true := by
            simp only [-eq_self, -iff_self, List.map_cons, List.map_nil, unionEvents,
              unionEvent, hDec, Bool.true_or]; rfl
          rw [hTailTrue, Bool.or_true]

/-- Weak powered-L2 maximal inequality directly on any finite martingale: a positive squared threshold times the
probability that some stage square reaches that threshold is bounded by the terminal second moment. -/
theorem poweredL2_maximal {α : Type}
    {distribution : Distribution α}
    {finest : PositiveEventPartition distribution}
    {filtration : Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) (positive : 0 < threshold) :
    threshold * distribution.probability
        (unionEvents (martingale.values.map fun value =>
          Measure.atLeastEvent threshold (fun item => value item ^ 2))) ≤
      distribution.expectation (fun item => terminalValue item ^ 2) := by
  cases martingale with
  | base partition _ =>
      have hTransfer : distribution.CrossingTransferFrom (fun _ => true) threshold
          (fun item => terminalValue item ^ 2) [fun item => terminalValue item ^ 2] := ⟨le_rfl, trivial⟩
      exact distribution.firstCrossing_l1_maximal threshold positive
        [fun item => terminalValue item ^ 2] (fun item => terminalValue item ^ 2)
        (fun atom _ => Arithmetic.sq_nonneg_direct (terminalValue atom.item))
        hTransfer
  | @extend coarse earlier coarseValue past fine refinement _ step =>
      let terminalSq : α → Fraction.Rational := fun item => terminalValue item ^ 2
      let upperList : List (α → Fraction.Rational) :=
        earlier.conditionalExpectationValues terminalSq ++ [terminalSq]
      have hTransfer :
          distribution.CrossingTransferFrom (fun _ => true) threshold terminalSq upperList :=
        distribution.crossingTransferFrom_append (fun _ => true) threshold terminalSq
          (earlier.conditionalExpectationValues terminalSq) [terminalSq]
          (earlier.canonicalCrossingTransfer terminalSq threshold) ⟨le_rfl, trivial⟩
      have hDoob := distribution.firstCrossing_l1_maximal threshold positive upperList terminalSq
        (fun atom _ => Arithmetic.sq_nonneg_direct (terminalValue atom.item)) hTransfer
      have hImplies : EventImpliesOn distribution.atoms
          (unionEvents ((past.values ++ [terminalValue]).map fun value =>
            Measure.atLeastEvent threshold (fun item => value item ^ 2)))
          (unionEvents (upperList.map (Measure.atLeastEvent threshold))) := by
        intro atom member selected
        rw [Map.map_append, unionEvents_append] at selected
        change unionEvents ((earlier.conditionalExpectationValues terminalSq ++ [terminalSq]).map
          (Measure.atLeastEvent threshold)) atom.item = true
        rw [Map.map_append, unionEvents_append]
        cases hLeft : unionEvents (past.values.map fun value =>
            Measure.atLeastEvent threshold (fun item => value item ^ 2)) atom.item
        · have hRight : unionEvents ([terminalValue].map fun value =>
              Measure.atLeastEvent threshold (fun item => value item ^ 2)) atom.item = true := by
            simpa only [-eq_self, -iff_self, hLeft, Bool.false_or] using selected
          have hRightUpper : unionEvents ([terminalSq].map
              (Measure.atLeastEvent threshold)) atom.item = true := hRight
          rw [hRightUpper, Bool.or_true]
        · have hPastUpper :=
            martingale_values_sq_implies_secondMoment past terminalValue step threshold atom member hLeft
          rw [hPastUpper]
          rfl
      have hProbLe := eventWeight_mono hImplies
      have hScaled :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct hProbLe positive.le
      exact hScaled.trans hDoob

end Martingale

end Filtration

end Purelib.Measure

end
