module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Transport strict coordinate gaps along operational equivalences

The original selected state and replacement channel each receive one finite
request. Their actual comparison pays the complete reading error before a
positive fraction of the original gap is transported to the replacement.
-/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Equivalence.Observation (Reading Request)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The common finite comparison cost for two paid reading allowances and one comparison target. -/
@[expose] def transportCost : Rational := 32 * 2 + 4

/-- The finite comparison cost is positive. -/
theorem transportCost_positive : 0 < transportCost := by
  have thirtyTwo : (0 : Rational) < 32 := Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.mul_pos_direct thirtyTwo (by decide)) (by decide)

/-- The common finite request pays a quarter of the original real-coordinate gap. -/
@[expose] def transportBudget (gap : Rational) : Rational := (gap / 4) ^ 2 / transportCost

/-- A positive original gap gives a positive request and comparison target. -/
theorem transportBudget_positive {gap : Rational} (positive : 0 < gap) : 0 < transportBudget gap :=
  Fraction.Order.Field.div_pos_direct
    (Arithmetic.pow_pos_direct (Bounds.Quarter.quarter_pos positive) 2) transportCost_positive

/-- The reading and comparison error costs fit exactly inside the quarter-gap square. -/
theorem transportBudget_paid (gap : Rational) :
    32 * (transportBudget gap + transportBudget gap) + 4 * transportBudget gap = (gap / 4) ^ 2 := by
  calc
    _ = transportBudget gap * transportCost := by unfold transportCost; ring1
    _ = (gap / 4) ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ transportCost_positive.ne'

/-- The two actual requests and operational comparison for replacing one retained endpoint.

The source request starts from the original selected source state. The target
request starts from the original replacement name. All requests and the
comparison share the same gap-indexed finite accuracy target.
-/
structure Alignment (source target : CoherentNamed) (state : source.name.process.State)
    (gap : Rational) (positive : 0 < gap) (equivalent : NamedEquivalent source.name target.name) where
  /-- The original selected source, based at its actual retained state. -/
  sourceRequest : Request (source.based state) (transportBudget gap)
  /-- The source request is the original finite request on the based source. -/
  source_eq : sourceRequest = Request.build (source.based state) (transportBudget gap)
    (transportBudget_positive positive)
  /-- The replacement channel's actual finite request. -/
  targetRequest : Request target (transportBudget gap)
  /-- The replacement request is computed on the unchanged original target. -/
  target_eq : targetRequest = Request.build target (transportBudget gap) (transportBudget_positive positive)
  /-- The comparison between the based original source and the unchanged target. -/
  comparison : Equivalence.Comparison (Name.Sampling.approximation (source.based state).name)
    (Name.Sampling.approximation target.name) 0 0 (transportBudget gap)
  /-- The comparison is the supplied equivalence transported through the original basing operation. -/
  comparison_eq : comparison = ((source.basedEquivalent state).symm.trans equivalent).compare
    0 0 (transportBudget gap) (transportBudget_positive positive)

constructive_injectivity Alignment

/-- Compute the original paired requests and operational comparison once. -/
def align (source target : CoherentNamed) (state : source.name.process.State)
    (gap : Rational) (positive : 0 < gap) (equivalent : NamedEquivalent source.name target.name) :
    Alignment source target state gap positive equivalent :=
  { sourceRequest := Request.build (source.based state) (transportBudget gap) (transportBudget_positive positive)
    source_eq := rfl
    targetRequest := Request.build target (transportBudget gap) (transportBudget_positive positive)
    target_eq := rfl
    comparison := ((source.basedEquivalent state).symm.trans equivalent).compare
      0 0 (transportBudget gap) (transportBudget_positive positive)
    comparison_eq := rfl }

namespace Alignment

/-- Every replacement candidate at the retained target state stays within the paid quarter-gap square. -/
theorem close {source target : CoherentNamed} {state : source.name.process.State}
    {gap : Rational} {positive : 0 < gap} {equivalent : NamedEquivalent source.name target.name}
    (alignment : Alignment source target state gap positive equivalent) {value : Canonical}
    (possible : target.name.process.Possible alignment.targetRequest.reading.state value) :
    Basic.normSq (alignment.sourceRequest.reading.value - value) ≤ (gap / 4) ^ 2 := by
  let candidate := Reading.retain target alignment.targetRequest.reading.state value possible
  have bounded := Reading.distance_le alignment.sourceRequest.reading candidate
    (transportBudget_positive positive) (transportBudget_positive positive)
    alignment.sourceRequest.allowance_lt alignment.targetRequest.allowance_lt alignment.comparison
  exact bounded.trans_eq (transportBudget_paid gap)

/-- The retained replacement state preserves candidates from its original named state. -/
theorem targetPersists {source target : CoherentNamed} {state : source.name.process.State}
    {gap : Rational} {positive : 0 < gap} {equivalent : NamedEquivalent source.name target.name}
    (alignment : Alignment source target state gap positive equivalent) {value : Canonical}
    (possible : target.name.process.Possible alignment.targetRequest.reading.state value) :
    target.name.process.Possible target.name.state value := by
  rewrite [alignment.targetRequest.state_eq] at possible
  exact target.name.process.refine_persists _ _ _ possible

end Alignment

/-- One quarter of a positive gap is at most the gap after its quarter is paid. -/
private theorem quarter_le_after {gap : Rational} (positive : 0 < gap) : gap / 4 ≤ gap - gap / 4 := by
  have quarter := (Bounds.Quarter.quarter_pos positive).le
  have nonnegative := Arithmetic.add_le_add_direct quarter quarter
  have shifted := Arithmetic.add_le_add_right_direct nonnegative (gap / 4)
  calc
    gap / 4 = (0 + 0) + gap / 4 := by ring1
    _ ≤ (gap / 4 + gap / 4) + gap / 4 := shifted
    _ = (gap / 4) * 4 - gap / 4 := by ring1
    _ = gap - gap / 4 := by rewrite [Fraction.Field.div_mul_cancel_of_ne gap 4 (by decide)]; rfl

/-- Replace the first endpoint through the supplied operational equivalence.

The returned alignment retains its actual requests and comparison. The new
strict relation uses the target request's original state, the unchanged
second state, and one quarter of the original positive gap.
-/
def replaceFirst {first second target : CoherentNamed} (original : Strict first second)
    (equivalent : NamedEquivalent first.name target.name) :
    (aligned : Alignment first target original.firstState original.gap original.positive equivalent) ×
      { result : Strict target second // result.firstState = aligned.targetRequest.reading.state ∧
        result.secondState = original.secondState ∧ result.gap = original.gap / 4 } := by
  let aligned := align first target original.firstState original.gap original.positive equivalent
  let result : Strict target second := by
    refine ⟨aligned.targetRequest.reading.state, aligned.targetPersists, original.secondState,
      original.secondPersists, original.gap / 4, Bounds.Quarter.quarter_pos original.positive, ?_⟩
    intro x y firstPossible secondPossible
    have sourcePossible : first.name.process.Possible original.firstState aligned.sourceRequest.reading.value :=
      aligned.sourceRequest.reading.state.persists aligned.sourceRequest.reading.possible
    have bound := original.lower sourcePossible secondPossible
    have square := (Coordinates.re_sub_sq_le_basic_normSq aligned.sourceRequest.reading.value x).trans
      (aligned.close firstPossible)
    have lower := (Bounds.Square.signed_bounds_of_sq_le_sq
      (Bounds.Quarter.quarter_pos original.positive).le square).1
    have combined := Arithmetic.add_le_add_direct bound lower
    calc
      original.gap / 4 ≤ original.gap - original.gap / 4 := quarter_le_after original.positive
      _ = original.gap + -(original.gap / 4) := by ring1
      _ ≤ (y.re - aligned.sourceRequest.reading.value.re) +
          (aligned.sourceRequest.reading.value.re - x.re) := combined
      _ = y.re - x.re := by ring1
  exact ⟨aligned, ⟨result, rfl, rfl, rfl⟩⟩

/-- Replace the second endpoint through the supplied operational equivalence.

The returned alignment retains its actual requests and comparison. The new
strict relation uses the unchanged first state, the target request's original
state, and one quarter of the original positive gap.
-/
def replaceSecond {first second target : CoherentNamed} (original : Strict first second)
    (equivalent : NamedEquivalent second.name target.name) :
    (aligned : Alignment second target original.secondState original.gap original.positive equivalent) ×
      { result : Strict first target // result.firstState = original.firstState ∧
        result.secondState = aligned.targetRequest.reading.state ∧ result.gap = original.gap / 4 } := by
  let aligned := align second target original.secondState original.gap original.positive equivalent
  let result : Strict first target := by
    refine ⟨original.firstState, original.firstPersists, aligned.targetRequest.reading.state,
      aligned.targetPersists, original.gap / 4, Bounds.Quarter.quarter_pos original.positive, ?_⟩
    intro x y firstPossible secondPossible
    have sourcePossible : second.name.process.Possible original.secondState aligned.sourceRequest.reading.value :=
      aligned.sourceRequest.reading.state.persists aligned.sourceRequest.reading.possible
    have bound := original.lower firstPossible sourcePossible
    have square := (Coordinates.re_sub_sq_le_basic_normSq aligned.sourceRequest.reading.value y).trans
      (aligned.close secondPossible)
    have upper := (Bounds.Square.signed_bounds_of_sq_le_sq
      (Bounds.Quarter.quarter_pos original.positive).le square).2
    have combined := Arithmetic.sub_le_sub_direct bound upper
    calc
      original.gap / 4 ≤ original.gap - original.gap / 4 := quarter_le_after original.positive
      _ ≤ (aligned.sourceRequest.reading.value.re - x.re) -
          (aligned.sourceRequest.reading.value.re - y.re) := combined
      _ = y.re - x.re := by ring1
  exact ⟨aligned, ⟨result, rfl, rfl, rfl⟩⟩

/-- Replace the lower channel when every new candidate has an old candidate within the stated upward displacement.

The original upper state persists and the certified one-sided displacement is subtracted from the gap. -/
def replaceFirstWithin {first second target : CoherentNamed} (original : Strict first second)
    (state : target.name.process.State)
    (persists : ∀ {z}, target.name.process.Possible state z → target.name.process.Possible target.name.state z)
    {error : Rational} (paid : error < original.gap)
    (near : ∀ {z}, target.name.process.Possible state z →
      ∃ x, first.name.process.Possible original.firstState x ∧ z.re - x.re ≤ error) : Strict target second := by
  refine ⟨state, persists, original.secondState, original.secondPersists, original.gap - error,
    Arithmetic.sub_pos_direct paid, ?_⟩
  intro z y hz hy
  obtain ⟨x, hx, move⟩ := near hz
  exact (Arithmetic.sub_le_sub_direct (original.lower hx hy) move).trans_eq (by ring1)

/-- Replace the upper channel when each new candidate has an old candidate within the stated downward displacement. -/
def replaceSecondWithin {first second target : CoherentNamed} (original : Strict first second)
    (state : target.name.process.State)
    (persists : ∀ {z}, target.name.process.Possible state z → target.name.process.Possible target.name.state z)
    {error : Rational} (paid : error < original.gap)
    (near : ∀ {z}, target.name.process.Possible state z →
      ∃ y, second.name.process.Possible original.secondState y ∧ y.re - z.re ≤ error) : Strict first target := by
  refine ⟨original.firstState, original.firstPersists, state, persists, original.gap - error,
    Arithmetic.sub_pos_direct paid, ?_⟩
  intro x z hx hz
  obtain ⟨y, hy, move⟩ := near hz
  exact (Arithmetic.sub_le_sub_direct (original.lower hx hy) move).trans_eq (by ring1)

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The paid alignment and resulting strict order from replacing the original first channel. -/
abbrev FirstResult {first second target : CoherentNamed} (original : Strict first second)
    (equivalent : NamedEquivalent first.name target.name) :=
  (aligned : Alignment first target original.firstState original.gap original.positive equivalent) ×
    { result : Strict target second // result.firstState = aligned.targetRequest.reading.state ∧
      result.secondState = original.secondState ∧ result.gap = original.gap / 4 }

/-- The paid alignment and resulting strict order from replacing the original second channel. -/
abbrev SecondResult {first second target : CoherentNamed} (original : Strict first second)
    (equivalent : NamedEquivalent second.name target.name) :=
  (aligned : Alignment second target original.secondState original.gap original.positive equivalent) ×
    { result : Strict first target // result.firstState = original.firstState ∧
      result.secondState = aligned.targetRequest.reading.state ∧ result.gap = original.gap / 4 }

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Compose a weak lower bound with a strict bound on the same original middle channel. -/
inductive WeakThenStrict {lower middle upper : CoherentNamed} (after : Strict middle upper) :
    (Strict lower middle ⊕ NamedEquivalent lower.name middle.name) → Type 1 where
  /-- The strict branch uses the original coherent strict composition. -/
  | strict (before : Strict lower middle) (result : Strict lower upper)
      (computed : result = before.trans after) : WeakThenStrict after (.inl before)
  /-- The equality branch retains the exact paid replacement of the middle channel. -/
  | equal (before : NamedEquivalent lower.name middle.name) (paid : Strict.FirstResult after before.symm)
      (computed : paid = after.replaceFirst before.symm) : WeakThenStrict after (.inr before)

constructive_injectivity WeakThenStrict

/-- Compose a strict bound with a weak upper bound on the same original middle channel. -/
inductive StrictThenWeak {lower middle upper : CoherentNamed} (before : Strict lower middle) :
    (Strict middle upper ⊕ NamedEquivalent middle.name upper.name) → Type 1 where
  /-- The strict branch uses the original coherent strict composition. -/
  | strict (after : Strict middle upper) (result : Strict lower upper)
      (computed : result = before.trans after) : StrictThenWeak before (.inl after)
  /-- The equality branch retains the exact paid replacement of the middle channel. -/
  | equal (after : NamedEquivalent middle.name upper.name) (paid : Strict.SecondResult before after)
      (computed : paid = before.replaceSecond after) : StrictThenWeak before (.inr after)

constructive_injectivity StrictThenWeak

namespace WeakThenStrict

/-- Compose the supplied weak branch and strict witness once, preserving any paid alignment. -/
def build {lower middle upper : CoherentNamed} (after : Strict middle upper) :
    (before : Strict lower middle ⊕ NamedEquivalent lower.name middle.name) → WeakThenStrict after before
  | .inl before => .strict before (before.trans after) rfl
  | .inr before => .equal before (after.replaceFirst before.symm) rfl

/-- Read the resulting strict bound from the same retained composition. -/
def bound {lower middle upper : CoherentNamed} {after : Strict middle upper}
    {before : Strict lower middle ⊕ NamedEquivalent lower.name middle.name}
    (retained : WeakThenStrict after before) : Strict lower upper :=
  match retained with
  | .strict _ result _ => result
  | .equal _ paid _ => paid.2.val

end WeakThenStrict

namespace StrictThenWeak

/-- Compose the supplied strict witness and weak branch once, preserving any paid alignment. -/
def build {lower middle upper : CoherentNamed} (before : Strict lower middle) :
    (after : Strict middle upper ⊕ NamedEquivalent middle.name upper.name) → StrictThenWeak before after
  | .inl after => .strict after (before.trans after) rfl
  | .inr after => .equal after (before.replaceSecond after) rfl

/-- Read the resulting strict bound from the same retained composition. -/
def bound {lower middle upper : CoherentNamed} {before : Strict lower middle}
    {after : Strict middle upper ⊕ NamedEquivalent middle.name upper.name}
    (retained : StrictThenWeak before after) : Strict lower upper :=
  match retained with
  | .strict _ result _ => result
  | .equal _ paid _ => paid.2.val

end StrictThenWeak

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Compose two witnessed weak bounds on the same original middle channel. -/
inductive WeakThenWeak {first middle last : CoherentNamed} :
    (Strict first middle ⊕ NamedEquivalent first.name middle.name) →
    (Strict middle last ⊕ NamedEquivalent middle.name last.name) → Type 1 where
  /-- A strict second bound uses the retained weak-then-strict composition. -/
  | rightStrict (before : Strict first middle ⊕ NamedEquivalent first.name middle.name)
      (after : Strict middle last) (paid : WeakThenStrict after before)
      (computed : paid = WeakThenStrict.build after before) : WeakThenWeak before (.inl after)
  /-- A strict first bound and equal second endpoint retain their paid replacement. -/
  | leftStrict (before : Strict first middle) (after : NamedEquivalent middle.name last.name)
      (paid : StrictThenWeak before (.inr after)) (computed : paid = StrictThenWeak.build before (.inr after)) :
      WeakThenWeak (.inl before) (.inr after)
  /-- Equal endpoints retain their original composed equivalence. -/
  | bothEqual (before : NamedEquivalent first.name middle.name) (after : NamedEquivalent middle.name last.name)
      (result : NamedEquivalent first.name last.name) (computed : result = before.trans after) :
      WeakThenWeak (.inr before) (.inr after)

constructive_injectivity WeakThenWeak

namespace WeakThenWeak

/-- Compose the supplied weak branches once and retain the exact paid operation. -/
def build {first middle last : CoherentNamed}
    (before : Strict first middle ⊕ NamedEquivalent first.name middle.name)
    (after : Strict middle last ⊕ NamedEquivalent middle.name last.name) : WeakThenWeak before after :=
  match before, after with
  | before, .inl strict => .rightStrict before strict (WeakThenStrict.build strict before) rfl
  | .inl strict, .inr equal => .leftStrict strict equal (StrictThenWeak.build strict (.inr equal)) rfl
  | .inr first, .inr second => .bothEqual first second (first.trans second) rfl

/-- Read the weak bound from the same retained composition. -/
def bound {first middle last : CoherentNamed}
    {before : Strict first middle ⊕ NamedEquivalent first.name middle.name}
    {after : Strict middle last ⊕ NamedEquivalent middle.name last.name}
    (retained : WeakThenWeak before after) : Strict first last ⊕ NamedEquivalent first.name last.name :=
  match retained with
  | .rightStrict _ _ paid _ => .inl paid.bound
  | .leftStrict _ _ paid _ => .inl paid.bound
  | .bothEqual _ _ equal _ => .inr equal

end WeakThenWeak
end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

end
