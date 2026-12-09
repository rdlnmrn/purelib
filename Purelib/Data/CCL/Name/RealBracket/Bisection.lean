module

public import Purelib.Data.CCL.Name.RealBracket
public import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Bisection of real coherent names with certified midpoint comparisons. -/

public section
namespace Purelib.Data.CCL.Name.RealBracket.Bisection

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Interval.Bisection

/-- Opposite endpoint signs, including their orientation and the original strict comparison data. -/
abbrev Signs (value : Rational → CoherentNamed) (target : CoherentNamed) (range : Bounds) :=
  (Strict (value range.lower) target × Strict target (value range.upper)) ⊕
    (Strict target (value range.lower) × Strict (value range.upper) target)

/-- At each rational input return an exact hit or the direction of strict separation from the target. -/
abbrev Comparison (value : Rational → CoherentNamed) (target : CoherentNamed) :=
  (x : Rational) → NamedEquivalent (value x).name target.name ⊕ (Strict (value x) target ⊕ Strict target (value x))

/-- A retained exact solution or a signed subinterval of the original search interval. -/
inductive Stage (value : Rational → CoherentNamed) (target : CoherentNamed) (span : Bounds) where
  /-- The displayed rational attains the target and belongs to the original interval. -/
  | hit (point : Rational) (inside : span.Contains point) (same : NamedEquivalent (value point).name target.name)
  /-- The displayed subinterval retains its two endpoint comparisons. -/
  | bracket (range : Bounds) (inside : range.Refines span) (signs : Signs value target range)

constructive_injectivity Stage

variable {value : Rational → CoherentNamed} {target : CoherentNamed} {span : Bounds}

/-- Start from the two supplied comparisons on the original interval. -/
@[expose] def start (signs : Signs value target span) : Stage value target span :=
  .bracket span ⟨le_rfl, le_rfl⟩ signs

namespace Stage

/-- The current enclosure is a singleton as soon as an exact midpoint is found. -/
@[expose] def enclosure : Stage value target span → Bounds
  | .hit q _ _ => ⟨q, q, le_rfl⟩
  | .bracket sub _ _ => sub

/-- Read the current rational sample at the lower endpoint of the saved enclosure. -/
@[expose] def point (s : Stage value target span) : Rational := s.enclosure.lower

/-- Every sample belongs to the original search interval. -/
theorem point_in (s : Stage value target span) : span.Contains s.point := by
  cases s with
  | hit _ inside _ => exact inside
  | bracket range within _ => exact ⟨within.1, range.valid.trans within.2⟩

/-- Compare the midpoint of an active interval and retain the appropriate old endpoint.
An exact stage returns its saved witness without another comparison. -/
@[expose] def step (s : Stage value target span) (classify : Comparison value target) : Stage value target span :=
  match s with
  | .hit q inside same => .hit q inside same
  | .bracket sub within signs =>
    have lower := lower_le_midpoint sub
    have upper := midpoint_le_upper sub
    match classify (midpoint sub) with
    | .inl same => .hit (midpoint sub) ⟨within.1.trans lower, upper.trans within.2⟩ same
    | .inr (.inl below) =>
      match signs with
      | .inl ⟨_, above⟩ => .bracket (rightHalf sub) ⟨within.1.trans lower, within.2⟩ (.inl ⟨below, above⟩)
      | .inr ⟨above, _⟩ => .bracket (leftHalf sub) ⟨within.1, upper.trans within.2⟩ (.inr ⟨above, below⟩)
    | .inr (.inr above) =>
      match signs with
      | .inl ⟨below, _⟩ => .bracket (leftHalf sub) ⟨within.1, upper.trans within.2⟩ (.inl ⟨below, above⟩)
      | .inr ⟨_, below⟩ => .bracket (rightHalf sub) ⟨within.1.trans lower, within.2⟩ (.inr ⟨above, below⟩)

/-- A midpoint comparison preserves containment and at least halves the current width. -/
theorem step_bounds (s : Stage value target span) (classify : Comparison value target) :
    (s.step classify).enclosure.Refines s.enclosure ∧ (s.step classify).enclosure.width ≤ s.enclosure.width / 2 := by
  cases s with
  | hit q inside same =>
    refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
    change q - q ≤ (q - q) / 2
    rw [show q - q = 0 by ring1, Fraction.Field.zero_div_direct]
  | bracket sub within signs =>
    dsimp only [step]
    cases classify (midpoint sub) with
    | inl same =>
      refine ⟨⟨lower_le_midpoint sub, midpoint_le_upper sub⟩, ?_⟩
      change midpoint sub - midpoint sub ≤ sub.width / 2
      rw [show midpoint sub - midpoint sub = 0 by ring1]
      exact Fraction.Order.Field.div_nonneg_direct (Fraction.Order.Arithmetic.sub_nonneg_direct sub.valid) (by decide)
    | inr direction =>
      cases direction <;> cases signs
      · exact ⟨⟨lower_le_midpoint sub, le_rfl⟩, (rightHalf_width sub).le⟩
      · exact ⟨⟨le_rfl, midpoint_le_upper sub⟩, (leftHalf_width sub).le⟩
      · exact ⟨⟨le_rfl, midpoint_le_upper sub⟩, (leftHalf_width sub).le⟩
      · exact ⟨⟨lower_le_midpoint sub, le_rfl⟩, (rightHalf_width sub).le⟩

/-- Continue for the requested number of steps, returning immediately upon reaching an exact solution. -/
@[expose] def advance (s : Stage value target span) (classify : Comparison value target) (count : Nat) :
    Stage value target span :=
  match count with
  | 0 => s
  | n + 1 =>
    match s with
    | .hit q inside same => .hit q inside same
    | .bracket range within signs => ((bracket range within signs).step classify).advance classify n
termination_by structural count

/-- A saved exact hit survives any subsequent request with its original equality witness. -/
theorem advance_hit (classify : Comparison value target) (q : Rational) (inside : span.Contains q)
    (same : NamedEquivalent (value q).name target.name) (n : Nat) :
    (hit q inside same).advance classify n = hit q inside same := by cases n <;> rfl

/-- Splitting the count resumes at precisely the intermediate stage, including its exact-hit evidence. -/
theorem advance_add (s : Stage value target span) (classify : Comparison value target) (first last : Nat) :
    s.advance classify (first + last) = (s.advance classify first).advance classify last := by
  induction first generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    cases s with
    | hit q inside same => rw [advance_hit, advance_hit, advance_hit]
    | bracket range within signs => exact ih _

/-- Reaching an exact rational point fixes every later stage, retaining its original witness. -/
theorem advance_of_hit (s : Stage value target span) (classify : Comparison value target)
    {i j : Nat} {q : Rational} {inside : span.Contains q} {same : NamedEquivalent (value q).name target.name}
    (hitAt : s.advance classify i = hit q inside same) (later : i ≤ j) :
    s.advance classify j = hit q inside same := by
  have split := s.advance_add classify i (j - i)
  rwa [Nat.add_sub_of_le later, hitAt, advance_hit] at split

/-- Reaching an exact rational point fixes all later samples, including requests from a different stage floor. -/
theorem point_of_hit (s : Stage value target span) (classify : Comparison value target)
    {i j : Nat} {q : Rational} {inside : span.Contains q} {same : NamedEquivalent (value q).name target.name}
    (hitAt : s.advance classify i = hit q inside same) (later : i ≤ j) : (s.advance classify j).point = q := by
  rw [s.advance_of_hit classify hitAt later]
  rfl

/-- Form the contracting CCL bracket rooted at any saved stage, using its actual nested halving enclosures. -/
@[expose] def tower (s : Stage value target span) (classify : Comparison value target) : RealBracket :=
  let next (k : Nat) := s.advance classify k
  have moved (k : Nat) : next (k + 1) = (next k).step classify := by
    have one (st : Stage value target span) : st.advance classify 1 = st.step classify := by cases st <;> rfl
    exact (s.advance_add classify k 1).trans (one _)
  have paid (k : Nat) := (next k).step_bounds classify
  RealBracket.ofHalving (fun k => (next k).enclosure)
    (fun k => by rw [moved k]; exact (paid k).1)
    (fun k => by rw [moved k]; exact (paid k).2)

end Stage
end Purelib.Data.CCL.Name.RealBracket.Bisection
