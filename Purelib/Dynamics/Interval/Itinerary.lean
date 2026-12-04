module

public import Purelib.Data.Function.Iterate
public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Data.List.DependentProduct

/-!
# Finite two-region itineraries

The word with one visit to `A` followed by a positive number of visits to `B`
is a closed walk when the available transitions are `A → B`, `B → A`, and
`B → B`. The return argument below allows the two regions to meet at a shared
boundary and uses a supplied relation between actual orbit coordinates.
-/

public section
namespace Purelib.Dynamics.Interval.Itinerary

open Purelib.Data.Function

/-- One of the two regions used in a finite itinerary. -/
inductive Region where
  /-- The region visited at the start of the nontrivial word. -/ | a
  /-- The region visited at all subsequent positions. -/ | b

/-- The three available directed transitions between the two regions.

Both transitions incident to `b` and the self-transition on `b` are allowed;
the self-transition on `a` is not required. -/
@[expose] def Transition (source target : Region) : Prop :=
  source = .b ∨ target = .b

/-- The `A B^extra` itinerary, indexed by exactly `extra + 1` positions.

The first position is `a`; every subsequent position is `b`. For a nontrivial
closed word, `extra` is positive. -/
@[expose] def word (extra : Nat) (position : Fin (extra + 1)) : Region :=
  match position.val with
  | 0 => .a
  | _ + 1 => .b

/-- The first position of the itinerary is `a`. -/
theorem word_first (extra : Nat) :
    word extra ⟨0, Nat.zero_lt_succ extra⟩ = .a := rfl

/-- Every positive position of the itinerary is `b`. -/
theorem word_later {extra : Nat} (position : Fin (extra + 1))
    (positive : 0 < position.val) : word extra position = .b := by
  cases position with
  | mk value bound =>
    cases value with
    | zero => exact (Nat.not_lt_zero 0 positive).elim
    | succ value => rfl

/-- Every adjacent pair in the itinerary is an available transition. -/
theorem word_next {extra : Nat} (position : Fin (extra + 1))
    (nextBound : position.val + 1 < extra + 1) :
    Transition (word extra position) (word extra ⟨position.val + 1, nextBound⟩) := by
  cases position with
  | mk value bound =>
    cases value with
    | zero => exact Or.inr rfl
    | succ value => exact Or.inl rfl

/-- A nontrivial itinerary closes from its last position back to its first. -/
theorem word_closes (extra : Nat) (positive : 0 < extra) :
    Transition (word extra ⟨extra, Nat.lt_succ_self extra⟩)
      (word extra ⟨0, Nat.zero_lt_succ extra⟩) := by
  cases extra with
  | zero => exact (Nat.not_lt_zero 0 positive).elim
  | succ extra => exact Or.inl rfl

/-- The single-position itinerary on `b` has an available closing transition. -/
theorem singleton_closes : Transition .b .b := Or.inl rfl

section SharedBoundary

variable {α : Type} (f : α → α) (related : α → α → Prop)
variable (aRegion bRegion : α → Prop) (boundary base : α) (period : Nat)

/-- A returning `A B^(n-1)` orbit cannot start at the shared boundary.

Membership in `bRegion` transports along `related`, and applying `f` preserves
that relation. The second iterate of the boundary lies outside `bRegion`.
When the period is two, return and boundary membership force the second
iterate into `bRegion`; for a longer period, the second visit forces it there. -/
theorem boundary_excluded
    (symmetric : ∀ {x y}, related x y → related y x)
    (mapRelated : ∀ {x y}, related x y → related (f x) (f y))
    (transportB : ∀ {x y}, related x y → bRegion x → bRegion y)
    (boundaryB : bRegion boundary)
    (secondOutside : ¬ bRegion (iterateMap f 2 boundary))
    (twoLe : 2 ≤ period)
    (returns : related (iterateMap f period base) base)
    (visits : ∀ index, 1 ≤ index → index < period → bRegion (iterateMap f index base)) :
    ¬ related base boundary := by
  intro same
  have secondRelated : related (iterateMap f 2 base) (iterateMap f 2 boundary) :=
    mapRelated (mapRelated same)
  have secondB : bRegion (iterateMap f 2 base) := by
    by_cases later : 2 < period
    · exact visits 2 (by decide) later
    · have periodEq : period = 2 := Nat.le_antisymm (Nat.le_of_not_gt later) twoLe
      have twoReturns : related (iterateMap f 2 base) base := periodEq ▸ returns
      have baseB : bRegion base := transportB (symmetric same) boundaryB
      exact transportB (symmetric twoReturns) baseB
  exact secondOutside (transportB secondRelated secondB)

/-- A returning `A B^(n-1)` orbit does not start in the other region.

The only points in both regions are related to their shared boundary, which
the second-iterate argument excludes. -/
theorem start_outside_b
    (symmetric : ∀ {x y}, related x y → related y x)
    (mapRelated : ∀ {x y}, related x y → related (f x) (f y))
    (transportB : ∀ {x y}, related x y → bRegion x → bRegion y)
    (overlap : ∀ x, aRegion x → bRegion x → related x boundary)
    (boundaryB : bRegion boundary)
    (secondOutside : ¬ bRegion (iterateMap f 2 boundary))
    (twoLe : 2 ≤ period)
    (starts : aRegion base)
    (returns : related (iterateMap f period base) base)
    (visits : ∀ index, 1 ≤ index → index < period → bRegion (iterateMap f index base)) :
    ¬ bRegion base := by
  intro baseB
  exact boundary_excluded f related bRegion boundary base period symmetric
    mapRelated transportB boundaryB secondOutside twoLe returns visits
      (overlap base starts baseB)

/-- Every earlier positive iterate of a returning itinerary differs from its start.

An earlier related return transports the `bRegion` membership of that iterate
to the start, contradicting the shared-boundary exclusion. The conclusion uses
the supplied relation and does not assume disjoint closed regions. -/
theorem no_early_return
    (symmetric : ∀ {x y}, related x y → related y x)
    (mapRelated : ∀ {x y}, related x y → related (f x) (f y))
    (transportB : ∀ {x y}, related x y → bRegion x → bRegion y)
    (overlap : ∀ x, aRegion x → bRegion x → related x boundary)
    (boundaryB : bRegion boundary)
    (secondOutside : ¬ bRegion (iterateMap f 2 boundary))
    (twoLe : 2 ≤ period)
    (starts : aRegion base)
    (returns : related (iterateMap f period base) base)
    (visits : ∀ index, 1 ≤ index → index < period → bRegion (iterateMap f index base))
    (index : Nat) (positive : 1 ≤ index) (earlier : index < period) :
    ¬ related (iterateMap f index base) base := by
  intro earlyReturn
  have baseB : bRegion base := transportB earlyReturn (visits index positive earlier)
  exact start_outside_b f related aRegion bRegion boundary base period symmetric
    mapRelated transportB overlap boundaryB secondOutside twoLe starts returns visits baseB

end SharedBoundary

end Purelib.Dynamics.Interval.Itinerary

namespace Purelib.Dynamics.Interval.Itinerary.Separation

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.List (DependentProduct)
open Purelib.Dynamics.Interval.EndpointCover

/-- An operationally distinct weak comparison retains its strict branch. -/
def strictOfWeak {first second : CoherentNamed} (weak : Weak first second)
    (different : ¬ Nonempty (NamedEquivalent first.name second.name)) : Strict first second :=
  match weak with
  | .inl strict => strict
  | .inr equal => False.elim (different ⟨equal⟩)

/-- A strict lower-side gap extended across one witnessed weak boundary comparison.

Strict visits retain their actual transitive result; equal-boundary visits
retain the complete original paid second-endpoint replacement and alignment.
-/
@[expose] def BelowResult {base boundary point : CoherentNamed}
    (start : Strict base boundary) (visit : Weak boundary point) : Type 1 :=
  match visit with
  | .inl strict => ULift.{1} { result : Strict base point // result = start.trans strict }
  | .inr equivalent => SecondReplacement start equivalent

/-- Compute one lower-side separation and retain its actual branch and transport cache. -/
def below {base boundary point : CoherentNamed} (start : Strict base boundary)
    (visit : Weak boundary point) : BelowResult start visit :=
  match visit with
  | .inl strict => ⟨⟨start.trans strict, rfl⟩⟩
  | .inr equivalent => start.replaceSecond equivalent

/-- Read the strict lower-side gap from the retained comparison branch. -/
def BelowResult.strict {base boundary point : CoherentNamed} {start : Strict base boundary}
    (visit : Weak boundary point) (result : BelowResult start visit) : Strict base point := by
  cases visit with
  | inl strict => exact result.down.val
  | inr equivalent => exact result.2.val

/-- A strict upper-side gap extended across one witnessed weak boundary comparison.

Strict visits retain their actual transitive result; equal-boundary visits
retain the complete original paid first-endpoint replacement and alignment.
-/
@[expose] def AboveResult {base boundary point : CoherentNamed}
    (start : Strict boundary base) (visit : Weak point boundary) : Type 1 :=
  match visit with
  | .inl strict => ULift.{1} { result : Strict point base // result = strict.trans start }
  | .inr equivalent => FirstReplacement start equivalent.symm

/-- Compute one upper-side separation and retain its actual branch and transport cache. -/
def above {base boundary point : CoherentNamed} (start : Strict boundary base)
    (visit : Weak point boundary) : AboveResult start visit :=
  match visit with
  | .inl strict => ⟨⟨strict.trans start, rfl⟩⟩
  | .inr equivalent => start.replaceFirst equivalent.symm

/-- Read the strict upper-side gap from the retained comparison branch. -/
def AboveResult.strict {base boundary point : CoherentNamed} {start : Strict boundary base}
    (visit : Weak point boundary) (result : AboveResult start visit) : Strict point base := by
  cases visit with
  | inl strict => exact result.down.val
  | inr equivalent => exact result.2.val

/-- Materialize the lower-side gaps for every original bounded visit once.

The input list owns each visit position. Its dependent product stores each
actual strict or equality-transport branch, including the retained alignment.
-/
def belowVisits {base boundary : CoherentNamed} (weak : Weak base boundary)
    (different : ¬ Nonempty (NamedEquivalent base.name boundary.name))
    (points : List CoherentNamed) (visits : (index : Fin points.length) → Weak boundary (points.get index)) :
    (start : { start : Strict base boundary // start = strictOfWeak weak different }) ×
      DependentProduct points (fun index => BelowResult start.val (visits index)) := by
  let start := strictOfWeak weak different
  let results := DependentProduct.ofFn points (fun index => below start (visits index))
  exact ⟨⟨start, rfl⟩, results⟩

/-- Materialize the upper-side gaps for every original bounded visit once. -/
def aboveVisits {base boundary : CoherentNamed} (weak : Weak boundary base)
    (different : ¬ Nonempty (NamedEquivalent boundary.name base.name))
    (points : List CoherentNamed) (visits : (index : Fin points.length) → Weak (points.get index) boundary) :
    (start : { start : Strict boundary base // start = strictOfWeak weak different }) ×
      DependentProduct points (fun index => AboveResult start.val (visits index)) := by
  let start := strictOfWeak weak different
  let results := DependentProduct.ofFn points (fun index => above start (visits index))
  exact ⟨⟨start, rfl⟩, results⟩

end Purelib.Dynamics.Interval.Itinerary.Separation

end
