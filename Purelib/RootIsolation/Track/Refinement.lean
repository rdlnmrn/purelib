module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Data.Rat.Bounds.AccuracyRadius
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Nat.Subtraction
import Purelib.Data.List.Search
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact finite root-track refinements and their reusable lazy state cache. -/

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Bounds
open Purelib.Data.Rat.Fraction.Order

namespace Purelib.Riemann.RootContinuation.CoherentRoot

open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry
open Purelib.RootIsolation

/-- The rational scalar type for root error and residual bounds. -/
public abbrev Coordinate := Rat.Fraction.Rational
/-- The executable Gaussian rational sample type. -/
public abbrev Gaussian := Gaussian.Basic.Canonical
/-- The dense Gaussian polynomial type defining the root equation. -/
public abbrev GaussianPolynomial :=
  Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial
/-- The rational box type retaining the root track's enclosure. -/
public abbrev Box := Rational.Box
/-- A certified winding-one root state inside its original ambient box. -/
public abbrev WindingOneState := State.WindingOne.Basic.WindingOneState
/-- The retained deterministic refinement track for one winding-one root state. -/
public abbrev WindingOneTrack := Track.Basic.WindingOneTrack

/-- The initial root box's squared diagonal, used as the geometric error scale.

The original initial box supplies its squared diagonal. That same retained
quantity is the scalar factor in every quarter-geometric target. -/
@[expose] public def scale {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : Coordinate :=
  track.initial.box.diagonalSq

open Purelib.Data in
/-- The initial proper box has strictly positive squared diagonal.

The retained initial box is proper, so its horizontal width square is
positive and its vertical width square nonnegative. Their original sum
therefore has a positive rational bound. -/
public theorem scale_positive {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : 0 < scale track := by
  rewrite [scale, Geometry.Rational.Box.diagonalSq_eq_original]
  have widthPositive : 0 < track.initial.box.widthX :=
    Arithmetic.sub_pos_direct track.initial.proper.1
  have widthSquarePositive : 0 < track.initial.box.widthX ^ 2 :=
    Arithmetic.pow_pos_direct widthPositive 2
  have heightSquareNonnegative :
      0 <= track.initial.box.widthY ^ 2 :=
    Arithmetic.sq_nonneg_direct _
  constructor
  · have sumNonnegative :=
      Arithmetic.add_le_add_direct
        (Arithmetic.le_of_lt_direct widthSquarePositive)
        heightSquareNonnegative
    have zeroIdentity : (0 : Coordinate) + 0 = 0 := by ring1
    rwa [zeroIdentity] at sumNonnegative
  · intro sumNonpositive
    apply widthSquarePositive.2
    have widthLeSum :=
      Arithmetic.add_le_add_direct (first :=
          track.initial.box.widthX ^ 2)
        (second := track.initial.box.widthX ^ 2) (third := 0)
        (fourth := track.initial.box.widthY ^ 2) le_rfl
        heightSquareNonnegative
    have widthIdentity :
        track.initial.box.widthX ^ 2 + (0 : Coordinate) =
          track.initial.box.widthX ^ 2 := by ring1
    rw [widthIdentity] at widthLeSum
    exact Basic.Compatibility.le_trans
      (track.initial.box.widthX ^ 2)
      (track.initial.box.widthX ^ 2 + track.initial.box.widthY ^ 2) 0
      widthLeSum sumNonpositive

section
/-- The quarter-geometric error target assigned to the next recursive refinement.

The same initial diagonal scale is used at the successor index. This
retained quarter-geometric target determines the next refinement request. -/
@[expose] public def stepTarget {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) : Coordinate :=
  quarterRadius (scale track) (index + 1)

/-- Every recursive refinement target is strictly positive.

The retained initial diagonal scale is positive. Its original
quarter-geometric value at the successor index remains positive. -/
public theorem stepTarget_positive {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) :
    0 < stepTarget track index :=
  quarterRadius_pos (scale_positive track) (index + 1)

end

section
open Purelib.Data
/-- The explicit recursive sequence of refined winding-one root states.

Start from the track's initial state and refine each predecessor using the corresponding positive accuracy radius. Every
state retains the original polynomial and ambient box. -/
@[expose] public def state {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : Nat ->
      WindingOneState polynomial ambient
  | 0 => track.initial
  | index + 1 =>
      track.refine (state track index)
        (AccuracyRadius.accuracyRadius (stepTarget track index))
        (AccuracyRadius.accuracyRadius_pos
          (stepTarget_positive track index))

/-- Each successive root box refines its immediate predecessor.

The next state uses the original track refinement at the retained
accuracy radius. The track's nesting certificate links its exact box
to the same predecessor state. -/
public theorem state_succ_refines {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) :
    (state track (index + 1)).box.Refines (state track index).box := by
  exact track.nested (state track index)
    (AccuracyRadius.accuracyRadius (stepTarget track index))
    (AccuracyRadius.accuracyRadius_pos
      (stepTarget_positive track index))

/-- Each successive root box lies strictly inside its same retained predecessor.

The original track supplies strict containment for the actual refinement
request, retaining both state owners and their complete box coordinates.
-/
public theorem state_succ_strict {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) :
    (state track (index + 1)).box.StrictInterior (state track index).box := by
  exact track.strict (state track index)
    (AccuracyRadius.accuracyRadius (stepTarget track index))
    (AccuracyRadius.accuracyRadius_pos
      (stepTarget_positive track index))

end

open Purelib.Geometry in
open Purelib.Data.Nat in
/-- A later root box refines every earlier box in the same deterministic track.

The supplied natural index ordering retains the original earlier and
later states. Their explicit difference counts successive refinements;
transitivity composes those exact box-nesting witnesses. -/
public theorem state_refines_of_le {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) {earlier later : Nat}
    (order : earlier <= later) :
    (state track later).box.Refines (state track earlier).box := by
  obtain ⟨extra, rfl⟩ : ∃ extra, later = earlier + extra :=
    ⟨later - earlier, (Subtraction.add_sub_of_le order).symm⟩
  clear order
  induction extra with
  | zero =>
      simpa only [Nat.add_zero] using
        Rational.Box.refines_refl (state track earlier).box
  | succ extra inductionHypothesis =>
      rw [Nat.add_succ]
      exact (state_succ_refines track (earlier + extra)).trans
        inductionHypothesis

open Purelib.Data in
/-- Each root box's squared diagonal is bounded by its quarter-geometric target.

The original initial box gives the zeroth bound. At a successor, the
track's accuracy certificate and the same retained accuracy-radius
square bound give the corresponding quarter-geometric target. -/
public theorem state_diagonal_le {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) :
    (state track index).box.diagonalSq <=
      quarterRadius (scale track) index := by
  cases index with
  | zero =>
      change track.initial.box.diagonalSq <=
        quarterRadius track.initial.box.diagonalSq 0
      unfold quarterRadius
      rw [pow_zero]
      have divideOne : track.initial.box.diagonalSq / 1 =
          track.initial.box.diagonalSq := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne
          Rat.Fraction.Field.zero_ne_one.symm
        calc
          (track.initial.box.diagonalSq / 1) * 1 =
              track.initial.box.diagonalSq :=
            Rat.Fraction.Field.div_mul_cancel_of_ne _ 1 Rat.Fraction.Field.zero_ne_one.symm
          _ = track.initial.box.diagonalSq * 1 :=
            (Rat.Fraction.Field.mul_one_direct _).symm
      rw [divideOne]
  | succ index =>
      have accurate := track.accurate (state track index)
        (AccuracyRadius.accuracyRadius (stepTarget track index))
        (AccuracyRadius.accuracyRadius_pos
          (stepTarget_positive track index))
      have targetBound := AccuracyRadius.accuracyRadius_sq_lt
        (stepTarget_positive track index)
      exact accurate.trans targetBound.le

namespace StateCache

set_option genInjectivity false in
/-- A finite cache entry tied to the exact deterministic root state.

Its thunk is retained for reuse by the successor and repeated sample lookups, with an equality identifying the returned
state at the stored index. -/
public structure Entry {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) where
  /-- The natural index of the cached deterministic state. -/ index : Nat
  /-- The shared thunk retaining the root state computation. -/ value : Thunk (WindingOneState polynomial ambient)
  /-- The thunk returns the exact original root state at the retained index. -/ value_eq : value.get = state track index

constructive_injectivity Entry

/-- Cache the initial root state as the first shared thunk.

The original initial state is retained in a thunk at index zero. The
state equality certifies the same track and nominal initial state. -/
@[expose] public def first {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : Entry track :=
  ⟨0, ⟨fun _ => track.initial⟩, rfl⟩

open Purelib.Data in
/-- Retain a checked complete original state as an actual stored cache entry.

The supplied equality identifies every original state field at that same
track and index. The thunk returns this literal retained state, so later
reads consume the completed data rather than repeat its original refinement.
-/
public def Entry.ofState {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat)
    (retained : WindingOneState polynomial ambient) (same : retained = state track index) : Entry track :=
  ⟨index, Thunk.pure retained, same⟩

/-- A checked state cache entry retains its original index exactly. -/
public theorem Entry.ofState_index {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat)
    (retained : WindingOneState polynomial ambient) (same : retained = state track index) :
    (Entry.ofState track index retained same).index = index := by
  unfold Entry.ofState
  rfl

/-- Reading a checked state cache entry returns the literal supplied complete state. -/
public theorem Entry.ofState_get {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat)
    (retained : WindingOneState polynomial ambient) (same : retained = state track index) :
    (Entry.ofState track index retained same).value.get = retained := by
  unfold Entry.ofState
  rfl

/-- Build the next original entry, optionally consuming a checked retained state at that exact next index.

The thunk keeps the original predecessor and total refinement on a cache
miss. A successful ordered lookup reads the supplied entry's literal stored
state. Neither lookup nor refinement is forced while constructing the thunk;
the original index and complete deterministic state equation are preserved.
-/
@[expose] public def Entry.next {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (entry : Entry track)
    (cached : Option (List (Entry track)) := none) : Entry track where
  index := entry.index + 1
  value := ⟨fun _ =>
    match cached.bind (fun entries => entries.find? (fun candidate => decide (candidate.index = entry.index + 1))) with
    | none => track.refine entry.value.get
        (AccuracyRadius.accuracyRadius (stepTarget track entry.index))
        (AccuracyRadius.accuracyRadius_pos (stepTarget_positive track entry.index))
    | some retained => retained.value.get⟩
  value_eq := by
    cases cached with
    | none =>
        change track.refine entry.value.get _ _ = state track (entry.index + 1)
        rw [state, entry.value_eq]
    | some entries =>
        cases found : entries.find? (fun candidate => decide (candidate.index = entry.index + 1)) with
        | none =>
            change (match entries.find? (fun candidate => decide (candidate.index = entry.index + 1)) with
              | none => track.refine entry.value.get _ _
              | some retained => retained.value.get) = state track (entry.index + 1)
            rewrite [found]
            rw [state, entry.value_eq]
        | some retained =>
            have accepted := Purelib.Data.List.Search.find?_eq_some_accepts_certificate found
            have index := of_decide_eq_true accepted
            change (match entries.find? (fun candidate => decide (candidate.index = entry.index + 1)) with
              | none => track.refine entry.value.get _ _
              | some retained => retained.value.get) = state track (entry.index + 1)
            rewrite [found]
            exact retained.value_eq.trans (congrArg (state track) index)

/-- A successful ordered successor lookup consumes the literal retained complete state.

The lookup remains inside the original lazy thunk. Once that thunk is read,
the supplied successful first match is returned directly; neither its
predecessor nor the original refinement is evaluated on this branch.
-/
public theorem Entry.next_get_of_find {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (entry : Entry track)
    (entries : List (Entry track)) (retained : Entry track)
    (found : entries.find? (fun candidate => decide (candidate.index = entry.index + 1)) = some retained) :
    (entry.next (some entries)).value.get = retained.value.get := by
  change (match entries.find? (fun candidate => decide (candidate.index = entry.index + 1)) with
    | none => track.refine entry.value.get _ _
    | some retained => retained.value.get) = retained.value.get
  rewrite [found]
  rfl

/-- The absent cache retains the whole previous lazy successor entry and original refinement operation. -/
public theorem Entry.next_none {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (entry : Entry track) :
    entry.next none =
      { index := entry.index + 1
        value := ⟨fun _ => track.refine entry.value.get
          (AccuracyRadius.accuracyRadius (stepTarget track entry.index))
          (AccuracyRadius.accuracyRadius_pos (stepTarget_positive track entry.index))⟩
        value_eq := by
          change track.refine entry.value.get _ _ = state track (entry.index + 1)
          rw [state, entry.value_eq] } := rfl

/-- Any checked retained bank preserves the whole original successor thunk, index and specification.

The successor thunk is constant in its Unit argument. The scalar original
state equation therefore transports its complete function by congrArg;
no function extensionality or reading-only owner identification is needed.
-/
public theorem Entry.next_cached_eq_default {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (entry : Entry track) (cached : Option (List (Entry track))) :
    entry.next cached = entry.next none := by
  have scalar := (entry.next cached).value_eq.trans (entry.next none).value_eq.symm
  have values : (entry.next cached).value = (entry.next none).value := by
    change (⟨fun _ => (entry.next cached).value.get⟩ : Thunk (WindingOneState polynomial ambient)) =
      (⟨fun _ => (entry.next none).value.get⟩ : Thunk (WindingOneState polynomial ambient))
    exact congrArg (fun value : WindingOneState polynomial ambient => (⟨fun _ => value⟩ : Thunk _)) scalar
  cases left : entry.next cached with
  | mk leftIndex leftValue leftEq =>
      cases right : entry.next none with
      | mk rightIndex rightValue rightEq =>
          have indices : leftIndex = rightIndex :=
            (congrArg Entry.index left).symm.trans (congrArg Entry.index right)
          rewrite [left, right] at values
          exact (Entry.mk.injEq leftIndex leftValue leftEq rightIndex rightValue rightEq).mpr ⟨indices, values⟩

/-- Construct a finite prefix of shared root-state thunks.

Building the list does not execute root refinements; each successor retains its predecessor's thunk and exact state
equality. -/
@[expose] public def buildPrefix {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (count : Nat) (entry : Entry track)
    (cached : Option (List (Entry track)) := none) : List (Entry track) :=
  match count with
  | 0 => []
  | count + 1 => entry :: buildPrefix count (entry.next cached) cached

/-- Every checked retained bank preserves the entire original ordered thunk prefix.

The original first entry remains literal. Each successor consumes the same
retained bank and retains its whole default-entry equality; structural list
congruence preserves every original index, thunk and suffix in order.
-/
public theorem buildPrefix_cached_eq_default {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (count : Nat) (entry : Entry track)
    (cached : Option (List (Entry track))) : buildPrefix count entry cached = buildPrefix count entry none := by
  induction count generalizing entry with
  | zero => rfl
  | succ count inductionHypothesis =>
      change entry :: buildPrefix count (entry.next cached) cached =
        entry :: buildPrefix count (entry.next none) none
      have tail := (inductionHypothesis (entry.next cached)).trans
        (congrArg (fun first => buildPrefix count first none) (entry.next_cached_eq_default cached))
      exact congrArg (List.cons entry) tail

/-- Construct the original shared prefix of sixty-four root-state thunks.

Every entry retains the same track and predecessor thunk. Building this
prefix prepares the persistent cache without evaluating a root refinement.
-/
@[expose] public def ofTrack {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : List (Entry track) :=
  buildPrefix 64 (first track)

/-- The finite thunk prefix has exactly the requested length.

Each positive count adds the original retained entry and recursively
builds its successor prefix. Structural induction counts those entries
without executing the retained state thunks. -/
@[simp] public theorem prefix_length {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (count : Nat) (entry : Entry track)
    (cached : Option (List (Entry track)) := none) :
    (buildPrefix count entry cached).length = count := by
  induction count generalizing entry with
  | zero => rfl
  | succ count ih =>
      change Nat.succ ((buildPrefix count (entry.next cached) cached).length) = Nat.succ count
      exact congrArg Nat.succ (ih (entry.next cached))

/-- Read a matching retained thunk or compute the original state on a cache miss.

The finite cache controls execution reuse only; every natural sample index remains supported by the original total
calculation. -/
@[expose] public def read {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) :
    List (Entry track) → WindingOneState polynomial ambient
  | [] => state track index
  | entry :: remaining =>
      if entry.index = index then entry.value.get else read track index remaining

/-- Every cache read equals the original deterministic state at the requested index.

A matching retained entry returns the state at its stored equal index.
On a miss, structural recursion reads the same remaining cache; the
empty-cache branch runs the original total state calculation. -/
public theorem read_eq {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) (entries : List (Entry track)) :
    read track index entries = state track index := by
  induction entries with
  | nil => rfl
  | cons entry remaining ih =>
      simp only [read]
      split
      · rename_i equal
        exact entry.value_eq.trans (congrArg (state track) equal)
      · exact ih

set_option genInjectivity false in
/-- Numerical state caches along the original ordered track spine. -/
public inductive TrackCaches {polynomial : GaussianPolynomial} {ambient : Box} :
    List (WindingOneTrack polynomial ambient) → Type where
  /-- The original empty track list. -/
  | nil : TrackCaches []
  /-- The retained cache for the original head and the caches for its same tail. -/
  | cons {track : WindingOneTrack polynomial ambient} {tracks : List (WindingOneTrack polynomial ambient)}
      (entries : List (Entry track)) (tail : TrackCaches tracks) : TrackCaches (track :: tracks)

constructive_injectivity TrackCaches

/-- Build the original finite cache prefix for every retained track. -/
@[expose] public def TrackCaches.prepare {polynomial : GaussianPolynomial} {ambient : Box} :
    (tracks : List (WindingOneTrack polynomial ambient)) → TrackCaches tracks
  | [] => .nil
  | track :: tracks => .cons (buildPrefix 64 (first track)) (prepare tracks)

/-- Read the actual cached entries at the bounded original track position. -/
@[expose] public def TrackCaches.get {polynomial : GaussianPolynomial} {ambient : Box} :
    {tracks : List (WindingOneTrack polynomial ambient)} → TrackCaches tracks →
      (index : Fin tracks.length) → List (Entry (tracks.get index))
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons entries _, ⟨0, _⟩ => entries
  | _ :: _, .cons _ tail, ⟨index + 1, bound⟩ => tail.get ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end StateCache

end Purelib.Riemann.RootContinuation.CoherentRoot
