module

public import Purelib.Dynamics.Interval.ReturnSite
public import Purelib.Dynamics.Interval.Itinerary.FastPullback
public import Purelib.Dynamics.Interval.Itinerary.Pullback
public import Purelib.Dynamics.Interval.Separation
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Orbit
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder

/-!
# Exact-period orbit construction for arbitrary period at least two

From the two-region covering graph `A → B`, `B → A`, `B → B` and shared-boundary
cycle data, this constructs the finite pullback chain `A B^(extra+1)`, its
return bracket for `Q_(extra+2)`, a single return-bank isolation and admitted
site, the authenticated forward itinerary bounds, and owned positive rational
separations to every earlier positive iterate.
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary

private theorem half_pos : (0 : Rational) < 1 / 2 := by decide

private theorem one_le_two : 1 ≤ 2 := by decide

/-- Propagate a stage-backed box enclosure across a real-coefficient Horner coefficient list. -/
private def hornerBoxList (x : CoherentNamed) (bx : Sidecar.BoxState x) :
    {acc : CoherentNamed} → Sidecar.BoxState acc → (coeffs : List Gaussian.Basic.Canonical) →
    Option (Sidecar.BoxState (Horner.horner x acc coeffs))
  | _, ba, [] => some ba
  | _, ba, c :: rest =>
    if imZero : c.im = 0 then
      hornerBoxList x bx (Sidecar.BoxState.add (Sidecar.BoxState.mul ba bx) (Sidecar.BoxState.exactReal c imZero)) rest
    else none

/-- Propagate a stage-backed box enclosure through one polynomial evaluation step without `Sidecar.arithmetic`. -/
private def hornerBox (polynomial : CoefficientPolynomial)
    {x : CoherentNamed} (bx : Sidecar.BoxState x) :
    Option (Sidecar.BoxState (output polynomial x)) :=
  hornerBoxList x bx (Sidecar.BoxState.exactReal 0 rfl) (gaussianTable polynomial).coeffs

/-- Precompute strict `B`-enclosure bounds for iterates `k + 1 .. k + remaining` using pure interval arithmetic. -/
private def buildBBounds (polynomial : CoefficientPolynomial)
    (b : OwnedInterval) (start : CoherentNamed)
    (bLeft : Sidecar.BoxState b.left) (bRight : Sidecar.BoxState b.right) :
    (k : Nat) → Sidecar.BoxState (iterateChannel polynomial k start) → (remaining : Nat) →
    Option ((pos : Nat) → (k + 1 ≤ pos) → (pos < k + 1 + remaining) →
      Weak b.left (iterateChannel polynomial pos start) × Weak (iterateChannel polynomial pos start) b.right)
  | _, _, 0 => some (fun _ h1 h2 => False.elim ((Nat.not_lt_of_ge h1) h2))
  | k, bk, remaining + 1 =>
    match hornerBox polynomial bk with
    | none => none
    | some bNextRaw =>
      have iterEq : output polynomial (iterateChannel polynomial k start) =
          iterateChannel polynomial (k + 1) start := iterateMap_last (output polynomial) k start
      let bNext : Sidecar.BoxState (iterateChannel polynomial (k + 1) start) := iterEq ▸ bNextRaw
      if ltL : bLeft.reHi < bNext.reLo then
        if ltR : bNext.reHi < bRight.reLo then
          let here : Weak b.left (iterateChannel polynomial (k + 1) start) ×
              Weak (iterateChannel polynomial (k + 1) start) b.right :=
            (.inl (Sidecar.BoxState.strict bLeft bNext ltL), .inl (Sidecar.BoxState.strict bNext bRight ltR))
          match buildBBounds polynomial b start bLeft bRight (k + 1) bNext remaining with
          | none => none
          | some tail =>
            some fun pos hLo hHi =>
              if hEq : pos = k + 1 then
                hEq ▸ here
              else
                have hGt : k + 2 ≤ pos := Nat.lt_of_le_of_ne hLo (fun h => hEq h.symm)
                have hHi' : pos < k + 2 + remaining := by
                  have e : k + 2 + remaining = k + 1 + (remaining + 1) :=
                    (Nat.succ_add (k + 1) remaining).trans (Nat.add_succ (k + 1) remaining).symm
                  rwa [e]
                tail pos hGt hHi'
        else none
      else none

/-- Try verifying all `B`-visit bounds `1 ≤ k < extra + 2` via pure stage-backed interval arithmetic. -/
private def tryFastBBounds (polynomial : CoefficientPolynomial)
    (b : OwnedInterval) (extra : Nat) {start : CoherentNamed} (startOwner : Sidecar start) :
    Option ((position : Nat) → (1 ≤ position) → (position < extra + 2) →
      Weak b.left (iterateChannel polynomial position start) ×
        Weak (iterateChannel polynomial position start) b.right) :=
  let tryLevel (steps : Nat) (margin : Rational) (marginPos : 0 < margin) :
      Option ((position : Nat) → (1 ≤ position) → (position < extra + 2) →
        Weak b.left (iterateChannel polynomial position start) ×
          Weak (iterateChannel polynomial position start) b.right) :=
    match Sidecar.BoxState.ofOrigin steps margin marginPos startOwner.origin,
        Sidecar.BoxState.ofOrigin steps margin marginPos b.leftOwner.origin,
        Sidecar.BoxState.ofOrigin steps margin marginPos b.rightOwner.origin with
    | some b0, some bL, some bR =>
      match buildBBounds polynomial b start bL bR 0 b0 (extra + 1) with
      | none => none
      | some lookup =>
        some fun pos hLo hHi =>
          have hHi' : pos < 0 + 1 + (extra + 1) := by
            have e : 0 + 1 + (extra + 1) = extra + 2 := by
              rw [Nat.zero_add, Nat.add_comm 1 (extra + 1)]
            rwa [e]
          lookup pos hLo hHi'
    | _, _, _ => none
  match tryLevel 4 ((1 / 2 : Rational) ^ 4) (pow_pos_direct half_pos 4) with
  | some fast => some fast
  | none =>
    match tryLevel 6 ((1 / 2 : Rational) ^ 6) (pow_pos_direct half_pos 6) with
    | some fast => some fast
    | none =>
      match tryLevel 10 ((1 / 2 : Rational) ^ 10) (pow_pos_direct half_pos 10) with
      | some fast => some fast
      | none =>
        match tryLevel 18 ((1 / 2 : Rational) ^ 18) (pow_pos_direct half_pos 18) with
        | some fast => some fast
        | none => tryLevel 30 ((1 / 2 : Rational) ^ 30) (pow_pos_direct half_pos 30)

/-- Compute all `B`-visit bounds `1 ≤ k < extra + 2`, falling back to `WordPullback.bBounds` if interval bounds miss. -/
private def computeWordBBounds (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (extra : Nat) (request : Option Rational)
    (chain : WordPullback polynomial a b aToB bToA bToB request extra)
    (selected : SelectedReturnSite polynomial (extra + 2) chain.interval) :
    (position : Nat) → (1 ≤ position) → (position < extra + 2) →
      Weak b.left (iterateChannel polynomial position selected.channel) ×
        Weak (iterateChannel polynomial position selected.channel) b.right :=
  match tryFastBBounds polynomial b extra selected.admitted.owner with
  | some fast => fast
  | none =>
    fun pos hLo hHi => by
      have h := chain.bBounds selected.point pos hLo hHi
      rw [selected.point_channel] at h
      exact h

/-- Two original cycle steps give the literal second iterate of their original input. -/
private def secondCycle {polynomial : CoefficientPolynomial} (boundary other outside : CoherentNamed)
    (first : NamedEquivalent (output polynomial boundary).name other.name)
    (second : NamedEquivalent (output polynomial other).name outside.name) :
    NamedEquivalent (iterateChannel polynomial 2 boundary).name outside.name :=
  (endpointHorner (polynomial := polynomial) (output polynomial boundary) other first).trans second

/-- A strict comparison rules out an operational equality between its endpoints. -/
private theorem strict_not_equivalent {first second : CoherentNamed} (strict : RealOrder.Strict first second)
    (same : NamedEquivalent first.name second.name) : False :=
  ((strict.replaceFirst same).2.val).false_of_self

/-- A point equivalent to a strictly lower endpoint cannot be weakly above the boundary. -/
private theorem below_not_weak {outside boundary point : CoherentNamed} (strict : RealOrder.Strict outside boundary)
    (same : NamedEquivalent point.name outside.name) (weak : Weak boundary point) : False := by
  cases weak with
  | inl gap => exact RealOrder.Strict.not_reverse strict ⟨(gap.replaceSecond same).2.val⟩
  | inr equal => exact strict_not_equivalent strict (equal.trans same).symm

/-- A point equivalent to a strictly higher endpoint cannot be weakly below the boundary. -/
private theorem above_not_weak {boundary outside point : CoherentNamed} (strict : RealOrder.Strict boundary outside)
    (same : NamedEquivalent point.name outside.name) (weak : Weak point boundary) : False := by
  cases weak with
  | inl gap => exact RealOrder.Strict.not_reverse strict ⟨(gap.replaceFirst same).2.val⟩
  | inr equal => exact strict_not_equivalent strict (equal.symm.trans same)

/-- Exclude the shared lower endpoint of `B` using only the return equivalence and second-iterate `B` bound. -/
private theorem excludeBoundaryBelow {polynomial : CoefficientPolynomial}
    {b : OwnedInterval} {extra : Nat} {start : CoherentNamed}
    (returns : NamedEquivalent (iterateChannel polynomial (extra + 2) start).name start.name)
    (bBounds : (position : Nat) → (1 ≤ position) → (position < extra + 2) →
      Weak b.left (iterateChannel polynomial position start) ×
        Weak (iterateChannel polynomial position start) b.right)
    (other outside : CoherentNamed)
    (first : NamedEquivalent (output polynomial b.left).name other.name)
    (second : NamedEquivalent (output polynomial other).name outside.name)
    (outsideOrder : RealOrder.Strict outside b.left) :
    ¬ Nonempty (NamedEquivalent start.name b.left.name) := by
  intro ⟨same⟩
  have mapped := endpointHorner (polynomial := polynomial) start b.left same
  have mappedAgain :=
    endpointHorner (polynomial := polynomial) (output polynomial start) (output polynomial b.left) mapped
  have secondSame : NamedEquivalent (iterateChannel polynomial 2 start).name outside.name :=
    mappedAgain.trans (secondCycle b.left other outside first second)
  cases extra with
  | zero =>
    exact strict_not_equivalent outsideOrder ((returns.trans same).symm.trans secondSame).symm
  | succ extra =>
    have earlier : 2 < (extra + 1) + 2 := Nat.add_lt_add_right (Nat.zero_lt_succ extra) 2
    exact below_not_weak outsideOrder secondSame (bBounds 2 one_le_two earlier).1

/-- Exclude the shared upper endpoint of `B` using only the return equivalence and second-iterate `B` bound. -/
private theorem excludeBoundaryAbove {polynomial : CoefficientPolynomial}
    {b : OwnedInterval} {extra : Nat} {start : CoherentNamed}
    (returns : NamedEquivalent (iterateChannel polynomial (extra + 2) start).name start.name)
    (bBounds : (position : Nat) → (1 ≤ position) → (position < extra + 2) →
      Weak b.left (iterateChannel polynomial position start) ×
        Weak (iterateChannel polynomial position start) b.right)
    (other outside : CoherentNamed)
    (first : NamedEquivalent (output polynomial b.right).name other.name)
    (second : NamedEquivalent (output polynomial other).name outside.name)
    (outsideOrder : RealOrder.Strict b.right outside) :
    ¬ Nonempty (NamedEquivalent start.name b.right.name) := by
  intro ⟨same⟩
  have mapped := endpointHorner (polynomial := polynomial) start b.right same
  have mappedAgain :=
    endpointHorner (polynomial := polynomial) (output polynomial start) (output polynomial b.right) mapped
  have secondSame : NamedEquivalent (iterateChannel polynomial 2 start).name outside.name :=
    mappedAgain.trans (secondCycle b.right other outside first second)
  cases extra with
  | zero =>
    exact strict_not_equivalent outsideOrder ((returns.trans same).symm.trans secondSame)
  | succ extra =>
    have earlier : 2 < (extra + 1) + 2 := Nat.add_lt_add_right (Nat.zero_lt_succ extra) 2
    exact above_not_weak outsideOrder secondSame (bBounds 2 one_le_two earlier).2

set_option genInjectivity false in
/-- Shared-boundary three-cycle data placing `P^[2](b)` strictly on the `A` side of `b`. -/
inductive SharedBoundaryData (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval) : Type 1 where
  /-- Forward orientation: `A` lies below `B` sharing `a.right = b.left`, and `P^[2](b.left) < b.left`. -/
  | forward (shared : a.right = b.left) (other outside : CoherentNamed)
      (first : NamedEquivalent (output polynomial b.left).name other.name)
      (second : NamedEquivalent (output polynomial other).name outside.name)
      (outsideOrder : RealOrder.Strict outside b.left) :
      SharedBoundaryData polynomial a b
  /-- Reverse orientation: `B` lies below `A` sharing `a.left = b.right`, and `b.right < P^[2](b.right)`. -/
  | reverse (shared : a.left = b.right) (other outside : CoherentNamed)
      (first : NamedEquivalent (output polynomial b.right).name other.name)
      (second : NamedEquivalent (output polynomial other).name outside.name)
      (outsideOrder : RealOrder.Strict b.right outside) :
      SharedBoundaryData polynomial a b

constructive_injectivity SharedBoundaryData

/-- Read the starting pullback interval `K_0` from a retained word pullback chain. -/
@[expose] def wordChainInterval {polynomial : CoefficientPolynomial} {a b : OwnedInterval}
    {aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right}
    {bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right}
    {bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right}
    {request : Option Rational} {extra : Nat}
    (chain : WordPullback polynomial a b aToB bToA bToB request extra) :
    IntervalWithin a.left a.right :=
  chain.interval

/-- Select the return site for `Q_(extra+2)` directly from a retained word pullback chain. -/
private def selectWordSite (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (extra : Nat) (request rootRequest : Option Rational)
    (chain : WordPullback polynomial a b aToB bToA bToB request extra) :
    SelectedReturnSite polynomial (extra + 2) (wordChainInterval chain) :=
  SelectedReturnSite.select (wordChainInterval chain) degree (Nat.zero_lt_succ (extra + 1)) rootRequest
    fun () => chain.returnBounds

section PeriodWordDef

attribute [local irreducible] wordChainInterval

set_option genInjectivity false in
/-- Retained pullback-chain evidence for `A B^(extra+1)` (1D real-axis fast chain or full unified chain). -/
inductive WordEvidence (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (extra : Nat) (request : Option Rational) : Type 2 where
  /-- Fast 1D real-axis finite backward pullback chain `K_0 ⊆ A, K_1, ..., K_(extra+1) ⊆ B`. -/
  | fast (chain : FastPullback.FastWordChain a b) :
      WordEvidence polynomial a b aToB bToA bToB extra request
  /-- Complete total unified pullback chain. -/
  | full (chain : WordPullback polynomial a b aToB bToA bToB request extra)
      (chain_eq : chain = wordPullback a b aToB bToA bToB request extra) :
      WordEvidence polynomial a b aToB bToA bToB extra request

constructive_injectivity WordEvidence

/-- Read the starting return-bracket interval `K_0 ⊆ A` from retained pullback evidence. -/
@[expose] def WordEvidence.interval {polynomial : CoefficientPolynomial} {a b : OwnedInterval}
    {aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right}
    {bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right}
    {bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right}
    {extra : Nat} {request : Option Rational} :
    WordEvidence polynomial a b aToB bToA bToB extra request → IntervalWithin a.left a.right
  | .fast chain => chain.interval
  | .full chain _ => wordChainInterval chain

set_option genInjectivity false in
/-- Complete exact-period orbit construction for period `extra + 2 ≥ 2`. -/
structure PeriodWord (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (boundary : SharedBoundaryData polynomial a b)
    (extra : Nat) (request rootRequest : Option Rational) where
  /-- The retained finite backward pullback chain for `A B^(extra+1)`. -/
  evidence : WordEvidence polynomial a b aToB bToA bToB extra request
  /-- The selected return site of `Q_(extra+2)` inside `K_0`. -/
  selected : SelectedReturnSite polynomial (extra + 2) evidence.interval
  /-- Certified weak `B`-region bounds for every intermediate positive iterate `1 ≤ k < extra + 2`. -/
  bBounds : (position : Nat) → (1 ≤ position) → (position < extra + 2) →
    Weak b.left (iterateChannel polynomial position selected.channel) ×
      Weak (iterateChannel polynomial position selected.channel) b.right
  /-- The retained strict real-order gap separating `x_0` from the shared boundary of `A` and `B`. -/
  boundaryGap : match boundary with
    | .forward _ _ _ _ _ _ => RealOrder.Strict selected.channel b.left
    | .reverse _ _ _ _ _ _ => RealOrder.Strict b.right selected.channel
  /-- The actual Horner evaluation orbit `[x_0, ..., x_(extra+2)]`. -/
  orbit : Horner.Orbit (gaussianTable polynomial) selected.channel (extra + 2)
  /-- The orbit is built directly from the original polynomial and admitted channel. -/
  orbit_eq : orbit = Horner.orbit (gaussianTable polynomial) selected.channel (extra + 2)

constructive_injectivity PeriodWord

end PeriodWordDef

namespace PeriodWord

attribute [local irreducible] wordChainInterval

variable {polynomial : CoefficientPolynomial}
variable {a b : OwnedInterval}
variable {aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial))
  a.left a.right b.left b.right}
variable {bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial))
  b.left b.right a.left a.right}
variable {bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial))
  b.left b.right b.left b.right}
variable {degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree}
variable {boundary : SharedBoundaryData polynomial a b}
variable {extra : Nat} {request rootRequest : Option Rational}

/-- Assemble `PeriodWord` from any retained `WordEvidence`, selected site, and `B`-region iterate bounds. -/
private def assemble (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (boundary : SharedBoundaryData polynomial a b)
    (extra : Nat) (request rootRequest : Option Rational)
    (evidence : WordEvidence polynomial a b aToB bToA bToB extra request)
    (selected : SelectedReturnSite polynomial (extra + 2) evidence.interval)
    (bBounds : (position : Nat) → (1 ≤ position) → (position < extra + 2) →
      Weak b.left (iterateChannel polynomial position selected.channel) ×
        Weak (iterateChannel polynomial position selected.channel) b.right) :
    PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest := by
  let orbit := Horner.orbit (gaussianTable polynomial) selected.channel (extra + 2)
  cases boundary with
  | forward shared other outside first second outsideOrder =>
    have baseWeak : Weak selected.channel b.left := by
      have h : Weak selected.point.channel b.left := shared ▸ selected.point.outer.upperBound
      change Weak selected.admitted.channel b.left
      rwa [← selected.point_channel]
    have excluded : ¬ Nonempty (NamedEquivalent selected.channel.name b.left.name) :=
      excludeBoundaryBelow selected.returns bBounds other outside first second outsideOrder
    let gap : RealOrder.Strict selected.admitted.channel b.left :=
      Separation.strictOfWeak baseWeak excluded
    exact ⟨evidence, selected, bBounds, gap, orbit, rfl⟩
  | reverse shared other outside first second outsideOrder =>
    have baseWeak : Weak b.right selected.channel := by
      have h : Weak b.right selected.point.channel := shared ▸ selected.point.outer.lowerBound
      change Weak b.right selected.admitted.channel
      rwa [← selected.point_channel]
    have excluded : ¬ Nonempty (NamedEquivalent selected.channel.name b.right.name) :=
      excludeBoundaryAbove selected.returns bBounds other outside first second outsideOrder
    have excludedSymm : ¬ Nonempty (NamedEquivalent b.right.name selected.channel.name) := fun ⟨eq⟩ =>
      excluded ⟨eq.symm⟩
    let gap : RealOrder.Strict b.right selected.admitted.channel :=
      Separation.strictOfWeak baseWeak excludedSymm
    exact ⟨evidence, selected, bBounds, gap, orbit, rfl⟩

/-- Try the fast 1D real-axis pullback chain, return-bank selection, and interval-arithmetic itinerary check. -/
private def tryFastBuild (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (boundary : SharedBoundaryData polynomial a b)
    (extra : Nat) (request rootRequest : Option Rational) :
    Option (PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest) :=
  match FastPullback.tryWordChain polynomial a b extra with
  | none => none
  | some fastChain =>
    let table := returnTable polynomial (extra + 2)
    match SelectedReturnSite.trySelectReal fastChain.interval table rfl with
    | none => none
    | some selected =>
      match tryFastBBounds polynomial b extra selected.admitted.owner with
      | none => none
      | some bBounds =>
        some (assemble polynomial a b aToB bToA bToB degree boundary extra request rootRequest
          (.fast fastChain) selected bBounds)

/-- Construct an exact-period `(extra + 2)` orbit from the covering graph and shared-boundary data. -/
def build (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval)
    (aToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) a.left a.right b.left b.right)
    (bToA : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right a.left a.right)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (boundary : SharedBoundaryData polynomial a b)
    (extra : Nat) (request rootRequest : Option Rational) :
    PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest :=
  match tryFastBuild polynomial a b aToB bToA bToB degree boundary extra request rootRequest with
  | some fast => fast
  | none =>
    let chain := wordPullback (polynomial := polynomial) a b aToB bToA bToB request extra
    let selected := selectWordSite polynomial a b aToB bToA bToB degree extra request rootRequest chain
    let bBounds := computeWordBBounds polynomial a b aToB bToA bToB extra request chain
      (by unfold wordChainInterval at selected; exact selected)
    assemble polynomial a b aToB bToA bToB degree boundary extra request rootRequest
      (.full chain rfl) selected bBounds

/-- The retained return table `Q_(extra+2)`. -/
@[expose] def table
    (result : PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest) :
    ReturnTable polynomial (extra + 2) :=
  result.selected.table

/-- The admitted periodic root channel. -/
@[expose] def channel
    (result : PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest) :
    CoherentNamed :=
  result.selected.channel

/-- Construct an owned positive separation between `x_0` and any earlier positive iterate `1 ≤ k < extra + 2`. -/
def separation
    (result : PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest)
    (position : Nat) (positive : 1 ≤ position) (earlier : position < extra + 2) :
    OrbitSeparation result.channel (iterateChannel polynomial position result.channel) := by
  let bounds := result.bBounds position positive earlier
  cases boundary with
  | forward shared other outside first second outsideOrder =>
    exact OrbitSeparation.ofForward (Separation.BelowResult.strict bounds.1
      (Separation.below result.boundaryGap bounds.1))
  | reverse shared other outside first second outsideOrder =>
    exact OrbitSeparation.ofReverse (Separation.AboveResult.strict bounds.2
      (Separation.above result.boundaryGap bounds.2))

/-- Every orbit coordinate `0 ≤ j ≤ extra + 2` lies weakly inside its itinerary region (`A` or `B`). -/
def inRegion
    (result : PeriodWord polynomial a b aToB bToA bToB degree boundary extra request rootRequest)
    (position : Fin (extra + 3)) :
    (Weak a.left (result.orbit.read position) × Weak (result.orbit.read position) a.right) ⊕
      (Weak b.left (result.orbit.read position) × Weak (result.orbit.read position) b.right) := by
  if zero : position.val = 0 then
    have readEq : result.orbit.read position = result.selected.point.channel := by
      rw [result.orbit.read_eq_iterate, zero, result.selected.point_channel]
      rfl
    let outer := result.selected.point.outer
    exact .inl (readEq.symm ▸ ⟨outer.lowerBound, outer.upperBound⟩)
  else if earlier : position.val < extra + 2 then
    have positive : 1 ≤ position.val := Nat.pos_of_ne_zero zero
    have readEq : result.orbit.read position = iterateChannel polynomial position.val result.selected.channel :=
      result.orbit.read_eq_iterate position
    exact .inr (readEq.symm ▸ result.bBounds position.val positive earlier)
  else
    have atEnd : position.val = extra + 2 :=
      Nat.le_antisymm (Nat.le_of_lt_succ position.isLt) (Nat.le_of_not_lt earlier)
    have readEq : result.orbit.read position = iterateChannel polynomial (extra + 2) result.selected.channel := by
      rw [result.orbit.read_eq_iterate, atEnd]
      rfl
    let outer := result.selected.point.outer
    have lower0 : Weak a.left result.selected.channel := by
      change Weak a.left result.selected.admitted.channel
      rw [← result.selected.point_channel]
      exact outer.lowerBound
    have upper0 : Weak result.selected.channel a.right := by
      change Weak result.selected.admitted.channel a.right
      rw [← result.selected.point_channel]
      exact outer.upperBound
    have lowerEnd : Weak a.left (iterateChannel polynomial (extra + 2) result.selected.channel) :=
      (RealOrder.WeakThenWeak.build lower0 (.inr result.selected.returns.symm)).bound
    have upperEnd : Weak (iterateChannel polynomial (extra + 2) result.selected.channel) a.right :=
      (RealOrder.WeakThenWeak.build (.inr result.selected.returns) upper0).bound
    exact .inl (readEq.symm ▸ ⟨lowerEnd, upperEnd⟩)

end PeriodWord

end Purelib.Dynamics.Interval
end
