module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.ApproxLe
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Dynamics.Interval.Separation
public import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Sign
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive Li–Yorke schedules and scrambled-pair certificates
-/

public section
namespace Purelib.Dynamics.Interval.Chaos

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Dynamics.Interval (OrbitSeparation)
open Purelib.Dynamics.Interval.EndpointCover (Weak)

export Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
  (ApproxLe ApproxLeWitness strictOfApproxLe cotransitiveStrict)

/-- Forward `OrbitSeparation x y` from `ApproxLe x a`, `Strict a b`, and `ApproxLe b y`. -/
def separationOfApproxLe {x a b y : CoherentNamed}
    (hXA : ApproxLe x a) (hAB : Strict a b) (hBY : ApproxLe b y) :
    { sep : OrbitSeparation x y // hAB.gap / 2 ≤ sep.gap } :=
  let ⟨s, hGap⟩ := strictOfApproxLe hXA hAB hBY
  ⟨⟨.inl s, Strict.paidReadings s, rfl⟩, hGap⟩

/-- Reverse `OrbitSeparation y x` from `ApproxLe x a`, `Strict a b`, and `ApproxLe b y`. -/
def separationOfApproxLeRev {x a b y : CoherentNamed}
    (hXA : ApproxLe x a) (hAB : Strict a b) (hBY : ApproxLe b y) :
    { sep : OrbitSeparation y x // hAB.gap / 2 ≤ sep.gap } :=
  let ⟨s, hGap⟩ := strictOfApproxLe hXA hAB hBY
  ⟨⟨.inr s, Strict.paidReadings s, rfl⟩, hGap⟩

/-! ### Public `ScrambledPair` certificate -/

/-- Convex-hull containment certificate for both channels of a scrambled pair. -/
structure ScrambledPairHull (first second : CoherentNamed) : Type 2 where
  /-- Lower convex-hull bound containing the pair. -/
  hullLower : CoherentNamed
  /-- Upper convex-hull bound containing the pair. -/
  hullUpper : CoherentNamed
  /-- `first` lies inside `[hullLower, hullUpper]`. -/
  firstInHull : ApproxLe hullLower first × ApproxLe first hullUpper
  /-- `second` lies inside `[hullLower, hullUpper]`. -/
  secondInHull : ApproxLe hullLower second × ApproxLe second hullUpper

constructive_injectivity ScrambledPairHull

/-- Uniform limsup separation certificate along an unbounded diverging iterate schedule. -/
structure LimsupSeparation (polynomial : CoefficientPolynomial)
    (first second : CoherentNamed) : Type 2 where
  /-- Uniform positive rational limsup separation threshold `δ > 0`. -/
  sepGap : Rational
  /-- Positivity of `sepGap`. -/
  sepGap_pos : 0 < sepGap
  /-- Unbounded schedule of diverging iterate times. -/
  divergeIndex : Nat → Nat
  /-- `divergeIndex k ≥ k` for every stage `k`. -/
  divergeIndex_ge : ∀ k, k ≤ divergeIndex k
  /-- Uniform `OrbitSeparation` with `gap ≥ sepGap` at every `divergeIndex k`. -/
  limsupSeparated : (k : Nat) →
    { sep : OrbitSeparation (iterateChannel polynomial (divergeIndex k) first)
        (iterateChannel polynomial (divergeIndex k) second) // sepGap ≤ sep.gap }

constructive_injectivity LimsupSeparation

/-- Effective liminf approach certificate via shared shrinking rational boxes. -/
structure LiminfApproach (polynomial : CoefficientPolynomial)
    (first second : CoherentNamed) : Type 2 where
  /-- Unbounded schedule of approaching iterate times. -/
  approachIndex : Nat → Nat
  /-- `approachIndex k ≥ k` for every stage `k`. -/
  approachIndex_ge : ∀ k, k ≤ approachIndex k
  /-- Shared shrinking rational box containing BOTH `P^[approachIndex k](first)` and
  `P^[approachIndex k](second)` at stage `k`. -/
  approachBox : Nat → Rat.Interval.Bounds
  /-- `P^[approachIndex k](first)` lies in `approachBox k`. -/
  firstInApproachBox : (k : Nat) →
    ApproxLe (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).lower))
      (iterateChannel polynomial (approachIndex k) first) ×
    ApproxLe (iterateChannel polynomial (approachIndex k) first)
      (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).upper))
  /-- `P^[approachIndex k](second)` lies in `approachBox k`. -/
  secondInApproachBox : (k : Nat) →
    ApproxLe (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).lower))
      (iterateChannel polynomial (approachIndex k) second) ×
    ApproxLe (iterateChannel polynomial (approachIndex k) second)
      (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).upper))
  /-- Effective liminf approach: for every rational `eps > 0`, returns an explicit threshold `K`
  such that for all `k ≥ K`, `approachBox k` has width `< eps`. -/
  liminfApproach : (eps : Rational) → 0 < eps →
    { K : Nat // ∀ k, K ≤ k → (approachBox k).upper - (approachBox k).lower < eps }

constructive_injectivity LiminfApproach

/-- Uniform asymptotic separation of both channels from every periodic orbit of any positive period. -/
structure PeriodicAvoidance (polynomial : CoefficientPolynomial)
    (first second : CoherentNamed) : Type 2 where
  /-- Uniform positive rational separation threshold from every periodic orbit. -/
  periodicSepGap : Rational
  /-- Positivity of `periodicSepGap`. -/
  periodicSepGap_pos : 0 < periodicSepGap
  /-- Constructive asymptotic separation of `first` from EVERY periodic point `z` of ANY
  positive period `p > 0` (real or complex): for every lower bound `m`, produces an explicit
  iterate `r ≥ m` with `OrbitSeparation (P^[r](first)) (P^[r](z))` having `gap ≥ periodicSepGap`. -/
  separatedFromPeriodic : (z : CoherentNamed) →
    (p : Nat) → 0 < p → NamedEquivalent (iterateChannel polynomial p z).name z.name →
    (m : Nat) →
    (r : { t : Nat // m ≤ t }) ×
    { sep : OrbitSeparation (iterateChannel polynomial r.val first)
        (iterateChannel polynomial r.val z) // periodicSepGap ≤ sep.gap }
  /-- Symmetric constructive asymptotic separation of `second` from EVERY periodic point `z` of
  ANY positive period `p > 0` (real or complex). -/
  secondSeparatedFromPeriodic : (z : CoherentNamed) →
    (p : Nat) → 0 < p → NamedEquivalent (iterateChannel polynomial p z).name z.name →
    (m : Nat) →
    (r : { t : Nat // m ≤ t }) ×
    { sep : OrbitSeparation (iterateChannel polynomial r.val second)
        (iterateChannel polynomial r.val z) // periodicSepGap ≤ sep.gap }

constructive_injectivity PeriodicAvoidance

/-- Constructive Li–Yorke scrambled pair of productive operationally real CCL channels
`(first, second)` for a rational polynomial `polynomial`, certifying:
1. Uniform limsup separation (`limsup`),
2. Effective liminf approach (`liminf`),
3. Uniform asymptotic separation of both `first` and `second` from EVERY periodic orbit `z`
   of ANY positive period `p > 0` (real or complex) (`periodic`). -/
structure ScrambledPair (polynomial : CoefficientPolynomial) : Type 2 where
  /-- First productive operationally real CCL channel of the scrambled pair. -/
  first : CoherentNamed
  /-- Second productive operationally real CCL channel of the scrambled pair. -/
  second : CoherentNamed
  /-- Operational realness of `first`. -/
  firstReal : NamedEquivalent first.name first.conj.name
  /-- Operational realness of `second`. -/
  secondReal : NamedEquivalent second.name second.conj.name
  /-- Convex-hull bounds containing both channels. -/
  hull : ScrambledPairHull first second
  /-- Uniform limsup separation along an unbounded diverging schedule. -/
  limsup : LimsupSeparation polynomial first second
  /-- Effective liminf approach via shared shrinking rational boxes. -/
  liminf : LiminfApproach polynomial first second
  /-- Uniform asymptotic separation of both channels from every periodic orbit. -/
  periodic : PeriodicAvoidance polynomial first second

constructive_injectivity ScrambledPair

/-! ### Synchronized 3-state `{0, 1, 2}` schedule (for universal three-cycle `Input`) -/

/-- Valid abstract transitions of the refined 3-region graph: `0 → 1, 0 → 2, 1 → 1, 1 → 2, 2 → 0`. -/
@[expose] def validEdge3 (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 0 && v == 2) || (u == 1 && v == 1) ||
    (u == 1 && v == 2) || (u == 2 && v == 0)

/-- Length-5 distinguishing block `0 → 2 → 0 → 1 → 2 → (0)`: visits `0` at offset `+2`. -/
@[expose] def block3Zero : List Nat := [0, 2, 0, 1, 2]

/-- Length-5 distinguishing block `0 → 1 → 2 → 0 → 2 → (0)`: visits `2` at offset `+2`. -/
@[expose] def block3One : List Nat := [0, 1, 2, 0, 2]

/-- Period-avoiding block `0 → 1^k → 2 → (0)` of exact length `k + 2`:
visits `0` at offset `0` and `2` at offset `k + 1`. -/
@[expose] def avoidBlock3 (k : Nat) : List Nat :=
  0 :: List.replicate k 1 ++ [2]

/-- Exact length of `avoidBlock3 k`. -/
theorem avoidBlock3_length (k : Nat) : (avoidBlock3 k).length = k + 2 := by
  unfold avoidBlock3
  rw [List.length_append, List.length_cons, List.length_replicate]
  change (k + 1) + 1 = k + 2
  omega0

/-- Exact synchronized length of stage `k` in the 3-state schedule:
`5` (contraction) + `5 * (k + 1)` (shared approach) + `5` (diverging bit) + `(k + 2)` (period avoidance). -/
@[expose] def stageLen3 (k : Nat) : Nat :=
  5 + 5 * (k + 1) + 5 + (k + 2)

/-- Starting time of stage `k` in the 3-state schedule. -/
@[expose] def stageStart3 : Nat → Nat
  | 0 => 0
  | k + 1 => stageStart3 k + stageLen3 k

/-- Approach evaluation index at stage `k` (`stageStart3 k + 5`). -/
@[expose] def approachIndex3 (k : Nat) : Nat := stageStart3 k + 5

/-- Diverging evaluation index at stage `k` (`stageStart3 k + 5 + 5 * (k + 1) + 2`). -/
@[expose] def divergeIndex3 (k : Nat) : Nat := stageStart3 k + 5 + 5 * (k + 1) + 2

/-- Period-avoidance start index at stage `k` (`stageStart3 k + 5 + 5 * (k + 1) + 5`). -/
@[expose] def avoidIndex3 (k : Nat) : Nat := stageStart3 k + 5 + 5 * (k + 1) + 5

/-- `k ≤ stageStart3 k` for every `k`. -/
theorem le_stageStart3 : (k : Nat) → k ≤ stageStart3 k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := le_stageStart3 k
    unfold stageStart3 stageLen3
    omega0

/-- `k ≤ approachIndex3 k` for every `k`. -/
theorem le_approachIndex3 (k : Nat) : k ≤ approachIndex3 k :=
  (le_stageStart3 k).trans (Nat.le_add_right _ _)

/-- `k ≤ divergeIndex3 k` for every `k`. -/
theorem le_divergeIndex3 (k : Nat) : k ≤ divergeIndex3 k :=
  (le_stageStart3 k).trans (by unfold divergeIndex3; omega0)

/-- `k ≤ avoidIndex3 k` for every `k`. -/
theorem le_avoidIndex3 (k : Nat) : k ≤ avoidIndex3 k :=
  (le_stageStart3 k).trans (by unfold avoidIndex3; omega0)

/-! ### Synchronized 2-state `{A, B}` schedule (for fast monotone `MonotoneABSystem`) -/

/-- Length-4 distinguishing `{A, B}` block `A B A B`: visits `A` (`false`) at offset `+2`. -/
@[expose] def abBlock0 : List Bool := [false, true, false, true]

/-- Length-4 distinguishing `{A, B}` block `A B B B`: visits `B` (`true`) at offset `+2`. -/
@[expose] def abBlock1 : List Bool := [false, true, true, true]

/-- Period-avoiding `{A, B}` block `A B^(k+1)` of exact length `k + 2`:
visits `A` (`false`) at offset `0` and `B` (`true`) at offset `k + 1`. -/
@[expose] def abAvoidBlock (k : Nat) : List Bool :=
  false :: List.replicate (k + 1) true

/-- Exact length of `abAvoidBlock k`. -/
theorem abAvoidBlock_length (k : Nat) : (abAvoidBlock k).length = k + 2 := by
  unfold abAvoidBlock
  rw [List.length_cons, List.length_replicate]

/-- Exact synchronized length of stage `k` in the 2-state `{A, B}` schedule:
`4` (contraction) + `4 * (k + 1)` (shared approach) + `4` (diverging bit) + `(k + 2)` (period avoidance). -/
@[expose] def abStageLen (k : Nat) : Nat :=
  4 + 4 * (k + 1) + 4 + (k + 2)

/-- Starting time of stage `k` in the 2-state `{A, B}` schedule. -/
@[expose] def abStageStart : Nat → Nat
  | 0 => 0
  | k + 1 => abStageStart k + abStageLen k

/-- Approach evaluation index at stage `k` (`abStageStart k + 4`). -/
@[expose] def abApproachIndex (k : Nat) : Nat := abStageStart k + 4

/-- Diverging evaluation index at stage `k` (`abStageStart k + 4 + 4 * (k + 1) + 2`). -/
@[expose] def abDivergeIndex (k : Nat) : Nat := abStageStart k + 4 + 4 * (k + 1) + 2

/-- Period-avoidance start index at stage `k` (`abStageStart k + 4 + 4 * (k + 1) + 4`). -/
@[expose] def abAvoidIndex (k : Nat) : Nat := abStageStart k + 4 + 4 * (k + 1) + 4

/-- `k ≤ abStageStart k` for every `k`. -/
theorem le_abStageStart : (k : Nat) → k ≤ abStageStart k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := le_abStageStart k
    unfold abStageStart abStageLen
    omega0

/-- `k ≤ abApproachIndex k` for every `k`. -/
theorem le_abApproachIndex (k : Nat) : k ≤ abApproachIndex k :=
  (le_abStageStart k).trans (Nat.le_add_right _ _)

/-- `k ≤ abDivergeIndex k` for every `k`. -/
theorem le_abDivergeIndex (k : Nat) : k ≤ abDivergeIndex k :=
  (le_abStageStart k).trans (by unfold abDivergeIndex; omega0)

/-- `k ≤ abAvoidIndex k` for every `k`. -/
theorem le_abAvoidIndex (k : Nat) : k ≤ abAvoidIndex k :=
  (le_abStageStart k).trans (by unfold abAvoidIndex; omega0)

end Purelib.Dynamics.Interval.Chaos
end
