module

public import Purelib.Dynamics.Interval.Chaos.MonotoneAB
import Purelib.Dynamics.Interval.Chaos.NestedPullback
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Li–Yorke scrambled pairs and parameterized bit-stream families

Assembles the universal theorem `ScrambledPair.build (input : Input)` (and parameterized
`ScrambledPair.ofStreams`) for EVERY validated three-cycle `Input`, together with the
fast pure-rational specialization `MonotoneABSystem.buildScrambledPair` for certified
monotone `{A, B}` systems.
-/

public section
namespace Purelib.Dynamics.Interval.Chaos

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Dynamics.Interval (OrbitSeparation)
open Purelib.Dynamics.Interval.Itinerary (iterate_congr)
open Purelib.Dynamics.Interval.Entropy (RefinedThreeCycle buildRefinedThreeCycle)

/-! ### Shared helpers for periodic-orbit separation and liminf approach -/

private theorem rat64_eq : (64 : Rational) = 4 * 4 * 4 := by ring1

private theorem rat64_pos : (0 : Rational) < 64 := by
  rw [rat64_eq]
  exact mul_pos_direct (mul_pos_direct (by decide) (by decide)) (by decide)

private theorem rat64_inv : (64 : Rational)⁻¹ = (4 : Rational)⁻¹ * (4 : Rational)⁻¹ * (4 : Rational)⁻¹ := by
  rw [rat64_eq, Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]

/-- Iterate addition law: `iterateChannel P b (iterateChannel P a x) = iterateChannel P (a + b) x`. -/
private theorem iterateChannel_add (polynomial : CoefficientPolynomial) :
    (a b : Nat) → (x : CoherentNamed) →
    iterateChannel polynomial b (iterateChannel polynomial a x) =
      iterateChannel polynomial (a + b) x
  | 0, b, x => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by
    rw [Nat.succ_add]
    exact iterateChannel_add polynomial a b (iterateChannel polynomial 1 x)

/-- If `P^[p](z) ≃ z`, then `P^[m * p](z) ≃ z` for every `m : Nat`. -/
private def iterate_mul_equiv (polynomial : CoefficientPolynomial) {z : CoherentNamed} {p : Nat}
    (hPer : NamedEquivalent (iterateChannel polynomial p z).name z.name) :
    (m : Nat) → NamedEquivalent (iterateChannel polynomial (m * p) z).name z.name
  | 0 => by rw [Nat.zero_mul]; exact NamedEquivalent.refl z.name
  | m + 1 => by
    have ih := iterate_mul_equiv polynomial hPer m
    have hMul : (m + 1) * p = p + m * p := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hMul, ← iterateChannel_add polynomial p (m * p) z]
    exact (iterate_congr polynomial (m * p) hPer).trans ih

/-- Constructive asymptotic separation from EVERY periodic point `z` of ANY positive period `p > 0`,
given an unbounded schedule `avoidIdx k ≥ k` where `P^[avoidIdx k](x)` and `P^[avoidIdx k + (k + 1)](x)`
lie on opposite sides of a fixed strict gap `Strict a b` (either forward or reversed). -/
private def buildPeriodicSeparation (polynomial : CoefficientPolynomial) (x : CoherentNamed)
    (avoidIdx : Nat → Nat) (avoidIdx_ge : ∀ k, k ≤ avoidIdx k)
    {a b : CoherentNamed} (gapStrict : Strict a b)
    (hAvoid : ∀ k,
      (ApproxLe (iterateChannel polynomial (avoidIdx k) x) a ×
       ApproxLe b (iterateChannel polynomial (avoidIdx k + (k + 1)) x)) ⊕
      (ApproxLe (iterateChannel polynomial (avoidIdx k + (k + 1)) x) a ×
       ApproxLe b (iterateChannel polynomial (avoidIdx k) x)))
    (z : CoherentNamed)
    (p : Nat) (hp : 0 < p) (hPer : NamedEquivalent (iterateChannel polynomial p z).name z.name)
    (m : Nat) :
    (r : { t : Nat // m ≤ t }) ×
    { sep : OrbitSeparation (iterateChannel polynomial r.val x)
        (iterateChannel polynomial r.val z) // gapStrict.gap / 64 ≤ sep.gap } := by
  let k : Nat := (m + 1) * p - 1
  have hkPos : 1 ≤ (m + 1) * p := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) hp
  have hkSucc : k + 1 = (m + 1) * p := Nat.sub_add_cancel hkPos
  have hmk : m ≤ k := by
    have h1 : m + 1 ≤ (m + 1) * p := by
      have h := Nat.mul_le_mul_left (m + 1) hp
      rw [Nat.mul_one] at h; exact h
    omega0
  have hmT : m ≤ avoidIdx k := hmk.trans (avoidIdx_ge k)
  have hmT2 : m ≤ avoidIdx k + (k + 1) := hmT.trans (Nat.le_add_right _ _)
  let t1 := avoidIdx k
  let t2 := avoidIdx k + (k + 1)
  let xt1 := iterateChannel polynomial t1 x
  let xt2 := iterateChannel polynomial t2 x
  let zt1 := iterateChannel polynomial t1 z
  let zt2 := iterateChannel polynomial t2 z
  -- `zt2 ≃ zt1` because `t2 = t1 + (m + 1) * p`.
  have hZtEq : NamedEquivalent zt2.name zt1.name := by
    have hEq : zt2 = iterateChannel polynomial t1 (iterateChannel polynomial ((m + 1) * p) z) := by
      dsimp only [zt2, t2, t1]
      rw [hkSucc, iterateChannel_add polynomial ((m + 1) * p) t1 z, Nat.add_comm]
    rw [hEq]
    exact iterate_congr polynomial t1 (iterate_mul_equiv polynomial hPer (m + 1))
  have hDiv4 : ∀ {u v : Rational}, u ≤ v → u / 4 ≤ v / 4 := fun h =>
    mul_le_mul_of_nonneg_right_direct h (show (0 : Rational) ≤ (4 : Rational)⁻¹ by decide)
  have h64Eq : gapStrict.gap / 64 = ((gapStrict.gap / 4) / 4) / 4 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, rat64_inv]
    ring1
  have h16Ge64 : gapStrict.gap / 64 ≤ (gapStrict.gap / 4) / 4 := by
    have hPos : 0 ≤ gapStrict.gap / 64 := (div_pos_direct gapStrict.positive rat64_pos).le
    have h1 := rat_add_le_add_left (add_le_add_direct hPos (add_le_add_direct hPos hPos)) (gapStrict.gap / 64)
    have eL : gapStrict.gap / 64 + (0 + (0 + 0)) = gapStrict.gap / 64 := by ring1
    have eR : gapStrict.gap / 64 + (gapStrict.gap / 64 + (gapStrict.gap / 64 + gapStrict.gap / 64)) =
        (gapStrict.gap / 4) / 4 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, rat64_inv]
      have h4 : (4 : Rational)⁻¹ + ((4 : Rational)⁻¹ + ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) = 1 := by decide
      calc gapStrict.gap * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹ * (4 : Rational)⁻¹) +
              (gapStrict.gap * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹ * (4 : Rational)⁻¹) +
                (gapStrict.gap * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹ * (4 : Rational)⁻¹) +
                  gapStrict.gap * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹ * (4 : Rational)⁻¹)))
          = gapStrict.gap * (4 : Rational)⁻¹ * (4 : Rational)⁻¹ *
              ((4 : Rational)⁻¹ + ((4 : Rational)⁻¹ + ((4 : Rational)⁻¹ + (4 : Rational)⁻¹))) := by ring1
        _ = gapStrict.gap * (4 : Rational)⁻¹ * (4 : Rational)⁻¹ * 1 := by rw [h4]
        _ = gapStrict.gap * (4 : Rational)⁻¹ * (4 : Rational)⁻¹ := by ring1
    rw [eL, eR] at h1; exact h1
  have hQuarterLeHalf : gapStrict.gap / 4 ≤ gapStrict.gap / 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    exact mul_le_mul_of_nonneg_left_direct (by decide : (4 : Rational)⁻¹ ≤ (2 : Rational)⁻¹) gapStrict.positive.le
  match hAvoid k with
  | .inl ⟨hX1A, hBX2⟩ =>
    let ⟨s12, hG12⟩ := strictOfApproxLe hX1A gapStrict hBX2
    have hG12' : gapStrict.gap / 4 ≤ s12.gap := hQuarterLeHalf.trans hG12
    match cotransitiveStrict s12 zt1 with
    | .inl ⟨sXZ, hGXZ⟩ =>
      exact ⟨⟨t1, hmT⟩, ⟨⟨.inl sXZ, Strict.paidReadings sXZ, rfl⟩, h16Ge64.trans ((hDiv4 hG12').trans hGXZ)⟩⟩
    | .inr ⟨sZX, hGZX⟩ =>
      let rep := sZX.replaceFirst hZtEq.symm
      have hGap : gapStrict.gap / 64 ≤ rep.2.val.gap := by
        rw [rep.2.property.2.2, h64Eq]
        exact hDiv4 ((hDiv4 hG12').trans hGZX)
      exact ⟨⟨t2, hmT2⟩, ⟨⟨.inr rep.2.val, Strict.paidReadings rep.2.val, rfl⟩, hGap⟩⟩
  | .inr ⟨hX2A, hBX1⟩ =>
    let ⟨s21, hG21⟩ := strictOfApproxLe hX2A gapStrict hBX1
    have hG21' : gapStrict.gap / 4 ≤ s21.gap := hQuarterLeHalf.trans hG21
    match cotransitiveStrict s21 zt1 with
    | .inl ⟨sXZ, hGXZ⟩ =>
      let rep := sXZ.replaceSecond hZtEq.symm
      have hGap : gapStrict.gap / 64 ≤ rep.2.val.gap := by
        rw [rep.2.property.2.2, h64Eq]
        exact hDiv4 ((hDiv4 hG21').trans hGXZ)
      exact ⟨⟨t2, hmT2⟩, ⟨⟨.inl rep.2.val, Strict.paidReadings rep.2.val, rfl⟩, hGap⟩⟩
    | .inr ⟨sZX, hGZX⟩ =>
      exact ⟨⟨t1, hmT⟩, ⟨⟨.inr sZX, Strict.paidReadings sZX, rfl⟩, h16Ge64.trans ((hDiv4 hG21').trans hGZX)⟩⟩

/-- Effective threshold `K` such that `W / 2 ^ (k + 1) < eps` for all `k ≥ K` (when `0 ≤ W` and `0 < eps`). -/
private def halvingThreshold (W : Rational) (hW : 0 ≤ W) (eps : Rational) (hEps : 0 < eps) :
    { K : Nat // ∀ k, K ≤ k → W / (2 : Rational) ^ (k + 1) < eps } := by
  let K := Nat.log2 (Rounding.Floor.ceilNat (W ^ 2 / eps ^ 2)) + 1
  have hSmall : quarterRadius (W ^ 2) K < eps ^ 2 := by
    have h := Search.terminal_quarterRadius_lt (sq_nonneg_direct W) (pow_pos_direct hEps 2) 0
    rwa [Nat.zero_add] at h
  refine ⟨K, fun k hKk => ?_⟩
  have hNonneg : 0 ≤ W / (2 : Rational) ^ (k + 1) :=
    div_nonneg_direct hW (pow_pos_direct (show (0 : Rational) < 2 by decide) (k + 1)).le
  have hSq : (W / (2 : Rational) ^ (k + 1)) ^ 2 < eps ^ 2 := by
    rw [← quarterRadius_sq_eq W (k + 1)]
    exact (quarterRadius_antitone (sq_nonneg_direct W) (hKk.trans (Nat.le_succ k))).trans_lt hSmall
  by_cases hGe : eps ≤ W / (2 : Rational) ^ (k + 1)
  · exfalso
    have hBad : eps ^ 2 ≤ (W / (2 : Rational) ^ (k + 1)) ^ 2 := pow_le_pow_direct hEps.le hGe 2
    exact not_lt_of_ge hBad hSq
  · exact lt_of_not_ge hGe

/-! ### Universal Li–Yorke scrambled family & pair for EVERY three-cycle `Input` -/

/-- Construct the productive operationally real chaotic channel for any three-cycle `Input`
and any binary stream `σ : Nat → Bool`. -/
def scrambledChannel (input : Input) (σ : Nat → Bool) : CoherentNamed :=
  (refinedTower (buildRefinedThreeCycle input) σ).channel

/-- **Parameterized Universal Li–Yorke Theorem:**
For EVERY validated three-cycle `Input` and ANY two binary streams `σ, τ : Nat → Bool` differing
at an unbounded set of indices (`∀ k, { j // k ≤ j ∧ σ j ≠ τ j }`), constructs a full certified
`ScrambledPair input.polynomial`! -/
def ScrambledPair.ofStreams (input : Input) (σ τ : Nat → Bool)
    (hDiff : ∀ k, { j : Nat // k ≤ j ∧ σ j ≠ τ j }) :
    ScrambledPair input.polynomial := by
  let ref := buildRefinedThreeCycle input
  let tX := refinedTower ref σ
  let tY := refinedTower ref τ
  let gapStrict := ref.partition.nonAdjacentStrict (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
  let W0 := (sharedApproachBox ref 0).bracket.upper - (sharedApproachBox ref 0).bracket.lower
  have hW0 : 0 ≤ W0 := sub_nonneg_direct (sharedApproachBox ref 0).bracket.valid
  exact
    { first := tX.channel
      second := tY.channel
      firstReal := tX.isReal
      secondReal := tY.isReal
      hull :=
        { hullLower := ref.partition.hullLower
          hullUpper := ref.partition.hullUpper
          firstInHull := refinedChannel_inHull ref σ
          secondInHull := refinedChannel_inHull ref τ }
      limsup :=
        { sepGap := gapStrict.gap / 2
          sepGap_pos := div_pos_direct gapStrict.positive (by decide)
          divergeIndex := fun k => divergeIndex3 (hDiff k).val
          divergeIndex_ge := fun k => (hDiff k).property.1.trans (le_divergeIndex3 (hDiff k).val)
          limsupSeparated := fun k => by
            let j := (hDiff k).val
            have hNe : σ j ≠ τ j := (hDiff k).property.2
            let vX := (refinedChannel_visits ref σ j).2.1
            let vY := (refinedChannel_visits ref τ j).2.1
            cases hSX : σ j with
            | false =>
              cases hSY : τ j with
              | false => exact False.elim (hNe (hSX.trans hSY.symm))
              | true =>
                rw [hSX] at vX; rw [hSY] at vY
                cases hF : ref.isForward with
                | true =>
                  have h0 : refRegion ref 0 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h0] at vX; rw [h2] at vY
                  exact separationOfApproxLe vX.2 gapStrict vY.1
                | false =>
                  have h0 : refRegion ref 0 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h0] at vX; rw [h2] at vY
                  exact separationOfApproxLeRev vY.2 gapStrict vX.1
            | true =>
              cases hSY : τ j with
              | true => exact False.elim (hNe (hSX.trans hSY.symm))
              | false =>
                rw [hSX] at vX; rw [hSY] at vY
                cases hF : ref.isForward with
                | true =>
                  have h0 : refRegion ref 0 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h2] at vX; rw [h0] at vY
                  exact separationOfApproxLeRev vY.2 gapStrict vX.1
                | false =>
                  have h0 : refRegion ref 0 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h2] at vX; rw [h0] at vY
                  exact separationOfApproxLe vX.2 gapStrict vY.1 }
      liminf :=
        { approachIndex := approachIndex3
          approachIndex_ge := le_approachIndex3
          approachBox := fun k => (sharedApproachBox ref (k + 1)).bracket
          firstInApproachBox := fun k => (refinedChannel_visits ref σ k).1
          secondInApproachBox := fun k => (refinedChannel_visits ref τ k).1
          liminfApproach := fun eps epsPos =>
            let ⟨K, hK⟩ := halvingThreshold W0 hW0 eps epsPos
            ⟨K, fun k hKk => by
              rw [sharedApproachBox_width ref (k + 1)]
              exact hK k hKk⟩ }
      periodic :=
        { periodicSepGap := gapStrict.gap / 64
          periodicSepGap_pos := div_pos_direct gapStrict.positive rat64_pos
          separatedFromPeriodic := fun z p hp hPer m =>
            buildPeriodicSeparation input.polynomial tX.channel avoidIndex3 le_avoidIndex3 gapStrict
              (fun k => by
                let v0 := (refinedChannel_visits ref σ k).2.2.1
                let v2 := (refinedChannel_visits ref σ k).2.2.2
                cases hF : ref.isForward with
                | true =>
                  have h0 : refRegion ref 0 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h0] at v0; rw [h2] at v2
                  exact .inl ⟨v0.2, v2.1⟩
                | false =>
                  have h0 : refRegion ref 0 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h0] at v0; rw [h2] at v2
                  exact .inr ⟨v2.2, v0.1⟩)
              z p hp hPer m
          secondSeparatedFromPeriodic := fun z p hp hPer m =>
            buildPeriodicSeparation input.polynomial tY.channel avoidIndex3 le_avoidIndex3 gapStrict
              (fun k => by
                let v0 := (refinedChannel_visits ref τ k).2.2.1
                let v2 := (refinedChannel_visits ref τ k).2.2.2
                cases hF : ref.isForward with
                | true =>
                  have h0 : refRegion ref 0 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h0] at v0; rw [h2] at v2
                  exact .inl ⟨v0.2, v2.1⟩
                | false =>
                  have h0 : refRegion ref 0 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  have h2 : refRegion ref 2 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
                  rw [h0] at v0; rw [h2] at v2
                  exact .inr ⟨v2.2, v0.1⟩)
              z p hp hPer m } }

/-- **Universal Constructive Li–Yorke Theorem (`ScrambledPair.build`):**
Every validated three-cycle `Input` constructively produces a certified `ScrambledPair`
of productive operationally real CCL channels! -/
def ScrambledPair.build (input : Input) : ScrambledPair input.polynomial :=
  ScrambledPair.ofStreams input (fun _ => false) (fun _ => true)
    (fun k => ⟨k, le_refl k, by decide⟩)

/-! ### Fast pure-rational Li–Yorke scrambled pairs for `MonotoneABSystem` -/

/-- Exact strict real order between two rational constants `q1 < q2` with `gap = q2 - q1`. -/
private def exactStrictGap {q1 q2 : Rational} (hLt : q1 < q2) :
    { s : Strict (Coherence.exact (realPoint q1)) (Coherence.exact (realPoint q2)) // s.gap = q2 - q1 } :=
  ⟨{ firstState := (Coherence.exact (realPoint q1)).name.state
     firstPersists := fun hv => hv
     secondState := (Coherence.exact (realPoint q2)).name.state
     secondPersists := fun hv => hv
     gap := q2 - q1
     positive := sub_pos_direct hLt
     lower := fun {x y} hx hy => by
       have hxEq : x = realPoint q1 := hx
       have hyEq : y = realPoint q2 := hy
       rw [hxEq, hyEq]; exact le_refl _ }, rfl⟩

namespace MonotoneABSystem

variable {polynomial : CoefficientPolynomial}

/-- Productive operationally real chaotic channel for a `MonotoneABSystem` and bitstream `σ`. -/
def scrambledChannel (sys : MonotoneABSystem polynomial) (σ : Nat → Bool) : CoherentNamed :=
  (sys.abTower σ).channel

/-- **Fast Parameterized Monotone `{A, B}` Li–Yorke Theorem:**
Pure rational arithmetic execution (`O(L)` evaluations of `P`, zero algebraic degree growth). -/
def ofStreams (sys : MonotoneABSystem polynomial) (σ τ : Nat → Bool)
    (hDiff : ∀ k, { j : Nat // k ≤ j ∧ σ j ≠ τ j }) :
    ScrambledPair polynomial := by
  let tX := sys.abTower σ
  let tY := sys.abTower τ
  let ⟨gapStrict, _hGapEq⟩ := exactStrictGap sys.gap_lt
  let W0 := sys.a1 - sys.a0
  have hW0 : 0 ≤ W0 := sys.a_lt.le |> sub_nonneg_direct
  -- Lift `tX.channel ∈ [a0, a1]` into `[a0, b1]`.
  let inHullOf (t : RationalTower) (hInit : t.initial = sys.boundsA) :
      ApproxLe (Coherence.exact (realPoint sys.a0)) t.channel ×
      ApproxLe t.channel (Coherence.exact (realPoint sys.b1)) :=
    let in0 := t.inBracket 0
    have hB0 : t.bracket 0 = sys.boundsA := t.zero_eq.trans hInit
    have hLo : (t.bracket 0).lower = sys.a0 := congrArg Bounds.lower hB0
    have hHi : (t.bracket 0).upper = sys.a1 := congrArg Bounds.upper hB0
    ⟨hLo ▸ in0.1,
     ⟨fun eps epsPos =>
       let ⟨s1, _, ⟨p1, _, hBnd⟩⟩ := (hHi ▸ in0.2).bound eps epsPos
       ⟨s1, (Coherence.exact (realPoint sys.b1)).name.state, ⟨p1, fun hv => hv, fun {x y} hx hy => by
         have hyEq : y = realPoint sys.b1 := hy
         have h1 : x.re ≤ sys.a1 + eps := hBnd hx (by change _ = _; rfl)
         rw [hyEq]; change x.re ≤ sys.b1 + eps
         exact h1.trans (add_le_add_right_direct (sys.gap_lt.le.trans sys.b_lt.le) eps)⟩⟩⟩⟩
  exact
    { first := tX.channel
      second := tY.channel
      firstReal := tX.isReal
      secondReal := tY.isReal
      hull :=
        { hullLower := Coherence.exact (realPoint sys.a0)
          hullUpper := Coherence.exact (realPoint sys.b1)
          firstInHull := inHullOf tX (sys.abTower_initial σ)
          secondInHull := inHullOf tY (sys.abTower_initial τ) }
      limsup :=
        { sepGap := gapStrict.gap / 2
          sepGap_pos := div_pos_direct gapStrict.positive (by decide)
          divergeIndex := fun k => abDivergeIndex (hDiff k).val
          divergeIndex_ge := fun k => (hDiff k).property.1.trans (le_abDivergeIndex (hDiff k).val)
          limsupSeparated := fun k => by
            let j := (hDiff k).val
            have hNe : σ j ≠ τ j := (hDiff k).property.2
            let vX := (sys.abChannel_visits σ j).2.1
            let vY := (sys.abChannel_visits τ j).2.1
            cases hSX : σ j with
            | false =>
              cases hSY : τ j with
              | false => exact False.elim (hNe (hSX.trans hSY.symm))
              | true =>
                rw [hSX] at vX; rw [hSY] at vY; dsimp only [regLo, regHi] at vX vY
                exact separationOfApproxLe vX.2 gapStrict vY.1
            | true =>
              cases hSY : τ j with
              | true => exact False.elim (hNe (hSX.trans hSY.symm))
              | false =>
                rw [hSX] at vX; rw [hSY] at vY; dsimp only [regLo, regHi] at vX vY
                exact separationOfApproxLeRev vY.2 gapStrict vX.1 }
      liminf :=
        { approachIndex := abApproachIndex
          approachIndex_ge := le_abApproachIndex
          approachBox := fun k => (sys.sharedApproachAB (k + 1)).bracket
          firstInApproachBox := fun k => (sys.abChannel_visits σ k).1
          secondInApproachBox := fun k => (sys.abChannel_visits τ k).1
          liminfApproach := fun eps epsPos =>
            let ⟨K, hK⟩ := halvingThreshold W0 hW0 eps epsPos
            ⟨K, fun k hKk => by
              rw [sys.sharedApproachAB_width (k + 1)]
              exact hK k hKk⟩ }
      periodic :=
        { periodicSepGap := gapStrict.gap / 64
          periodicSepGap_pos := div_pos_direct gapStrict.positive rat64_pos
          separatedFromPeriodic := fun z p hp hPer m =>
            buildPeriodicSeparation polynomial tX.channel abAvoidIndex le_abAvoidIndex gapStrict
              (fun k =>
                let v0 := (sys.abChannel_visits σ k).2.2.1
                let v1 := (sys.abChannel_visits σ k).2.2.2
                .inl ⟨v0.2, v1.1⟩)
              z p hp hPer m
          secondSeparatedFromPeriodic := fun z p hp hPer m =>
            buildPeriodicSeparation polynomial tY.channel abAvoidIndex le_abAvoidIndex gapStrict
              (fun k =>
                let v0 := (sys.abChannel_visits τ k).2.2.1
                let v1 := (sys.abChannel_visits τ k).2.2.2
                .inl ⟨v0.2, v1.1⟩)
              z p hp hPer m } }

/-- **Fast Executable Monotone `{A, B}` Li–Yorke Scrambled Pair.** -/
def buildScrambledPair (sys : MonotoneABSystem polynomial) : ScrambledPair polynomial :=
  sys.ofStreams (fun _ => false) (fun _ => true) (fun k => ⟨k, le_refl k, by decide⟩)

end MonotoneABSystem

end Purelib.Dynamics.Interval.Chaos
end
