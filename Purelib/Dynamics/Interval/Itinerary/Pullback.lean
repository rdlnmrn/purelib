module

public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Dynamics.Interval.EndpointCover.Degree
public import Purelib.Dynamics.Interval.Itinerary
public import Purelib.Dynamics.Interval.PolyIVT
public import Purelib.Dynamics.Interval.ReturnSite
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Sign
public import Purelib.RootIsolation.Real.TotalBank
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealOrderSort
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.List.Adjacent.FirstChange
import Purelib.Data.List.Membership
import Purelib.Data.List.Sort.Insertion
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Square.Centered.Norm
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Unified backward pullbacks for a finite two-region word

Each pullback step isolates real roots of the two composed target annihilators
via `TotalRealBank`, filters to `[source.left, source.right]`, sorts all hits
with `Insertion.sort` and `RealOrderSort`, and extracts an adjacent opposite-
label pair via `FirstChange.firstChange`. Totality and pointwise image
containment follow directly from `PolyIVT.preimageOfTargetSignChange` and
`TotalRealBank.noRootAway`.
-/

public section
namespace Purelib.Dynamics.Interval.Itinerary

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Dense.Gaussian.Substitution
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign (outputReal)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Dynamics.Interval.SelectedReturnSite (EndpointReturnBounds)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.RootIsolation.Real (TotalRealBank TotalRealSite isolateTotal)

/-- Pulling out the last step of `iterateMap` equals applying `map` after `count` iterations. -/
theorem iterateMap_last {α : Type u} (map : α → α) :
    (count : Nat) → (item : α) →
    map (Data.Function.iterateMap map count item) = Data.Function.iterateMap map (count + 1) item
  | 0, _ => rfl
  | count + 1, item => iterateMap_last map count (map item)

private theorem pos64 : (0 : Rational) < 64 := by decide +kernel
private theorem pos8 : (0 : Rational) < 8 := by decide +kernel
private theorem pos2 : (0 : Rational) < 2 := by decide +kernel
private theorem inv64_nonneg : (0 : Rational) ≤ (64 : Rational)⁻¹ := by decide +kernel
private theorem inv8_sq : (8 : Rational)⁻¹ ^ 2 = (64 : Rational)⁻¹ := by decide +kernel
private theorem three_quarters_id : -((8 : Rational)⁻¹) - (8 : Rational)⁻¹ + 1 = (3 / 4 : Rational) := by decide +kernel
private theorem half_le_three_quarters : (2 : Rational)⁻¹ ≤ (3 / 4 : Rational) := by decide +kernel

/-- A strict real order excludes operational equivalence of the same channels. -/
private theorem strict_not_equiv {x y : CoherentNamed} (lt : RealOrder.Strict x y)
    (eq : NamedEquivalent x.name y.name) : False :=
  (lt.replaceSecond eq.symm).2.val.false_of_self

/-- A weak real order excludes strict order in the reverse direction. -/
private theorem weak_not_strict_rev {x y : CoherentNamed} (w : Weak x y) (lt : RealOrder.Strict y x) : False :=
  match w with
  | .inl h => h.not_reverse ⟨lt⟩
  | .inr eq => strict_not_equiv lt eq.symm

/-- Compose a weak bound followed by a strict bound into a strict bound. -/
private def strict_of_weak_strict {x y z : CoherentNamed} (w : Weak x y) (lt : RealOrder.Strict y z) :
    RealOrder.Strict x z :=
  match w with
  | .inl h => h.trans lt
  | .inr eq => (lt.replaceFirst eq.symm).2.val

/-- Compose a strict bound followed by a weak bound into a strict bound. -/
private def strict_of_strict_weak {x y z : CoherentNamed} (lt : RealOrder.Strict x y) (w : Weak y z) :
    RealOrder.Strict x z :=
  match w with
  | .inl h => lt.trans h
  | .inr eq => (lt.replaceSecond eq).2.val

/-- Compose two weak real-order bounds. -/
private def weak_trans {x y z : CoherentNamed} (h1 : Weak x y) (h2 : Weak y z) : Weak x z :=
  (RealOrder.WeakThenWeak.build h1 h2).bound

/-- Replace both endpoints of a strict real-order comparison across operational equivalences. -/
private def strict_replace_both {a a' b b' : CoherentNamed} (lt : RealOrder.Strict a b)
    (ea : NamedEquivalent a.name a'.name) (eb : NamedEquivalent b.name b'.name) :
    RealOrder.Strict a' b' :=
  ((lt.replaceFirst ea).2.val.replaceSecond eb).2.val

/-- Operational congruence for finite rational-polynomial iterates. -/
def iterate_congr (polynomial : CoefficientPolynomial) :
    (count : Nat) → {x y : CoherentNamed} → NamedEquivalent x.name y.name →
    NamedEquivalent (iterateChannel polynomial count x).name (iterateChannel polynomial count y).name
  | 0, _, _, eq => eq
  | count + 1, _, _, eq => iterate_congr polynomial count (endpointHorner _ _ eq)

/-- Certify `x < y` directly at canonical process state `stateAt ... m` once both semantic
allowances satisfy `8 * allowance ≤ ((vy.re - vx.re) / 4)^2` (avoiding `RealProjection`
and `strict_replace_both` transport overhead). -/
private def strictOfStateAt (x y : CoherentNamed) (m : Nat)
    (hLt : (Process.Sampling.witnessAt x.name.process x.name.state m).re <
      (Process.Sampling.witnessAt y.name.process y.name.state m).re)
    (hX : 8 * x.coherent.allowance (Process.Sampling.stateAt x.name.process x.name.state m) ≤
      (((Process.Sampling.witnessAt y.name.process y.name.state m).re -
        (Process.Sampling.witnessAt x.name.process x.name.state m).re) / 4) ^ 2)
    (hY : 8 * y.coherent.allowance (Process.Sampling.stateAt y.name.process y.name.state m) ≤
      (((Process.Sampling.witnessAt y.name.process y.name.state m).re -
        (Process.Sampling.witnessAt x.name.process x.name.state m).re) / 4) ^ 2) :
    RealOrder.Strict x y := by
  let sx := Process.Sampling.stateAt x.name.process x.name.state m
  let sy := Process.Sampling.stateAt y.name.process y.name.state m
  let vx := Process.Sampling.witnessAt x.name.process x.name.state m
  let vy := Process.Sampling.witnessAt y.name.process y.name.state m
  let d := vy.re - vx.re
  have dPos : 0 < d := by
    have h := sub_lt_sub_right_direct hLt vx.re
    have e : vx.re - vx.re = 0 := by ring1
    rwa [e] at h
  have pos4 : (0 : Rational) < 4 := by decide
  have d4Pos : 0 < d / 4 := div_pos_direct dPos pos4
  exact
    { firstState := sx
      firstPersists := fun p => Process.Sampling.stateAt_possible_at_start x.name.process x.name.state m p
      secondState := sy
      secondPersists := fun p => Process.Sampling.stateAt_possible_at_start y.name.process y.name.state m p
      gap := d / 2
      positive := div_pos_direct dPos pos2
      lower := fun {a b} ha hb => by
        have hXClose := x.coherent.possible_close ha
          (Process.Sampling.witnessAt_possible x.name.process x.name.state m)
        have hYClose := y.coherent.possible_close hb
          (Process.Sampling.witnessAt_possible y.name.process y.name.state m)
        have hXSq : (a.re - vx.re) ^ 2 ≤ (d / 4) ^ 2 := by
          have h1 := (Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq a vx).trans hXClose
          have e : 4 * (x.coherent.allowance sx + x.coherent.allowance sx) = 8 * x.coherent.allowance sx := by ring1
          rw [e] at h1
          exact h1.trans hX
        have hYSq : (b.re - vy.re) ^ 2 ≤ (d / 4) ^ 2 := by
          have h1 := (Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq b vy).trans hYClose
          have e : 4 * (y.coherent.allowance sy + y.coherent.allowance sy) = 8 * y.coherent.allowance sy := by ring1
          rw [e] at h1
          exact h1.trans hY
        have h1 := (Bounds.Square.signed_bounds_of_sq_le_sq d4Pos.le hYSq).1
        have h2 := (Bounds.Square.signed_bounds_of_sq_le_sq d4Pos.le hXSq).2
        have hSub := sub_le_sub_direct h1 h2
        have hAdd := add_le_add_right_direct hSub d
        have eL : -(d / 4) - d / 4 + d = d / 2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have hHalf : -((4 : Rational)⁻¹) - (4 : Rational)⁻¹ + 1 = (2 : Rational)⁻¹ := by decide
          calc -(d * (4 : Rational)⁻¹) - d * (4 : Rational)⁻¹ + d
              = d * (-((4 : Rational)⁻¹) - (4 : Rational)⁻¹ + 1) := by ring1
            _ = d * (2 : Rational)⁻¹ := by rw [hHalf]
        have eR : (b.re - vy.re) - (a.re - vx.re) + d = b.re - a.re := by dsimp only [d]; ring1
        rwa [eL, eR] at hAdd }

/-- Bounded direct state-sampling probe separating two coherent channels at low indices
`start, ..., start + fuel - 1` directly on their own process states. -/
def trySeparateReal (x y : CoherentNamed) :
    (fuel : Nat) → (start : Nat := 0) → Option (RealOrder.Strict x y ⊕ RealOrder.Strict y x)
  | 0, _ => none
  | fuel + 1, m =>
    let sx := Process.Sampling.stateAt x.name.process x.name.state m
    let sy := Process.Sampling.stateAt y.name.process y.name.state m
    let vx := Process.Sampling.witnessAt x.name.process x.name.state m
    let vy := Process.Sampling.witnessAt y.name.process y.name.state m
    if hLt : vx.re < vy.re then
      let tol := ((vy.re - vx.re) / 4) ^ 2
      if hX : 8 * x.coherent.allowance sx ≤ tol then
        if hY : 8 * y.coherent.allowance sy ≤ tol then
          some (.inl (strictOfStateAt x y m hLt hX hY))
        else trySeparateReal x y fuel (m + 1)
      else trySeparateReal x y fuel (m + 1)
    else if hGt : vy.re < vx.re then
      let tol := ((vx.re - vy.re) / 4) ^ 2
      if hY : 8 * y.coherent.allowance sy ≤ tol then
        if hX : 8 * x.coherent.allowance sx ≤ tol then
          some (.inr (strictOfStateAt y x m hGt hY hX))
        else trySeparateReal x y fuel (m + 1)
      else trySeparateReal x y fuel (m + 1)
    else trySeparateReal x y fuel (m + 1)

/-- Certify `x < y` from real-projection samples at index `m` once both error bounds
are at most `((y_m - x_m) / 8)^2`. -/
private def strictOfRealSample {x y : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) (yReal : NamedEquivalent y.name y.conj.name)
    (m : Nat)
    (hLt : ((RealProjection.source x).sample m).re < ((RealProjection.source y).sample m).re)
    (hSmallX : quarterRadius (RealProjection.source x).errorScale m ≤
      ((((RealProjection.source y).sample m).re - ((RealProjection.source x).sample m).re) / 8) ^ 2)
    (hSmallY : quarterRadius (RealProjection.source y).errorScale m ≤
      ((((RealProjection.source y).sample m).re - ((RealProjection.source x).sample m).re) / 8) ^ 2) :
    RealOrder.Strict x y := by
  let srcX := RealProjection.source x
  let srcY := RealProjection.source y
  let xProj := CoherentNamed.ofApproximation srcX.toApproximation
  let yProj := CoherentNamed.ofApproximation srcY.toApproximation
  let xEq : NamedEquivalent x.name xProj.name := RealProjection.equivalent x xReal
  let yEq : NamedEquivalent y.name yProj.name := RealProjection.equivalent y yReal
  let rx := (srcX.sample m).re
  let ry := (srcY.sample m).re
  let d := ry - rx
  have dPos : 0 < d := by
    have h := sub_lt_sub_right_direct hLt rx
    have e : rx - rx = 0 := by ring1
    rwa [e] at h
  have d8Pos : 0 < d / 8 := div_pos_direct dPos pos8
  let ltProj : RealOrder.Strict xProj yProj :=
    { firstState := m
      firstPersists := fun ⟨k, hk, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      secondState := m
      secondPersists := fun ⟨k, hk, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      gap := d / 2
      positive := div_pos_direct dPos pos2
      lower := fun {a b} ha hb => by
        obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨j, hj, rfl⟩ := hb
        have hXSq : ((srcX.sample i).re - rx) ^ 2 ≤ (d / 8) ^ 2 :=
          ((Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq _ _).trans
            (srcX.later_close hi)).trans hSmallX
        have hYSq : ((srcY.sample j).re - ry) ^ 2 ≤ (d / 8) ^ 2 :=
          ((Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq _ _).trans
            (srcY.later_close hj)).trans hSmallY
        have h1 := (Bounds.Square.signed_bounds_of_sq_le_sq d8Pos.le hYSq).1
        have h2 := (Bounds.Square.signed_bounds_of_sq_le_sq d8Pos.le hXSq).2
        have hSub := sub_le_sub_direct h1 h2
        have hAdd := add_le_add_right_direct hSub d
        have eL : -(d / 8) - d / 8 + d = d * (3 / 4 : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          calc -(d * (8 : Rational)⁻¹) - d * (8 : Rational)⁻¹ + d
              = d * (-((8 : Rational)⁻¹) - (8 : Rational)⁻¹ + 1) := by ring1
            _ = d * (3 / 4 : Rational) := by rw [three_quarters_id]
        have eR : ((srcY.sample j).re - ry) - ((srcX.sample i).re - rx) + d =
            (srcY.sample j).re - (srcX.sample i).re := by dsimp only [d, rx, ry]; ring1
        rw [eL, eR] at hAdd
        have hHalfLe : d / 2 ≤ d * (3 / 4 : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          exact mul_le_mul_of_nonneg_left_direct half_le_three_quarters dPos.le
        exact hHalfLe.trans hAdd }
  exact strict_replace_both ltProj xEq.symm yEq.symm

/-- If two real channels have strictly ordered rational-polynomial images, they are strictly ordered. -/
def orderOfImageStrict (polynomial : CoefficientPolynomial) {x y : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) (yReal : NamedEquivalent y.name y.conj.name)
    (imgLt : RealOrder.Strict (output polynomial x) (output polynomial y)) :
    RealOrder.Strict x y ⊕ RealOrder.Strict y x := by
  match trySeparateReal x y 12 0 with
  | some found => exact found
  | none =>
  let polyG := gaussianTable polynomial
  let srcX := RealProjection.source x
  let srcY := RealProjection.source y
  let xProj := CoherentNamed.ofApproximation srcX.toApproximation
  let yProj := CoherentNamed.ofApproximation srcY.toApproximation
  let xEq : NamedEquivalent x.name xProj.name := RealProjection.equivalent x xReal
  let yEq : NamedEquivalent y.name yProj.name := RealProjection.equivalent y yReal
  let evX := Evaluation.evaluate polyG srcX
  let evY := Evaluation.evaluate polyG srcY
  let evXEq : NamedEquivalent (output polynomial x).name (CoherentNamed.ofApproximation evX.toApproximation).name :=
    CoherentEvaluation.evaluate_agrees polyG x srcX xEq
  let evYEq : NamedEquivalent (output polynomial y).name (CoherentNamed.ofApproximation evY.toApproximation).name :=
    CoherentEvaluation.evaluate_agrees polyG y srcY yEq
  let evLt := strict_replace_both imgLt evXEq evYEq
  let radiusSq := srcX.centerBound + srcY.centerBound
  have radiusNonneg : 0 ≤ radiusSq := by
    have h := add_le_add_direct srcX.centerBound_nonneg srcY.centerBound_nonneg
    have e : (0 : Rational) + 0 = 0 := by decide
    rwa [e] at h
  have boundX : srcX.centerBound ≤ radiusSq := by
    have h := add_le_add_direct (le_refl srcX.centerBound) srcY.centerBound_nonneg
    have e : srcX.centerBound + 0 = srcX.centerBound := by ring1
    rwa [e] at h
  have boundY : srcY.centerBound ≤ radiusSq := by
    have h := add_le_add_direct srcX.centerBound_nonneg (le_refl srcY.centerBound)
    have e : 0 + srcY.centerBound = srcY.centerBound := by ring1
    rwa [e] at h
  let box := Centered.normBox radiusSq radiusNonneg
  let L := Dense.Gaussian.Bounds.Box.denseLipschitzBound polyG box
  have LPos : 0 < L := Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos polyG box
  let deltaSq := evLt.gap ^ 2 / L
  have deltaSqPos : 0 < deltaSq := div_pos_direct (pow_pos_direct evLt.positive 2) LPos
  let eps := deltaSq / 64
  have epsPos : 0 < eps := div_pos_direct deltaSqPos pos64
  let f1 : Nat := evLt.firstState
  let f2 : Nat := evLt.secondState
  let k0 : Nat := f1 + f2
  let sX : Nat := Nat.log2 (Rounding.Floor.ceilNat (srcX.errorScale / eps)) + 1
  let sY : Nat := Nat.log2 (Rounding.Floor.ceilNat (srcY.errorScale / eps)) + 1
  let m : Nat := (k0 + sX) + sY
  have mGeX : k0 + sX ≤ m := Nat.le_add_right (k0 + sX) sY
  have mGeY : k0 + sY ≤ m := by
    have e : (k0 + sX) + sY = (k0 + sY) + sX := by
      rw [Nat.add_assoc, Nat.add_comm sX sY, ← Nat.add_assoc]
    change k0 + sY ≤ (k0 + sX) + sY
    rw [e]
    exact Nat.le_add_right (k0 + sY) sX
  have mGe1 : f1 ≤ m :=
    (Nat.le_add_right f1 f2).trans ((Nat.le_add_right k0 sX).trans mGeX)
  have mGe2 : f2 ≤ m :=
    (Nat.le_add_left f2 f1).trans ((Nat.le_add_right k0 sX).trans mGeX)
  have hGapAtM : evLt.gap ≤ (polyG.eval (srcY.sample m)).re - (polyG.eval (srcX.sample m)).re := by
    have h := evLt.lower ⟨m, mGe1, rfl⟩ ⟨m, mGe2, rfl⟩
    change evLt.gap ≤ (evY.sample m).re - (evX.sample m).re at h
    dsimp only [evX, evY] at h
    rw [Evaluation.evaluate_sample, Evaluation.evaluate_sample] at h
    exact h
  have hDiffSq : deltaSq ≤ ((srcY.sample m).re - (srcX.sample m).re) ^ 2 := by
    have h1 : evLt.gap ^ 2 ≤ ((polyG.eval (srcY.sample m)).re - (polyG.eval (srcX.sample m)).re) ^ 2 :=
      pow_le_pow_direct evLt.positive.le hGapAtM 2
    have h2 : ((polyG.eval (srcY.sample m)).re - (polyG.eval (srcX.sample m)).re) ^ 2 ≤
        normSq (polyG.eval (srcY.sample m) - polyG.eval (srcX.sample m)) :=
      Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq _ _
    have xIn : box.Contains (srcX.sample m) :=
      Centered.normBox_contains radiusNonneg ((srcX.sample_bounded m).trans boundX)
    have yIn : box.Contains (srcY.sample m) :=
      Centered.normBox_contains radiusNonneg ((srcY.sample_bounded m).trans boundY)
    have hLip := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polyG yIn xIn
    have hNormReal : normSq (srcY.sample m - srcX.sample m) =
        ((srcY.sample m).re - (srcX.sample m).re) ^ 2 := by
      change ((srcY.sample m).re - (srcX.sample m).re) ^ 2 +
          ((srcY.sample m).im - (srcX.sample m).im) ^ 2 = _
      rw [RealProjection.source_sample_im, RealProjection.source_sample_im]
      ring1
    have hProd : evLt.gap ^ 2 ≤ L * ((srcY.sample m).re - (srcX.sample m).re) ^ 2 :=
      (h1.trans h2).trans (hNormReal ▸ hLip)
    have hDiv := mul_le_mul_of_nonneg_right_direct hProd (inv_pos_direct LPos).le
    dsimp only [deltaSq]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hCancel : L * ((srcY.sample m).re - (srcX.sample m).re) ^ 2 * L⁻¹ =
        ((srcY.sample m).re - (srcX.sample m).re) ^ 2 := by
      have hInv := Fraction.Field.mul_inv_cancel L (ne_of_gt LPos)
      calc L * ((srcY.sample m).re - (srcX.sample m).re) ^ 2 * L⁻¹
          = (L * L⁻¹) * ((srcY.sample m).re - (srcX.sample m).re) ^ 2 := by ring1
        _ = 1 * ((srcY.sample m).re - (srcX.sample m).re) ^ 2 := by rw [hInv]
        _ = ((srcY.sample m).re - (srcX.sample m).re) ^ 2 := by ring1
    rwa [hCancel] at hDiv
  have hSmallX : quarterRadius srcX.errorScale m < eps :=
    (quarterRadius_antitone srcX.errorScale_nonneg mGeX).trans_lt
      (Search.terminal_quarterRadius_lt srcX.errorScale_nonneg epsPos k0)
  have hSmallY : quarterRadius srcY.errorScale m < eps :=
    (quarterRadius_antitone srcY.errorScale_nonneg mGeY).trans_lt
      (Search.terminal_quarterRadius_lt srcY.errorScale_nonneg epsPos k0)
  have hEpsLe : ∀ (d : Rational), deltaSq ≤ d ^ 2 → eps ≤ (d / 8) ^ 2 := fun d hD => by
    have h1 := mul_le_mul_of_nonneg_right_direct hD inv64_nonneg
    have eL : deltaSq * (64 : Rational)⁻¹ = eps := by
      dsimp only [eps]; rw [Fraction.Field.div_eq_mul_inv_direct]
    have eR : d ^ 2 * (64 : Rational)⁻¹ = (d / 8) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      calc d ^ 2 * (64 : Rational)⁻¹ = d ^ 2 * (8 : Rational)⁻¹ ^ 2 := by rw [inv8_sq]
        _ = (d * (8 : Rational)⁻¹) ^ 2 := by ring1
    rwa [eL, eR] at h1
  let rx := (srcX.sample m).re
  let ry := (srcY.sample m).re
  if hLt : rx < ry then
    exact .inl (strictOfRealSample xReal yReal m hLt
      (hSmallX.le.trans (hEpsLe (ry - rx) hDiffSq))
      (hSmallY.le.trans (hEpsLe (ry - rx) hDiffSq)))
  else if hGt : ry < rx then
    have hDiffSq' : deltaSq ≤ (rx - ry) ^ 2 := by
      have e : (ry - rx) ^ 2 = (rx - ry) ^ 2 := by dsimp only [rx, ry]; ring1
      rwa [e] at hDiffSq
    exact .inr (strictOfRealSample yReal xReal m hGt
      (hSmallY.le.trans (hEpsLe (rx - ry) hDiffSq'))
      (hSmallX.le.trans (hEpsLe (rx - ry) hDiffSq')))
  else
    have hEq : rx = ry := le_antisymm (le_of_not_gt_direct hGt) (le_of_not_gt_direct hLt)
    have hZero : ((srcY.sample m).re - (srcX.sample m).re) ^ 2 = 0 := by
      change (ry - rx) ^ 2 = 0
      rw [hEq]
      have e : ry - ry = 0 := by ring1
      rw [e]; decide
    exact False.elim (lt_irrefl 0 (deltaSqPos.trans_le (hZero ▸ hDiffSq)))

set_option genInjectivity false in
/-- A real algebraic site in `[source.left, source.right]` mapping to either `low` (`false`) or `high` (`true`). -/
private structure HitSite (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    (low high : CoherentNamed) : Type 2 where
  /-- Admitted real root channel. -/
  channel : CoherentNamed
  /-- Algebraic owner of `channel`. -/
  owner : Sidecar channel
  /-- Operational realness of `channel`. -/
  real : NamedEquivalent channel.name channel.conj.name
  /-- `source.left ≤ channel`. -/
  lowerInside : Weak source.left channel
  /-- `channel ≤ source.right`. -/
  upperInside : Weak channel source.right
  /-- `false` when `P(channel) ≃ low`; `true` when `P(channel) ≃ high`. -/
  label : Bool
  /-- Operational image identity `P(channel) ≃ target`. -/
  imageEq : NamedEquivalent (output polynomial channel).name (if label then high else low).name

set_option genInjectivity false in
/-- Outcome of filtering one `TotalRealSite` against `[source.left, source.right]` and `target`. -/
private inductive SiteCheck (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    (low high : CoherentNamed) (tag : Bool) (siteChannel : CoherentNamed) : Type 2 where
  /-- Accepted into the target hit list. -/
  | kept (hit : HitSite polynomial source low high) (chEq : hit.channel = siteChannel)
      (labelEq : hit.label = tag) : SiteCheck polynomial source low high tag siteChannel
  /-- Strictly below `source.left`. -/
  | belowLeft (lt : RealOrder.Strict siteChannel source.left) :
      SiteCheck polynomial source low high tag siteChannel
  /-- Strictly above `source.right`. -/
  | aboveRight (lt : RealOrder.Strict source.right siteChannel) :
      SiteCheck polynomial source low high tag siteChannel
  /-- Image strictly below `target`. -/
  | imageBelow (lt : RealOrder.Strict (output polynomial siteChannel) (if tag then high else low)) :
      SiteCheck polynomial source low high tag siteChannel
  /-- Image strictly above `target`. -/
  | imageAbove (lt : RealOrder.Strict (if tag then high else low) (output polynomial siteChannel)) :
      SiteCheck polynomial source low high tag siteChannel

/-- Test one `TotalRealSite` for membership in `[source.left, source.right]` and `P(site) ≃ target`. -/
private def checkTargetSite (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    {low high : CoherentNamed} (tag : Bool)
    (targetOwner : Sidecar (if tag then high else low))
    (targetReal : NamedEquivalent (if tag then high else low).name (if tag then high else low).conj.name)
    {g : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (site : TotalRealSite g) : SiteCheck polynomial source low high tag site.channel :=
  match (Sidecar.compareOrder source.leftOwner site.owner source.leftReal site.real).order with
  | .inr (.inr sLtL) => .belowLeft sLtL
  | .inl eqL =>
    match (Sidecar.compareOrder site.owner source.rightOwner site.real source.rightReal).order with
    | .inr (.inr rLtS) => .aboveRight rLtS
    | .inl eqR =>
      let ev := AlgebraicInput.evaluate site.owner (gaussianTable polynomial)
      let outReal := outputReal (Ascending.ofAscending polynomial) site.channel site.real
      match (Sidecar.compareOrder ev.output targetOwner outReal targetReal).order with
      | .inl imgEq => .kept ⟨site.channel, site.owner, site.real, .inr eqL, .inr eqR, tag, imgEq⟩ rfl rfl
      | .inr (.inl ltT) => .imageBelow ltT
      | .inr (.inr gtT) => .imageAbove gtT
    | .inr (.inl ltR) =>
      let ev := AlgebraicInput.evaluate site.owner (gaussianTable polynomial)
      let outReal := outputReal (Ascending.ofAscending polynomial) site.channel site.real
      match (Sidecar.compareOrder ev.output targetOwner outReal targetReal).order with
      | .inl imgEq => .kept ⟨site.channel, site.owner, site.real, .inr eqL, .inl ltR, tag, imgEq⟩ rfl rfl
      | .inr (.inl ltT) => .imageBelow ltT
      | .inr (.inr gtT) => .imageAbove gtT
  | .inr (.inl ltL) =>
    match (Sidecar.compareOrder site.owner source.rightOwner site.real source.rightReal).order with
    | .inr (.inr rLtS) => .aboveRight rLtS
    | .inl eqR =>
      let ev := AlgebraicInput.evaluate site.owner (gaussianTable polynomial)
      let outReal := outputReal (Ascending.ofAscending polynomial) site.channel site.real
      match (Sidecar.compareOrder ev.output targetOwner outReal targetReal).order with
      | .inl imgEq => .kept ⟨site.channel, site.owner, site.real, .inl ltL, .inr eqR, tag, imgEq⟩ rfl rfl
      | .inr (.inl ltT) => .imageBelow ltT
      | .inr (.inr gtT) => .imageAbove gtT
    | .inr (.inl ltR) =>
      let ev := AlgebraicInput.evaluate site.owner (gaussianTable polynomial)
      let outReal := outputReal (Ascending.ofAscending polynomial) site.channel site.real
      match (Sidecar.compareOrder ev.output targetOwner outReal targetReal).order with
      | .inl imgEq => .kept ⟨site.channel, site.owner, site.real, .inl ltL, .inl ltR, tag, imgEq⟩ rfl rfl
      | .inr (.inl ltT) => .imageBelow ltT
      | .inr (.inr gtT) => .imageAbove gtT

/-- Filter a `TotalRealBank`'s site list into accepted `HitSite` entries with rejection reasons for every other site. -/
private def filterTargetSites (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    {low high : CoherentNamed} (tag : Bool)
    (targetOwner : Sidecar (if tag then high else low))
    (targetReal : NamedEquivalent (if tag then high else low).name (if tag then high else low).conj.name)
    {g : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} :
    (sites : List (TotalRealSite g)) →
    (hits : List (HitSite polynomial source low high)) ×
      PLift (∀ h ∈ hits, h.label = tag) ×
      PLift (∀ s ∈ sites,
        (∃ h ∈ hits, h.channel = s.channel) ∨
        Nonempty (RealOrder.Strict s.channel source.left) ∨
        Nonempty (RealOrder.Strict source.right s.channel) ∨
        Nonempty (RealOrder.Strict (output polynomial s.channel) (if tag then high else low)) ∨
        Nonempty (RealOrder.Strict (if tag then high else low) (output polynomial s.channel)))
  | [] => ⟨[], ⟨fun _ hm => by cases hm⟩, ⟨fun _ hm => by cases hm⟩⟩
  | site :: rest =>
    let ⟨tailHits, ⟨tailLab⟩, ⟨tailCov⟩⟩ :=
      filterTargetSites polynomial source tag targetOwner targetReal rest
    match checkTargetSite polynomial source tag targetOwner targetReal site with
    | .kept hit chEq labEq =>
      ⟨hit :: tailHits,
        ⟨fun h hm => by
          cases hm with
          | head => exact labEq
          | tail _ hT => exact tailLab h hT⟩,
        ⟨fun s hm => by
          cases hm with
          | head => exact Or.inl ⟨hit, List.Mem.head _, chEq⟩
          | tail _ hT =>
            match tailCov s hT with
            | Or.inl ⟨h, hM, hC⟩ => exact Or.inl ⟨h, List.Mem.tail _ hM, hC⟩
            | Or.inr r => exact Or.inr r⟩⟩
    | .belowLeft lt =>
      ⟨tailHits, ⟨tailLab⟩, ⟨fun s hm => by
        cases hm with
        | head => exact Or.inr (Or.inl ⟨lt⟩)
        | tail _ hT => exact tailCov s hT⟩⟩
    | .aboveRight lt =>
      ⟨tailHits, ⟨tailLab⟩, ⟨fun s hm => by
        cases hm with
        | head => exact Or.inr (Or.inr (Or.inl ⟨lt⟩))
        | tail _ hT => exact tailCov s hT⟩⟩
    | .imageBelow lt =>
      ⟨tailHits, ⟨tailLab⟩, ⟨fun s hm => by
        cases hm with
        | head => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt⟩)))
        | tail _ hT => exact tailCov s hT⟩⟩
    | .imageAbove lt =>
      ⟨tailHits, ⟨tailLab⟩, ⟨fun s hm => by
        cases hm with
        | head => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lt⟩)))
        | tail _ hT => exact tailCov s hT⟩⟩

/-- Convert a site-filter rejection or hit separation into strict separation from a real preimage `r`. -/
private theorem away_of_filter_or_hits {polynomial : CoefficientPolynomial} {source : OwnedInterval}
    {low high : CoherentNamed} {tag : Bool}
    {g : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {sites : List (TotalRealSite g)} {hits : List (HitSite polynomial source low high)}
    (cov : ∀ s ∈ sites,
      (∃ h ∈ hits, h.channel = s.channel) ∨
      Nonempty (RealOrder.Strict s.channel source.left) ∨
      Nonempty (RealOrder.Strict source.right s.channel) ∨
      Nonempty (RealOrder.Strict (output polynomial s.channel) (if tag then high else low)) ∨
      Nonempty (RealOrder.Strict (if tag then high else low) (output polynomial s.channel)))
    {r : CoherentNamed} (rReal : NamedEquivalent r.name r.conj.name)
    (rLo : Weak source.left r) (rHi : Weak r source.right)
    (rImg : NamedEquivalent (output polynomial r).name (if tag then high else low).name)
    (hitsAway : ∀ h ∈ hits, Nonempty (RealOrder.Strict r h.channel) ∨ Nonempty (RealOrder.Strict h.channel r)) :
    ∀ s ∈ sites, Nonempty (RealOrder.Strict r s.channel) ∨ Nonempty (RealOrder.Strict s.channel r) := by
  intro s hs
  match cov s hs with
  | Or.inl ⟨h, hMem, hCh⟩ => exact hCh ▸ hitsAway h hMem
  | Or.inr (Or.inl ⟨sLtL⟩) => exact Or.inr ⟨strict_of_strict_weak sLtL rLo⟩
  | Or.inr (Or.inr (Or.inl ⟨rLtS⟩)) => exact Or.inl ⟨strict_of_weak_strict rHi rLtS⟩
  | Or.inr (Or.inr (Or.inr (Or.inl ⟨imgLt⟩))) =>
    have hStrict : RealOrder.Strict (output polynomial s.channel) (output polynomial r) :=
      (imgLt.replaceSecond rImg.symm).2.val
    match orderOfImageStrict polynomial s.real rReal hStrict with
    | .inl sLtR => exact Or.inr ⟨sLtR⟩
    | .inr rLtS => exact Or.inl ⟨rLtS⟩
  | Or.inr (Or.inr (Or.inr (Or.inr ⟨imgGt⟩))) =>
    have hStrict : RealOrder.Strict (output polynomial r) (output polynomial s.channel) :=
      (imgGt.replaceFirst rImg.symm).2.val
    match orderOfImageStrict polynomial rReal s.real hStrict with
    | .inl rLtS => exact Or.inl ⟨rLtS⟩
    | .inr sLtR => exact Or.inr ⟨sLtR⟩

/-- Every element of a pairwise weakly ordered list split as `before ++ left :: right :: after`
lies weakly below `left` or weakly above `right`. -/
private theorem pairwise_split_side {Alpha : Type u} {R : Alpha → Alpha → Prop}
    (rRefl : ∀ x, R x x) :
    ∀ (before : List Alpha) (left right : Alpha) (after : List Alpha),
      (before ++ left :: right :: after).Pairwise R →
      ∀ x ∈ before ++ left :: right :: after, R x left ∨ R right x
  | [], left, right, after, pw, x, hx => by
    cases hx with
    | head => exact Or.inl (rRefl left)
    | tail _ hx' =>
      have hTail := (List.pairwise_cons.mp pw).2
      cases hx' with
      | head => exact Or.inr (rRefl right)
      | tail _ hAfter => exact Or.inr ((List.pairwise_cons.mp hTail).1 x hAfter)
  | head :: before, left, right, after, pw, x, hx => by
    have ⟨hHead, hRest⟩ := List.pairwise_cons.mp pw
    cases hx with
    | head =>
      have hLeftMem : left ∈ before ++ left :: right :: after :=
        Data.List.Membership.mem_append.mpr (Or.inr (List.Mem.head _))
      exact Or.inl (hHead left hLeftMem)
    | tail _ hx' => exact pairwise_split_side rRefl before left right after hRest x hx'

/-- Refute an empty target hit list when a covering inequality guarantees a real preimage of `target`. -/
private theorem refuteEmptyTargetHits {polynomial : CoefficientPolynomial}
    {source : OwnedInterval} {low high : CoherentNamed} (tag : Bool)
    (targetOwner : Sidecar (if tag then high else low))
    (targetReal : NamedEquivalent (if tag then high else low).name (if tag then high else low).conj.name)
    {span : Rat.Interval.Bounds}
    (loIn : RealOrder.Strict (Coherence.exact (realPoint span.lower)) source.left)
    (hiIn : RealOrder.Strict source.right (Coherence.exact (realPoint span.upper)))
    (compDegPos : 0 < (Composition.compose targetOwner.polynomial (gaussianTable polynomial)).natDegree)
    (bank : TotalRealBank (Composition.compose targetOwner.polynomial (gaussianTable polynomial)) span)
    (cov : ∀ s ∈ bank.sites,
      (∃ h ∈ ([] : List (HitSite polynomial source low high)), h.channel = s.channel) ∨
      Nonempty (RealOrder.Strict s.channel source.left) ∨
      Nonempty (RealOrder.Strict source.right s.channel) ∨
      Nonempty (RealOrder.Strict (output polynomial s.channel) (if tag then high else low)) ∨
      Nonempty (RealOrder.Strict (if tag then high else low) (output polynomial s.channel)))
    (bracket :
      (Weak (output polynomial source.left) (if tag then high else low) ×
       Weak (if tag then high else low) (output polynomial source.right)) ⊕
      (Weak (if tag then high else low) (output polynomial source.left) ×
       Weak (output polynomial source.right) (if tag then high else low))) : False := by
  have refuteLeft : NamedEquivalent (output polynomial source.left).name (if tag then high else low).name → False :=
    fun eqL => by
      let res := PolyIVT.composedResidual source.leftOwner.residual.source source.leftOwner.residual.equivalent
        targetOwner.residual eqL compDegPos
      exact bank.noRootAway source.leftReal res loIn (source.order.trans hiIn)
        (away_of_filter_or_hits cov source.leftReal (.inr (NamedEquivalent.refl _)) (.inl source.order) eqL
          (fun _ hm => by cases hm))
  have refuteRight : NamedEquivalent (output polynomial source.right).name (if tag then high else low).name → False :=
    fun eqR => by
      let res := PolyIVT.composedResidual source.rightOwner.residual.source source.rightOwner.residual.equivalent
        targetOwner.residual eqR compDegPos
      exact bank.noRootAway source.rightReal res (loIn.trans source.order) hiIn
        (away_of_filter_or_hits cov source.rightReal (.inl source.order) (.inr (NamedEquivalent.refl _)) eqR
          (fun _ hm => by cases hm))
  have strictSigns :
      (RealOrder.Strict (output polynomial source.left) (if tag then high else low) ×
       RealOrder.Strict (if tag then high else low) (output polynomial source.right)) ⊕
      (RealOrder.Strict (if tag then high else low) (output polynomial source.left) ×
       RealOrder.Strict (output polynomial source.right) (if tag then high else low)) :=
    match bracket with
    | .inl ⟨.inr eqL, _⟩ => False.elim (refuteLeft eqL)
    | .inl ⟨_, .inr eqR⟩ => False.elim (refuteRight eqR.symm)
    | .inl ⟨.inl ltL, .inl gtR⟩ => .inl ⟨ltL, gtR⟩
    | .inr ⟨.inr eqL, _⟩ => False.elim (refuteLeft eqL.symm)
    | .inr ⟨_, .inr eqR⟩ => False.elim (refuteRight eqR)
    | .inr ⟨.inl gtL, .inl ltR⟩ => .inr ⟨gtL, ltR⟩
  let ivt := PolyIVT.preimageOfTargetSignChange (Ascending.ofAscending polynomial)
    source.leftReal source.rightReal targetOwner targetReal source.order strictSigns
  exact bank.noRootAway ivt.rootReal ivt.residual (loIn.trans ivt.lowerStrict) (ivt.upperStrict.trans hiIn)
    (away_of_filter_or_hits cov ivt.rootReal (.inl ivt.lowerStrict) (.inl ivt.upperStrict) ivt.imageEq
      (fun _ hm => by cases hm))

/-- Endpoint-image orientation witness for a pullback step from `interval` to `[low, high]`. -/
abbrev StepEndpointImages (polynomial : CoefficientPolynomial) {outerLeft outerRight : CoherentNamed}
    (interval : IntervalWithin outerLeft outerRight) (low high : CoherentNamed) : Type :=
  (NamedEquivalent (output polynomial interval.left).name low.name ×
   NamedEquivalent (output polynomial interval.right).name high.name) ⊕
  (NamedEquivalent (output polynomial interval.left).name high.name ×
   NamedEquivalent (output polynomial interval.right).name low.name)

set_option genInjectivity false in
/-- One exact pullback step from `source` to an inner target interval `inner ⊆ target`. -/
structure PullbackStep (polynomial : CoefficientPolynomial) (source target : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) source.left source.right target.left target.right)
    (inner : IntervalWithin target.left target.right) (request : Option Rational) : Type 2 where
  /-- Selected adjacent opposite-label subinterval inside `source`. -/
  interval : IntervalWithin source.left source.right
  /-- Exact endpoint-image identities mapping `{interval.left, interval.right}` onto `{inner.left, inner.right}`. -/
  endpointImages : StepEndpointImages polynomial interval inner.left inner.right
  /-- Every real algebraic point in `interval` maps weakly into `inner`. -/
  imageContained : (pt : IntervalWithin.Point interval) →
    Weak inner.left (output polynomial pt.channel) × Weak (output polynomial pt.channel) inner.right

constructive_injectivity PullbackStep

/-- Build one total pullback step via `TotalRealBank`, `Insertion.sort`, `FirstChange`, and `PolyIVT`. -/
def pullbackStep {polynomial : CoefficientPolynomial} (source target : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) source.left source.right target.left target.right)
    (inner : IntervalWithin target.left target.right) (request : Option Rational) :
    PullbackStep polynomial source target cover inner request := by
  let restricted := restrict inner.lowerInside inner.upperInside cover
  have degP : 0 < (Ascending.ofAscending polynomial).natDegree :=
    positive_degree polynomial source.left source.right inner.left inner.right restricted.cover inner.order
  have degLow : 0 < (Composition.compose inner.leftOwner.polynomial (gaussianTable polynomial)).natDegree :=
    composed_degree_positive inner.leftOwner.polynomial polynomial
      inner.leftOwner.residual.degreePositive degP
  have degHigh : 0 < (Composition.compose inner.rightOwner.polynomial (gaussianTable polynomial)).natDegree :=
    composed_degree_positive inner.rightOwner.polynomial polynomial
      inner.rightOwner.residual.degreePositive degP
  have nzLow := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos degLow
  have nzHigh := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos degHigh
  let ⟨span, loIn, hiIn⟩ := enclosingSpan source.leftOwner source.rightOwner source.leftReal source.rightReal
  let bankLow := isolateTotal _ nzLow span request 2000
  let bankHigh := isolateTotal _ nzHigh span request 2000
  let ⟨lowHits, ⟨lowLabs⟩, ⟨lowCov⟩⟩ :=
    filterTargetSites polynomial source (low := inner.left) (high := inner.right)
      false inner.leftOwner inner.leftReal bankLow.sites
  let ⟨highHits, ⟨highLabs⟩, ⟨highCov⟩⟩ :=
    filterTargetSites polynomial source (low := inner.left) (high := inner.right)
      true inner.rightOwner inner.rightReal bankHigh.sites
  match lowHits, lowLabs, lowCov with
  | [], _, lowCovEmpty =>
    have bracket :
        (Weak (output polynomial source.left) inner.left × Weak inner.left (output polynomial source.right)) ⊕
        (Weak inner.left (output polynomial source.left) × Weak (output polynomial source.right) inner.left) :=
      match restricted.cover with
      | .inl ⟨lo, hi⟩ => .inl ⟨lo, weak_trans (.inl inner.order) hi⟩
      | .inr ⟨lo, hi⟩ => .inr ⟨weak_trans (.inl inner.order) hi, lo⟩
    exact False.elim (refuteEmptyTargetHits false inner.leftOwner inner.leftReal
      loIn hiIn degLow bankLow lowCovEmpty bracket)
  | lowHead :: lowTail, lowLabs, lowCov =>
  match highHits, highLabs, highCov with
  | [], _, highCovEmpty =>
    have bracket :
        (Weak (output polynomial source.left) inner.right × Weak inner.right (output polynomial source.right)) ⊕
        (Weak inner.right (output polynomial source.left) × Weak (output polynomial source.right) inner.right) :=
      match restricted.cover with
      | .inl ⟨lo, hi⟩ => .inl ⟨weak_trans lo (.inl inner.order), hi⟩
      | .inr ⟨lo, hi⟩ => .inr ⟨hi, weak_trans lo (.inl inner.order)⟩
    exact False.elim (refuteEmptyTargetHits true inner.rightOwner inner.rightReal
      loIn hiIn degHigh bankHigh highCovEmpty bracket)
  | highHead :: highTail, highLabs, highCov =>
  let lowHits := lowHead :: lowTail
  let highHits := highHead :: highTail
  have lowHeadMem : lowHead ∈ lowHits := List.Mem.head _
  have highHeadMem : highHead ∈ highHits := List.Mem.head _
  let ch : HitSite polynomial source inner.left inner.right → CoherentNamed := fun h => h.channel
  let own : (h : HitSite polynomial source inner.left inner.right) → Sidecar (ch h) := fun h => h.owner
  let rl : (h : HitSite polynomial source inner.left inner.right) →
      NamedEquivalent (ch h).name (ch h).conj.name := fun h => h.real
  let hitWeak : HitSite polynomial source inner.left inner.right →
      HitSite polynomial source inner.left inner.right → Prop :=
    fun a b => Nonempty (Weak a.channel b.channel)
  have hitBefore : ∀ a b (ev : RealOrderSort.Evidence ch own rl a b),
      RealOrderSort.choose ch own rl a b ev = true → hitWeak a b := by
    intro a b ev hSel
    cases hOrd : ev.order with
    | inl eq => exact ⟨.inr eq⟩
    | inr dir =>
      cases dir with
      | inl lt => exact ⟨.inl lt⟩
      | inr _ =>
        unfold RealOrderSort.choose at hSel
        rw [hOrd] at hSel
        cases hSel
  have hitAfter : ∀ a b (ev : RealOrderSort.Evidence ch own rl a b),
      RealOrderSort.choose ch own rl a b ev = false → hitWeak b a := by
    intro a b ev hSel
    cases hOrd : ev.order with
    | inl _ =>
      unfold RealOrderSort.choose at hSel
      rw [hOrd] at hSel
      cases hSel
    | inr dir =>
      cases dir with
      | inl _ =>
        unfold RealOrderSort.choose at hSel
        rw [hOrd] at hSel
        cases hSel
      | inr lt => exact ⟨.inl lt⟩
  have hitTrans : ∀ {a b c}, hitWeak a b → hitWeak b c → hitWeak a c :=
    fun ⟨h1⟩ ⟨h2⟩ => ⟨weak_trans h1 h2⟩
  let allHits := lowHits ++ highHits
  let sorted := Data.List.Sort.Insertion.sort
    (RealOrderSort.compare ch own rl)
    (RealOrderSort.choose ch own rl)
    hitWeak hitBefore hitAfter (fun h1 h2 => hitTrans h1 h2) allHits
  have lowHeadSorted : lowHead ∈ sorted.values :=
    (Data.List.Sort.Insertion.Sorted.mem_iff _ _ _ sorted lowHead).mp
      (Data.List.Membership.mem_append.mpr (Or.inl lowHeadMem))
  have highHeadSorted : highHead ∈ sorted.values :=
    (Data.List.Sort.Insertion.Sorted.mem_iff _ _ _ sorted highHead).mp
      (Data.List.Membership.mem_append.mpr (Or.inr highHeadMem))
  let selected := Data.List.Adjacent.firstChange (fun h => h.label) sorted.values
    lowHead highHead lowHeadSorted highHeadSorted (lowLabs lowHead lowHeadMem) (highLabs highHead highHeadMem)
  let u := selected.left
  let v := selected.right
  have uWeakV : hitWeak u v := by
    have hTail : (u :: v :: selected.after).Pairwise hitWeak := by
      have pw0 := selected.split ▸ sorted.ordered
      revert pw0
      induction selected.before with
      | nil => exact fun h => h
      | cons _ _ ih => exact fun h => ih (List.pairwise_cons.mp h).2
    exact (List.pairwise_cons.mp hTail).1 v (List.Mem.head _)
  have epImgs : (NamedEquivalent (output polynomial u.channel).name inner.left.name ×
                 NamedEquivalent (output polynomial v.channel).name inner.right.name) ⊕
                (NamedEquivalent (output polynomial u.channel).name inner.right.name ×
                 NamedEquivalent (output polynomial v.channel).name inner.left.name) := by
    cases hU : u.label with
    | false =>
      cases hV : v.label with
      | false => exact False.elim (selected.different (hU.trans hV.symm))
      | true =>
        have eu := u.imageEq; rw [hU] at eu
        have ev := v.imageEq; rw [hV] at ev
        exact .inl ⟨eu, ev⟩
    | true =>
      cases hV : v.label with
      | true => exact False.elim (selected.different (hU.trans hV.symm))
      | false =>
        have eu := u.imageEq; rw [hU] at eu
        have ev := v.imageEq; rw [hV] at ev
        exact .inr ⟨eu, ev⟩
  have uNeV : ¬ Nonempty (NamedEquivalent u.channel.name v.channel.name) :=
    match epImgs with
    | .inl ⟨eu, ev⟩ => RealOrderSort.distinct_of_images ch u v (gaussianTable polynomial)
        inner.left inner.right eu ev inner.order
    | .inr ⟨eu, ev⟩ => fun ⟨eq⟩ =>
        RealOrderSort.distinct_of_images ch v u (gaussianTable polynomial)
          inner.left inner.right ev eu inner.order ⟨eq.symm⟩
  let uLtV : RealOrder.Strict u.channel v.channel :=
    match (Sidecar.compareOrder u.owner v.owner u.real v.real).order with
    | .inl eq => False.elim (uNeV ⟨eq⟩)
    | .inr (.inl lt) => lt
    | .inr (.inr rev) => False.elim (by obtain ⟨w⟩ := uWeakV; exact weak_not_strict_rev w rev)
  let interval : IntervalWithin source.left source.right :=
    ⟨u.channel, v.channel, u.owner, v.owner, u.real, v.real, uLtV, u.lowerInside, v.upperInside⟩
  have hitsSplit : ∀ h ∈ allHits, hitWeak h u ∨ hitWeak v h := by
    intro h hMem
    have hS : h ∈ selected.before ++ u :: v :: selected.after :=
      selected.split ▸ ((Data.List.Sort.Insertion.Sorted.mem_iff _ _ _ sorted h).mp hMem)
    exact pairwise_split_side (fun x => ⟨.inr (NamedEquivalent.refl _)⟩)
      selected.before u v selected.after (selected.split ▸ sorted.ordered) h hS
  have lowHitsSplit : ∀ h ∈ lowHits, hitWeak h u ∨ hitWeak v h :=
    fun h hm => hitsSplit h (Data.List.Membership.mem_append.mpr (Or.inl hm))
  have highHitsSplit : ∀ h ∈ highHits, hitWeak h u ∨ hitWeak v h :=
    fun h hm => hitsSplit h (Data.List.Membership.mem_append.mpr (Or.inr hm))
  have noBetweenLow : ∀ {r : CoherentNamed},
      NamedEquivalent r.name r.conj.name →
      RealOrder.Strict u.channel r → RealOrder.Strict r v.channel →
      NamedEquivalent (output polynomial r).name inner.left.name →
      Residual (Composition.compose inner.leftOwner.polynomial (gaussianTable polynomial)) r → False := by
    intro r rReal uLtR rLtV rImg rRes
    exact bankLow.noRootAway rReal rRes
      (strict_of_strict_weak loIn u.lowerInside |>.trans uLtR)
      (rLtV.trans (strict_of_weak_strict v.upperInside hiIn))
      (away_of_filter_or_hits lowCov rReal
        (.inl (strict_of_weak_strict u.lowerInside uLtR))
        (.inl (strict_of_strict_weak rLtV v.upperInside)) rImg
        (fun h hm =>
          match lowHitsSplit h hm with
          | Or.inl ⟨hLeU⟩ => Or.inr ⟨strict_of_weak_strict hLeU uLtR⟩
          | Or.inr ⟨vLeH⟩ => Or.inl ⟨strict_of_strict_weak rLtV vLeH⟩))
  have noBetweenHigh : ∀ {r : CoherentNamed},
      NamedEquivalent r.name r.conj.name →
      RealOrder.Strict u.channel r → RealOrder.Strict r v.channel →
      NamedEquivalent (output polynomial r).name inner.right.name →
      Residual (Composition.compose inner.rightOwner.polynomial (gaussianTable polynomial)) r → False := by
    intro r rReal uLtR rLtV rImg rRes
    exact bankHigh.noRootAway rReal rRes
      (strict_of_strict_weak loIn u.lowerInside |>.trans uLtR)
      (rLtV.trans (strict_of_weak_strict v.upperInside hiIn))
      (away_of_filter_or_hits highCov rReal
        (.inl (strict_of_weak_strict u.lowerInside uLtR))
        (.inl (strict_of_strict_weak rLtV v.upperInside)) rImg
        (fun h hm =>
          match highHitsSplit h hm with
          | Or.inl ⟨hLeU⟩ => Or.inr ⟨strict_of_weak_strict hLeU uLtR⟩
          | Or.inr ⟨vLeH⟩ => Or.inl ⟨strict_of_strict_weak rLtV vLeH⟩))
  let contained : (pt : IntervalWithin.Point interval) →
      Weak inner.left (output polynomial pt.channel) × Weak (output polynomial pt.channel) inner.right := fun pt => by
    let evPt := AlgebraicInput.evaluate pt.owner (gaussianTable polynomial)
    let outReal := outputReal (Ascending.ofAscending polynomial) pt.channel pt.real
    let loBound : Weak inner.left (output polynomial pt.channel) :=
      match (Sidecar.compareOrder inner.leftOwner evPt.output inner.leftReal outReal).order with
      | .inl eq => .inr eq
      | .inr (.inl lt) => .inl lt
      | .inr (.inr outLtLow) =>
        False.elim (by
          match epImgs with
          | .inl ⟨eu, ev⟩ =>
            have ptNeV : ¬ Nonempty (NamedEquivalent pt.channel.name v.channel.name) := fun ⟨eq⟩ =>
              strict_not_equiv (outLtLow.trans inner.order) ((endpointHorner _ _ eq).trans ev)
            have ptLtV : RealOrder.Strict pt.channel v.channel :=
              match pt.upper with
              | .inl lt => lt
              | .inr eq => False.elim (ptNeV ⟨eq⟩)
            have lowLtPV : RealOrder.Strict inner.left (output polynomial v.channel) :=
              (inner.order.replaceSecond ev.symm).2.val
            let ivt := PolyIVT.preimageOfTargetSignChange (Ascending.ofAscending polynomial)
              pt.real v.real inner.leftOwner inner.leftReal ptLtV (.inl ⟨outLtLow, lowLtPV⟩)
            exact noBetweenLow ivt.rootReal (strict_of_weak_strict pt.lower ivt.lowerStrict) ivt.upperStrict
              ivt.imageEq ivt.residual
          | .inr ⟨eu, _⟩ =>
            have uNePt : ¬ Nonempty (NamedEquivalent u.channel.name pt.channel.name) := fun ⟨eq⟩ =>
              strict_not_equiv (outLtLow.trans inner.order) ((endpointHorner _ _ eq.symm).trans eu)
            have uLtPt : RealOrder.Strict u.channel pt.channel :=
              match pt.lower with
              | .inl lt => lt
              | .inr eq => False.elim (uNePt ⟨eq⟩)
            have lowLtPU : RealOrder.Strict inner.left (output polynomial u.channel) :=
              (inner.order.replaceSecond eu.symm).2.val
            let ivt := PolyIVT.preimageOfTargetSignChange (Ascending.ofAscending polynomial)
              u.real pt.real inner.leftOwner inner.leftReal uLtPt (.inr ⟨lowLtPU, outLtLow⟩)
            exact noBetweenLow ivt.rootReal ivt.lowerStrict (strict_of_strict_weak ivt.upperStrict pt.upper)
              ivt.imageEq ivt.residual)
    let hiBound : Weak (output polynomial pt.channel) inner.right :=
      match (Sidecar.compareOrder evPt.output inner.rightOwner outReal inner.rightReal).order with
      | .inl eq => .inr eq
      | .inr (.inl lt) => .inl lt
      | .inr (.inr highLtOut) =>
        False.elim (by
          match epImgs with
          | .inl ⟨eu, _⟩ =>
            have uNePt : ¬ Nonempty (NamedEquivalent u.channel.name pt.channel.name) := fun ⟨eq⟩ =>
              strict_not_equiv (inner.order.trans highLtOut) (eu.symm.trans (endpointHorner _ _ eq))
            have uLtPt : RealOrder.Strict u.channel pt.channel :=
              match pt.lower with
              | .inl lt => lt
              | .inr eq => False.elim (uNePt ⟨eq⟩)
            have pULtHigh : RealOrder.Strict (output polynomial u.channel) inner.right :=
              (inner.order.replaceFirst eu.symm).2.val
            let ivt := PolyIVT.preimageOfTargetSignChange (Ascending.ofAscending polynomial)
              u.real pt.real inner.rightOwner inner.rightReal uLtPt (.inl ⟨pULtHigh, highLtOut⟩)
            exact noBetweenHigh ivt.rootReal ivt.lowerStrict (strict_of_strict_weak ivt.upperStrict pt.upper)
              ivt.imageEq ivt.residual
          | .inr ⟨_, ev⟩ =>
            have ptNeV : ¬ Nonempty (NamedEquivalent pt.channel.name v.channel.name) := fun ⟨eq⟩ =>
              strict_not_equiv (inner.order.trans highLtOut) (ev.symm.trans (endpointHorner _ _ eq.symm))
            have ptLtV : RealOrder.Strict pt.channel v.channel :=
              match pt.upper with
              | .inl lt => lt
              | .inr eq => False.elim (ptNeV ⟨eq⟩)
            have pVLtHigh : RealOrder.Strict (output polynomial v.channel) inner.right :=
              (inner.order.replaceFirst ev.symm).2.val
            let ivt := PolyIVT.preimageOfTargetSignChange (Ascending.ofAscending polynomial)
              pt.real v.real inner.rightOwner inner.rightReal ptLtV (.inr ⟨highLtOut, pVLtHigh⟩)
            exact noBetweenHigh ivt.rootReal (strict_of_weak_strict pt.lower ivt.lowerStrict) ivt.upperStrict
              ivt.imageEq ivt.residual)
    exact ⟨loBound, hiBound⟩
  exact ⟨interval, epImgs, contained⟩

/-- Step a point in `step.interval` forward to a point in `inner`. -/
def PullbackStep.stepPoint {polynomial : CoefficientPolynomial} {source target : OwnedInterval}
    {cover : Covers (gaussianTable polynomial) source.left source.right target.left target.right}
    {inner : IntervalWithin target.left target.right} {request : Option Rational}
    (step : PullbackStep polynomial source target cover inner request)
    (pt : IntervalWithin.Point step.interval) :
    { out : IntervalWithin.Point inner // out.channel = output polynomial pt.channel } :=
  let ev := AlgebraicInput.evaluate pt.owner (gaussianTable polynomial)
  let outReal := outputReal (Ascending.ofAscending polynomial) pt.channel pt.real
  let bounds := step.imageContained pt
  ⟨⟨output polynomial pt.channel, ev.output, outReal, bounds.1, bounds.2⟩, rfl⟩

/-- A finite retained sequence of `B → B` pullbacks starting at one inner `B` interval. -/
@[expose] def BLoop {polynomial : CoefficientPolynomial} (region : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) region.left region.right region.left region.right)
    (request : Option Rational) :
    Nat → IntervalWithin region.left region.right → Type 2
  | 0, _ => ULift.{2} Unit
  | count + 1, inner =>
    (step : PullbackStep polynomial region region cover inner request) ×
      BLoop region cover request count step.interval

namespace BLoop

variable {polynomial : CoefficientPolynomial}

/-- Read the starting interval of a retained finite `B → B` pullback sequence. -/
@[expose] def final (region : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) region.left region.right region.left region.right)
    (request : Option Rational) :
    (count : Nat) → (inner : IntervalWithin region.left region.right) →
    BLoop region cover request count inner → IntervalWithin region.left region.right
  | 0, inner, _ => inner
  | count + 1, _, ⟨step, rest⟩ => final region cover request count step.interval rest

/-- Build `count` backward `B → B` pullback steps starting from `inner`. -/
def build (region : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) region.left region.right region.left region.right)
    (request : Option Rational) :
    (count : Nat) → (inner : IntervalWithin region.left region.right) →
    BLoop region cover request count inner
  | 0, _ => ⟨()⟩
  | count + 1, inner =>
    let step := pullbackStep region region cover inner request
    ⟨step, build region cover request count step.interval⟩

/-- Composed endpoint-image identities across `count` steps of a `BLoop`. -/
def endpointImages (region : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) region.left region.right region.left region.right)
    (request : Option Rational) :
    (count : Nat) → (inner : IntervalWithin region.left region.right) →
    (chain : BLoop region cover request count inner) →
    (NamedEquivalent (iterateChannel polynomial count (final region cover request count inner chain).left).name
        inner.left.name ×
     NamedEquivalent (iterateChannel polynomial count (final region cover request count inner chain).right).name
        inner.right.name) ⊕
    (NamedEquivalent (iterateChannel polynomial count (final region cover request count inner chain).left).name
        inner.right.name ×
     NamedEquivalent (iterateChannel polynomial count (final region cover request count inner chain).right).name
        inner.left.name)
  | 0, inner, _ => .inl ⟨NamedEquivalent.refl inner.left.name, NamedEquivalent.refl inner.right.name⟩
  | count + 1, _, ⟨step, rest⟩ => by
    let prev := endpointImages region cover request count step.interval rest
    let start := final region cover request count step.interval rest
    have stepEqL : iterateChannel polynomial (count + 1) start.left =
        output polynomial (iterateChannel polynomial count start.left) :=
      (iterateMap_last (output polynomial) count start.left).symm
    have stepEqR : iterateChannel polynomial (count + 1) start.right =
        output polynomial (iterateChannel polynomial count start.right) :=
      (iterateMap_last (output polynomial) count start.right).symm
    match prev, step.endpointImages with
    | .inl ⟨pL, pR⟩, .inl ⟨sL, sR⟩ =>
      exact .inl ⟨stepEqL.symm ▸ ((endpointHorner _ _ pL).trans sL),
                  stepEqR.symm ▸ ((endpointHorner _ _ pR).trans sR)⟩
    | .inl ⟨pL, pR⟩, .inr ⟨sL, sR⟩ =>
      exact .inr ⟨stepEqL.symm ▸ ((endpointHorner _ _ pL).trans sL),
                  stepEqR.symm ▸ ((endpointHorner _ _ pR).trans sR)⟩
    | .inr ⟨pL, pR⟩, .inl ⟨sL, sR⟩ =>
      exact .inr ⟨stepEqL.symm ▸ ((endpointHorner _ _ pL).trans sR),
                  stepEqR.symm ▸ ((endpointHorner _ _ pR).trans sL)⟩
    | .inr ⟨pL, pR⟩, .inr ⟨sL, sR⟩ =>
      exact .inl ⟨stepEqL.symm ▸ ((endpointHorner _ _ pL).trans sR),
                  stepEqR.symm ▸ ((endpointHorner _ _ pR).trans sL)⟩

/-- Forward iterate containment through all `0 ≤ j ≤ count` stages of a `BLoop`. -/
def visitBounds (region : OwnedInterval)
    (cover : Covers (gaussianTable polynomial) region.left region.right region.left region.right)
    (request : Option Rational) :
    (count : Nat) → (inner : IntervalWithin region.left region.right) →
    (chain : BLoop region cover request count inner) →
    (pt : IntervalWithin.Point (final region cover request count inner chain)) →
    { out : IntervalWithin.Point inner // out.channel = iterateChannel polynomial count pt.channel } ×
      ((j : Nat) → j ≤ count →
        Weak region.left (iterateChannel polynomial j pt.channel) ×
        Weak (iterateChannel polynomial j pt.channel) region.right)
  | 0, _, _, pt =>
    let outer := pt.outer
    ⟨⟨pt, rfl⟩, fun j hj => by
      have j0 : j = 0 := Nat.le_zero.mp hj
      exact j0.symm ▸ ⟨outer.lowerBound, outer.upperBound⟩⟩
  | count + 1, _, ⟨step, rest⟩, pt =>
    let ⟨⟨midPt, midEq⟩, prevBounds⟩ := visitBounds region cover request count step.interval rest pt
    let ⟨endPt, endEq⟩ := step.stepPoint midPt
    have fullEq : endPt.channel = iterateChannel polynomial (count + 1) pt.channel := by
      rw [endEq, midEq]
      exact iterateMap_last (output polynomial) count pt.channel
    let endOuter := endPt.outer
    ⟨⟨endPt, fullEq⟩, fun j hj =>
      if hEq : j = count + 1 then
        hEq.symm ▸ (fullEq ▸ ⟨endOuter.lowerBound, endOuter.upperBound⟩)
      else
        prevBounds j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj hEq))⟩

end BLoop

set_option genInjectivity false in
/-- The retained backward pullback chain for the closed word `A B^(extra + 1)`. -/
structure WordPullback (polynomial : CoefficientPolynomial) (a b : OwnedInterval)
    (aToB : Covers (gaussianTable polynomial) a.left a.right b.left b.right)
    (bToA : Covers (gaussianTable polynomial) b.left b.right a.left a.right)
    (bToB : Covers (gaussianTable polynomial) b.left b.right b.left b.right)
    (request : Option Rational) (extra : Nat) : Type 2 where
  /-- Final `B → A` pullback step starting from `a.full`. -/
  first : PullbackStep polynomial b a bToA a.full request
  /-- `extra` backward `B → B` pullback steps. -/
  middle : BLoop b bToB request extra first.interval
  /-- Initial `A → B` pullback step yielding `K_0 ⊆ A`. -/
  last : PullbackStep polynomial a b aToB (BLoop.final b bToB request extra first.interval middle) request

constructive_injectivity WordPullback

/-- Build the complete backward pullback chain for `A B^(extra + 1)`. -/
def wordPullback {polynomial : CoefficientPolynomial} (a b : OwnedInterval)
    (aToB : Covers (gaussianTable polynomial) a.left a.right b.left b.right)
    (bToA : Covers (gaussianTable polynomial) b.left b.right a.left a.right)
    (bToB : Covers (gaussianTable polynomial) b.left b.right b.left b.right)
    (request : Option Rational) (extra : Nat) :
    WordPullback polynomial a b aToB bToA bToB request extra :=
  let first := pullbackStep b a bToA a.full request
  let middle := BLoop.build b bToB request extra first.interval
  let last := pullbackStep a b aToB (BLoop.final b bToB request extra first.interval middle) request
  ⟨first, middle, last⟩

namespace WordPullback

variable {polynomial : CoefficientPolynomial} {a b : OwnedInterval}
variable {aToB : Covers (gaussianTable polynomial) a.left a.right b.left b.right}
variable {bToA : Covers (gaussianTable polynomial) b.left b.right a.left a.right}
variable {bToB : Covers (gaussianTable polynomial) b.left b.right b.left b.right}
variable {request : Option Rational} {extra : Nat}

/-- Read the starting return-bracket interval `K_0 ⊆ A`. -/
@[expose] def interval (chain : WordPullback polynomial a b aToB bToA bToB request extra) :
    IntervalWithin a.left a.right :=
  chain.last.interval

/-- Compose endpoint images across the entire word `A B^(extra + 1)` to obtain opposite return bounds on `K_0`. -/
def returnBounds (chain : WordPullback polynomial a b aToB bToA bToB request extra) :
    EndpointReturnBounds polynomial (extra + 2) chain.interval := by
  let k0 := chain.last.interval
  let loopImgs := BLoop.endpointImages b bToB request extra chain.first.interval chain.middle
  have iterEq : ∀ x : CoherentNamed,
      iterateChannel polynomial (extra + 2) x =
      output polynomial (iterateChannel polynomial extra (output polynomial x)) := fun x => by
    have h1 : iterateChannel polynomial (extra + 2) x =
        iterateChannel polynomial (extra + 1) (output polynomial x) := rfl
    rw [h1]
    exact (iterateMap_last (output polynomial) extra (output polynomial x)).symm
  let midFinal := BLoop.final b bToB request extra chain.first.interval chain.middle
  let composeFull : (x y : CoherentNamed) →
      NamedEquivalent (output polynomial x).name midFinal.left.name →
      NamedEquivalent (output polynomial y).name midFinal.right.name →
      (NamedEquivalent (iterateChannel polynomial (extra + 2) x).name a.left.name ×
       NamedEquivalent (iterateChannel polynomial (extra + 2) y).name a.right.name) ⊕
      (NamedEquivalent (iterateChannel polynomial (extra + 2) x).name a.right.name ×
       NamedEquivalent (iterateChannel polynomial (extra + 2) y).name a.left.name) := fun x y eqX eqY => by
    have hX := iterate_congr polynomial extra eqX
    have hY := iterate_congr polynomial extra eqY
    match loopImgs, chain.first.endpointImages with
    | .inl ⟨lL, lR⟩, .inl ⟨fL, fR⟩ =>
      exact .inl ⟨(iterEq x).symm ▸ ((endpointHorner _ _ (hX.trans lL)).trans fL),
                  (iterEq y).symm ▸ ((endpointHorner _ _ (hY.trans lR)).trans fR)⟩
    | .inl ⟨lL, lR⟩, .inr ⟨fL, fR⟩ =>
      exact .inr ⟨(iterEq x).symm ▸ ((endpointHorner _ _ (hX.trans lL)).trans fL),
                  (iterEq y).symm ▸ ((endpointHorner _ _ (hY.trans lR)).trans fR)⟩
    | .inr ⟨lL, lR⟩, .inl ⟨fL, fR⟩ =>
      exact .inr ⟨(iterEq x).symm ▸ ((endpointHorner _ _ (hX.trans lL)).trans fR),
                  (iterEq y).symm ▸ ((endpointHorner _ _ (hY.trans lR)).trans fL)⟩
    | .inr ⟨lL, lR⟩, .inr ⟨fL, fR⟩ =>
      exact .inl ⟨(iterEq x).symm ▸ ((endpointHorner _ _ (hX.trans lL)).trans fR),
                  (iterEq y).symm ▸ ((endpointHorner _ _ (hY.trans lR)).trans fL)⟩
  let fullImgs :
      (NamedEquivalent (iterateChannel polynomial (extra + 2) k0.left).name a.left.name ×
       NamedEquivalent (iterateChannel polynomial (extra + 2) k0.right).name a.right.name) ⊕
      (NamedEquivalent (iterateChannel polynomial (extra + 2) k0.left).name a.right.name ×
       NamedEquivalent (iterateChannel polynomial (extra + 2) k0.right).name a.left.name) :=
    match chain.last.endpointImages with
    | .inl ⟨eqL, eqR⟩ => composeFull k0.left k0.right eqL eqR
    | .inr ⟨eqL, eqR⟩ =>
      match composeFull k0.right k0.left eqR eqL with
      | .inl ⟨hR, hL⟩ => .inr ⟨hL, hR⟩
      | .inr ⟨hR, hL⟩ => .inl ⟨hL, hR⟩
  match fullImgs with
  | .inl ⟨eqL, eqR⟩ =>
    exact .inl ⟨weak_trans (.inr eqL) k0.lowerInside, weak_trans k0.upperInside (.inr eqR.symm)⟩
  | .inr ⟨eqL, eqR⟩ =>
    exact .inr ⟨weak_trans (.inl k0.order) (weak_trans k0.upperInside (.inr eqL.symm)),
                weak_trans (.inr eqR) (weak_trans k0.lowerInside (.inl k0.order))⟩

/-- Certified weak `B`-region bounds for every intermediate iterate `1 ≤ pos < extra + 2` of any point in `K_0`. -/
def bBounds (chain : WordPullback polynomial a b aToB bToA bToB request extra)
    (pt : IntervalWithin.Point chain.interval) (pos : Nat) (hLo : 1 ≤ pos) (hHi : pos < extra + 2) :
    Weak b.left (iterateChannel polynomial pos pt.channel) ×
      Weak (iterateChannel polynomial pos pt.channel) b.right := by
  let ⟨pt1, eq1⟩ := chain.last.stepPoint pt
  let ⟨_, loopBounds⟩ := BLoop.visitBounds b bToB request extra chain.first.interval chain.middle pt1
  match pos, hLo, hHi with
  | 0, h0, _ => exact False.elim (Nat.not_succ_le_zero 0 h0)
  | j + 1, _, hLt =>
    have jLe : j ≤ extra := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hLt)
    have chEq : iterateChannel polynomial (j + 1) pt.channel = iterateChannel polynomial j pt1.channel := by
      change iterateChannel polynomial j (output polynomial pt.channel) = iterateChannel polynomial j pt1.channel
      rw [eq1]
    exact chEq.symm ▸ loopBounds j jLe

end WordPullback

end Purelib.Dynamics.Interval.Itinerary
end
