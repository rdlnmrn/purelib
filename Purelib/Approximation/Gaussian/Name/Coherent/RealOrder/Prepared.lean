module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Approximation.Gaussian.Process.Coherence.Apart
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Request.Common
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Immediate denominator preparation from strict real separation

A strict real-coordinate gap between two coherent channels implies that every
candidate of their actual difference stays strictly on one side of the
imaginary axis. Shifting the initial enclosure ball along the real axis
produces a whole-ball-apart equivalent denominator immediately without forcing
an eager process refinement.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Process
open Purelib.Approximation.Gaussian.Process.Apart
open Purelib.Approximation.Gaussian.Process.Coherence.Basic
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)

private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have eq0 : (0 : Rational) + 0 = 0 := by ring1
  rwa [eq0] at h

/-- Purely scalar containment bound for the shifted real-axis ball. -/
private theorem shifted_contains_scalar {B gap sign : Rational} (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    {v : Canonical} (normBound : normSq v ≤ B) (reBound : gap ≤ sign * v.re)
    (bNonneg : 0 ≤ B) :
    normSq (v - ⟨sign * (B / gap + gap), 0⟩) ≤ (B / gap + gap - gap / 2) ^ 2 := by
  let M := B / gap + gap
  have mPos : 0 < M :=
    add_pos_of_nonneg_of_pos_direct (Fraction.Order.Field.div_nonneg_direct bNonneg gapPos.le) gapPos
  have twoMNonneg : 0 ≤ 2 * M := mul_nonneg_direct (by decide) mPos.le
  have prodBound : 2 * M * gap ≤ 2 * M * (sign * v.re) :=
    mul_le_mul_of_nonneg_left_direct reBound twoMNonneg
  have mGap : M * gap = B + gap ^ 2 := by
    change (B / gap + gap) * gap = B + gap ^ 2
    calc (B / gap + gap) * gap = (B / gap) * gap + gap ^ 2 := by ring1
      _ = B + gap ^ 2 := by rw [Fraction.Field.div_mul_cancel_of_ne B gap gapPos.ne']
  have distEq : normSq (v - ⟨sign * M, 0⟩) = normSq v - 2 * M * (sign * v.re) + M ^ 2 := by
    change (v.re - sign * M) ^ 2 + (v.im - 0) ^ 2 = (v.re ^ 2 + v.im ^ 2) - 2 * M * (sign * v.re) + M ^ 2
    calc (v.re - sign * M) ^ 2 + (v.im - 0) ^ 2 =
        (v.re ^ 2 + v.im ^ 2) - 2 * M * (sign * v.re) + sign ^ 2 * M ^ 2 := by ring1
      _ = (v.re ^ 2 + v.im ^ 2) - 2 * M * (sign * v.re) + 1 * M ^ 2 := by rw [signSq]
      _ = (v.re ^ 2 + v.im ^ 2) - 2 * M * (sign * v.re) + M ^ 2 := by ring1
  have step1 : normSq v - 2 * M * (sign * v.re) + M ^ 2 ≤ B - 2 * M * gap + M ^ 2 :=
    add_le_add_right_direct (sub_le_sub_direct normBound prodBound) (M ^ 2)
  have rhsEq : B - 2 * M * gap + M ^ 2 = M ^ 2 - B - 2 * gap ^ 2 := by
    calc B - 2 * M * gap + M ^ 2 = B - 2 * (M * gap) + M ^ 2 := by ring1
      _ = B - 2 * (B + gap ^ 2) + M ^ 2 := by rw [mGap]
      _ = M ^ 2 - B - 2 * gap ^ 2 := by ring1
  have radEq : (M - gap / 2) ^ 2 = M ^ 2 - B - (3 / 4 : Rational) * gap ^ 2 := by
    rw [div_eq_mul_inv_direct]
    have h2 : 2 * (2 : Rational)⁻¹ = 1 := by decide
    have h4 : ((2 : Rational)⁻¹) ^ 2 = 1 / 4 := by decide
    have h34 : -(1 : Rational) + 1 / 4 = -(3 / 4 : Rational) := by decide
    calc (M - gap * (2 : Rational)⁻¹) ^ 2 =
        M ^ 2 - (2 * (2 : Rational)⁻¹) * (M * gap) + ((2 : Rational)⁻¹) ^ 2 * gap ^ 2 := by ring1
      _ = M ^ 2 - 1 * (B + gap ^ 2) + (1 / 4 : Rational) * gap ^ 2 := by rw [h2, mGap, h4]
      _ = M ^ 2 - B + (-(1 : Rational) + 1 / 4) * gap ^ 2 := by ring1
      _ = M ^ 2 - B + (-(3 / 4 : Rational)) * gap ^ 2 := by rw [h34]
      _ = M ^ 2 - B - (3 / 4 : Rational) * gap ^ 2 := by ring1
  have diffNonneg : 0 ≤ (5 / 4 : Rational) * gap ^ 2 :=
    mul_nonneg_direct (by decide) (sq_nonneg_direct gap)
  have step2 : M ^ 2 - B - 2 * gap ^ 2 ≤ M ^ 2 - B - (3 / 4 : Rational) * gap ^ 2 := by
    have added := add_le_add_direct (le_refl (M ^ 2 - B - 2 * gap ^ 2)) diffNonneg
    have eqL : M ^ 2 - B - 2 * gap ^ 2 + 0 = M ^ 2 - B - 2 * gap ^ 2 := by ring1
    have h5 : -(2 : Rational) + 5 / 4 = -(3 / 4 : Rational) := by decide
    have eqR : M ^ 2 - B - 2 * gap ^ 2 + (5 / 4 : Rational) * gap ^ 2 =
        M ^ 2 - B - (3 / 4 : Rational) * gap ^ 2 := by
      calc M ^ 2 - B - 2 * gap ^ 2 + (5 / 4 : Rational) * gap ^ 2 =
          M ^ 2 - B + (-(2 : Rational) + 5 / 4) * gap ^ 2 := by ring1
        _ = M ^ 2 - B + (-(3 / 4 : Rational)) * gap ^ 2 := by rw [h5]
        _ = M ^ 2 - B - (3 / 4 : Rational) * gap ^ 2 := by ring1
    rw [eqL, eqR] at added
    exact added
  change normSq (v - ⟨sign * M, 0⟩) ≤ (M - gap / 2) ^ 2
  rw [distEq, radEq]
  exact step1.trans (rhsEq ▸ step2)

/-- Purely scalar apartness bound for the shifted real-axis ball. -/
private theorem shifted_apart_scalar {M gap sign : Rational} (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (radPos : 0 < M - gap / 2) {z : Canonical}
    (inside : normSq (z - ⟨sign * M, 0⟩) ≤ (M - gap / 2) ^ 2) :
    gap ^ 2 / 8 ≤ normSq z := by
  have reSq : (M - sign * z.re) ^ 2 ≤ (M - gap / 2) ^ 2 := by
    have h := add_le_add_direct (le_refl ((z.re - sign * M) ^ 2)) (sq_nonneg_direct (z.im - 0))
    have eqL : (z.re - sign * M) ^ 2 + 0 = (z.re - sign * M) ^ 2 := by ring1
    rw [eqL] at h
    have sqEq : (M - sign * z.re) ^ 2 = (z.re - sign * M) ^ 2 := by
      calc (M - sign * z.re) ^ 2 =
          (1 : Rational) * M ^ 2 - 2 * M * (sign * z.re) + sign ^ 2 * z.re ^ 2 := by ring1
        _ = sign ^ 2 * M ^ 2 - 2 * M * (sign * z.re) + 1 * z.re ^ 2 := by rw [signSq]
        _ = (z.re - sign * M) ^ 2 := by ring1
    rw [sqEq]
    exact h.trans inside
  have reLe : M - sign * z.re ≤ M - gap / 2 := by
    if hLe : M - sign * z.re ≤ M - gap / 2 then exact hLe
    else
      have hGt : M - gap / 2 < M - sign * z.re := lt_of_not_ge hLe
      have p1 := mul_lt_mul_of_pos_left_direct radPos hGt
      have p2 := mul_lt_mul_of_pos_left_direct (radPos.trans hGt) hGt
      have sqGt : (M - gap / 2) ^ 2 < (M - sign * z.re) ^ 2 := by
        have e1 : (M - gap / 2) * (M - gap / 2) = (M - gap / 2) ^ 2 := by ring1
        have e2 : (M - sign * z.re) * (M - sign * z.re) = (M - sign * z.re) ^ 2 := by ring1
        have mid := p1.trans ((Fraction.Field.mul_comm _ _).symm ▸ p2)
        rw [e1, e2] at mid
        exact mid
      exact False.elim ((not_lt_of_ge reSq) sqGt)
  have reLower : gap / 2 ≤ sign * z.re := by
    have h := sub_le_sub_left_direct reLe M
    have eqL : M - (M - gap / 2) = gap / 2 := by ring1
    have eqR : M - (M - sign * z.re) = sign * z.re := by ring1
    rw [eqL, eqR] at h
    exact h
  have halfPos : 0 < gap / 2 := Fraction.Order.Field.div_pos_direct gapPos (by decide)
  have sqLower : (gap / 2) ^ 2 ≤ z.re ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_left_direct reLower halfPos.le
    have p2 := mul_le_mul_of_nonneg_right_direct reLower (halfPos.le.trans reLower)
    have mid := p1.trans p2
    have e1 : (gap / 2) * (gap / 2) = (gap / 2) ^ 2 := by ring1
    have e2 : (sign * z.re) * (sign * z.re) = z.re ^ 2 := by
      calc (sign * z.re) * (sign * z.re) = sign ^ 2 * z.re ^ 2 := by ring1
        _ = 1 * z.re ^ 2 := by rw [signSq]
        _ = z.re ^ 2 := by ring1
    rw [e1, e2] at mid
    exact mid
  have eighthLeQuarter : gap ^ 2 / 8 ≤ (gap / 2) ^ 2 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have h4 : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide
    have hCmp : (8 : Rational)⁻¹ ≤ (4 : Rational)⁻¹ := by decide
    have scaled := mul_le_mul_of_nonneg_left_direct hCmp (sq_nonneg_direct gap)
    have eqR : gap ^ 2 * (4 : Rational)⁻¹ = (gap * (2 : Rational)⁻¹) ^ 2 := by
      calc gap ^ 2 * (4 : Rational)⁻¹ = gap ^ 2 * ((2 : Rational)⁻¹) ^ 2 := by rw [h4]
        _ = (gap * (2 : Rational)⁻¹) ^ 2 := by ring1
    rw [eqR] at scaled
    exact scaled
  have zReLeNorm : z.re ^ 2 ≤ normSq z := by
    have h := add_le_add_direct (le_refl (z.re ^ 2)) (sq_nonneg_direct z.im)
    have eqL : z.re ^ 2 + 0 = z.re ^ 2 := by ring1
    rw [eqL] at h
    exact h
  exact (eighthLeQuarter.trans sqLower).trans zReLeNorm

/-- Select the real (`false`) or imaginary (`true`) coordinate of a Gaussian rational. -/
private def axisCoord (imag : Bool) (z : Canonical) : Rational :=
  if imag then z.im else z.re

/-- Place a signed coordinate on the real (`false`) or imaginary (`true`) axis. -/
private def axisCenter (imag : Bool) (c : Rational) : Canonical :=
  if imag then ⟨0, c⟩ else ⟨c, 0⟩

/-- Purely scalar containment bound for the shifted axis ball (real or imaginary). -/
private theorem shifted_contains_axis {imag : Bool} {B gap sign : Rational}
    (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    {v : Canonical} (normBound : normSq v ≤ B) (coordBound : gap ≤ sign * axisCoord imag v)
    (bNonneg : 0 ≤ B) :
    normSq (v - axisCenter imag (sign * (B / gap + gap))) ≤ (B / gap + gap - gap / 2) ^ 2 := by
  cases imag with
  | false => exact shifted_contains_scalar gapPos signSq normBound coordBound bNonneg
  | true =>
    let w : Canonical := ⟨v.im, v.re⟩
    have wNorm : normSq w ≤ B := by
      have eqN : normSq w = normSq v := by
        change v.im ^ 2 + v.re ^ 2 = v.re ^ 2 + v.im ^ 2
        ring1
      rwa [eqN]
    have h := shifted_contains_scalar gapPos signSq wNorm coordBound bNonneg
    have eqSub : normSq (v - ⟨0, sign * (B / gap + gap)⟩) = normSq (w - ⟨sign * (B / gap + gap), 0⟩) := by
      change (v.re - 0) ^ 2 + (v.im - sign * (B / gap + gap)) ^ 2 =
        (v.im - sign * (B / gap + gap)) ^ 2 + (v.re - 0) ^ 2
      ring1
    change normSq (v - ⟨0, sign * (B / gap + gap)⟩) ≤ _
    rwa [eqSub]

/-- Purely scalar apartness bound for the shifted axis ball (real or imaginary). -/
private theorem shifted_apart_axis {imag : Bool} {M gap sign : Rational}
    (gapPos : 0 < gap) (signSq : sign ^ 2 = 1) (radPos : 0 < M - gap / 2) {z : Canonical}
    (inside : normSq (z - axisCenter imag (sign * M)) ≤ (M - gap / 2) ^ 2) :
    gap ^ 2 / 8 ≤ normSq z := by
  cases imag with
  | false => exact shifted_apart_scalar gapPos signSq radPos inside
  | true =>
    let w : Canonical := ⟨z.im, z.re⟩
    have eqSub : normSq (w - ⟨sign * M, 0⟩) = normSq (z - ⟨0, sign * M⟩) := by
      change (z.im - sign * M) ^ 2 + (z.re - 0) ^ 2 = (z.re - 0) ^ 2 + (z.im - sign * M) ^ 2
      ring1
    have h := shifted_apart_scalar gapPos signSq radPos (eqSub.symm ▸ inside)
    have eqN : normSq w = normSq z := by
      change z.im ^ 2 + z.re ^ 2 = z.re ^ 2 + z.im ^ 2
      ring1
    rwa [eqN] at h

section ShiftedBall

variable (channel : CoherentNamed) (base : channel.name.process.State)
variable (imag : Bool) (gap sign : Rational)

/-- Nonnegative squared-norm bound on all candidates at the base state. -/
private def candidateBound : Rational :=
  2 * (channel.coherent.allowance base + channel.name.process.centerBound)

private theorem candidateBound_nonneg : 0 ≤ candidateBound channel base :=
  mul_nonneg_direct (by decide)
    (add_nonneg_rat (channel.coherent.allowance_nonneg base) channel.name.process.centerBound_nonneg)

/-- Shifted axis center coordinate containing all base candidates while staying apart from zero. -/
private def shiftCenter : Rational :=
  candidateBound channel base / gap + gap

private theorem shiftRadius_pos (gapPos : 0 < gap) : 0 < shiftCenter channel base gap - gap / 2 := by
  have nonnegDiv : 0 ≤ candidateBound channel base / gap :=
    Fraction.Order.Field.div_nonneg_direct (candidateBound_nonneg channel base) gapPos.le
  have halfPos : 0 < gap / 2 := Fraction.Order.Field.div_pos_direct gapPos (by decide)
  have eqR : shiftCenter channel base gap - gap / 2 = candidateBound channel base / gap + gap / 2 := by
    unfold shiftCenter
    rw [div_eq_mul_inv_direct]
    have h : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
    calc candidateBound channel base / gap + gap - gap * (2 : Rational)⁻¹ =
        candidateBound channel base / gap + gap * (1 - (2 : Rational)⁻¹) := by ring1
      _ = candidateBound channel base / gap + gap * (2 : Rational)⁻¹ := by rw [h]
  rw [eqR]
  exact add_pos_of_nonneg_of_pos_direct nonnegDiv halfPos

/-- Initial shifted enclosure ball on the signed coordinate axis. -/
private def initialBall : Enclosure.Ball where
  center := axisCenter imag (sign * shiftCenter channel base gap)
  radiusSq := (shiftCenter channel base gap - gap / 2) ^ 2
  radiusSq_nonneg := sq_nonneg_direct _

/-- Candidate apartness certificate on the based channel from the uniform axis lower bound. -/
private def possibleApartOfLower (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) :
    Possible.PossibleApart (Process.Based.based channel.name.process base) where
  lowerSq := gap ^ 2
  positive := pow_pos_direct gapPos 2
  lower := by
    intro state v possible
    have basePoss : channel.name.process.Possible base v := state.persists possible
    have coordLower : gap ≤ sign * axisCoord imag v := lower basePoss
    have p1 := mul_le_mul_of_nonneg_left_direct coordLower gapPos.le
    have p2 := mul_le_mul_of_nonneg_right_direct coordLower (gapPos.le.trans coordLower)
    have mid := p1.trans p2
    have e1 : gap * gap = gap ^ 2 := by ring1
    have e2 : (sign * axisCoord imag v) * (sign * axisCoord imag v) = axisCoord imag v ^ 2 := by
      calc (sign * axisCoord imag v) * (sign * axisCoord imag v) = sign ^ 2 * axisCoord imag v ^ 2 := by ring1
        _ = 1 * axisCoord imag v ^ 2 := by rw [signSq]
        _ = axisCoord imag v ^ 2 := by ring1
    rw [e1, e2] at mid
    have coordLeNorm : axisCoord imag v ^ 2 ≤ normSq v := by
      cases imag with
      | false =>
        have h := add_le_add_direct (le_refl (v.re ^ 2)) (sq_nonneg_direct v.im)
        have eqL : v.re ^ 2 + 0 = v.re ^ 2 := by ring1
        rwa [eqL] at h
      | true =>
        have h := add_le_add_direct (sq_nonneg_direct v.re) (le_refl (v.im ^ 2))
        have eqL : 0 + v.im ^ 2 = v.im ^ 2 := by ring1
        rwa [eqL] at h
    exact mid.trans coordLeNorm

/-- Equivalent whole-ball-apart process whose initial state uses the shifted axis ball without refining. -/
private def shiftedProcess (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) : Process :=
  let based := Process.Based.based channel.name.process base
  let apart := possibleApartOfLower channel base imag gap sign gapPos signSq lower
  let apartProc := Preparation.apartify apart
  { State := Option (Preparation.ApartState based apart)
    ball
      | none => initialBall channel base imag gap sign
      | some a => apartProc.ball a
    Possible
      | none, v => channel.name.process.Possible base v
      | some a, v => apartProc.Possible a v
    witness
      | none => channel.name.process.witness base
      | some a => apartProc.witness a
    refine
      | none, target, positive =>
          some (apartProc.refine
            (Preparation.prepareApartState apart (Process.Based.BasedState.initial channel.name.process base))
            target positive)
      | some a, target, positive => some (apartProc.refine a target positive)
    centerBound := normSq (initialBall channel base imag gap sign).center + apartProc.centerBound
    laws :=
      { possible_inside := by
          intro state v possible
          cases state with
          | none =>
              exact shifted_contains_axis gapPos signSq
                (Coherent.possible_normSq_le channel.coherent possible)
                (lower possible) (candidateBound_nonneg channel base)
          | some a => exact apartProc.possible_inside possible
        refine_persists := by
          intro state target positive v possible
          cases state with
          | none =>
              have step := apartProc.refine_persists
                (Preparation.prepareApartState apart (Process.Based.BasedState.initial channel.name.process base))
                target positive possible
              exact (Preparation.prepareApartState apart
                (Process.Based.BasedState.initial channel.name.process base)).source.persists step
          | some a => exact apartProc.refine_persists a target positive possible
        accurate := by
          intro state target positive
          cases state with
          | none =>
              exact apartProc.accurate
                (Preparation.prepareApartState apart (Process.Based.BasedState.initial channel.name.process base))
                target positive
          | some a => exact apartProc.accurate a target positive
        centerBound_nonneg := add_nonneg_rat (normSq_nonneg _) apartProc.centerBound_nonneg
        center_bounded := by
          intro state
          cases state with
          | none =>
              have h := add_le_add_direct (le_refl (normSq (initialBall channel base imag gap sign).center))
                apartProc.centerBound_nonneg
              have eqL : normSq (initialBall channel base imag gap sign).center + 0 =
                  normSq (initialBall channel base imag gap sign).center := by ring1
              rw [eqL] at h
              exact h
          | some a =>
              have h := add_le_add_direct (normSq_nonneg (initialBall channel base imag gap sign).center)
                (apartProc.center_bounded a)
              have eqL : 0 + normSq (apartProc.ball a).center = normSq (apartProc.ball a).center := by ring1
              rw [eqL] at h
              exact h } }

/-- Uniform whole-ball apartness of the shifted-initial process. -/
private def shiftedApart (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) :
    Process.Apart (shiftedProcess channel base imag gap sign gapPos signSq lower) where
  lowerSq := gap ^ 2 / 8
  positive := Fraction.Order.Field.div_pos_direct (pow_pos_direct gapPos 2) (by decide)
  lower := by
    intro state z inside
    cases state with
    | none => exact shifted_apart_axis gapPos signSq (shiftRadius_pos channel base gap gapPos) inside
    | some a => exact a.wholeBallLower inside

/-- Coherence certificate for the shifted-initial process. -/
private def shiftedCoherent (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) :
    Coherent (shiftedProcess channel base imag gap sign gapPos signSq lower) :=
  let based := channel.based base
  let apart := possibleApartOfLower channel base imag gap sign gapPos signSq lower
  let apartCoh := Coherent.apartify based.coherent apart
  { allowance
      | none => (initialBall channel base imag gap sign).radiusSq + channel.coherent.allowance base
      | some a => apartCoh.allowance a
    allowance_nonneg := by
      intro state
      cases state with
      | none => exact add_nonneg_rat (sq_nonneg_direct _) (channel.coherent.allowance_nonneg base)
      | some a => exact apartCoh.allowance_nonneg a
    ball_radius_le := by
      intro state
      cases state with
      | none =>
          have h := add_le_add_direct (le_refl (initialBall channel base imag gap sign).radiusSq)
            (channel.coherent.allowance_nonneg base)
          have eqL : (initialBall channel base imag gap sign).radiusSq + 0 =
              (initialBall channel base imag gap sign).radiusSq := by ring1
          rw [eqL] at h
          exact h
      | some a => exact apartCoh.ball_radius_le a
    possible_close := by
      intro leftState rightState leftValue rightValue leftPoss rightPoss
      have toOrig : ∀ (st : (shiftedProcess channel base imag gap sign gapPos signSq lower).State)
          {v : Canonical}, (shiftedProcess channel base imag gap sign gapPos signSq lower).Possible st v →
          ∃ s : channel.name.process.State, channel.name.process.Possible s v ∧
            channel.coherent.allowance s ≤
              (match st with
              | none => (initialBall channel base imag gap sign).radiusSq + channel.coherent.allowance base
              | some a => apartCoh.allowance a) := by
        intro st v poss
        cases st with
        | none =>
            refine ⟨base, poss, ?_⟩
            have h := add_le_add_direct (sq_nonneg_direct (shiftCenter channel base gap - gap / 2))
              (le_refl (channel.coherent.allowance base))
            have eqL : 0 + channel.coherent.allowance base = channel.coherent.allowance base := by ring1
            rw [eqL] at h
            exact h
        | some a => exact ⟨a.source.source, poss, le_rfl⟩
      obtain ⟨sL, pL, aL⟩ := toOrig leftState leftPoss
      obtain ⟨sR, pR, aR⟩ := toOrig rightState rightPoss
      have close := channel.coherent.possible_close pL pR
      have bound := mul_le_mul_of_nonneg_left_direct (add_le_add_direct aL aR) (by decide : (0 : Rational) ≤ 4)
      exact close.trans bound
    accuracyRequest := apartCoh.accuracyRequest
    accuracyRequest_pos := apartCoh.accuracyRequest_pos
    refine_accurate := by
      intro state target positive request requestPos requestSmall
      cases state with
      | none =>
          exact apartCoh.refine_accurate
            (Preparation.prepareApartState apart (Process.Based.BasedState.initial channel.name.process base))
            target positive request requestPos requestSmall
      | some a => exact apartCoh.refine_accurate a target positive request requestPos requestSmall }

/-- The coherent named denominator built from the shifted-initial process. -/
private def shiftedNamed (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) :
    CoherentNamed where
  name :=
    { process := shiftedProcess channel base imag gap sign gapPos signSq lower
      state := none }
  coherent := shiftedCoherent channel base imag gap sign gapPos signSq lower

/-- Every sampled state of the shifted process is already a refined apart state. -/
private theorem shifted_stateAt_isSome (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) :
    ∀ index : Nat, ∃ a,
      Sampling.stateAt (shiftedProcess channel base imag gap sign gapPos signSq lower) none index = some a
  | 0 => ⟨_, rfl⟩
  | index + 1 => by
      obtain ⟨a, eq⟩ := shifted_stateAt_isSome gapPos signSq lower index
      refine ⟨(Preparation.apartify (possibleApartOfLower channel base imag gap sign gapPos signSq lower)).refine a
        (Sampling.refinementTarget (index + 1)) (Sampling.refinementTarget_pos (index + 1)), ?_⟩
      change (shiftedProcess channel base imag gap sign gapPos signSq lower).refine
        (Sampling.stateAt (shiftedProcess channel base imag gap sign gapPos signSq lower) none index)
        (Sampling.refinementTarget (index + 1)) (Sampling.refinementTarget_pos (index + 1)) = _
      rw [eq]
      rfl

/-- The shifted-initial denominator agrees operationally with the based channel without eager refinement. -/
private def shiftedEquivalent (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * axisCoord imag v) :
    NamedEquivalent (channel.based base).name (shiftedNamed channel base imag gap sign gapPos signSq lower).name where
  compare := by
    intro leftIndex rightIndex target positive
    let based := channel.based base
    let shifted := shiftedNamed channel base imag gap sign gapPos signSq lower
    let startIndex := max leftIndex rightIndex
    let semanticTarget := target / 8
    have semanticPositive : 0 < semanticTarget := Bounds.Quarter.eighth_pos positive
    let leftRequest := based.coherent.accuracyRequest semanticTarget
    let rightRequest := shifted.coherent.accuracyRequest semanticTarget
    let processRequest := Request.Common.commonTarget leftRequest rightRequest
    have leftRequestPositive : 0 < leftRequest := based.coherent.accuracyRequest_pos semanticPositive
    have rightRequestPositive : 0 < rightRequest := shifted.coherent.accuracyRequest_pos semanticPositive
    have processRequestPositive : 0 < processRequest :=
      Request.Common.commonTarget_pos leftRequestPositive rightRequestPositive
    let comparisonIndex := Search.firstQuarterBelow 1 startIndex processRequest
    have comparisonRequestSmall : Sampling.refinementTarget comparisonIndex < processRequest :=
      Search.firstQuarterBelow_accurate 1 (by decide) startIndex processRequest processRequestPositive
    have comparisonLeftSmall : Sampling.refinementTarget comparisonIndex < leftRequest :=
      comparisonRequestSmall.trans (Request.Common.commonTarget_lt_left leftRequestPositive rightRequestPositive)
    have comparisonRightSmall : Sampling.refinementTarget comparisonIndex < rightRequest :=
      comparisonRequestSmall.trans (Request.Common.commonTarget_lt_right leftRequestPositive rightRequestPositive)
    exact
      { leftIndex := comparisonIndex
        rightIndex := comparisonIndex
        left_ge := by
          apply Nat.le_trans _ (Search.firstQuarterBelow_ge 1 startIndex processRequest)
          change leftIndex ≤ max leftIndex rightIndex
          rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
          exact Purelib.Data.Nat.Order.le_max_left leftIndex rightIndex
        right_ge := by
          apply Nat.le_trans _ (Search.firstQuarterBelow_ge 1 startIndex processRequest)
          change rightIndex ≤ max leftIndex rightIndex
          rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
          exact Purelib.Data.Nat.Order.le_max_right leftIndex rightIndex
        close := by
          intro leftLater rightLater leftOrder rightOrder
          have leftAllowanceLt :
              based.coherent.allowance (Sampling.stateAt based.name.process based.name.state leftLater) <
                target / 8 :=
            Coherent.stateAt_allowance_lt based.coherent based.name.state leftLater semanticTarget semanticPositive
              ((quarterRadius_antitone (by decide) leftOrder).trans_lt comparisonLeftSmall)
          have rightAllowanceLt :
              shifted.coherent.allowance (Sampling.stateAt shifted.name.process shifted.name.state rightLater) <
                target / 8 :=
            Coherent.stateAt_allowance_lt shifted.coherent shifted.name.state rightLater semanticTarget
              semanticPositive
              ((quarterRadius_antitone (by decide) rightOrder).trans_lt comparisonRightSmall)
          obtain ⟨a, stateEq⟩ := shifted_stateAt_isSome channel base imag gap sign gapPos signSq lower rightLater
          have rightPossOrig : channel.name.process.Possible a.source.source
              (Sampling.witnessAt shifted.name.process shifted.name.state rightLater) := by
            have p := Sampling.witnessAt_possible shifted.name.process shifted.name.state rightLater
            change (shiftedProcess channel base imag gap sign gapPos signSq lower).Possible
              (Sampling.stateAt (shiftedProcess channel base imag gap sign gapPos signSq lower) none rightLater)
              (Sampling.witnessAt shifted.name.process shifted.name.state rightLater) at p
            rw [stateEq] at p
            exact p
          have leftPossOrig : channel.name.process.Possible
              (Sampling.stateAt based.name.process based.name.state leftLater).source
              (Sampling.witnessAt based.name.process based.name.state leftLater) :=
            Sampling.witnessAt_possible based.name.process based.name.state leftLater
          have close := channel.coherent.possible_close leftPossOrig rightPossOrig
          have rightAllowEq : channel.coherent.allowance a.source.source =
              shifted.coherent.allowance (Sampling.stateAt shifted.name.process shifted.name.state rightLater) := by
            change channel.coherent.allowance a.source.source =
              (shiftedCoherent channel base imag gap sign gapPos signSq lower).allowance
                (Sampling.stateAt (shiftedProcess channel base imag gap sign gapPos signSq lower) none rightLater)
            rw [stateEq]
            rfl
          have sumLt : channel.coherent.allowance
              (Sampling.stateAt based.name.process based.name.state leftLater).source +
              channel.coherent.allowance a.source.source < target / 8 + target / 8 := by
            rw [rightAllowEq]
            exact add_lt_add_direct leftAllowanceLt rightAllowanceLt
          have scaled : 4 * (channel.coherent.allowance
              (Sampling.stateAt based.name.process based.name.state leftLater).source +
              channel.coherent.allowance a.source.source) < 4 * (target / 8 + target / 8) :=
            mul_lt_mul_of_pos_left_direct (by decide) sumLt
          have eqTarget : 4 * (target / 8 + target / 8) = target := by
            rw [div_eq_mul_inv_direct]
            have h : (4 : Rational) * (2 * (8 : Rational)⁻¹) = 1 := by decide
            calc 4 * (target * (8 : Rational)⁻¹ + target * (8 : Rational)⁻¹) =
                (4 * (2 * (8 : Rational)⁻¹)) * target := by ring1
              _ = 1 * target := by rw [h]
              _ = target := by ring1
          rw [eqTarget] at scaled
          exact close.trans_lt scaled }

end ShiftedBall

/-- Prepare any coherent channel whose candidates at a retained state lie strictly on one side of the imaginary axis. -/
def preparedOfRealLower (channel : CoherentNamed) (base : channel.name.process.State)
    (gap sign : Rational) (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * v.re) :
    Division.Prepared channel where
  denominator := shiftedNamed channel base false gap sign gapPos signSq lower
  apart := ⟨shiftedApart channel base false gap sign gapPos signSq lower⟩
  equivalent := (channel.basedEquivalent base).trans
    (shiftedEquivalent channel base false gap sign gapPos signSq lower)

/-- Prepare any coherent channel whose candidates at a retained state lie strictly on one side of the real axis. -/
def preparedOfImagLower (channel : CoherentNamed) (base : channel.name.process.State)
    (gap sign : Rational) (gapPos : 0 < gap) (signSq : sign ^ 2 = 1)
    (lower : ∀ {v : Canonical}, channel.name.process.Possible base v → gap ≤ sign * v.im) :
    Division.Prepared channel where
  denominator := shiftedNamed channel base true gap sign gapPos signSq lower
  apart := ⟨shiftedApart channel base true gap sign gapPos signSq lower⟩
  equivalent := (channel.basedEquivalent base).trans
    (shiftedEquivalent channel base true gap sign gapPos signSq lower)

/-- Prepare the actual difference of two strictly ordered real channels immediately without refining either input. -/
def preparedDifference {first second : CoherentNamed} (order : Strict first second) :
    Division.Prepared (Difference.difference first second) :=
  preparedOfRealLower (Difference.difference first second) (order.secondState, order.firstState)
    order.gap 1 order.positive (by decide) (by
      intro v possible
      change ∃ right negative : Canonical, second.name.process.Possible order.secondState right ∧
        (∃ left : Canonical, first.name.process.Possible order.firstState left ∧ negative = -left) ∧
        v = right + negative at possible
      obtain ⟨right, negative, rightPoss, ⟨left, leftPoss, rfl⟩, rfl⟩ := possible
      have h := order.lower leftPoss rightPoss
      have eqR : (1 : Rational) * (right + -left).re = right.re - left.re := by
        simp only [Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.neg_re]
        ring1
      rw [eqR]
      exact h)

/-- Prepare the actual difference of two reversely ordered real channels immediately without refining either input. -/
def preparedReverseDifference {first second : CoherentNamed} (order : Strict second first) :
    Division.Prepared (Difference.difference first second) :=
  preparedOfRealLower (Difference.difference first second) (order.firstState, order.secondState)
    order.gap (-1) order.positive (by decide) (by
      intro v possible
      change ∃ right negative : Canonical, second.name.process.Possible order.firstState right ∧
        (∃ left : Canonical, first.name.process.Possible order.secondState left ∧ negative = -left) ∧
        v = right + negative at possible
      obtain ⟨right, negative, rightPoss, ⟨left, leftPoss, rfl⟩, rfl⟩ := possible
      have h := order.lower rightPoss leftPoss
      have eqR : (-1 : Rational) * (right + -left).re = left.re - right.re := by
        simp only [Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.neg_re]
        ring1
      rw [eqR]
      exact h)

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

end
