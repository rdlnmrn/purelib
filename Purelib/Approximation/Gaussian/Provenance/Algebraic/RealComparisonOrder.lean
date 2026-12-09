module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonBounds
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Approximation.Gaussian.Equivalence.NamedComparison
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealBracket
import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Prepared
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Riemann.RootContinuation.CoherentRoot.PointComparison
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Strict order from retained real algebraic comparison

The signed original difference selects one of the two strict real-coordinate
orders. Equality retains the same operational comparison and both sidecars.
-/

public section

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedComparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Enclosure.Ball.Imaginary
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)

namespace RotationResult

variable {first second : CoherentNamed}
variable {firstReal : NamedEquivalent first.name first.conj.name}
variable {secondReal : NamedEquivalent second.name second.conj.name}
variable {prepared : Division.Prepared (Difference.difference first second)}

/-- Retain the original ordered operand states and the positive inspection's half-centre gap. -/
def positiveOrder (result : RotationResult (differenceReal firstReal secondReal) prepared)
    (test : Positive.PositiveTest result.sign.1.retained.ball) : RealOrder.Strict first second :=
  { firstState := result.firstState
    firstPersists := result.firstPersists
    secondState := result.secondState
    secondPersists := result.secondPersists
    gap := result.sign.1.retained.ball.center.im / 2
    positive := Positive.half_positive test
    lower := fun firstPossible secondPossible => result.positiveBound test firstPossible secondPossible }

/-- Reverse the original operand states and retain the negative inspection's positive quarter gap. -/
def negativeOrder (result : RotationResult (differenceReal firstReal secondReal) prepared)
    (certificate : Acquisition.Signed.Certificate.Negative result.retained.2.1.based
      result.sign.1.retained result.retained.2.1.gap) : RealOrder.Strict second first :=
  { firstState := result.secondState
    firstPersists := result.secondPersists
    secondState := result.firstState
    secondPersists := result.firstPersists
    gap := result.retained.2.1.gap / 4
    positive := Bounds.Quarter.quarter_pos result.retained.2.1.positive
    lower := by
      intro x y firstPossible secondPossible
      have bound := result.negativeBound certificate secondPossible firstPossible
      have reversed := Fraction.Order.Arithmetic.neg_le_neg_direct bound
      have negated : -(x.re - y.re) = y.re - x.re := by ring1
      rewrite [neg_neg, negated] at reversed
      exact reversed }

/-- Read the strict direction from the same retained signed outcome and its original operand states. -/
def order (result : RotationResult (differenceReal firstReal secondReal) prepared) :
    RealOrder.Strict first second ⊕ RealOrder.Strict second first :=
  match result.sign.2 with
  | .positive test => .inl (result.positiveOrder test)
  | .negative certificate => .inr (result.negativeOrder certificate)

end RotationResult

/-- Read a strict direction or equality from the same retained real comparison. -/
def readOrder {first second : CoherentNamed} {left : Sidecar first} {right : Sidecar second}
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (actual : (compared : Compared left right) × RealOutcome firstReal secondReal compared) :
    NamedEquivalent first.name second.name ⊕ (RealOrder.Strict first second ⊕ RealOrder.Strict second first) := by
  have evidence := actual.2
  unfold RealOutcome at evidence
  cases selected : actual.1.decision with
  | excluded zero =>
      rewrite [selected] at evidence
      exact .inl evidence.down
  | prepared prepared =>
      rewrite [selected] at evidence
      exact .inr evidence.order

/-- The checked original real comparison and its derived strict-order classification.

Both the original equality/distinctness comparison and the derived strict real
order or operational equality are retained for the unchanged original channels.
-/
structure OrderResult {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) where
  /-- The checked operational equality or whole-ball-apart difference comparison. -/
  comparison : NamedComparison first second
  /-- Equality or a strict ordering of the unchanged original channels. -/
  order : NamedEquivalent first.name second.name ⊕ (RealOrder.Strict first second ⊕ RealOrder.Strict second first)

constructive_injectivity OrderResult

/-- Build an `OrderResult` directly from a prepared real difference without recomparing. -/
private def orderOfPrepared {first second : CoherentNamed} {left : Sidecar first} {right : Sidecar second}
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (prepared : Division.Prepared (Difference.difference first second)) :
    OrderResult left right firstReal secondReal :=
  let retained := Process.Imaginary.Separation.ofPreparedReal (differenceReal firstReal secondReal) prepared
  let rotation : RotationResult (differenceReal firstReal secondReal) prepared :=
    ⟨retained, retained.2.1.decideSign⟩
  let different : ¬ Nonempty (NamedEquivalent first.name second.name) := fun ⟨equivalent⟩ =>
    Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared
      (Difference.difference_zero_of_equivalent first second equivalent.symm) prepared
  ⟨.distinct prepared different, .inr rotation.order⟩

/-- Bound a squared real-coordinate deviation from an enclosure ball. -/
private theorem re_sub_sq_le_ball {b : Enclosure.Ball} {z : Data.Gaussian.Basic.Canonical}
    (inBall : normSq (z - b.center) ≤ b.radiusSq) :
    (z.re - b.center.re) ^ 2 ≤ b.radiusSq := by
  have h := add_le_add_direct (le_refl ((z.re - b.center.re) ^ 2)) (sq_nonneg_direct (z.im - b.center.im))
  have eqL : (z.re - b.center.re) ^ 2 + 0 = (z.re - b.center.re) ^ 2 := by ring1
  rw [eqL] at h
  exact h.trans inBall

/-- Derive a strict real order directly from two separated ball states without multivariate rotation. -/
private def strictOfBallGap {first second : CoherentNamed}
    (s1 : Refinement.State first) (s2 : Refinement.State second)
    (gap rBound : Rational)
    (gapEq : gap = (second.name.process.ball s2.source).center.re - (first.name.process.ball s1.source).center.re)
    (gapPos : 0 < gap) (rNonneg : 0 ≤ rBound) (rSmall : rBound < gap ^ 2)
    (sumSqBound : ∀ {x y : Data.Gaussian.Basic.Canonical},
      normSq (x - (first.name.process.ball s1.source).center) ≤
        (first.name.process.ball s1.source).radiusSq →
      normSq (y - (second.name.process.ball s2.source).center) ≤
        (second.name.process.ball s2.source).radiusSq →
      ((x.re - (first.name.process.ball s1.source).center.re) +
        ((second.name.process.ball s2.source).center.re - y.re)) ^ 2 ≤ rBound) :
    RealOrder.Strict first second := by
  let b1 := first.name.process.ball s1.source
  let b2 := second.name.process.ball s2.source
  let delta := gap ^ 2 - rBound
  have deltaPos : 0 < delta := sub_pos_direct rSmall
  have twoGapPos : 0 < 2 * gap := mul_pos_direct (by decide) gapPos
  let eps := delta / (2 * gap)
  have epsPos : 0 < eps := Fraction.Order.Field.div_pos_direct deltaPos twoGapPos
  have marginPos : 0 < gap - eps := by
    have halfPos : 0 < gap / 2 := Fraction.Order.Field.div_pos_direct gapPos (by decide)
    have deltaLe : delta ≤ gap ^ 2 := by
      have h := sub_le_sub_left_direct rNonneg (gap ^ 2)
      have eqR : gap ^ 2 - 0 = gap ^ 2 := by ring1
      rw [eqR] at h
      exact h
    have epsLe : eps ≤ gap / 2 := by
      apply (Fraction.Order.Field.div_le_iff_pos twoGapPos).mpr
      have eqR : (gap / 2) * (2 * gap) = gap ^ 2 := by
        rw [div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc gap * (2 : Rational)⁻¹ * (2 * gap) = gap * ((2 : Rational)⁻¹ * 2) * gap := by ring1
          _ = gap * 1 * gap := by rw [h2]
          _ = gap ^ 2 := by ring1
      rw [eqR]
      exact deltaLe
    have hSub := sub_le_sub_left_direct epsLe gap
    have eqL : gap - gap / 2 = gap / 2 := by
      rw [div_eq_mul_inv_direct]
      have h : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      calc gap - gap * (2 : Rational)⁻¹ = gap * (1 - (2 : Rational)⁻¹) := by ring1
        _ = gap * (2 : Rational)⁻¹ := by rw [h]
    rw [eqL] at hSub
    exact halfPos.trans_le hSub
  have rLtMarginSq : rBound < (gap - eps) ^ 2 := by
    have epsSqPos : 0 < eps ^ 2 := pow_pos_direct epsPos 2
    have expand : (gap - eps) ^ 2 = rBound + eps ^ 2 := by
      have mulEps : 2 * gap * eps = delta := by
        change 2 * gap * (delta / (2 * gap)) = delta
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne delta (2 * gap) twoGapPos.ne'
      calc (gap - eps) ^ 2 = gap ^ 2 - (2 * gap * eps) + eps ^ 2 := by ring1
        _ = gap ^ 2 - delta + eps ^ 2 := by rw [mulEps]
        _ = rBound + eps ^ 2 := by change gap ^ 2 - (gap ^ 2 - rBound) + eps ^ 2 = rBound + eps ^ 2; ring1
    rw [expand]
    have h := add_lt_add_left_direct epsSqPos rBound
    have eqL : rBound + 0 = rBound := by ring1
    rw [eqL] at h
    exact h
  exact
    { firstState := s1.source
      firstPersists := fun possible => s1.persists possible
      secondState := s2.source
      secondPersists := fun possible => s2.persists possible
      gap := eps
      positive := epsPos
      lower := by
        intro x y xPoss yPoss
        have in1 := first.name.process.possible_inside xPoss
        have in2 := second.name.process.possible_inside yPoss
        let s := (x.re - b1.center.re) + (b2.center.re - y.re)
        have sSqLe : s ^ 2 ≤ rBound := sumSqBound in1 in2
        have sLe : s ≤ gap - eps := by
          if hLe : s ≤ gap - eps then exact hLe
          else
            have hGt : gap - eps < s := lt_of_not_ge hLe
            have hSq := mul_lt_mul_of_pos_left_direct marginPos hGt
            have hSq2 := mul_lt_mul_of_pos_left_direct (marginPos.trans hGt) hGt
            have sqGt : (gap - eps) ^ 2 < s ^ 2 := by
              have e1 : (gap - eps) * (gap - eps) = (gap - eps) ^ 2 := by ring1
              have e2 : s * s = s ^ 2 := by ring1
              have mid := hSq.trans ((Fraction.Field.mul_comm _ _).symm ▸ hSq2)
              rw [e1, e2] at mid
              exact mid
            exact False.elim ((not_lt_of_ge sSqLe) (rLtMarginSq.trans sqGt))
        have final := sub_le_sub_left_direct sLe gap
        have eqL : gap - (gap - eps) = eps := by ring1
        have eqR : gap - s = y.re - x.re := by
          change gap - ((x.re - b1.center.re) + (b2.center.re - y.re)) = y.re - x.re
          rw [gapEq]
          ring1
        rw [eqL, eqR] at final
        exact final }

/-- Try deriving a strict real order directly from two ball states at the current refinement. -/
private def tryDirectBallOrder {first second : CoherentNamed}
    (s1 : Refinement.State first) (s2 : Refinement.State second) :
    Option (RealOrder.Strict first second ⊕ RealOrder.Strict second first) :=
  let b1 := first.name.process.ball s1.source
  let b2 := second.name.process.ball s2.source
  let gap := b2.center.re - b1.center.re
  let revGap := b1.center.re - b2.center.re
  let checkPair {a b : CoherentNamed} (sa : Refinement.State a) (sb : Refinement.State b)
      (g : Rational)
      (gEq : g = (b.name.process.ball sb.source).center.re - (a.name.process.ball sa.source).center.re)
      (gPos : 0 < g) : Option (RealOrder.Strict a b) :=
    let ba := a.name.process.ball sa.source
    let bb := b.name.process.ball sb.source
    if r1Zero : ba.radiusSq = 0 then
      if r2Pos : 0 ≤ bb.radiusSq then
        if rSmall : bb.radiusSq < g ^ 2 then
          some (strictOfBallGap sa sb g bb.radiusSq gEq gPos r2Pos rSmall (by
            intro x y in1 in2
            have xSq : (x.re - ba.center.re) ^ 2 ≤ 0 := r1Zero ▸ re_sub_sq_le_ball in1
            have xZero : x.re - ba.center.re = 0 := by
              if hx : x.re - ba.center.re = 0 then exact hx
              else
                have posSq : 0 < (x.re - ba.center.re) ^ 2 := by
                  rcases lt_or_gt_of_ne hx with hLt | hGt
                  · have hNegPos : 0 < -(x.re - ba.center.re) := by
                      have h := sub_pos_direct hLt
                      have eq0 : (0 : Rational) - (x.re - ba.center.re) = -(x.re - ba.center.re) := by ring1
                      rwa [eq0] at h
                    have hSq := pow_pos_direct hNegPos 2
                    have eqSq : (-(x.re - ba.center.re)) ^ 2 = (x.re - ba.center.re) ^ 2 := by ring1
                    rwa [eqSq] at hSq
                  · exact pow_pos_direct hGt 2
                exact False.elim ((not_lt_of_ge xSq) posSq)
            have ySq : (bb.center.re - y.re) ^ 2 ≤ bb.radiusSq := by
              have eqSq : (bb.center.re - y.re) ^ 2 = (y.re - bb.center.re) ^ 2 := by ring1
              rw [eqSq]
              exact re_sub_sq_le_ball in2
            rw [xZero]
            have eq0 : (0 + (bb.center.re - y.re)) ^ 2 = (bb.center.re - y.re) ^ 2 := by ring1
            rw [eq0]
            exact ySq))
        else none
      else none
    else if r2Zero : bb.radiusSq = 0 then
      if r1Pos : 0 ≤ ba.radiusSq then
        if rSmall : ba.radiusSq < g ^ 2 then
          some (strictOfBallGap sa sb g ba.radiusSq gEq gPos r1Pos rSmall (by
            intro x y in1 in2
            have ySq : (y.re - bb.center.re) ^ 2 ≤ 0 := r2Zero ▸ re_sub_sq_le_ball in2
            have yZero : bb.center.re - y.re = 0 := by
              if hy : bb.center.re - y.re = 0 then exact hy
              else
                have posSq : 0 < (y.re - bb.center.re) ^ 2 := by
                  have hy' : y.re - bb.center.re ≠ 0 := fun h =>
                    hy (by
                      have e : bb.center.re - y.re = -(y.re - bb.center.re) := by ring1
                      rw [e, h]
                      ring1)
                  rcases lt_or_gt_of_ne hy' with hLt | hGt
                  · have hNegPos : 0 < -(y.re - bb.center.re) := by
                      have h := sub_pos_direct hLt
                      have eq0 : (0 : Rational) - (y.re - bb.center.re) = -(y.re - bb.center.re) := by ring1
                      rwa [eq0] at h
                    have hSq := pow_pos_direct hNegPos 2
                    have eqSq : (-(y.re - bb.center.re)) ^ 2 = (y.re - bb.center.re) ^ 2 := by ring1
                    rwa [eqSq] at hSq
                  · exact pow_pos_direct hGt 2
                exact False.elim ((not_lt_of_ge ySq) posSq)
            rw [yZero]
            have eq0 : ((x.re - ba.center.re) + 0) ^ 2 = (x.re - ba.center.re) ^ 2 := by ring1
            rw [eq0]
            exact re_sub_sq_le_ball in1))
        else none
      else none
    else
      let rBound := 2 * (ba.radiusSq + bb.radiusSq)
      if rNonneg : 0 ≤ rBound then
        if rSmall : rBound < g ^ 2 then
          some (strictOfBallGap sa sb g rBound gEq gPos rNonneg rSmall (by
            intro x y in1 in2
            have xSq := re_sub_sq_le_ball in1
            have ySq : (bb.center.re - y.re) ^ 2 ≤ bb.radiusSq := by
              have eqSq : (bb.center.re - y.re) ^ 2 = (y.re - bb.center.re) ^ 2 := by ring1
              rw [eqSq]
              exact re_sub_sq_le_ball in2
            have diffSq := sq_nonneg_direct ((x.re - ba.center.re) - (bb.center.re - y.re))
            have sumLe := add_le_add_direct
              (le_refl (((x.re - ba.center.re) + (bb.center.re - y.re)) ^ 2)) diffSq
            have eqL : ((x.re - ba.center.re) + (bb.center.re - y.re)) ^ 2 + 0 =
                ((x.re - ba.center.re) + (bb.center.re - y.re)) ^ 2 := by ring1
            have eqR : ((x.re - ba.center.re) + (bb.center.re - y.re)) ^ 2 +
                ((x.re - ba.center.re) - (bb.center.re - y.re)) ^ 2 =
                2 * ((x.re - ba.center.re) ^ 2 + (bb.center.re - y.re) ^ 2) := by ring1
            rw [eqL, eqR] at sumLe
            have bound2 := mul_le_mul_of_nonneg_left_direct (add_le_add_direct xSq ySq)
              (by decide : (0 : Rational) ≤ 2)
            exact sumLe.trans bound2))
        else none
      else none
  if gapPos : 0 < gap then
    (checkPair s1 s2 gap rfl gapPos).map .inl
  else if revPos : 0 < revGap then
    (checkPair s2 s1 revGap rfl revPos).map .inr
  else none

/-- Build an `OrderResult` directly from a strict real-coordinate order without eager refinement. -/
private def orderOfStrict {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (ord : RealOrder.Strict first second ⊕ RealOrder.Strict second first) :
    OrderResult left right firstReal secondReal :=
  let prepared : Division.Prepared (Difference.difference first second) :=
    match ord with
    | .inl forward => forward.preparedDifference
    | .inr reverse => reverse.preparedReverseDifference
  let different : ¬ Nonempty (NamedEquivalent first.name second.name) := fun ⟨equivalent⟩ =>
    Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared
      (Difference.difference_zero_of_equivalent first second equivalent.symm) prepared
  ⟨.distinct prepared different, .inr ord⟩

/-- Try separating two real channels via direct ball gaps and immediate shifted-ball preparation. -/
private def tryGeometricOrder {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    Nat → Refinement.State first → Refinement.State second →
    Option (OrderResult left right firstReal secondReal)
  | 0, _, _ => none
  | fuel + 1, s1, s2 =>
    match tryDirectBallOrder s1 s2 with
    | some ord => some (orderOfStrict left right firstReal secondReal ord)
    | none =>
      match fuel with
      | 0 => none
      | next + 1 =>
        tryGeometricOrder left right firstReal secondReal (next + 1) s1.advance s2.advance

/-- Negating an exact Gaussian channel agrees with the exact negated Gaussian value. -/
private def exactNegEquivalent (point : Data.Gaussian.Basic.Canonical) :
    NamedEquivalent (CoherentNamed.neg (CoherentNamed.Coherence.exact point)).name
      (CoherentNamed.Coherence.exact (-point)).name :=
  Equivalence.Equivalent.of_constant_samples _ _ (-point) (fun _ => rfl) (fun _ => rfl)

/-- Try ordering an exact scalar against a cached polynomial root without Sylvester elimination. -/
private def tryScalarRootOrder {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    Option (OrderResult left right firstReal secondReal) :=
  match left.scalar?, right.scalar? with
  | some ls, some rs =>
    if same : ls.value = rs.value then
      let eq : NamedEquivalent first.name second.name :=
        ls.equivalent.trans (same ▸ rs.equivalent.symm)
      some ⟨.equal eq, .inl eq⟩
    else none
  | some ls, none =>
    match right.cached.root? with
    | none => none
    | some rRoot =>
      match rRoot.view? with
      | none => none
      | some rView =>
        if _isRoot : rView.polynomial.eval ls.value = 0 then
          let pointCmp := Riemann.RootContinuation.CoherentRoot.PointComparison.prepare
            rView.root rView.input ls.value 0
          let negEq : NamedEquivalent (CoherentNamed.neg first).name
              (CoherentNamed.Coherence.exact (-ls.value)).name :=
            (Coherent.Additive.coherentNeg_respects first (CoherentNamed.Coherence.exact ls.value)
              ls.equivalent).trans (exactNegEquivalent ls.value)
          let diffEq : NamedEquivalent (Difference.difference first second).name
              (CoherentNamed.add rView.root.value (CoherentNamed.Coherence.exact (-ls.value))).name :=
            Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
              second rView.root.value (CoherentNamed.neg first)
              (CoherentNamed.Coherence.exact (-ls.value)) rView.equivalent negEq
          match pointCmp.differenceDecision with
          | .excluded zero =>
            let eq : NamedEquivalent first.name second.name :=
              (Difference.equivalent_of_difference_zero first second (diffEq.trans zero)).symm
            some ⟨.equal eq, .inl eq⟩
          | .prepared prepared =>
            some (orderOfPrepared firstReal secondReal (prepared.transport diffEq.symm))
        else none
  | none, some rs =>
    match left.cached.root? with
    | none => none
    | some lRoot =>
      match lRoot.view? with
      | none => none
      | some lView =>
        if _isRoot : lView.polynomial.eval rs.value = 0 then
          let pointCmp := Riemann.RootContinuation.CoherentRoot.PointComparison.prepare
            lView.root lView.input rs.value 0
          match pointCmp with
          | .root _ _ _ (.equal equal) =>
            let eq : NamedEquivalent first.name second.name :=
              lView.equivalent.trans (equal.trans rs.equivalent.symm)
            some ⟨.equal eq, .inl eq⟩
          | _ => none
        else none
  | none, none => none

/-- Derive a strict real order from disjoint stage-zero real intervals on the unchanged initial states. -/
private def strictOfDisjointIntervals {first second : CoherentNamed}
    {hi1 lo2 : Rational} (lt : hi1 < lo2)
    (h1 : ∀ {x : Data.Gaussian.Basic.Canonical}, first.name.process.Possible first.name.state x → x.re ≤ hi1)
    (h2 : ∀ {y : Data.Gaussian.Basic.Canonical}, second.name.process.Possible second.name.state y → lo2 ≤ y.re) :
    RealOrder.Strict first second where
  firstState := first.name.state
  firstPersists := fun possible => possible
  secondState := second.name.state
  secondPersists := fun possible => possible
  gap := lo2 - hi1
  positive := sub_pos_direct lt
  lower := by
    intro x y xPoss yPoss
    exact sub_le_sub_direct (h2 yPoss) (h1 xPoss)

/-- Exact stage-zero real-coordinate interval `(lo, hi)` proved for every initial candidate without refining. -/
private def exactInitialInterval {channel : CoherentNamed} (sidecar : Sidecar channel) :
    Option (PSigma fun bounds : Rational × Rational =>
      PLift (∀ {v : Data.Gaussian.Basic.Canonical},
        channel.name.process.Possible channel.name.state v → bounds.1 ≤ v.re ∧ v.re ≤ bounds.2)) :=
  let fromRoot : Option (PSigma fun bounds : Rational × Rational =>
      PLift (∀ {v : Data.Gaussian.Basic.Canonical},
        channel.name.process.Possible channel.name.state v → bounds.1 ≤ v.re ∧ v.re ≤ bounds.2)) :=
    match sidecar.cached.root? with
    | some rRoot =>
      match rRoot.view? with
      | some view =>
        match view.channelEq? with
        | some ⟨channelEq⟩ =>
          let b0 := view.track.initial.box
          some ⟨(b0.xLower, b0.xUpper), ⟨by
            intro v possible
            have possible' : view.root.value.name.process.Possible view.root.value.name.state v :=
              Eq.mp (congrArg (fun c : CoherentNamed => c.name.process.Possible c.name.state v) channelEq) possible
            have inside := view.root.possible_initial_inside possible'
            exact ⟨inside.1, inside.2.1⟩⟩⟩
        | none => none
      | none => none
    | none => none
  match fromRoot with
  | some found => some found
  | none =>
    let b := channel.name.process.ball channel.name.state
    if rZero : b.radiusSq = 0 then
      some ⟨(b.center.re, b.center.re), ⟨by
        intro v possible
        have inBall := channel.name.process.possible_inside possible
        have vSq : (v.re - b.center.re) ^ 2 ≤ 0 := rZero ▸ re_sub_sq_le_ball inBall
        have vEq : v.re = b.center.re := by
          if hEq : v.re - b.center.re = 0 then
            calc v.re = (v.re - b.center.re) + b.center.re := by ring1
              _ = 0 + b.center.re := by rw [hEq]
              _ = b.center.re := by ring1
          else
            have posSq : 0 < (v.re - b.center.re) ^ 2 := by
              rcases lt_or_gt_of_ne hEq with hLt | hGt
              · have hNegPos : 0 < -(v.re - b.center.re) := by
                  have h := sub_pos_direct hLt
                  have eq0 : (0 : Rational) - (v.re - b.center.re) = -(v.re - b.center.re) := by ring1
                  rwa [eq0] at h
                have hSq := pow_pos_direct hNegPos 2
                have eqSq : (-(v.re - b.center.re)) ^ 2 = (v.re - b.center.re) ^ 2 := by ring1
                rwa [eqSq] at hSq
              · exact pow_pos_direct hGt 2
            exact False.elim ((not_lt_of_ge vSq) posSq)
        rw [vEq]
        exact ⟨le_rfl, le_rfl⟩⟩⟩
    else none

/-- Try separating two real sidecars using their exact stage-zero root boxes or zero-radius balls. -/
private def tryInitialBoxOrder {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    Option (OrderResult left right firstReal secondReal) :=
  match exactInitialInterval left, exactInitialInterval right with
  | some ⟨(lo1, hi1), ⟨h1⟩⟩, some ⟨(lo2, hi2), ⟨h2⟩⟩ =>
    if lt12 : hi1 < lo2 then
      some (orderOfStrict left right firstReal secondReal
        (.inl (strictOfDisjointIntervals lt12 (fun p => (h1 p).2) (fun p => (h2 p).1))))
    else if lt21 : hi2 < lo1 then
      some (orderOfStrict left right firstReal secondReal
        (.inr (strictOfDisjointIntervals lt21 (fun p => (h2 p).2) (fun p => (h1 p).1))))
    else none
  | _, _ => none

/-- Bisect two real-polynomial root brackets until their rational intervals separate. -/
private def bisectSeparateBoth {c1 c2 : CoherentNamed}
    {v1 : CertifiedName.View c1} {v2 : CertifiedName.View c2} :
    Nat → RealBracket.RealRootData v1 → RealBracket.RealRootData v2 →
    Option (PSigma (fun pair : RealBracket.RealRootData v1 × RealBracket.RealRootData v2 =>
        PLift (pair.1.interval.upper < pair.2.interval.lower)) ⊕
      PSigma (fun pair : RealBracket.RealRootData v1 × RealBracket.RealRootData v2 =>
        PLift (pair.2.interval.upper < pair.1.interval.lower)))
  | fuel, d1, d2 =>
    if lt12 : d1.interval.upper < d2.interval.lower then
      some (.inl ⟨(d1, d2), ⟨lt12⟩⟩)
    else if lt21 : d2.interval.upper < d1.interval.lower then
      some (.inr ⟨(d1, d2), ⟨lt21⟩⟩)
    else
      match fuel with
      | 0 => none
      | next + 1 => bisectSeparateBoth next d1.bisect d2.bisect

/-- Bisect one real-polynomial root bracket until it separates from a rational point. -/
private def bisectSeparatePoint {c : CoherentNamed} {v : CertifiedName.View c}
    (q : Rational) :
    Nat → RealBracket.RealRootData v →
    Option (PSigma (fun d : RealBracket.RealRootData v => PLift (q < d.interval.lower)) ⊕
      PSigma (fun d : RealBracket.RealRootData v => PLift (d.interval.upper < q)))
  | fuel, d =>
    if ltLeft : q < d.interval.lower then
      some (.inl ⟨d, ⟨ltLeft⟩⟩)
    else if ltRight : d.interval.upper < q then
      some (.inr ⟨d, ⟨ltRight⟩⟩)
    else
      match fuel with
      | 0 => none
      | next + 1 => bisectSeparatePoint q next d.bisect

/-- Strict real order between two retained process states with disjoint real bounds. -/
private def strictOfStageBounds {first second : CoherentNamed}
    (s1 : first.name.process.State)
    (pers1 : ∀ {x : Data.Gaussian.Basic.Canonical},
      first.name.process.Possible s1 x → first.name.process.Possible first.name.state x)
    (s2 : second.name.process.State)
    (pers2 : ∀ {y : Data.Gaussian.Basic.Canonical},
      second.name.process.Possible s2 y → second.name.process.Possible second.name.state y)
    {hi1 lo2 : Rational} (lt : hi1 < lo2)
    (h1 : ∀ {x : Data.Gaussian.Basic.Canonical}, first.name.process.Possible s1 x → x.re ≤ hi1)
    (h2 : ∀ {y : Data.Gaussian.Basic.Canonical}, second.name.process.Possible s2 y → lo2 ≤ y.re) :
    RealOrder.Strict first second where
  firstState := s1
  firstPersists := pers1
  secondState := s2
  secondPersists := pers2
  gap := lo2 - hi1
  positive := sub_pos_direct lt
  lower := fun px py => sub_le_sub_direct (h2 py) (h1 px)

/-- Quarter-gap margins keep strictly ordered rational endpoints strictly disjoint. -/
private theorem quarter_margins_disjoint {hi1 lo2 : Rational} (lt : hi1 < lo2) :
    hi1 + (lo2 - hi1) / 4 < lo2 - (lo2 - hi1) / 4 := by
  have gapPos : 0 < lo2 - hi1 := sub_pos_direct lt
  have halfPos : 0 < (lo2 - hi1) / 2 := Fraction.Order.Field.div_pos_direct gapPos (by decide)
  have h := add_lt_add_left_direct halfPos (hi1 + (lo2 - hi1) / 4)
  have eqL : hi1 + (lo2 - hi1) / 4 + 0 = hi1 + (lo2 - hi1) / 4 := by ring1
  have eqR : hi1 + (lo2 - hi1) / 4 + (lo2 - hi1) / 2 = lo2 - (lo2 - hi1) / 4 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have h4 : (4 : Rational)⁻¹ + (2 : Rational)⁻¹ + (4 : Rational)⁻¹ = 1 := by decide
    calc hi1 + (lo2 - hi1) * (4 : Rational)⁻¹ + (lo2 - hi1) * (2 : Rational)⁻¹ =
        hi1 + ((4 : Rational)⁻¹ + (2 : Rational)⁻¹ + (4 : Rational)⁻¹) * (lo2 - hi1) -
          (lo2 - hi1) * (4 : Rational)⁻¹ := by ring1
      _ = hi1 + 1 * (lo2 - hi1) - (lo2 - hi1) * (4 : Rational)⁻¹ := by rw [h4]
      _ = lo2 - (lo2 - hi1) * (4 : Rational)⁻¹ := by ring1
  rwa [eqL, eqR] at h

/-- Helper: subtracting half of a positive gap keeps the upper side strictly above the point. -/
private theorem half_margin_above {q lo : Rational} (lt : q < lo) :
    q < lo - (lo - q) / 2 := by
  have halfPos : 0 < (lo - q) / 2 := Fraction.Order.Field.div_pos_direct (sub_pos_direct lt) (by decide)
  have h := add_lt_add_left_direct halfPos q
  have eqL : q + 0 = q := by ring1
  have eqR : q + (lo - q) / 2 = lo - (lo - q) / 2 := by
    rw [div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
    calc q + (lo - q) * (2 : Rational)⁻¹ =
        q + ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) * (lo - q) - (lo - q) * (2 : Rational)⁻¹ := by ring1
      _ = q + 1 * (lo - q) - (lo - q) * (2 : Rational)⁻¹ := by rw [h2]
      _ = lo - (lo - q) * (2 : Rational)⁻¹ := by ring1
  rwa [eqL, eqR] at h

/-- Helper: adding half of a positive gap keeps the lower side strictly below the point. -/
private theorem half_margin_below {hi q : Rational} (lt : hi < q) :
    hi + (q - hi) / 2 < q := by
  have halfPos : 0 < (q - hi) / 2 := Fraction.Order.Field.div_pos_direct (sub_pos_direct lt) (by decide)
  have h := add_lt_add_left_direct halfPos (hi + (q - hi) / 2)
  have eqL : hi + (q - hi) / 2 + 0 = hi + (q - hi) / 2 := by ring1
  have eqR : hi + (q - hi) / 2 + (q - hi) / 2 = q := by
    rw [div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
    calc hi + (q - hi) * (2 : Rational)⁻¹ + (q - hi) * (2 : Rational)⁻¹ =
        hi + ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) * (q - hi) := by ring1
      _ = hi + 1 * (q - hi) := by rw [h2]
      _ = q := by ring1
  rwa [eqL, eqR] at h

/-- Extract a real-polynomial root bracket together with its exact channel identity when available. -/
private def extractRootBracket {channel : CoherentNamed} (sidecar : Sidecar channel) :
    Option (PSigma fun view : CertifiedName.View channel =>
      PLift (channel = view.root.value) × RealBracket.RealRootData view) :=
  match sidecar.cached.root? with
  | none => none
  | some rRoot =>
    match rRoot.view? with
    | none => none
    | some view =>
      match view.channelEq? with
      | none => none
      | some eq =>
        match RealBracket.RealRootData.ofView? view with
        | none => none
        | some data => some ⟨view, eq, data⟩

/-- Extract an exact real rational value from a zero-radius ball channel. -/
private def extractExactReal {channel : CoherentNamed} (sidecar : Sidecar channel) :
    Option (PSigma fun q : Rational =>
      PLift ((∀ {v : Data.Gaussian.Basic.Canonical},
          channel.name.process.Possible channel.name.state v → v.re = q) ∧
        (Option (NamedEquivalent channel.name (CoherentNamed.Coherence.exact ⟨q, 0⟩).name) → True)) ×
      Option (NamedEquivalent channel.name (CoherentNamed.Coherence.exact ⟨q, 0⟩).name)) :=
  let b := channel.name.process.ball channel.name.state
  if rZero : b.radiusSq = 0 then
    have hRe : ∀ {v : Data.Gaussian.Basic.Canonical},
        channel.name.process.Possible channel.name.state v → v.re = b.center.re := by
      intro v possible
      have inBall := channel.name.process.possible_inside possible
      have vSq : (v.re - b.center.re) ^ 2 ≤ 0 := rZero ▸ re_sub_sq_le_ball inBall
      if hEq : v.re - b.center.re = 0 then
        calc v.re = (v.re - b.center.re) + b.center.re := by ring1
          _ = 0 + b.center.re := by rw [hEq]
          _ = b.center.re := by ring1
      else
        have posSq : 0 < (v.re - b.center.re) ^ 2 := by
          rcases lt_or_gt_of_ne hEq with hLt | hGt
          · have hNegPos : 0 < -(v.re - b.center.re) := by
              have h := sub_pos_direct hLt
              have eq0 : (0 : Rational) - (v.re - b.center.re) = -(v.re - b.center.re) := by ring1
              rwa [eq0] at h
            have hSq := pow_pos_direct hNegPos 2
            have eqSq : (-(v.re - b.center.re)) ^ 2 = (v.re - b.center.re) ^ 2 := by ring1
            rwa [eqSq] at hSq
          · exact pow_pos_direct hGt 2
        exact False.elim ((not_lt_of_ge vSq) posSq)
    let eqOpt : Option (NamedEquivalent channel.name (CoherentNamed.Coherence.exact ⟨b.center.re, 0⟩).name) :=
      match sidecar.scalar? with
      | some sc =>
        if hVal : sc.value = ⟨b.center.re, 0⟩ then
          some (hVal ▸ sc.equivalent)
        else none
      | none => none
    some ⟨b.center.re, ⟨hRe, fun _ => trivial⟩, eqOpt⟩
  else none

/-- Try comparing two real sidecars via pure rational sign-bracket bisection with zero `stateAt` evaluations. -/
private def tryRealBracketOrder {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    Option (OrderResult left right firstReal secondReal) :=
  match extractRootBracket left, extractRootBracket right with
  | some ⟨_, ⟨eq1⟩, d1⟩, some ⟨_, ⟨eq2⟩, d2⟩ =>
    match bisectSeparateBoth 60 d1 d2 with
    | some (.inl ⟨(b1, b2), ⟨lt12⟩⟩) =>
      let margin := (b2.interval.lower - b1.interval.upper) / 4
      have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct lt12) (by decide)
      let t1 := b1.tailStage eq1 margin marginPos
      let t2 := b2.tailStage eq2 margin marginPos
      some (orderOfStrict left right firstReal secondReal
        (.inl (strictOfStageBounds t1.1 t1.2.down.1 t2.1 t2.2.down.1
          (quarter_margins_disjoint lt12) (fun p => (t1.2.down.2 p).2.1) (fun p => (t2.2.down.2 p).1))))
    | some (.inr ⟨(b1, b2), ⟨lt21⟩⟩) =>
      let margin := (b1.interval.lower - b2.interval.upper) / 4
      have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct lt21) (by decide)
      let t1 := b1.tailStage eq1 margin marginPos
      let t2 := b2.tailStage eq2 margin marginPos
      some (orderOfStrict left right firstReal secondReal
        (.inr (strictOfStageBounds t2.1 t2.2.down.1 t1.1 t1.2.down.1
          (quarter_margins_disjoint lt21) (fun p => (t2.2.down.2 p).2.1) (fun p => (t1.2.down.2 p).1))))
    | none => none
  | none, some ⟨v2, ⟨eq2⟩, d2⟩ =>
    match extractExactReal left with
    | none => none
    | some ⟨q, ⟨hRe1, _⟩, eqOpt1⟩ =>
      let b0 := v2.track.initial.box
      if isRoot : d2.realPoly.eval q = 0 then
        if inBox : b0.xLower ≤ q ∧ q ≤ b0.xUpper then
          match eqOpt1 with
          | some eq1 =>
            let eq : NamedEquivalent first.name second.name :=
              eq1.trans (d2.equalOfExactRoot q isRoot inBox).symm
            some ⟨.equal eq, .inl eq⟩
          | none => none
        else
          match bisectSeparatePoint q 60 d2 with
          | some (.inl ⟨b2, ⟨ltLeft⟩⟩) =>
            let margin := (b2.interval.lower - q) / 2
            have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltLeft) (by decide)
            let t2 := b2.tailStage eq2 margin marginPos
            some (orderOfStrict left right firstReal secondReal
              (.inl (strictOfStageBounds first.name.state (fun p => p) t2.1 t2.2.down.1
                (half_margin_above ltLeft) (fun p => (hRe1 p).le) (fun p => (t2.2.down.2 p).1))))
          | some (.inr ⟨b2, ⟨ltRight⟩⟩) =>
            let margin := (q - b2.interval.upper) / 2
            have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltRight) (by decide)
            let t2 := b2.tailStage eq2 margin marginPos
            some (orderOfStrict left right firstReal secondReal
              (.inr (strictOfStageBounds t2.1 t2.2.down.1 first.name.state (fun p => p)
                (half_margin_below ltRight) (fun p => (t2.2.down.2 p).2.1) (fun p => (hRe1 p).ge))))
          | none => none
      else
        match bisectSeparatePoint q 60 d2 with
        | some (.inl ⟨b2, ⟨ltLeft⟩⟩) =>
          let margin := (b2.interval.lower - q) / 2
          have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltLeft) (by decide)
          let t2 := b2.tailStage eq2 margin marginPos
          some (orderOfStrict left right firstReal secondReal
            (.inl (strictOfStageBounds first.name.state (fun p => p) t2.1 t2.2.down.1
              (half_margin_above ltLeft) (fun p => (hRe1 p).le) (fun p => (t2.2.down.2 p).1))))
        | some (.inr ⟨b2, ⟨ltRight⟩⟩) =>
          let margin := (q - b2.interval.upper) / 2
          have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltRight) (by decide)
          let t2 := b2.tailStage eq2 margin marginPos
          some (orderOfStrict left right firstReal secondReal
            (.inr (strictOfStageBounds t2.1 t2.2.down.1 first.name.state (fun p => p)
              (half_margin_below ltRight) (fun p => (t2.2.down.2 p).2.1) (fun p => (hRe1 p).ge))))
        | none => none
  | some ⟨v1, ⟨eq1⟩, d1⟩, none =>
    match extractExactReal right with
    | none => none
    | some ⟨q, ⟨hRe2, _⟩, eqOpt2⟩ =>
      let b0 := v1.track.initial.box
      if isRoot : d1.realPoly.eval q = 0 then
        if inBox : b0.xLower ≤ q ∧ q ≤ b0.xUpper then
          match eqOpt2 with
          | some eq2 =>
            let eq : NamedEquivalent first.name second.name :=
              (d1.equalOfExactRoot q isRoot inBox).trans eq2.symm
            some ⟨.equal eq, .inl eq⟩
          | none => none
        else
          match bisectSeparatePoint q 60 d1 with
          | some (.inl ⟨b1, ⟨ltLeft⟩⟩) =>
            let margin := (b1.interval.lower - q) / 2
            have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltLeft) (by decide)
            let t1 := b1.tailStage eq1 margin marginPos
            some (orderOfStrict left right firstReal secondReal
              (.inr (strictOfStageBounds second.name.state (fun p => p) t1.1 t1.2.down.1
                (half_margin_above ltLeft) (fun p => (hRe2 p).le) (fun p => (t1.2.down.2 p).1))))
          | some (.inr ⟨b1, ⟨ltRight⟩⟩) =>
            let margin := (q - b1.interval.upper) / 2
            have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltRight) (by decide)
            let t1 := b1.tailStage eq1 margin marginPos
            some (orderOfStrict left right firstReal secondReal
              (.inl (strictOfStageBounds t1.1 t1.2.down.1 second.name.state (fun p => p)
                (half_margin_below ltRight) (fun p => (t1.2.down.2 p).2.1) (fun p => (hRe2 p).ge))))
          | none => none
      else
        match bisectSeparatePoint q 60 d1 with
        | some (.inl ⟨b1, ⟨ltLeft⟩⟩) =>
          let margin := (b1.interval.lower - q) / 2
          have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltLeft) (by decide)
          let t1 := b1.tailStage eq1 margin marginPos
          some (orderOfStrict left right firstReal secondReal
            (.inr (strictOfStageBounds second.name.state (fun p => p) t1.1 t1.2.down.1
              (half_margin_above ltLeft) (fun p => (hRe2 p).le) (fun p => (t1.2.down.2 p).1))))
        | some (.inr ⟨b1, ⟨ltRight⟩⟩) =>
          let margin := (q - b1.interval.upper) / 2
          have marginPos : 0 < margin := Fraction.Order.Field.div_pos_direct (sub_pos_direct ltRight) (by decide)
          let t1 := b1.tailStage eq1 margin marginPos
          some (orderOfStrict left right firstReal secondReal
            (.inl (strictOfStageBounds t1.1 t1.2.down.1 second.name.state (fun p => p)
              (half_margin_below ltRight) (fun p => (t1.2.down.2 p).2.1) (fun p => (hRe2 p).ge))))
        | none => none
  | none, none => none

/-- Check whether an algebraic provenance tree contains any polynomial-root leaf. -/
private def hasRootOrigin : {channel : CoherentNamed} → Origin channel → Bool
  | _, .rational _ => false
  | _, .root _ => true
  | _, .recondition _ _ _ => true
  | _, .arithmetic _ left right => hasRootOrigin left || hasRootOrigin right
  | _, .powZero _ => false
  | _, .neg sub => hasRootOrigin sub
  | _, .conj sub => hasRootOrigin sub
  | _, .reciprocal sub _ => hasRootOrigin sub
  | _, .transport sub _ => hasRootOrigin sub

/-- Product of a rational with a bounded interval stays between the endpoint products. -/
private theorem mul_right_interval {z a b y : Rational} (hLo : a ≤ y) (hHi : y ≤ b) :
    min (z * a) (z * b) ≤ z * y ∧ z * y ≤ max (z * a) (z * b) := by
  if zNn : 0 ≤ z then
    exact ⟨(Basic.min_le_left _ _).trans (mul_le_mul_of_nonneg_left_direct hLo zNn),
      (mul_le_mul_of_nonneg_left_direct hHi zNn).trans (Basic.le_max_right _ _)⟩
  else
    have negPos : 0 < -z := by
      have h := sub_pos_direct (lt_of_not_ge_direct zNn)
      have e : (0 : Rational) - z = -z := by ring1
      rwa [e] at h
    have p1 := neg_le_neg_direct (mul_le_mul_of_nonneg_left_direct hHi negPos.le)
    have p2 := neg_le_neg_direct (mul_le_mul_of_nonneg_left_direct hLo negPos.le)
    have e1 : -(-z * b) = z * b := by ring1
    have e2 : -(-z * y) = z * y := by ring1
    have e3 : -(-z * a) = z * a := by ring1
    rw [e1, e2] at p1
    rw [e2, e3] at p2
    exact ⟨(Basic.min_le_right _ _).trans p1, p2.trans (Basic.le_max_left _ _)⟩

/-- Product of two bounded rationals stays between the four corner products. -/
private theorem mul_interval_bounds {a1 b1 a2 b2 x y : Rational}
    (hx1 : a1 ≤ x) (hx2 : x ≤ b1) (hy1 : a2 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * a2) (a1 * b2)) (min (b1 * a2) (b1 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * a2) (a1 * b2)) (max (b1 * a2) (b1 * b2)) := by
  have hyComm : min (y * a1) (y * b1) ≤ y * x ∧ y * x ≤ max (y * a1) (y * b1) :=
    mul_right_interval hx1 hx2
  have eqYX : y * x = x * y := by ring1
  have eqA : y * a1 = a1 * y := by ring1
  have eqB : y * b1 = b1 * y := by ring1
  rw [eqYX, eqA, eqB] at hyComm
  have hA := mul_right_interval (z := a1) hy1 hy2
  have hB := mul_right_interval (z := b1) hy1 hy2
  constructor
  · have m1 : min (min (a1 * a2) (a1 * b2)) (min (b1 * a2) (b1 * b2)) ≤ a1 * y :=
      (Basic.min_le_left _ _).trans hA.1
    have m2 : min (min (a1 * a2) (a1 * b2)) (min (b1 * a2) (b1 * b2)) ≤ b1 * y :=
      (Basic.min_le_right _ _).trans hB.1
    exact (Basic.le_min m1 m2).trans hyComm.1
  · have m1 : a1 * y ≤ max (max (a1 * a2) (a1 * b2)) (max (b1 * a2) (b1 * b2)) :=
      hA.2.trans (Basic.le_max_left _ _)
    have m2 : b1 * y ≤ max (max (a1 * a2) (a1 * b2)) (max (b1 * a2) (b1 * b2)) :=
      hB.2.trans (Basic.le_max_right _ _)
    exact hyComm.2.trans (Basic.max_le m1 m2)

/-- Product of two symmetric-bounded rationals stays within the product of their bounds. -/
private theorem mul_sym_bounds {m n x y : Rational} (mNn : 0 ≤ m) (nNn : 0 ≤ n)
    (hx1 : -m ≤ x) (hx2 : x ≤ m) (hy1 : -n ≤ y) (hy2 : y ≤ n) :
    -(m * n) ≤ x * y ∧ x * y ≤ m * n := by
  have h := mul_interval_bounds hx1 hx2 hy1 hy2
  have mnNn : 0 ≤ m * n := mul_nonneg_direct mNn nNn
  have negLe : -(m * n) ≤ m * n := by
    have hNeg := neg_le_neg_direct mnNn
    have eq0 : -(0 : Rational) = 0 := by decide
    rw [eq0] at hNeg
    exact hNeg.trans mnNn
  have e1 : -m * -n = m * n := by ring1
  have e2 : -m * n = -(m * n) := by ring1
  have e3 : m * -n = -(m * n) := by ring1
  rw [e1, e2, e3] at h
  have loEq : -(m * n) ≤ min (min (m * n) (-(m * n))) (min (-(m * n)) (m * n)) :=
    Basic.le_min (Basic.le_min negLe (le_refl _)) (Basic.le_min (le_refl _) negLe)
  have hiEq : max (max (m * n) (-(m * n))) (max (-(m * n)) (m * n)) ≤ m * n :=
    Basic.max_le (Basic.max_le (le_refl _) negLe) (Basic.max_le negLe (le_refl _))
  exact ⟨loEq.trans h.1, h.2.trans hiEq⟩

/-- Stage-backed box enclosure for an arithmetic provenance tree with zero `stateAt` evaluations. -/
structure BoxState (channel : CoherentNamed) where
  /-- The retained process state backing this box enclosure. -/
  state : channel.name.process.State
  /-- Lower bound on the real part of every possible value at `state`. -/
  reLo : Rational
  /-- Upper bound on the real part of every possible value at `state`. -/
  reHi : Rational
  /-- Nonnegative symmetric bound on the imaginary part of every possible value at `state`. -/
  imBound : Rational
  /-- The imaginary bound is nonnegative. -/
  imBound_nonneg : 0 ≤ imBound
  /-- Every value possible at `state` remains possible at the initial channel state. -/
  persists : ∀ {v : Data.Gaussian.Basic.Canonical},
    channel.name.process.Possible state v → channel.name.process.Possible channel.name.state v
  /-- Every value possible at `state` lies in `[reLo, reHi] × [-imBound, imBound]`. -/
  bounds : ∀ {v : Data.Gaussian.Basic.Canonical},
    channel.name.process.Possible state v →
      reLo ≤ v.re ∧ v.re ≤ reHi ∧ -imBound ≤ v.im ∧ v.im ≤ imBound

/-- Exact zero-radius stage-backed box enclosure for a real exact Gaussian scalar. -/
def BoxState.exactReal (c : Data.Gaussian.Basic.Canonical) (imZero : c.im = 0) :
    BoxState (CoherentNamed.Coherence.exact c) :=
  ⟨(CoherentNamed.Coherence.exact c).name.state, c.re, c.re, 0, le_refl 0, fun p => p, by
    intro v possible
    have inBall := (CoherentNamed.Coherence.exact c).name.process.possible_inside possible
    have nSq : normSq (v - c) ≤ 0 := inBall
    have reSq : (v.re - c.re) ^ 2 ≤ 0 :=
      (Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq v c).trans nSq
    have imSq : (v.im - c.im) ^ 2 ≤ 0 := by
      have h := add_le_add_direct (sq_nonneg_direct (v.re - c.re)) (le_refl ((v.im - c.im) ^ 2))
      have eqL : 0 + (v.im - c.im) ^ 2 = (v.im - c.im) ^ 2 := by ring1
      rw [eqL] at h
      exact h.trans nSq
    have zeroOfSq : ∀ t : Rational, t ^ 2 ≤ 0 → t = 0 := fun t ht => by
      if h0 : t = 0 then exact h0
      else
        have posSq : 0 < t ^ 2 := by
          rcases lt_or_gt_of_ne h0 with hLt | hGt
          · have hNeg : 0 < -t := by
              have h := sub_pos_direct hLt
              have e : (0 : Rational) - t = -t := by ring1
              rwa [e] at h
            have sq := pow_pos_direct hNeg 2
            have e : (-t) ^ 2 = t ^ 2 := by ring1
            rwa [e] at sq
          · exact pow_pos_direct hGt 2
        exact False.elim ((not_lt_of_ge ht) posSq)
    have vReEq : v.re = c.re := by
      have h0 := zeroOfSq (v.re - c.re) reSq
      calc v.re = (v.re - c.re) + c.re := by ring1
        _ = 0 + c.re := by rw [h0]
        _ = c.re := by ring1
    have vImEq : v.im = 0 := by
      have h0 := zeroOfSq (v.im - c.im) imSq
      rw [imZero] at h0
      calc v.im = (v.im - 0) + 0 := by ring1
        _ = 0 + 0 := by rw [h0]
        _ = 0 := by ring1
    rw [vReEq, vImEq]
    exact ⟨le_rfl, le_rfl, by decide, le_rfl⟩⟩

/-- Add two stage-backed rectangular box enclosures on coherent sum channels. -/
def BoxState.add {first second : CoherentNamed} (left : BoxState first) (right : BoxState second) :
    BoxState (first.add second) :=
  let ⟨s1, lo1, hi1, im1, im1Nn, pers1, b1⟩ := left
  let ⟨s2, lo2, hi2, im2, im2Nn, pers2, b2⟩ := right
  have imSumNn : 0 ≤ im1 + im2 := by
    have h := add_le_add_direct im1Nn im2Nn
    have eq0 : (0 : Rational) + 0 = 0 := by ring1
    rwa [eq0] at h
  ⟨(s1, s2), lo1 + lo2, hi1 + hi2, im1 + im2, imSumNn, by
    intro v poss
    obtain ⟨u, w, uPoss, wPoss, rfl⟩ := poss
    exact ⟨u, w, pers1 uPoss, pers2 wPoss, rfl⟩, by
    intro v poss
    obtain ⟨u, w, uPoss, wPoss, rfl⟩ := poss
    have bu := b1 uPoss
    have bw := b2 wPoss
    have hImLo := add_le_add_direct bu.2.2.1 bw.2.2.1
    have eqNeg : -im1 + -im2 = -(im1 + im2) := by ring1
    rw [eqNeg] at hImLo
    exact ⟨add_le_add_direct bu.1 bw.1, add_le_add_direct bu.2.1 bw.2.1,
      hImLo, add_le_add_direct bu.2.2.2 bw.2.2.2⟩⟩

/-- Multiply two stage-backed rectangular box enclosures on coherent product channels. -/
def BoxState.mul {first second : CoherentNamed} (left : BoxState first) (right : BoxState second) :
    BoxState (first.mul second) :=
  let ⟨s1, lo1, hi1, im1, im1Nn, pers1, b1⟩ := left
  let ⟨s2, lo2, hi2, im2, im2Nn, pers2, b2⟩ := right
  let pMin := min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2))
  let pMax := max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2))
  let imProd := im1 * im2
  let lMax := max (max (-lo1) hi1) 0
  let rMax := max (max (-lo2) hi2) 0
  let imOut := lMax * im2 + im1 * rMax
  have lMaxNn : 0 ≤ lMax := Basic.le_max_right _ _
  have rMaxNn : 0 ≤ rMax := Basic.le_max_right _ _
  have imOutNn : 0 ≤ imOut := by
    have h := add_le_add_direct (mul_nonneg_direct lMaxNn im2Nn) (mul_nonneg_direct im1Nn rMaxNn)
    have eq0 : (0 : Rational) + 0 = 0 := by ring1
    rwa [eq0] at h
  ⟨(s1, s2), pMin - imProd, pMax + imProd, imOut, imOutNn, by
    intro v poss
    obtain ⟨u, w, uPoss, wPoss, rfl⟩ := poss
    exact ⟨u, w, pers1 uPoss, pers2 wPoss, rfl⟩, by
    intro v poss
    obtain ⟨u, w, uPoss, wPoss, rfl⟩ := poss
    have bu := b1 uPoss
    have bw := b2 wPoss
    have hRe := mul_interval_bounds bu.1 bu.2.1 bw.1 bw.2.1
    have hIm := mul_sym_bounds im1Nn im2Nn bu.2.2.1 bu.2.2.2 bw.2.2.1 bw.2.2.2
    have uReSym : -lMax ≤ u.re ∧ u.re ≤ lMax := by
      have negLo : -lMax ≤ lo1 := by
        have h := neg_le_neg_direct ((Basic.le_max_left (-lo1) hi1).trans (Basic.le_max_left _ 0))
        have e : -(-lo1) = lo1 := by ring1
        rwa [e] at h
      exact ⟨negLo.trans bu.1, bu.2.1.trans ((Basic.le_max_right (-lo1) hi1).trans (Basic.le_max_left _ 0))⟩
    have wReSym : -rMax ≤ w.re ∧ w.re ≤ rMax := by
      have negLo : -rMax ≤ lo2 := by
        have h := neg_le_neg_direct ((Basic.le_max_left (-lo2) hi2).trans (Basic.le_max_left _ 0))
        have e : -(-lo2) = lo2 := by ring1
        rwa [e] at h
      exact ⟨negLo.trans bw.1, bw.2.1.trans ((Basic.le_max_right (-lo2) hi2).trans (Basic.le_max_left _ 0))⟩
    have hCross1 := mul_sym_bounds lMaxNn im2Nn uReSym.1 uReSym.2 bw.2.2.1 bw.2.2.2
    have hCross2 := mul_sym_bounds im1Nn rMaxNn bu.2.2.1 bu.2.2.2 wReSym.1 wReSym.2
    change pMin - imProd ≤ u.re * w.re - u.im * w.im ∧
      u.re * w.re - u.im * w.im ≤ pMax + imProd ∧
      -imOut ≤ u.re * w.im + u.im * w.re ∧
      u.re * w.im + u.im * w.re ≤ imOut
    have reLoB := sub_le_sub_direct hRe.1 hIm.2
    have reHiB : u.re * w.re - u.im * w.im ≤ pMax + imProd := by
      have s := sub_le_sub_direct hRe.2 hIm.1
      have eqR : pMax - -(im1 * im2) = pMax + imProd := by ring1
      rwa [eqR] at s
    have imLoB := add_le_add_direct hCross1.1 hCross2.1
    have eqImNeg : -(lMax * im2) + -(im1 * rMax) = -imOut := by
      dsimp only [imOut]; ring1
    rw [eqImNeg] at imLoB
    exact ⟨reLoB, reHiB, imLoB, add_le_add_direct hCross1.2 hCross2.2⟩⟩

/-- Build a strict real-order certificate directly from two separated stage-backed boxes. -/
def BoxState.strict {first second : CoherentNamed} (left : BoxState first) (right : BoxState second)
    (separated : left.reHi < right.reLo) : RealOrder.Strict first second :=
  strictOfStageBounds left.state left.persists right.state right.persists separated
    (fun p => (left.bounds p).2.1) (fun p => (right.bounds p).1)

/-- Evaluate a stage-backed rectangular box enclosure over an algebraic provenance tree without `stateAt`. -/
def BoxState.ofOrigin (steps : Nat) (margin : Rational) (marginPos : 0 < margin) :
    {channel : CoherentNamed} → (origin : Origin channel) → Option (BoxState channel)
  | channel, .rational _ =>
    let b := channel.name.process.ball channel.name.state
    if rZero : b.radiusSq = 0 then
      if imZero : b.center.im = 0 then
        some ⟨channel.name.state, b.center.re, b.center.re, 0, le_refl 0, fun p => p, by
          intro v possible
          have inBall := channel.name.process.possible_inside possible
          have nSq : normSq (v - b.center) ≤ 0 := rZero ▸ inBall
          have reSq : (v.re - b.center.re) ^ 2 ≤ 0 :=
            (Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq v b.center).trans nSq
          have imSq : (v.im - b.center.im) ^ 2 ≤ 0 := by
            have h := add_le_add_direct (sq_nonneg_direct (v.re - b.center.re))
              (le_refl ((v.im - b.center.im) ^ 2))
            have eqL : 0 + (v.im - b.center.im) ^ 2 = (v.im - b.center.im) ^ 2 := by ring1
            rw [eqL] at h
            exact h.trans nSq
          have zeroOfSq : ∀ t : Rational, t ^ 2 ≤ 0 → t = 0 := fun t ht => by
            if h0 : t = 0 then exact h0
            else
              have posSq : 0 < t ^ 2 := by
                rcases lt_or_gt_of_ne h0 with hLt | hGt
                · have hNeg : 0 < -t := by
                    have h := sub_pos_direct hLt
                    have e : (0 : Rational) - t = -t := by ring1
                    rwa [e] at h
                  have sq := pow_pos_direct hNeg 2
                  have e : (-t) ^ 2 = t ^ 2 := by ring1
                  rwa [e] at sq
                · exact pow_pos_direct hGt 2
              exact False.elim ((not_lt_of_ge ht) posSq)
          have vReEq : v.re = b.center.re := by
            have h0 := zeroOfSq (v.re - b.center.re) reSq
            calc v.re = (v.re - b.center.re) + b.center.re := by ring1
              _ = 0 + b.center.re := by rw [h0]
              _ = b.center.re := by ring1
          have vImEq : v.im = 0 := by
            have h0 := zeroOfSq (v.im - b.center.im) imSq
            rw [imZero] at h0
            calc v.im = (v.im - 0) + 0 := by ring1
              _ = 0 + 0 := by rw [h0]
              _ = 0 := by ring1
          rw [vReEq, vImEq]
          exact ⟨le_rfl, le_rfl, by decide, le_rfl⟩⟩
      else none
    else none
  | _, .root sidecar =>
    match sidecar.view? with
    | none => none
    | some view =>
      match view.channelEq? with
      | none => none
      | some ⟨eq⟩ =>
        match RealBracket.RealRootData.ofView? view with
        | none => none
        | some data =>
          let refined := data.iterateBisect steps
          let t := refined.tailStage eq margin marginPos
          some ⟨t.1, refined.interval.lower - margin, refined.interval.upper + margin, margin,
            marginPos.le, t.2.down.1, t.2.down.2⟩
  | _, .powZero _ => some (BoxState.exactReal 1 rfl)
  | _, .neg sub =>
    match BoxState.ofOrigin steps margin marginPos sub with
    | none => none
    | some ⟨s, lo, hi, imB, imNn, pers, bounds⟩ =>
      some ⟨s, -hi, -lo, imB, imNn, by
        intro v poss
        obtain ⟨u, uPoss, rfl⟩ := poss
        exact ⟨u, pers uPoss, rfl⟩, by
        intro v poss
        obtain ⟨u, uPoss, rfl⟩ := poss
        have bu := bounds uPoss
        have hIm1 := neg_le_neg_direct bu.2.2.2
        have hIm2 := neg_le_neg_direct bu.2.2.1
        have eqNeg : -(-imB) = imB := by ring1
        rw [eqNeg] at hIm2
        exact ⟨neg_le_neg_direct bu.2.1, neg_le_neg_direct bu.1, hIm1, hIm2⟩⟩
  | _, .conj sub =>
    match BoxState.ofOrigin steps margin marginPos sub with
    | none => none
    | some ⟨s, lo, hi, imB, imNn, pers, bounds⟩ =>
      some ⟨s, lo, hi, imB, imNn, by
        intro v poss
        obtain ⟨u, uPoss, rfl⟩ := poss
        exact ⟨u, pers uPoss, rfl⟩, by
        intro v poss
        obtain ⟨u, uPoss, rfl⟩ := poss
        have bu := bounds uPoss
        have hIm1 := neg_le_neg_direct bu.2.2.2
        have hIm2 := neg_le_neg_direct bu.2.2.1
        have eqNeg : -(-imB) = imB := by ring1
        rw [eqNeg] at hIm2
        exact ⟨bu.1, bu.2.1, hIm1, hIm2⟩⟩
  | _, .arithmetic op lOrig rOrig =>
    match BoxState.ofOrigin steps margin marginPos lOrig, BoxState.ofOrigin steps margin marginPos rOrig with
    | some bLeft, some bRight =>
      match op with
      | .add => some (BoxState.add bLeft bRight)
      | .mul => some (BoxState.mul bLeft bRight)
    | _, _ => none
  | _, _ => none

/-- Unwrap any `.transport` wrappers on an `Origin` while retaining the composed operational equivalence. -/
private def unwrapOrigin {ch : CoherentNamed} :
    Origin ch → Σ base : CoherentNamed, Origin base × NamedEquivalent ch.name base.name
  | .transport sub eq =>
    let ⟨base, orig, rest⟩ := unwrapOrigin sub
    ⟨base, orig, eq.trans rest⟩
  | orig => ⟨ch, orig, NamedEquivalent.refl ch.name⟩

/-- Transport a strict real order back across unwrapped `.transport` equivalences. -/
private def transportStrict {a a0 b b0 : CoherentNamed}
    (eqA : NamedEquivalent a.name a0.name) (eqB : NamedEquivalent b.name b0.name)
    (strict : RealOrder.Strict a0 b0) : RealOrder.Strict a b :=
  let s1 := (strict.replaceFirst eqA.symm).2.val
  (s1.replaceSecond eqB.symm).2.val

/-- Try separating two algebraic sidecars via interval arithmetic over pure-rational bisected roots. -/
private def tryIntervalArithmeticOrder {first second : CoherentNamed}
    (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    Option (OrderResult left right firstReal secondReal) :=
  let ⟨_, orig1, eq1⟩ := unwrapOrigin left.origin
  let ⟨_, orig2, eq2⟩ := unwrapOrigin right.origin
  let tryLevel (steps : Nat) (margin : Rational) (marginPos : 0 < margin) :
      Option (OrderResult left right firstReal secondReal) :=
    match BoxState.ofOrigin steps margin marginPos orig1,
        BoxState.ofOrigin steps margin marginPos orig2 with
    | some b1, some b2 =>
      if lt12 : b1.reHi < b2.reLo then
        some (orderOfStrict left right firstReal secondReal
          (.inl (transportStrict eq1 eq2 (BoxState.strict b1 b2 lt12))))
      else if lt21 : b2.reHi < b1.reLo then
        some (orderOfStrict left right firstReal secondReal
          (.inr (transportStrict eq2 eq1 (BoxState.strict b2 b1 lt21))))
      else none
    | _, _ => none
  have halfPos : (0 : Rational) < 1 / 2 := by decide
  match tryLevel 8 ((1 / 2 : Rational) ^ 10) (pow_pos_direct halfPos 10) with
  | some res => some res
  | none =>
    match tryLevel 18 ((1 / 2 : Rational) ^ 20) (pow_pos_direct halfPos 20) with
    | some res => some res
    | none => tryLevel 32 ((1 / 2 : Rational) ^ 32) (pow_pos_direct halfPos 32)

/-- Compare two real algebraic inputs and retain their actual comparison and strict ordering.

Fast stage-zero box separation, pure rational sign-bracket bisection, interval
arithmetic over bisected roots, finite geometric ball separation, and direct
scalar-to-root point comparisons resolve separated or exact-scalar cases
without Sylvester elimination; all remaining cases run the complete original
`compareReal` classifier.
-/
def compareOrder {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) : OrderResult left right firstReal secondReal :=
  match tryInitialBoxOrder left right firstReal secondReal with
  | some result => result
  | none =>
    match tryRealBracketOrder left right firstReal secondReal with
    | some result => result
    | none =>
      match tryIntervalArithmeticOrder left right firstReal secondReal with
      | some result => result
      | none =>
        let s1 := Refinement.State.initial first
        let s2 := Refinement.State.initial second
        let fuel := if hasRootOrigin left.origin || hasRootOrigin right.origin then 1 else 7
        match tryGeometricOrder left right firstReal secondReal fuel s1 s2 with
        | some result => result
        | none =>
          match tryScalarRootOrder left right firstReal secondReal with
          | some result => result
          | none =>
            let actual := compareReal left right firstReal secondReal
            ⟨actual.1.comparison, readOrder firstReal secondReal actual⟩

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar

end
