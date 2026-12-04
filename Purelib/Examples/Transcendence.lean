module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.E
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Reanchor
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Pi.Integral
public import Purelib.Approximation.Gaussian.Pi.Polygon
public import Purelib.Approximation.Gaussian.SquareRoot.Two
public import Purelib.Approximation.Gaussian.Trigonometric.Name
public import Purelib.NumberTheory.Transcendence
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.SquareRoot.Two
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.NumberTheory.Transcendence.TranscendenceE
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Evaluation
import Purelib.Polynomial.Ascending.Integer.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Worked examples of constructive transcendence and productive reciprocals

Demonstrates certified `Division.Prepared` witnesses and productive reciprocal
channels for `e - 2`, `e² - 7`, `π - 22/7`, `π² - 10`, `e^{√2} - 4`,
`2 cos(1) - 1`, `10 sin²(1) - 7`, and `log(2) - 1` directly on the repository's
executable CCL channels.
-/

namespace Purelib.Examples.Transcendence

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Pi
open Purelib.Approximation.Gaussian.Sequence.Equivalence
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.SquareRoot.Two
  (bracket lower_le_upper lower_spec upper_bounds upper_spec width_eq width_sq)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Transcendence.ElementaryCorollaries
open Purelib.NumberTheory.Transcendence.IrrationalityE
open Purelib.NumberTheory.Transcendence.IrrationalityPi
open Purelib.NumberTheory.Transcendence.LindemannPi
open Purelib.NumberTheory.Transcendence.LindemannWeierstrass
open Purelib.NumberTheory.Transcendence.TranscendenceE
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Integer.Basic (eval eval_cons)

/-! ## Exact linear and quadratic algebraic root certificates -/

private theorem eval_linear_exact_zero (c : Int) (n : Nat) :
    (Evaluation.evaluate (toDenseGaussian [-c, 1]) (GeometricApproximation.exact (c : Canonical))).sample n =
      (Name.Sampling.approximation (Named.exact 0)).sample n := by
  have hright : (Name.Sampling.approximation (Named.exact 0)).sample n = 0 :=
    Process.Sampling.witnessAt_possible_start (Named.exact 0).process (Named.exact 0).state n
  rw [hright]
  change (toDenseGaussian [-c, 1]).eval (c : Canonical) = 0
  rw [eval_toDenseGaussian, eval_cons, eval_cons]
  change ((-c : Int) : Canonical) + (c : Canonical) * (((1 : Int) : Canonical) + (c : Canonical) * 0) = 0
  have hneg : ((-c : Int) : Canonical) = -(c : Canonical) :=
    Purelib.Algebra.Ring.IntCast.neg c
  rw [hneg]
  change -(c : Canonical) + (c : Canonical) * (1 + (c : Canonical) * 0) = 0
  ring0

/-- Exact integer `c` is operationally annihilated by `X - c`. -/
public def exactInt_annihilated (c : Int) :
    NamedEquivalent
      (Horner.polynomialEval (toDenseGaussian [-c, 1])
        (CoherentNamed.Coherence.exact (c : Canonical))).name
      (Named.exact 0) :=
  let gC := GeometricApproximation.exact (c : Canonical)
  let hAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian [-c, 1])
    (CoherentNamed.Coherence.exact (c : Canonical)) gC
    (CoherentEvaluation.exact_agrees (c : Canonical))
  let hApp : Equivalent (Evaluation.evaluate (toDenseGaussian [-c, 1]) gC).toApproximation
      (Name.Sampling.approximation (Named.exact 0)) :=
    approximationEquivalentOfSamplesEq _ _ (eval_linear_exact_zero c)
  hAg.trans ((Equivalent.toNamed_sampling _).trans hApp)

private def sqrtTwoGeom : GeometricApproximation where
  sample := SquareRoot.Two.sample
  errorScale := 1
  errorScale_nonneg := by decide +kernel
  later_close := SquareRoot.Two.later_close
  centerBound := 9
  centerBound_nonneg := by decide +kernel
  sample_bounded := SquareRoot.Two.sample_bounded

private theorem sqrtTwo_eval_sq_sub_two_bound (n : Nat) :
    normSq ((Evaluation.evaluate (toDenseGaussian [-2, 0, 1]) sqrtTwoGeom).sample n) ≤
      quarterRadius 36 n := by
  let b := bracket n
  let u : Rational := b.upper
  let l : Rational := b.lower
  have huSpec := upper_spec n
  have hlSpec := lower_spec n
  have huBnd := upper_bounds n
  have hwidth : u - l = 1 / (2 ^ n : Nat) := width_eq n
  have hleLU : l ≤ u := lower_le_upper n n
  have hev : (Evaluation.evaluate (toDenseGaussian [-2, 0, 1]) sqrtTwoGeom).sample n =
      realPoint (u ^ 2 - 2) := by
    change (toDenseGaussian [-2, 0, 1]).eval (realPoint u) = realPoint (u ^ 2 - 2)
    rw [eval_toDenseGaussian, eval_cons, eval_cons, eval_cons]
    change ((-2 : Int) : Canonical) +
        realPoint u * (((0 : Int) : Canonical) +
          realPoint u * (((1 : Int) : Canonical) + realPoint u * 0)) =
      realPoint (u ^ 2 - 2)
    apply Basic.Canonical.ext
    · change (-2 : Rational) + (u * (0 + (u * (1 + (u * 0 - 0 * 0)) - 0 * _)) - 0 * _) =
        u ^ 2 - 2
      ring0
    · change (0 : Rational) + (u * (0 + (u * (0 + (u * 0 + 0 * 0)) + 0 * _)) + 0 * _) = 0
      ring0
  rw [hev, RationalEmbedding.normSq_realPoint]
  have hdiffPos : 0 ≤ u ^ 2 - 2 := by
    have h := Arithmetic.add_le_add_right_direct huSpec.2.le (-2)
    have hL : (2 : Rational) + -2 = 0 := by ring0
    have hR : u ^ 2 + -2 = u ^ 2 - 2 := by ring0
    rw [hL, hR] at h; exact h
  have hdiffLe : u ^ 2 - 2 ≤ u ^ 2 - l ^ 2 := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (u ^ 2))
      (Arithmetic.neg_le_neg_direct hlSpec.2)
    have hL : u ^ 2 + -2 = u ^ 2 - 2 := by ring0
    have hR : u ^ 2 + -(l ^ 2) = u ^ 2 - l ^ 2 := by ring0
    rw [hL, hR] at h; exact h
  have hfac : u ^ 2 - l ^ 2 = (u - l) * (u + l) := by ring0
  have hsumLe6 : u + l ≤ 6 := by
    have h1 := Arithmetic.add_le_add_direct huBnd.2 (hleLU.trans huBnd.2)
    have h6 : (3 : Rational) + 3 = 6 := by decide +kernel
    rw [h6] at h1; exact h1
  have hdiffNonneg : 0 ≤ u - l := by
    have h := Arithmetic.add_le_add_right_direct hleLU (-l)
    have hL : l + -l = 0 := by ring0
    have hR : u + -l = u - l := by ring0
    rw [hL, hR] at h; exact h
  have hsumNonneg : 0 ≤ u + l := by
    have h := Arithmetic.add_le_add_direct huSpec.1.le hlSpec.1
    have h0 : (0 : Rational) + 0 = 0 := by ring0
    rw [h0] at h; exact h
  have hprodLe : u ^ 2 - 2 ≤ (1 / (2 ^ n : Nat)) * 6 := by
    rw [hfac, hwidth] at hdiffLe
    have h1 := Arithmetic.mul_le_mul_direct (Basic.le_refl ((1 : Rational) / (2 ^ n : Nat)))
      hsumLe6 hsumNonneg (hwidth ▸ hdiffNonneg)
    exact hdiffLe.trans h1
  have hsqLe := Arithmetic.pow_le_pow_direct hdiffPos hprodLe 2
  have hwidthSq : ((1 : Rational) / (2 ^ n : Nat)) ^ 2 =
      quarterRadius 1 n := width_sq n
  have h36 : ((1 : Rational) / (2 ^ n : Nat) * 6) ^ 2 =
      36 * ((1 : Rational) / (2 ^ n : Nat)) ^ 2 :=
    (show ∀ a : Rational, (a * 6) ^ 2 = 36 * a ^ 2 from fun _ => by ring0) _
  rw [h36, hwidthSq] at hsqLe
  have hqScale : (36 : Rational) * quarterRadius 1 n =
      quarterRadius 36 n := by
    unfold quarterRadius
    exact (show ∀ a : Rational, 36 * (1 / a) = 36 / a from fun a => by
      rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
        Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]; ring0) _
  rw [hqScale] at hsqLe
  exact hsqLe

/-- `SquareRoot.Two.named` is operationally annihilated by `X² - 2`. -/
public def sqrtTwo_annihilated :
    NamedEquivalent
      (Horner.polynomialEval (toDenseGaussian [-2, 0, 1]) SquareRoot.Two.named).name
      (Named.exact 0) :=
  let hSqrtAg : NamedEquivalent SquareRoot.Two.named.name sqrtTwoGeom.toApproximation.toNamed :=
    approximationEquivalent_toNamed
      (approximationEquivalentOfSamplesEq SquareRoot.Two.approximation
        sqrtTwoGeom.toApproximation (fun _ => rfl))
  let gEval := Evaluation.evaluate (toDenseGaussian [-2, 0, 1]) sqrtTwoGeom
  let hEvalAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian [-2, 0, 1])
    SquareRoot.Two.named sqrtTwoGeom hSqrtAg
  let hApp : Equivalent gEval.toApproximation (Name.Sampling.approximation (Named.exact 0)) :=
    { compare := fun leftStart rightStart target htarget =>
        let cut := Geometric.Search.firstQuarterBelow 36 0 target
        let idx := leftStart + cut
        { leftIndex := idx
          rightIndex := rightStart
          left_ge := Nat.le_add_right leftStart cut
          right_ge := Nat.le_refl rightStart
          close := fun {m n} hm _ => by
            have hright : (Name.Sampling.approximation (Named.exact 0)).sample n = 0 :=
              Process.Sampling.witnessAt_possible_start (Named.exact 0).process
                (Named.exact 0).state n
            rw [hright]
            have hsub0 : gEval.toApproximation.sample m - 0 = gEval.sample m :=
              (show ∀ a : Canonical, a - 0 = a from fun _ => by ring0) _
            rw [hsub0]
            have h1 := sqrtTwo_eval_sq_sub_two_bound m
            have h2 := quarterRadius_antitone
              (by decide +kernel : (0 : Rational) ≤ 36)
              (Nat.le_trans (Nat.le_add_left cut leftStart) hm)
            have h3 := Geometric.Search.firstQuarterBelow_accurate 36
              (by decide +kernel) 0 target htarget
            exact ⟨(h1.trans h2).trans h3.1,
              fun hlt => h3.2 (hlt.trans (h1.trans h2))⟩ } }
  hEvalAg.trans ((Equivalent.toNamed_sampling _).trans hApp)

/-- Constructive reciprocal channel `1 / channel` derived from a `Division.Prepared` certificate. -/
public def preparedReciprocal {channel : CoherentNamed} (prep : Division.Prepared channel) :
    CoherentNamed :=
  CoherentNamed.div (CoherentNamed.Coherence.exact 1) prep.denominator prep.apart

/-! ## Worked examples for `e` on `E.horner` and `E.factorial` -/

/-- Certified division preparation for `e - 2` on `E.horner`. -/
public def e_horner_sub_two_prepared :
    Division.Prepared (CoherentNamed.sub E.horner (CoherentNamed.Coherence.exact (realPoint 2))) :=
  prepared_e_horner_sub_rational 2

/-- Productive reciprocal channel for `1 / (e - 2)` on `E.horner`. -/
public def inv_e_horner_sub_two : CoherentNamed :=
  preparedReciprocal e_horner_sub_two_prepared

/-- Certified division preparation for `e - 2` on `E.factorial`. -/
public def e_factorial_sub_two_prepared :
    Division.Prepared (CoherentNamed.sub E.factorial (CoherentNamed.Coherence.exact (realPoint 2))) :=
  prepared_e_factorial_sub_rational 2

/-- Certified division preparation for `e² - 7` on `E.horner`. -/
public def e_horner_sq_sub_seven_prepared :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian [-7, 0, 1]) E.horner) :=
  prepared_poly_e_horner [-7, 0, 1] ⟨0, by decide⟩

/-- Productive reciprocal channel for `1 / (e² - 7)` on `E.horner`. -/
public def inv_e_horner_sq_sub_seven : CoherentNamed :=
  preparedReciprocal e_horner_sq_sub_seven_prepared

/-- Certified division preparation for `e² - 7` on `E.factorial`. -/
public def e_factorial_sq_sub_seven_prepared :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian [-7, 0, 1]) E.factorial) :=
  prepared_poly_e_factorial [-7, 0, 1] ⟨0, by decide⟩

/-! ## Worked examples for `π` on `Pi.Integral.named` and `Pi.Polygon.named` -/

/-- Certified division preparation for `π - 22/7` on `Pi.Integral.named`. -/
public def pi_integral_sub_22_7_prepared :
    Division.Prepared (CoherentNamed.sub Integral.named
      (CoherentNamed.Coherence.exact (realPoint ((22 : Rational) / 7)))) :=
  prepared_pi_integral_sub_rational ((22 : Rational) / 7)

/-- Certified division preparation for `π - 22/7` on `Pi.Polygon.named`. -/
public def pi_polygon_sub_22_7_prepared :
    Division.Prepared (CoherentNamed.sub Polygon.named
      (CoherentNamed.Coherence.exact (realPoint ((22 : Rational) / 7)))) :=
  prepared_pi_polygon_sub_rational ((22 : Rational) / 7)

/-- Certified division preparation for `π² - 10` on `Pi.Integral.named`. -/
public def pi_integral_sq_sub_ten_prepared :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian [-10, 0, 1]) Integral.named) :=
  prepared_poly_pi_integral [-10, 0, 1] ⟨0, by decide⟩

/-- Productive reciprocal channel for `1 / (π² - 10)` on `Pi.Integral.named`. -/
public def inv_pi_integral_sq_sub_ten : CoherentNamed :=
  preparedReciprocal pi_integral_sq_sub_ten_prepared

/-- Certified division preparation for `π² - 10` on `Pi.Polygon.named`. -/
public def pi_polygon_sq_sub_ten_prepared :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian [-10, 0, 1]) Polygon.named) :=
  prepared_poly_pi_polygon [-10, 0, 1] ⟨0, by decide⟩

/-! ## Worked examples for `e^{√2}`, `cos(1)`, `sin(1)`, and `log(2)` -/

/-- Certified division preparation for `e^{√2} - 4` on `Progressive.Range.Coherent.exp`. -/
public def exp_sqrtTwo_sub_four_prepared :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-4, 1])
        (Progressive.Range.Coherent.exp SquareRoot.Two.named.name)) :=
  prepared_poly_exp_algebraic [-4, 1] [-2, 0, 1] 2
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    SquareRoot.Two.named sqrtTwo_annihilated

/-- Productive reciprocal channel for `1 / (e^{√2} - 4)`. -/
public def inv_exp_sqrtTwo_sub_four : CoherentNamed :=
  preparedReciprocal exp_sqrtTwo_sub_four_prepared

/-- Certified division preparation for `2 cos(1) - 1` on `Trigonometric.Name.cosine`. -/
public def two_cos_one_sub_one_prepared :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-1, 2])
        (Trigonometric.Name.cosine (CoherentNamed.Coherence.exact 1))) :=
  prepared_poly_cos_algebraic [-1, 2] [-1, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact 1) (exactInt_annihilated 1)

/-- Certified division preparation for `10 sin²(1) - 7` on `Trigonometric.Name.sine`. -/
public def ten_sin_one_sq_sub_seven_prepared :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-7, 0, 10])
        (Trigonometric.Name.sine (CoherentNamed.Coherence.exact 1))) :=
  prepared_poly_sin_algebraic [-7, 0, 10] [-1, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact 1) (exactInt_annihilated 1)

/-- Anchored complex-logarithm chart at `2`, reanchored in one certified step from `1`. -/
public def logTwoBranch : AnchoredChart (CoherentNamed.Coherence.exact (2 : Canonical)) :=
  AnchoredChart.reanchorExact Anchor.Unit.exactOneAnchor (by decide) (2 : Canonical)
    (by decide) (by decide)

/-- Certified division preparation for `log(2) - 1` on `logTwoBranch.output`. -/
public def log_two_sub_one_prepared :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-1, 1]) logTwoBranch.output) :=
  prepared_poly_log_algebraic [-1, 1] [-2, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (2 : Canonical)) (exactInt_annihilated 2) logTwoBranch

end Purelib.Examples.Transcendence
