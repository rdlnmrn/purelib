module

import Purelib.Curves.Hyperelliptic.Family.Nodal
import Purelib.Curves.Hyperelliptic.PicardLefschetz
import Purelib.Curves.Hyperelliptic.Preparation.Nodal
import Purelib.Curves.Legendre.Monodromy
import Purelib.Curves.Legendre.PicardLefschetz
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Gaussian.LinearFactor
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Evaluation
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.Power
import Purelib.Tactic.Ring
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
import Purelib.Topology.Surface.CellularHomology
import Purelib.Topology.Surface.CellularHomology.GenusOne.Action
import Purelib.Topology.Surface.CellularHomology.Transvection

/-! # Stage 2 Picard–Lefschetz regressions (Legendre, transverse ±1 twists, and arbitrary genus) -/

namespace TestPurelib.Curves.Hyperelliptic.PicardLefschetz

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.PicardLefschetz
open Purelib.Curves.Hyperelliptic.Preparation
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.PicardLefschetz
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Factorization
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface.CellularHomology
open Purelib.Topology.Surface.CellularHomology.GenusOne

/-- Legendre site-0 Picard–Lefschetz certifies local radius, winding two, `zeroMatrix`, and nontriviality. -/
example :
    let res := legendrePicardLefschetzTheorem 0
    res.patch.smoothingWinding = 2 ∧
    (0 < res.patch.radiusSq) ∧
    (∀ v, res.action.monodromy v = Action.actMatrix Monodromy.zeroMatrix v) ∧
    (∀ v, res.action.inverseMonodromy (res.action.monodromy v) = v) ∧
    (res.action.monodromy (bCycle (0 : Fin 1)) ≠ bCycle (0 : Fin 1)) := by
  let res := legendrePicardLefschetzTheorem 0
  exact ⟨res.patch.smoothingWinding_eq, res.patch.radiusSq_pos, res.compatibility.agrees_with_matrix,
    res.action.inverse_left, (legendrePicardLefschetz_nontrivial 0).1⟩

/-- Legendre site-1 Picard–Lefschetz certifies local radius, winding two, and `oneMatrix`. -/
example :
    let res := legendrePicardLefschetzTheorem 1
    res.patch.smoothingWinding = 2 ∧
    (0 < res.patch.radiusSq) ∧
    (∀ v, res.action.monodromy v = Action.actMatrix Monodromy.oneMatrix v) ∧
    (∀ v, res.action.inverseMonodromy (res.action.monodromy v) = v) := by
  let res := legendrePicardLefschetzTheorem 1
  exact ⟨res.patch.smoothingWinding_eq, res.patch.radiusSq_pos, res.compatibility.agrees_with_matrix,
    res.action.inverse_left⟩

/-- Positive and negative transverse local twists match signed braid generators and differ on duals. -/
example (site : Fin 2) :
    (∀ v, positiveTransverseTwist site v = Homology.actGenerator ⟨site, .positive⟩ v) ∧
    (∀ v, negativeTransverseTwist site v = Homology.actGenerator ⟨site, .negative⟩ v) ∧
    (let dual := if site = 0 then bCycle (0 : Fin 1) else aCycle (0 : Fin 1)
     positiveTransverseTwist site dual ≠ negativeTransverseTwist site dual) :=
  ⟨positiveTransverseTwist_eq_generator site,
   negativeTransverseTwist_eq_generator site,
   positiveTransverseTwist_ne_negativeTransverseTwist site⟩

/-- Genus-one even-degree (`deg = 4`) transverse simple nodal family `x^2 (x - 1)(x - 2) - t`. -/
private def evenGenusOneBivariate : GaussianBivariate :=
  ⟨[⟨[1]⟩, ⟨[-3]⟩, ⟨[2]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩

/-- Squarefree cofactor `(x - 1)(x - 2) = x^2 - 3x + 2` for `evenGenusOneBivariate`. -/
private def evenGenusOneCofactor : CoefficientPolynomial := ⟨[1, -3, 2]⟩

/-- Certified even-degree (`2g + 2 = 4`) genus-one transverse simple nodal family. -/
private def evenGenusOneFamily : SimpleNodalHyperellipticFamily where
  genus := 1
  coefficients := evenGenusOneBivariate
  criticalParameter := 0
  nodePoint := 0
  degreeShape := Or.inr rfl
  leading_nonzero := by decide +kernel
  node :=
    { degreeShape := .even (by decide +kernel)
      power :=
        { order := 2
          factor := Power.power (Gaussian.LinearFactor.linearFactor 0) 2
          factor_eq := rfl
          quotient := evenGenusOneCofactor
          quotient_nonzero := by decide +kernel
          identity := by decide +kernel
          order_le := by decide +kernel }
      order_eq := rfl
      cofactorSquarefree :=
        Gaussian.Squarefree.Evaluation.ofEvalBezoutUnit evenGenusOneCofactor (by decide +kernel)
          1 (by decide +kernel) ⟨[-4]⟩ ⟨[2, -3]⟩ (by
            intro point
            have hd : Gaussian.GCD.derivative evenGenusOneCofactor = ⟨[2, -3]⟩ := by decide +kernel
            rw [hd]
            have hq : evenGenusOneCofactor.eval point = point ^ 2 - 3 * point + 2 := by
              change (((0 * point + 1) * point + -3) * point + 2) = _; ring1
            have hqd : (⟨[2, -3]⟩ : CoefficientPolynomial).eval point = 2 * point - 3 := by
              change ((0 * point + 2) * point + -3) = _; ring1
            have hu : (⟨[-4]⟩ : CoefficientPolynomial).eval point = -4 := by
              change (0 * point + -4) = _; ring1
            rw [hq, hqd, hu]
            ring1) }
  transverse := by
    rw [Nodal.smoothingDerivative_eq]
    decide +kernel

/-- Genus-two odd-degree (`deg = 5`) transverse simple nodal family `x^2 (x - 1)(x - 2)(x - 3) - t`. -/
private def oddGenusTwoBivariate : GaussianBivariate :=
  ⟨[⟨[1]⟩, ⟨[-6]⟩, ⟨[11]⟩, ⟨[-6]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩

/-- Squarefree cofactor `(x - 1)(x - 2)(x - 3) = x^3 - 6x^2 + 11x - 6` for `oddGenusTwoBivariate`. -/
private def oddGenusTwoCofactor : CoefficientPolynomial := ⟨[1, -6, 11, -6]⟩

/-- Certified odd-degree (`2g + 1 = 5`) genus-two transverse simple nodal family. -/
private def oddGenusTwoFamily : SimpleNodalHyperellipticFamily where
  genus := 2
  coefficients := oddGenusTwoBivariate
  criticalParameter := 0
  nodePoint := 0
  degreeShape := Or.inl rfl
  leading_nonzero := by decide +kernel
  node :=
    { degreeShape := .odd (by decide +kernel)
      power :=
        { order := 2
          factor := Power.power (Gaussian.LinearFactor.linearFactor 0) 2
          factor_eq := rfl
          quotient := oddGenusTwoCofactor
          quotient_nonzero := by decide +kernel
          identity := by decide +kernel
          order_le := by decide +kernel }
      order_eq := rfl
      cofactorSquarefree :=
        Gaussian.Squarefree.Evaluation.ofEvalBezoutUnit oddGenusTwoCofactor (by decide +kernel)
          2 (by decide +kernel) ⟨[-9, 18]⟩ ⟨[3, -12, 10]⟩ (by
            intro point
            have hd : Gaussian.GCD.derivative oddGenusTwoCofactor = ⟨[3, -12, 11]⟩ := by decide +kernel
            rw [hd]
            have hq : oddGenusTwoCofactor.eval point =
                point ^ 3 - 6 * point ^ 2 + 11 * point - 6 := by
              change ((((0 * point + 1) * point + -6) * point + 11) * point + -6) = _; ring1
            have hqd : (⟨[3, -12, 11]⟩ : CoefficientPolynomial).eval point =
                3 * point ^ 2 - 12 * point + 11 := by
              change (((0 * point + 3) * point + -12) * point + 11) = _; ring1
            have hu : (⟨[-9, 18]⟩ : CoefficientPolynomial).eval point = -9 * point + 18 := by
              change ((0 * point + -9) * point + 18) = _; ring1
            have hv : (⟨[3, -12, 10]⟩ : CoefficientPolynomial).eval point =
                3 * point ^ 2 - 12 * point + 10 := by
              change (((0 * point + 3) * point + -12) * point + 10) = _; ring1
            rw [hq, hqd, hu, hv]
            ring1) }
  transverse := by
    rw [Nodal.smoothingDerivative_eq]
    decide +kernel

/-- Even-degree (`2g + 2 = 4`) genus-one simple nodal family satisfies `picardLefschetzTheorem`. -/
example :
    let res := picardLefschetzTheorem evenGenusOneFamily
    0 < res.degeneration.localRadiusSq ∧
    res.degeneration.smoothingMultiplicity = 1 ∧
    (∀ v, res.action.inverseMonodromy (res.action.monodromy v) = v) ∧
    (res.action.monodromy (bCycle (0 : Fin 1)) ≠ res.action.inverseMonodromy (bCycle (0 : Fin 1))) := by
  let res := picardLefschetzTheorem evenGenusOneFamily
  exact ⟨res.degeneration.localRadiusSq_pos, res.degeneration.smoothingMultiplicity_eq, res.action.inverse_left,
    picardLefschetz_positive_ne_negative evenGenusOneFamily (by decide +kernel)⟩

/-- Odd-degree (`2g + 1 = 5`) genus-two simple nodal family fixes complementary handle `1` (both forward
and inverse, without `genusPos`), fixes all A-cycles, and acts nontrivially on the dual cycle. -/
example (handle : Fin 2) :
    let res := picardLefschetzTheorem oddGenusTwoFamily
    0 < res.degeneration.localRadiusSq ∧
    res.degeneration.smoothingMultiplicity = 1 ∧
    res.action.monodromy (aCycle (1 : Fin 2)) = aCycle (1 : Fin 2) ∧
    res.action.monodromy (bCycle (1 : Fin 2)) = bCycle (1 : Fin 2) ∧
    res.action.inverseMonodromy (aCycle (1 : Fin 2)) = aCycle (1 : Fin 2) ∧
    res.action.inverseMonodromy (bCycle (1 : Fin 2)) = bCycle (1 : Fin 2) ∧
    res.action.monodromy (aCycle handle) = aCycle handle ∧
    (res.action.monodromy (bCycle (0 : Fin 2)) ≠ bCycle (0 : Fin 2)) ∧
    (res.action.monodromy (bCycle (0 : Fin 2)) ≠ res.action.inverseMonodromy (bCycle (0 : Fin 2))) := by
  let res := picardLefschetzTheorem oddGenusTwoFamily
  have hOther := picardLefschetz_fixes_other_handles oddGenusTwoFamily (1 : Fin 2) (by decide +kernel)
  have hA := picardLefschetz_fixes_all_aCycles oddGenusTwoFamily handle
  have hNonId := picardLefschetz_monodromy_ne_id oddGenusTwoFamily (by decide +kernel)
  exact ⟨res.degeneration.localRadiusSq_pos, res.degeneration.smoothingMultiplicity_eq,
    hOther.1, hOther.2.1, hOther.2.2.1, hOther.2.2.2, hA.1, hNonId.1,
    picardLefschetz_positive_ne_negative oddGenusTwoFamily (by decide +kernel)⟩

/-- Transvection additivity and `n`-fold power iteration hold for arbitrary genus. -/
example (genus : Nat) (sign : Int) (vanishing left right : FirstHomology genus) (count : Nat) :
    transvection sign vanishing (addHomology left right) =
      addHomology (transvection sign vanishing left) (transvection sign vanishing right) ∧
    Nat.iterate (transvection 1 vanishing) count left = transvection (count : Int) vanishing left :=
  ⟨transvection_linear_add sign vanishing left right,
    transvection_iterate vanishing count left⟩

/-- A non-simple triple-root degeneration `x^3 - t` admits no simple-node certificate at `(0, 0)`. -/
private def tripleRootBivariate : GaussianBivariate :=
  ⟨[⟨[1]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩

/-- Non-simple triple-root degeneration `x^3` cannot have an order-two simple node with nonzero cofactor at `0`. -/
example : IsEmpty (Nodal.Node (atInner 0 tripleRootBivariate) 1 0) := by
  refine ⟨fun node => ?_⟩
  let q := node.power.quotient
  let xPoly : CoefficientPolynomial := Gaussian.LinearFactor.linearFactor 0
  let xSq : CoefficientPolynomial := Power.power xPoly 2
  have h1 : Identity.ProductIdentity (atInner 0 tripleRootBivariate) xSq q :=
    Identity.factorizationOfCandidateEvals _ _ _ (fun x _ => by
      have h := node.eval x
      rw [h, Power.eval_power, Gaussian.LinearFactor.linearFactor_eval])
  have hd1 (x : Canonical) :
      (Derivative.derivative (atInner 0 tripleRootBivariate)).eval x =
        xPoly.eval x * (Basic.DensePolynomial.scale 2 q + xPoly * Derivative.derivative q).eval x := by
    have h := Identity.eval_derivative_factorization h1 x
    change (Derivative.derivative (atInner 0 tripleRootBivariate)).eval x =
      (Derivative.derivative (xSq * q)).eval x at h
    rw [Derivative.eval_derivative_mul] at h
    have hxsq : xSq.eval x = x ^ 2 := by
      rw [Power.eval_power, Gaussian.LinearFactor.linearFactor_eval]; ring1
    have hdxsq : (Derivative.derivative xSq).eval x = 2 * x := by
      have hdx : Derivative.derivative xSq = ⟨[2, 0]⟩ := by decide +kernel
      rw [hdx]
      change ((0 * x + 2) * x + 0) = 2 * x
      ring1
    rw [h, hxsq, hdxsq, Gaussian.LinearFactor.linearFactor_eval, Basic.DensePolynomial.eval_add,
      Basic.DensePolynomial.eval_scale, Basic.DensePolynomial.eval_mul,
      Gaussian.LinearFactor.linearFactor_eval]
    ring1
  have h2 : Identity.ProductIdentity
      (Derivative.derivative (atInner 0 tripleRootBivariate)) xPoly
      (Basic.DensePolynomial.scale 2 q + xPoly * Derivative.derivative q) :=
    Identity.factorizationOfCandidateEvals _ _ _ (fun x _ => hd1 x)
  have hd2 := Identity.eval_derivative_factorization h2 0
  change (Derivative.derivative (Derivative.derivative (atInner 0 tripleRootBivariate))).eval 0 =
    (Derivative.derivative (xPoly * (Basic.DensePolynomial.scale 2 q + xPoly * Derivative.derivative q))).eval 0 at hd2
  rw [Derivative.eval_derivative_mul] at hd2
  have hlhs : (Derivative.derivative (Derivative.derivative (atInner 0 tripleRootBivariate))).eval 0 = 0 := by
    decide +kernel
  have hdx : (Derivative.derivative xPoly).eval 0 = 1 := by decide +kernel
  have hx0 : xPoly.eval 0 = 0 := by decide +kernel
  rw [hlhs, hdx, hx0, Basic.DensePolynomial.eval_add, Basic.DensePolynomial.eval_scale,
    Basic.DensePolynomial.eval_mul, hx0] at hd2
  have h2q : (2 : Canonical) * q.eval 0 = 0 := by
    calc
      (2 : Canonical) * q.eval 0 =
          1 * (2 * q.eval 0 + 0 * (Derivative.derivative q).eval 0) +
            0 * (Derivative.derivative (Basic.DensePolynomial.scale 2 q +
              xPoly * Derivative.derivative q)).eval 0 := by ring1
      _ = 0 := hd2.symm
  have hq0 : q.eval 0 = 0 := by
    have h2ne : (2 : Canonical) ≠ 0 := by decide +kernel
    have hinv := Purelib.Data.Gaussian.Basic.Canonical.inv_mul_cancel 2 h2ne
    calc
      q.eval 0 = (2⁻¹ * 2) * q.eval 0 := by rw [hinv]; ring1
      _ = 2⁻¹ * (2 * q.eval 0) := by ring1
      _ = 0 := by rw [h2q]; ring1
  exact node.power.quotient_nonzero hq0

end TestPurelib.Curves.Hyperelliptic.PicardLefschetz
