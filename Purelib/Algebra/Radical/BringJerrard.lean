module

public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.CurveMonodromy
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Algebra.Galois.BallValue
import Purelib.Algebra.Galois.Criterion
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.UnsolvableQuintic
import Purelib.Algebra.Modular.PrimeField
import Purelib.Algebra.Radical.AbelRuffini
import Purelib.Algebra.Radical.CharPoly
import Purelib.Algebra.Radical.Continuation
import Purelib.Algebra.Radical.RootTable
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.RootBound
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Unsolvability of the 1-Parameter Bring–Jerrard Quintic `z^5 + z + t = 0`

Proves that no 1-parameter finite radical formula `Phi : RadicalFormula 1 h` represents a root
branch of the Bring–Jerrard quintic `z^5 + z + t = 0` on any nonempty open ball or Zariski-open
subset of `ℂ`, constructively and axiom-free.

The proof combines:
1. Certified analytic continuation along `NonrootRoute` (`transport_curve_branch_to_nonroot`) from
   any regular parameter point `tStart` to a nonroot point `t_k = -(1 + i) / (4 k^5)` (`k ≥ 1`)
   avoiding the formula's exceptional polynomial.
2. Exact Gaussian-rational rescaling `w = k(1 - i) z`, which transforms `z^5 + z + t_k = 0` into
   the irreducible Eisenstein depressed quintic `w^5 - 4 k^4 w + 2 = 0` over `ℚ`.
3. Specialization (`specializeIntegralTowerFormula`) to a constant `RadicalFormula 0 h`,
   contradicting `depressed_quintic_no_constant_radicalFormula_ballValue` (`Gal ≅ S_5`).
-/

public section

namespace Purelib.Algebra.Radical.BringJerrard

open Purelib.Algebra.Galois (depressedQuintic depressedQuintic_eval
  depressed_quintic_no_constant_radicalFormula_ballValue
  eisenstein_irred evalPolyInRingEval polyOfAscCoeffs PolyIrreducible)
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.AbelRuffini
  (branchOutput squareBox squareBox_proper normSq_sub_lt_of_squareBox
   sideForRadius sideForRadius_pos two_mul_sideForRadius_sq_le rat_pow_pos normSqLe_pow_ofGaussian)
open Purelib.Algebra.Radical.BallValue (ApproxEq IsZero NormSqGe ofGaussian mul pow ringEval
  approxEq_refl approxEq_symm approxEq_trans zero_of_mul_zero_of_ne_zero)
open Purelib.Algebra.Radical.CharPoly (lowestTermDecomp charPoly charPoly_terms_ne_nil)
open Purelib.Algebra.Radical.CurveMonodromy
open Purelib.Algebra.Radical.Continuation (elemGap elemGap_pos algElem_dichotomy)
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.RootTable (normSqGe_of_mul_normSqLe)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (avoidBoxes terms_ne_nil_of_ne_zero)

/-! ## Section 1: Bring–Jerrard Family and Exact Scaling to Eisenstein Depressed Quintics -/

/-- Coefficient family for the 1-parameter Bring–Jerrard quintic `z^5 + z + t = 0`. -/
@[expose] def bringJerrardCoeffs : CurveFamily 5
  | ⟨0, _⟩ => Sparse.atom (0 : Fin 1)
  | ⟨1, _⟩ => Sparse.constant 1
  | ⟨2, _⟩ => Sparse.zero
  | ⟨3, _⟩ => Sparse.zero
  | ⟨4, _⟩ => Sparse.zero

/-- Evaluate the Bring–Jerrard quintic `z^5 + z + t` in any `RingEval V` at parameter `t`. -/
@[expose] def evalBringJerrard {V : Type*} (R : RingEval V) (t : Canonical) (z : V) : V :=
  evalCurveMonic R bringJerrardCoeffs t z

/-- Gaussian-rational parameter point `t_k = -(1 + i) / (4 k^5)` for `k : Nat`. -/
private def bjPoint (k : Nat) : Canonical :=
  let c : Rational := -((1 : Rational) / (4 * ((k : Rational) ^ 5)))
  ⟨c, c⟩

/-- Gaussian-rational scaling factor `scale_k = k (1 - i)` for `k : Nat`. -/
private def bjScale (k : Nat) : Canonical :=
  ⟨(k : Rational), -((k : Rational))⟩

private theorem evalBringJerrard_expand {V : Type*} (R : RingEval V) (t : Canonical) (z : V) :
    R.eqv (evalBringJerrard R t z) (R.add (R.pow z 5) (R.add z (R.ofGaussian t))) := by
  unfold evalBringJerrard evalCurveMonic evalGenericMonic
  have hc0 : (bringJerrardCoeffs ⟨0, by omega0⟩).eval (fun _ => t) = t := Sparse.eval_atom (fun _ => t) 0
  have hc1 : (bringJerrardCoeffs ⟨1, by omega0⟩).eval (fun _ => t) = 1 := Sparse.eval_constant (fun _ => t) 1
  have hc2 : (bringJerrardCoeffs ⟨2, by omega0⟩).eval (fun _ => t) = 0 := Sparse.eval_zero (fun _ => t)
  have hc3 : (bringJerrardCoeffs ⟨3, by omega0⟩).eval (fun _ => t) = 0 := Sparse.eval_zero (fun _ => t)
  have hc4 : (bringJerrardCoeffs ⟨4, by omega0⟩).eval (fun _ => t) = 0 := Sparse.eval_zero (fun _ => t)
  have hAux0 : evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 0 = R.ofGaussian 0 := rfl
  have hAux1 : R.eqv (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 1)
      (R.ofGaussian t) := by
    change R.eqv (R.add (R.ofGaussian 0)
      (R.mul (R.ofGaussian ((bringJerrardCoeffs ⟨0, by omega0⟩).eval (fun _ => t))) (R.pow z 0))) _
    rw [hc0]
    exact R.equivalence.eqv_trans (R.arithmetic.zero_add _)
      (R.equivalence.eqv_trans
        (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.arithmetic.pow_zero z)) (R.mul_one _))
  have hAux2 : R.eqv (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 2)
      (R.add z (R.ofGaussian t)) := by
    change R.eqv (R.add (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 1)
      (R.mul (R.ofGaussian ((bringJerrardCoeffs ⟨1, by omega0⟩).eval (fun _ => t))) (R.pow z 1))) _
    rw [hc1]
    have hz1 : R.eqv (R.mul (R.ofGaussian 1) (R.pow z 1)) z :=
      R.equivalence.eqv_trans (R.arithmetic.one_mul (R.pow z 1))
        (R.equivalence.eqv_trans (R.arithmetic.pow_succ z 0)
          (R.equivalence.eqv_trans
            (R.equivalence.mul_congr (R.arithmetic.pow_zero z) (R.equivalence.eqv_refl z))
            (R.arithmetic.one_mul z)))
    exact R.equivalence.eqv_trans (R.equivalence.add_congr hAux1 hz1) (R.arithmetic.add_comm (R.ofGaussian t) z)
  have hAux3 : R.eqv (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 3)
      (R.add z (R.ofGaussian t)) := by
    change R.eqv (R.add (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 2)
      (R.mul (R.ofGaussian ((bringJerrardCoeffs ⟨2, by omega0⟩).eval (fun _ => t))) (R.pow z 2))) _
    rw [hc2]
    exact R.equivalence.eqv_trans (R.equivalence.add_congr hAux2 (R.zero_mul _)) (R.add_zero _)
  have hAux4 : R.eqv (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 4)
      (R.add z (R.ofGaussian t)) := by
    change R.eqv (R.add (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 3)
      (R.mul (R.ofGaussian ((bringJerrardCoeffs ⟨3, by omega0⟩).eval (fun _ => t))) (R.pow z 3))) _
    rw [hc3]
    exact R.equivalence.eqv_trans (R.equivalence.add_congr hAux3 (R.zero_mul _)) (R.add_zero _)
  have hAux5 : R.eqv (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 5)
      (R.add z (R.ofGaussian t)) := by
    change R.eqv (R.add (evalGenericMonicAux R (fun k => (bringJerrardCoeffs k).eval (fun _ => t)) z 4)
      (R.mul (R.ofGaussian ((bringJerrardCoeffs ⟨4, by omega0⟩).eval (fun _ => t))) (R.pow z 4))) _
    rw [hc4]
    exact R.equivalence.eqv_trans (R.equivalence.add_congr hAux4 (R.zero_mul _)) (R.add_zero _)
  exact R.equivalence.add_congr (R.equivalence.eqv_refl _) hAux5

private theorem evalDepressedQuintic_expand {V : Type*} (R : RingEval V)
    (c1 c0 : Rational) (w : V) :
    R.eqv (evalPolyInRingEval R (depressedQuintic c1 c0) w)
      (R.add (R.pow w 5) (R.add (R.mul (R.ofGaussian ⟨c1, 0⟩) w) (R.ofGaussian ⟨c0, 0⟩))) := by
  unfold evalPolyInRingEval depressedQuintic
  have hZero : (⟨0, 0⟩ : Canonical) = 0 := rfl
  have hOne : (⟨1, 0⟩ : Canonical) = 1 := rfl
  have hStep : ∀ {acc : V} {k : Nat}, R.eqv acc (R.pow w k) →
      R.eqv (R.add (R.mul acc w) (R.ofGaussian 0)) (R.pow w (k + 1)) := fun hAcc =>
    R.equivalence.eqv_trans (R.add_zero _)
      (R.equivalence.eqv_trans (R.equivalence.mul_congr hAcc (R.equivalence.eqv_refl w))
        (R.equivalence.eqv_symm (R.arithmetic.pow_succ w _)))
  have h0 : R.eqv (R.add (R.mul (R.ofGaussian 0) w) (R.ofGaussian 1)) (R.pow w 0) :=
    R.equivalence.eqv_trans (R.equivalence.add_congr (R.zero_mul w) (R.equivalence.eqv_refl _))
      (R.equivalence.eqv_trans (R.arithmetic.zero_add (R.ofGaussian 1))
        (R.equivalence.eqv_symm (R.arithmetic.pow_zero w)))
  have h1 := hStep h0
  have h2 := hStep h1
  have h3 := hStep h2
  have h4 : R.eqv (R.add (R.mul _ w) (R.ofGaussian ⟨c1, 0⟩)) (R.add (R.pow w 4) (R.ofGaussian ⟨c1, 0⟩)) :=
    R.equivalence.add_congr
      (R.equivalence.eqv_trans (R.equivalence.mul_congr h3 (R.equivalence.eqv_refl w))
        (R.equivalence.eqv_symm (R.arithmetic.pow_succ w 3))) (R.equivalence.eqv_refl _)
  have h5 : R.eqv (R.mul (R.add (R.pow w 4) (R.ofGaussian ⟨c1, 0⟩)) w)
      (R.add (R.pow w 5) (R.mul (R.ofGaussian ⟨c1, 0⟩) w)) :=
    R.equivalence.eqv_trans (R.right_distrib (R.pow w 4) (R.ofGaussian ⟨c1, 0⟩) w)
      (R.equivalence.add_congr (R.equivalence.eqv_symm (R.arithmetic.pow_succ w 4)) (R.equivalence.eqv_refl _))
  change R.eqv
    (R.add (R.mul (R.add (R.mul (R.add (R.mul (R.add (R.mul (R.add (R.mul (R.add
      (R.mul (R.ofGaussian 0) w) (R.ofGaussian ⟨1, 0⟩)) w) (R.ofGaussian ⟨0, 0⟩)) w) (R.ofGaussian ⟨0, 0⟩)) w)
      (R.ofGaussian ⟨0, 0⟩)) w) (R.ofGaussian ⟨c1, 0⟩)) w) (R.ofGaussian ⟨c0, 0⟩)) _
  rw [hZero, hOne]
  exact R.equivalence.eqv_trans
    (R.equivalence.add_congr
      (R.equivalence.eqv_trans (R.equivalence.mul_congr h4 (R.equivalence.eqv_refl w)) h5)
      (R.equivalence.eqv_refl _))
    (R.arithmetic.add_assoc _ _ _)

private theorem bjScale_pow4 (k : Nat) :
    bjScale k ^ 4 = (⟨-(4 * (k : Rational) ^ 4), 0⟩ : Canonical) := by
  have hSq : bjScale k * bjScale k = (⟨0, -(2 * (k : Rational) ^ 2)⟩ : Canonical) := by
    unfold bjScale
    apply Canonical.ext
    · change (k : Rational) * (k : Rational) - -(k : Rational) * -(k : Rational) = 0
      ring1
    · change (k : Rational) * -(k : Rational) + -(k : Rational) * (k : Rational) = -(2 * (k : Rational) ^ 2)
      ring1
  have h4Eq : bjScale k ^ 4 = (bjScale k * bjScale k) * (bjScale k * bjScale k) := by ring1
  rw [h4Eq, hSq]
  apply Canonical.ext
  · change 0 * 0 - -(2 * (k : Rational) ^ 2) * -(2 * (k : Rational) ^ 2) = -(4 * (k : Rational) ^ 4)
    ring1
  · change 0 * -(2 * (k : Rational) ^ 2) + -(2 * (k : Rational) ^ 2) * 0 = 0
    ring1

private theorem bjScale_pow5_mul_bjPoint {k : Nat} (hk : 1 ≤ k) :
    bjScale k ^ 5 * bjPoint k = (⟨2, 0⟩ : Canonical) := by
  have hkPos : (0 : Rational) < (k : Rational) := natCast_pos_direct hk
  have hPow5Pos : (0 : Rational) < 4 * (k : Rational) ^ 5 := by
    have hp1 := hkPos
    have hp2 := mul_pos_direct hp1 hp1
    have hp4 := mul_pos_direct hp2 hp2
    have hp5 := mul_pos_direct hp4 hp1
    have hEq : (k : Rational) ^ 5 = (k : Rational) * (k : Rational) * ((k : Rational) * (k : Rational)) *
        (k : Rational) := by ring1
    rw [hEq]
    exact mul_pos_direct (by decide +kernel) hp5
  have h5 : bjScale k ^ 5 = (⟨-(4 * (k : Rational) ^ 5), 4 * (k : Rational) ^ 5⟩ : Canonical) := by
    have hP5 : bjScale k ^ 5 = bjScale k ^ 4 * bjScale k := by ring1
    rw [hP5, bjScale_pow4]
    unfold bjScale
    apply Canonical.ext
    · change -(4 * (k : Rational) ^ 4) * (k : Rational) - 0 * -(k : Rational) = -(4 * (k : Rational) ^ 5)
      ring1
    · change -(4 * (k : Rational) ^ 4) * -(k : Rational) + 0 * (k : Rational) = 4 * (k : Rational) ^ 5
      ring1
  rw [h5]
  unfold bjPoint
  have hCancel : (4 * (k : Rational) ^ 5) * (1 / (4 * (k : Rational) ^ 5)) = 1 := by
    rw [div_eq_mul_inv_direct]
    calc (4 * (k : Rational) ^ 5) * (1 * (4 * (k : Rational) ^ 5)⁻¹)
        = (4 * (k : Rational) ^ 5) * (4 * (k : Rational) ^ 5)⁻¹ := by ring1
      _ = 1 := mul_inv_cancel _ hPow5Pos.ne'
  apply Canonical.ext
  · change -(4 * (k : Rational) ^ 5) * -(1 / (4 * (k : Rational) ^ 5)) -
      (4 * (k : Rational) ^ 5) * -(1 / (4 * (k : Rational) ^ 5)) = 2
    calc -(4 * (k : Rational) ^ 5) * -(1 / (4 * (k : Rational) ^ 5)) -
          (4 * (k : Rational) ^ 5) * -(1 / (4 * (k : Rational) ^ 5))
        = 2 * ((4 * (k : Rational) ^ 5) * (1 / (4 * (k : Rational) ^ 5))) := by ring1
      _ = 2 * 1 := by rw [hCancel]
      _ = 2 := by ring1
  · change -(4 * (k : Rational) ^ 5) * -(1 / (4 * (k : Rational) ^ 5)) +
      (4 * (k : Rational) ^ 5) * -(1 / (4 * (k : Rational) ^ 5)) = 0
    ring1

/-- Rescaling `w = k(1 - i) z` transforms any `BallValue` root `z` of `z^5 + z + t_k = 0` into a
`BallValue` root `w` of the depressed quintic `w^5 - 4 k^4 w + 2 = 0`. -/
private theorem isZero_depressed_of_bringJerrard {k : Nat} (hk : 1 ≤ k) {z : BallValue}
    (hRoot : IsZero (evalBringJerrard ringEval (bjPoint k) z)) :
    IsZero (evalPolyInRingEval ringEval (depressedQuintic (-(4 * (k : Rational) ^ 4)) 2)
      (mul (ofGaussian (bjScale k)) z)) := by
  let s := bjScale k
  let w := mul (ofGaussian s) z
  have hExpBJ := approxEq_trans (approxEq_symm (evalBringJerrard_expand ringEval (bjPoint k) z)) hRoot
  have hMul0 : IsZero (mul (ofGaussian (s ^ 5)) (ringEval.add (ringEval.pow z 5)
      (ringEval.add z (ofGaussian (bjPoint k))))) :=
    approxEq_trans (BallValue.mul_congr (approxEq_refl _) hExpBJ) (ringEval.mul_zero _)
  have hDist1 : ApproxEq (mul (ofGaussian (s ^ 5)) (ringEval.add (ringEval.pow z 5)
      (ringEval.add z (ofGaussian (bjPoint k)))))
      (ringEval.add (mul (ofGaussian (s ^ 5)) (ringEval.pow z 5))
        (ringEval.add (mul (ofGaussian (s ^ 5)) z)
          (mul (ofGaussian (s ^ 5)) (ofGaussian (bjPoint k))))) :=
    approxEq_trans (ringEval.arithmetic.left_distrib _ _ _)
      (BallValue.add_congr (approxEq_refl _) (ringEval.arithmetic.left_distrib _ _ _))
  have hTerm1 : ApproxEq (mul (ofGaussian (s ^ 5)) (ringEval.pow z 5)) (ringEval.pow w 5) := by
    have hPowS : ApproxEq (ofGaussian (s ^ 5)) (ringEval.pow (ofGaussian s) 5) := by
      have hOfPow : ∀ (c : Canonical) (m : Nat), ApproxEq (ofGaussian (c ^ m)) (ringEval.pow (ofGaussian c) m) := by
        intro c m; induction m with
        | zero => exact approxEq_refl _
        | succ m ihm =>
            have hM : c ^ (m + 1) = c ^ m * c := rfl
            rw [hM]
            exact approxEq_trans (ringEval.embedding.ofGaussian_mul (c ^ m) c)
              (BallValue.mul_congr ihm (approxEq_refl _))
      exact hOfPow s 5
    exact approxEq_trans (BallValue.mul_congr hPowS (approxEq_refl _))
      (approxEq_symm (ringEval.mul_pow (ofGaussian s) z 5))
  have hTerm2 : ApproxEq (mul (ofGaussian (s ^ 5)) z) (mul (ofGaussian ⟨-(4 * (k : Rational) ^ 4), 0⟩) w) := by
    have hS5 : s ^ 5 = s ^ 4 * s := by ring1
    have h1 : ApproxEq (ofGaussian (s ^ 5)) (mul (ofGaussian (s ^ 4)) (ofGaussian s)) := by
      rw [hS5]; exact ringEval.embedding.ofGaussian_mul (s ^ 4) s
    have h2 : ApproxEq (mul (ofGaussian (s ^ 5)) z) (mul (ofGaussian (s ^ 4)) w) :=
      approxEq_trans (BallValue.mul_congr h1 (approxEq_refl z)) (BallValue.mul_assoc _ _ _)
    rw [bjScale_pow4 k] at h2
    exact h2
  have hTerm3 : ApproxEq (mul (ofGaussian (s ^ 5)) (ofGaussian (bjPoint k))) (ofGaussian ⟨2, 0⟩) := by
    have h1 := approxEq_symm (ringEval.embedding.ofGaussian_mul (s ^ 5) (bjPoint k))
    rw [bjScale_pow5_mul_bjPoint hk] at h1
    exact h1
  have hSumEq : ApproxEq
      (ringEval.add (ringEval.pow w 5) (ringEval.add (mul (ofGaussian ⟨-(4 * (k : Rational) ^ 4), 0⟩) w)
        (ofGaussian ⟨2, 0⟩)))
      (mul (ofGaussian (s ^ 5)) (ringEval.add (ringEval.pow z 5)
        (ringEval.add z (ofGaussian (bjPoint k))))) :=
    approxEq_symm (approxEq_trans hDist1
      (BallValue.add_congr hTerm1 (BallValue.add_congr hTerm2 hTerm3)))
  exact approxEq_trans (evalDepressedQuintic_expand ringEval (-(4 * (k : Rational) ^ 4)) 2 w)
    (approxEq_trans hSumEq hMul0)

/-! ## Section 2: Eisenstein Irreducibility and Nonroot Selection along `t_k` -/

private theorem depressedQuintic_4k4_irred (k : Nat) :
    PolyIrreducible (depressedQuintic (-(4 * (k : Rational) ^ 4)) 2) := by
  have hNotDvd : ¬ ((2 : Int) * (2 : Int) ∣ (2 : Int)) := fun ⟨m, hm⟩ =>
    match m, hm with
    | Int.ofNat 0, hm => nomatch hm
    | Int.ofNat (n + 1), hm =>
      have h : 2 = 4 * n + 4 := Int.ofNat.inj hm
      nomatch Nat.succ.inj (Nat.succ.inj h)
    | Int.negSucc _, hm => nomatch hm
  let cs : Fin 6 → Int
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => -(4 * (k : Int) ^ 4)
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 1
  have hEis := eisenstein_irred Purelib.Algebra.Modular.PrimeField.prime_two (by decide : 1 ≤ 5) cs rfl
    (fun j hj => by
      match j with
      | ⟨0, _⟩ => exact ⟨1, rfl⟩
      | ⟨1, _⟩ => exact ⟨-(2 * (k : Int) ^ 4), by ring1⟩
      | ⟨2, _⟩ => exact ⟨0, rfl⟩
      | ⟨3, _⟩ => exact ⟨0, rfl⟩
      | ⟨4, _⟩ => exact ⟨0, rfl⟩
      | ⟨5, _⟩ => exact False.elim (Nat.lt_irrefl 5 hj))
    hNotDvd
  have hNatAdd : ∀ a b : Nat, ((a + b : Nat) : Rational) = (a : Rational) + (b : Rational) := by
    intro a b; induction b with
    | zero => rw [Nat.add_zero, Nat.cast_zero]; ring1
    | succ b ih => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih]; ring1
  have hNatMul : ∀ a b : Nat, ((a * b : Nat) : Rational) = (a : Rational) * (b : Rational) := by
    intro a b; induction a with
    | zero => rw [Nat.zero_mul, Nat.cast_zero]; ring1
    | succ a ih => rw [Nat.succ_mul, hNatAdd, ih, Nat.cast_succ]; ring1
  have hIntNegNat : ∀ n : Nat, ((-(n : Int) : Int) : Rational) = -((n : Nat) : Rational) := fun n => by
    cases n with
    | zero => decide +kernel
    | succ _ => rfl
  have hIntEq : -(4 * (k : Int) ^ 4) = -(((4 * (k * (k * (k * k))) : Nat)) : Int) := by
    have hMul : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
    rw [hMul, hMul, hMul, hMul]
    change -(4 * (k : Int) ^ 4) = -((4 : Int) * ((k : Int) * ((k : Int) * ((k : Int) * (k : Int)))))
    ring1
  have hCastC1 : ((-(4 * (k : Int) ^ 4) : Int) : Rational) = -(4 * (k : Rational) ^ 4) := by
    rw [hIntEq, hIntNegNat, hNatMul, hNatMul, hNatMul, hNatMul]
    change -((4 : Rational) * ((k : Rational) * ((k : Rational) * ((k : Rational) * (k : Rational))))) =
      -(4 * (k : Rational) ^ 4)
    ring1
  have hEq : polyOfAscCoeffs (fun j : Fin 6 => (cs j : Rational)) =
      depressedQuintic (-(4 * (k : Rational) ^ 4)) 2 := by
    apply DensePolynomial.ext
    change [((1 : Int) : Rational), ((0 : Int) : Rational), ((0 : Int) : Rational),
      ((0 : Int) : Rational), ((-(4 * (k : Int) ^ 4) : Int) : Rational), ((2 : Int) : Rational)] =
      [1, 0, 0, 0, -(4 * (k : Rational) ^ 4), 2]
    rw [hCastC1]
    rfl
  rw [← hEq]
  exact hEis

private theorem depressedQuintic_4k4_neg_at_one {k : Nat} (hk : 1 ≤ k) :
    1 + (-(4 * (k : Rational) ^ 4)) + 2 < 0 := by
  have hkGe1 : (1 : Rational) ≤ (k : Rational) := by
    have h := natCast_le_direct hk; rwa [Nat.cast_one] at h
  have hk2Ge1 : (1 : Rational) ≤ (k : Rational) * (k : Rational) := by
    have h := mul_le_mul_direct hkGe1 hkGe1 (by decide +kernel) ((by decide +kernel : (0 : Rational) ≤ 1).trans hkGe1)
    have h1 : (1 : Rational) * 1 = 1 := by ring1
    rwa [h1] at h
  have hk4Ge1 : (1 : Rational) ≤ (k : Rational) ^ 4 := by
    have h := mul_le_mul_direct hk2Ge1 hk2Ge1 (by decide +kernel)
      ((by decide +kernel : (0 : Rational) ≤ 1).trans hk2Ge1)
    have h1 : (1 : Rational) * 1 = 1 := by ring1
    have h4 : (k : Rational) * (k : Rational) * ((k : Rational) * (k : Rational)) = (k : Rational) ^ 4 := by ring1
    rwa [h1, h4] at h
  have h4Ge4 : (4 : Rational) ≤ 4 * (k : Rational) ^ 4 := by
    have h := mul_le_mul_of_nonneg_left_direct hk4Ge1 (by decide +kernel : (0 : Rational) ≤ 4)
    have h1 : (4 : Rational) * 1 = 4 := by ring1
    rwa [h1] at h
  have h3Lt : (3 : Rational) < 4 * (k : Rational) ^ 4 :=
    lt_of_lt_of_le (by decide +kernel : (3 : Rational) < 4) h4Ge4
  have hSubPos : (0 : Rational) < 4 * (k : Rational) ^ 4 - 3 :=
    (Basic.lt_iff_zero_lt_sub _ _).mp h3Lt
  apply (Basic.lt_iff_zero_lt_sub _ _).mpr
  have hEq : (0 : Rational) - (1 + -(4 * (k : Rational) ^ 4) + 2) = 4 * (k : Rational) ^ 4 - 3 := by ring1
  rwa [hEq]

private theorem bjPoint_injective {k1 k2 : Nat} (h1 : 1 ≤ k1) (h2 : 1 ≤ k2)
    (hEq : bjPoint k1 = bjPoint k2) : k1 = k2 := by
  have hRe : -((1 : Rational) / (4 * (k1 : Rational) ^ 5)) = -((1 : Rational) / (4 * (k2 : Rational) ^ 5)) :=
    congrArg Canonical.re hEq
  have hInvEq : (1 : Rational) / (4 * (k1 : Rational) ^ 5) = (1 : Rational) / (4 * (k2 : Rational) ^ 5) := by
    calc (1 : Rational) / (4 * (k1 : Rational) ^ 5)
        = -(-((1 : Rational) / (4 * (k1 : Rational) ^ 5))) := by ring1
      _ = -(-((1 : Rational) / (4 * (k2 : Rational) ^ 5))) := by rw [hRe]
      _ = (1 : Rational) / (4 * (k2 : Rational) ^ 5) := by ring1
  have hPos : ∀ m : Nat, 1 ≤ m → (0 : Rational) < 4 * (m : Rational) ^ 5 := fun m hm => by
    have hp1 := natCast_pos_direct hm
    have hp2 := mul_pos_direct hp1 hp1
    have hp4 := mul_pos_direct hp2 hp2
    have hp5 := mul_pos_direct hp4 hp1
    have hE : (m : Rational) ^ 5 = (m : Rational) * (m : Rational) * ((m : Rational) * (m : Rational)) *
        (m : Rational) := by ring1
    rw [hE]
    exact mul_pos_direct (by decide +kernel) hp5
  have hMul : (4 * (k1 : Rational) ^ 5) * (4 * (k2 : Rational) ^ 5) *
      ((1 : Rational) / (4 * (k1 : Rational) ^ 5)) =
      (4 * (k1 : Rational) ^ 5) * (4 * (k2 : Rational) ^ 5) *
      ((1 : Rational) / (4 * (k2 : Rational) ^ 5)) := congrArg _ hInvEq
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct] at hMul
  have hL : (4 * (k1 : Rational) ^ 5) * (4 * (k2 : Rational) ^ 5) * (1 * (4 * (k1 : Rational) ^ 5)⁻¹) =
      4 * (k2 : Rational) ^ 5 := by
    calc _ = ((4 * (k1 : Rational) ^ 5) * (4 * (k1 : Rational) ^ 5)⁻¹) * (4 * (k2 : Rational) ^ 5) := by ring1
      _ = 1 * (4 * (k2 : Rational) ^ 5) := by rw [mul_inv_cancel _ (hPos k1 h1).ne']
      _ = 4 * (k2 : Rational) ^ 5 := by ring1
  have hR : (4 * (k1 : Rational) ^ 5) * (4 * (k2 : Rational) ^ 5) * (1 * (4 * (k2 : Rational) ^ 5)⁻¹) =
      4 * (k1 : Rational) ^ 5 := by
    calc _ = ((4 * (k2 : Rational) ^ 5) * (4 * (k2 : Rational) ^ 5)⁻¹) * (4 * (k1 : Rational) ^ 5) := by ring1
      _ = 1 * (4 * (k1 : Rational) ^ 5) := by rw [mul_inv_cancel _ (hPos k2 h2).ne']
      _ = 4 * (k1 : Rational) ^ 5 := by ring1
  rw [hL, hR] at hMul
  have hPowEq : (k2 : Rational) ^ 5 = (k1 : Rational) ^ 5 := by
    have h4 := congrArg (fun x => (4 : Rational)⁻¹ * x) hMul
    have hC : (4 : Rational)⁻¹ * 4 = 1 := by rw [mul_comm]; exact mul_inv_cancel 4 (by decide +kernel)
    calc (k2 : Rational) ^ 5 = ((4 : Rational)⁻¹ * 4) * (k2 : Rational) ^ 5 := by rw [hC]; ring1
      _ = (4 : Rational)⁻¹ * (4 * (k2 : Rational) ^ 5) := by ring1
      _ = (4 : Rational)⁻¹ * (4 * (k1 : Rational) ^ 5) := h4
      _ = ((4 : Rational)⁻¹ * 4) * (k1 : Rational) ^ 5 := by ring1
      _ = (k1 : Rational) ^ 5 := by rw [hC]; ring1
  have hLtPow : ∀ a b : Nat, 1 ≤ a → a < b → (a : Rational) ^ 5 < (b : Rational) ^ 5 := fun a b ha hab => by
    have haP : (0 : Rational) < (a : Rational) := natCast_pos_direct ha
    have habR : (a : Rational) < (b : Rational) := by
      have hS := natCast_le_direct hab
      have hLt1 : (a : Rational) < (a : Rational) + 1 := by
        apply (Basic.lt_iff_zero_lt_sub _ _).mpr
        have hE : ((a : Rational) + 1) - (a : Rational) = 1 := by ring1
        rw [hE]; decide +kernel
      rw [Nat.cast_succ] at hS
      exact lt_of_lt_of_le hLt1 hS
    have hMulLt : ∀ {x1 y1 x2 y2 : Rational}, 0 < x1 → 0 < x2 → x1 < y1 → x2 < y2 →
        x1 * x2 < y1 * y2 := fun hx1 hx2 hxy1 hxy2 =>
      lt_trans (mul_lt_mul_of_pos_right_direct hxy1 hx2)
        (mul_lt_mul_of_pos_left_direct (lt_trans hx1 hxy1) hxy2)
    have h2 := hMulLt haP haP habR habR
    have h4 := hMulLt (mul_pos_direct haP haP) (mul_pos_direct haP haP) h2 h2
    have h5 := hMulLt (mul_pos_direct (mul_pos_direct haP haP) (mul_pos_direct haP haP)) haP h4 habR
    have hEa : (a : Rational) * (a : Rational) * ((a : Rational) * (a : Rational)) * (a : Rational) =
        (a : Rational) ^ 5 := by ring1
    have hEb : (b : Rational) * (b : Rational) * ((b : Rational) * (b : Rational)) * (b : Rational) =
        (b : Rational) ^ 5 := by ring1
    rwa [hEa, hEb] at h5
  by_cases hLt1 : k1 < k2
  · have h := hLtPow k1 k2 h1 hLt1
    rw [hPowEq] at h
    exact False.elim (lt_irrefl _ h)
  · by_cases hLt2 : k2 < k1
    · have h := hLtPow k2 k1 h2 hLt2
      rw [← hPowEq] at h
      exact False.elim (lt_irrefl _ h)
    · omega0

private def seqPointList (f : Nat → Canonical) : Nat → List Canonical
  | 0 => []
  | n + 1 => f (n + 1) :: seqPointList f n

private theorem seqPointList_length (f : Nat → Canonical) (n : Nat) : (seqPointList f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem seqPointList_mem_le (f : Nat → Canonical) {n : Nat} {z : Canonical}
    (hz : z ∈ seqPointList f n) : ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧ z = f k := by
  induction n with
  | zero => cases hz
  | succ n ih =>
      cases hz with
      | head => exact ⟨n + 1, Nat.succ_pos n, Nat.le_refl _, rfl⟩
      | tail _ ht =>
          obtain ⟨k, hk1, hkn, rfl⟩ := ih ht
          exact ⟨k, hk1, Nat.le_succ_of_le hkn, rfl⟩

private theorem seqPointList_nodup (f : Nat → Canonical)
    (hInj : ∀ {k1 k2 : Nat}, 1 ≤ k1 → 1 ≤ k2 → f k1 = f k2 → k1 = k2) (n : Nat) :
    (seqPointList f n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
      refine List.Pairwise.cons (fun z hz hEq => ?_) ih
      obtain ⟨k, hk1, hkn, rfl⟩ := seqPointList_mem_le f hz
      have hK := hInj (Nat.succ_pos n) hk1 hEq
      omega0

private def findSeqNonroot (q : DensePolynomial Canonical) (f : Nat → Canonical) : (n : Nat) →
    Option { k : Nat // 1 ≤ k ∧ q.eval (f k) ≠ 0 }
  | 0 => none
  | n + 1 =>
      if h : q.eval (f (n + 1)) ≠ 0 then some ⟨n + 1, Nat.succ_pos n, h⟩
      else findSeqNonroot q f n

private theorem findSeqNonroot_none_all_zero (q : DensePolynomial Canonical) (f : Nat → Canonical) (n : Nat)
    (hNone : findSeqNonroot q f n = none) : ∀ z ∈ seqPointList f n, q.eval z = 0 := by
  induction n with
  | zero => intro _ hz; cases hz
  | succ n ih =>
      unfold findSeqNonroot at hNone
      by_cases h : q.eval (f (n + 1)) ≠ 0
      · rw [dite_eq_left h] at hNone; cases hNone
      · rw [dite_eq_right h] at hNone
        intro z hz
        cases hz with
        | head =>
            cases Decidable.em (q.eval (f (n + 1)) = 0) with
            | inl h0 => exact h0
            | inr hNe => exact False.elim (h hNe)
        | tail _ ht => exact ih hNone z ht

private theorem exists_bjPoint_nonroot (E : BasePoly 1) {tStart : Canonical}
    (hStart : E.eval (fun _ => tStart) ≠ 0) :
    ∃ k : Nat, 1 ≤ k ∧ E.eval (fun _ => bjPoint k) ≠ 0 := by
  let q := denseOfBasePoly1 E
  have hqStart : q.eval tStart ≠ 0 := by rw [eval_denseOfBasePoly1]; exact hStart
  have hqNz : q.isZero = false := by
    cases hZ : q.isZero with
    | false => rfl
    | true => exact False.elim (hqStart (DensePolynomial.eval_eq_zero_of_isZero hZ tStart))
  match hFind : findSeqNonroot q bjPoint q.degreeCount with
  | some ⟨k, hk1, hNe⟩ =>
      rw [eval_denseOfBasePoly1] at hNe
      exact ⟨k, hk1, hNe⟩
  | none =>
      exfalso
      have hAllZero := findSeqNonroot_none_all_zero q bjPoint q.degreeCount hFind
      have hLt := nodup_zeros_length_lt_degreeCount q hqNz (seqPointList bjPoint q.degreeCount)
        (seqPointList_nodup bjPoint (fun h1 h2 hEq => bjPoint_injective h1 h2 hEq) q.degreeCount) hAllZero
      rw [seqPointList_length] at hLt
      exact Nat.lt_irrefl q.degreeCount hLt

/-! ## Section 3: Flagship Bring–Jerrard Unsolvability Theorems -/

/-- **Pointwise Bring–Jerrard Unsolvability**:
For any 1-parameter radical formula `Phi : RadicalFormula 1 h` and any Gaussian-rational parameter
`tStart` avoiding `curveFormulaExceptionalPoly Phi bringJerrardCoeffs`, no valid `BallValue`
evaluation of `Phi` at `tStart` solves `z^5 + z + tStart = 0`. -/
theorem bring_jerrard_pointwise_unsolvable {h : Nat} (Phi : RadicalFormula 1 h)
    (tStart : Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi bringJerrardCoeffs).eval (fun _ => tStart) ≠ 0)
    (uStart : Fin h → BallValue) (valStart : BallValue)
    (hValStart : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian tStart) uStart)
    (hOutStart : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian tStart) uStart) valStart) :
    ¬ IsZero (evalBringJerrard ringEval tStart valStart) := by
  intro hRootStart
  unfold curveFormulaExceptionalPoly at hEp
  cases hElim : eliminateFormula.{0} Phi with
  | invalid Eelim _ hRefute =>
      rw [hElim] at hEp
      exact hRefute ringEval (fun _ => tStart) uStart valStart hEp hValStart hOutStart
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv _ _ sound =>
      rw [hElim] at hEp
      have hEelimStart : Eelim.eval (fun _ => tStart) ≠ 0 := eval_ne_zero_left_of_mul hEp
      have hEloopStart : (curveLoopExceptionalPoly T bringJerrardCoeffs outNum outDen).eval (fun _ => tStart) ≠ 0 :=
        eval_ne_zero_right_of_mul hEp
      obtain ⟨hVStart, hOutStartEq⟩ := sound ringEval (fun _ => tStart) uStart valStart hEelimStart hValStart hOutStart
      let vStart : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval (fun _ => tStart))) (uStart i)
      have hBranchEq : ApproxEq (branchOutput T outNum outDen (fun _ => tStart) vStart) valStart := by
        unfold branchOutput
        have hDenNe := outDenDiv (fun _ => tStart) hEelimStart
        have hInv := Canonical.mul_inv_cancel _ hDenNe
        have h1 := BallValue.mul_congr (approxEq_symm hOutStartEq)
          (approxEq_refl (ofGaussian (outDen.eval (fun _ => tStart))⁻¹))
        have h2 := BallValue.mul_assoc (ofGaussian (outDen.eval (fun _ => tStart))) valStart
          (ofGaussian (outDen.eval (fun _ => tStart))⁻¹)
        have h3 := BallValue.mul_congr (approxEq_refl (ofGaussian (outDen.eval (fun _ => tStart))))
          (BallValue.mul_comm valStart (ofGaussian (outDen.eval (fun _ => tStart))⁻¹))
        have h4 := approxEq_symm (BallValue.mul_assoc (ofGaussian (outDen.eval (fun _ => tStart)))
          (ofGaussian (outDen.eval (fun _ => tStart))⁻¹) valStart)
        have h5 : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => tStart)))
            (ofGaussian (outDen.eval (fun _ => tStart))⁻¹)) (ofGaussian 1) := by
          have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => tStart)) (outDen.eval (fun _ => tStart))⁻¹
          rw [hInv] at this; exact approxEq_symm this
        exact approxEq_trans h1
          (approxEq_trans h2 (approxEq_trans h3 (approxEq_trans h4
            (approxEq_trans (BallValue.mul_congr h5 (approxEq_refl _)) (ringEval.arithmetic.one_mul valStart)))))
      have hRootBranchStart : IsZero (evalCurveMonic ringEval bringJerrardCoeffs tStart
          (branchOutput T outNum outDen (fun _ => tStart) vStart)) := by
        have hCongr : ApproxEq (evalCurveMonic ringEval bringJerrardCoeffs tStart
            (branchOutput T outNum outDen (fun _ => tStart) vStart))
            (evalBringJerrard ringEval tStart valStart) :=
          approxEq_trans (evalBringJerrard_expand ringEval tStart _)
            (approxEq_trans
              (BallValue.add_congr (ringEval.pow_congr hBranchEq 5)
                (BallValue.add_congr hBranchEq (approxEq_refl _)))
              (approxEq_symm (evalBringJerrard_expand ringEval tStart valStart)))
        exact approxEq_trans hCongr hRootStart
      -- Locate a parameter `t_k = -(1 + i) / (4 k^5)` (`k ≥ 1`) avoiding `curveLoopExceptionalPoly`:
      obtain ⟨k, hk1, hEloopEnd⟩ := exists_bjPoint_nonroot
        (curveLoopExceptionalPoly T bringJerrardCoeffs outNum outDen) hEloopStart
      -- Analytically continue the integral-tower root branch from `tStart` to `bjPoint k`:
      obtain ⟨vEnd, hVEnd, hRootEnd⟩ := transport_curve_branch_to_nonroot T hDeg bringJerrardCoeffs
        outNum outDen hEloopStart hEloopEnd vStart hVStart hRootBranchStart
      -- Specialize `(T, outNum, outDen)` at `bjPoint k` scaled by `bjScale k = k (1 - i)`:
      let Fk : RadicalFormula 0 h :=
        specializeIntegralTowerFormula T hDeg outNum outDen (fun _ => bjPoint k) (bjScale k)
      have hValidFk : Fk.tower.ValidIn ringEval.toEvalStructure Fin.elim0 vEnd :=
        validIn_specializeIntegralTower T hDeg (fun _ => bjPoint k) vEnd hVEnd
      have hOutFk : Fk.output.EvalIn ringEval.toEvalStructure (combineEnv Fin.elim0 vEnd)
          (mul (ofGaussian (bjScale k)) (branchOutput T outNum outDen (fun _ => bjPoint k) vEnd)) :=
        evalIn_specializeIntegralTowerFormula T hDeg outNum outDen (fun _ => bjPoint k) (bjScale k) vEnd
      have hDepRoot : IsZero (evalPolyInRingEval ringEval
          (depressedQuintic (-(4 * (k : Rational) ^ 4)) 2)
          (mul (ofGaussian (bjScale k)) (branchOutput T outNum outDen (fun _ => bjPoint k) vEnd))) :=
        isZero_depressed_of_bringJerrard hk1 hRootEnd
      have hEval0Pos : (0 : Rational) < (depressedQuintic (-(4 * (k : Rational) ^ 4)) 2).eval 0 := by
        rw [depressedQuintic_eval]
        have hEq : (0 : Rational) ^ 5 + -(4 * (k : Rational) ^ 4) * 0 + 2 = 2 := by ring1
        rw [hEq]; decide +kernel
      have hEval1Neg : (depressedQuintic (-(4 * (k : Rational) ^ 4)) 2).eval 1 < 0 := by
        rw [depressedQuintic_eval]
        have hEq : (1 : Rational) ^ 5 + -(4 * (k : Rational) ^ 4) * 1 + 2 =
            1 + -(4 * (k : Rational) ^ 4) + 2 := by ring1
        rw [hEq]; exact depressedQuintic_4k4_neg_at_one hk1
      exact depressed_quintic_no_constant_radicalFormula_ballValue
        (-(4 * (k : Rational) ^ 4)) 2 (depressedQuintic_4k4_irred k)
        0 1 (by decide +kernel) hEval0Pos hEval1Neg
        Fk vEnd hValidFk _ hOutFk hDepRoot

/-- Generic quantitative apartness upgrade for any 1-parameter curve family `P : CurveFamily d`:
once a formula `Phi` has been shown not to vanish at a regular point `tStart`, constructively
compute a branch-independent positive lower bound `eta > 0` with `|P(val, tStart)|² ≥ eta`. -/
private def curve_apartness_of_not_root {d h : Nat} (P : CurveFamily d)
    (Phi : RadicalFormula 1 h) (tStart : Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi P).eval (fun _ => tStart) ≠ 0)
    (hNotRoot : ∀ (uStart : Fin h → BallValue) (valStart : BallValue),
      Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian tStart) uStart →
      Phi.output.EvalIn ringEval.toEvalStructure
        (combineEnv (fun _ => ofGaussian tStart) uStart) valStart →
      ¬ IsZero (evalCurveMonic ringEval P tStart valStart)) :
    { eta : Rational // 0 < eta ∧
        ∀ (uStart : Fin h → BallValue) (valStart : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian tStart) uStart →
          Phi.output.EvalIn ringEval.toEvalStructure
            (combineEnv (fun _ => ofGaussian tStart) uStart) valStart →
          NormSqGe (evalCurveMonic ringEval P tStart valStart) eta } := by
  cases hElim : eliminateFormula.{0} Phi with
  | invalid Eelim _ hRefute =>
      refine ⟨1, by decide +kernel, fun uStart valStart hValStart hOutStart => ?_⟩
      unfold curveFormulaExceptionalPoly at hEp
      rw [hElim] at hEp
      exact False.elim (hRefute ringEval (fun _ => tStart) uStart valStart hEp hValStart hOutStart)
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv _ _ sound =>
      have hEp' : (Eelim * curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => tStart) ≠ 0 := by
        unfold curveFormulaExceptionalPoly at hEp; rwa [hElim] at hEp
      have hEelimStart : Eelim.eval (fun _ => tStart) ≠ 0 := eval_ne_zero_left_of_mul hEp'
      have hEloopStart : (curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => tStart) ≠ 0 :=
        eval_ne_zero_right_of_mul hEp'
      let resElem := curveResidualElem T P outNum outDen
      let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem))
        (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
      let aBound : Rational := max 1 (normSq tStart)
      have hAB : 1 ≤ aBound := Basic.le_max_left 1 (normSq tStart)
      have hResCNe : resDecomp.coeff.eval (fun _ => tStart) ≠ 0 := eval_ne_zero_right_of_mul hEloopStart
      let resCMin : Rational := normSq (resDecomp.coeff.eval (fun _ => tStart))
      have hResCMinPos : 0 < resCMin := normSq_pos hResCNe
      let gap : Rational := elemGap T resElem aBound resCMin
      have hGapPos : 0 < gap := elemGap_pos T resElem aBound hResCMinPos
      let denPow : Rational := normSq (outDen.eval (fun _ => tStart)) ^ d
      have hDenPowPos : 0 < denPow := rat_pow_pos (normSq_pos (outDenDiv (fun _ => tStart) hEelimStart)) d
      refine ⟨gap / denPow, div_pos_direct hGapPos hDenPowPos, fun uStart valStart hValStart hOutStart => ?_⟩
      obtain ⟨hVStart, hOutEq⟩ := sound ringEval (fun _ => tStart) uStart valStart hEelimStart hValStart hOutStart
      let vStart : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval (fun _ => tStart))) (uStart i)
      have hResEq := evalAlg_curveResidualElem ringEval T P tStart vStart hVStart
        outNum outDen valStart hOutEq
      have hResNz : ¬ IsZero (evalAlg ringEval T (fun _ => tStart) vStart resElem) := fun hResZ => by
        have hProdZ : IsZero (mul (pow (ofGaussian (outDen.eval (fun _ => tStart))) d)
            (evalCurveMonic ringEval P tStart valStart)) :=
          approxEq_trans (approxEq_symm hResEq) hResZ
        have hDenPowNz : ¬ IsZero (pow (ofGaussian (outDen.eval (fun _ => tStart))) d) := fun hZ =>
          BallValue.ofGaussian_ne_zero (outDenDiv (fun _ => tStart) hEelimStart) (ringEval.isZero_of_pow_zero hZ)
        exact hNotRoot uStart valStart hValStart hOutStart (zero_of_mul_zero_of_ne_zero hDenPowNz hProdZ)
      have hResGe : NormSqGe (evalAlg ringEval T (fun _ => tStart) vStart resElem) gap :=
        algElem_dichotomy T resElem hAB hResCMinPos (fun _ => tStart)
          (fun _ => Basic.le_max_right 1 (normSq tStart)) (le_refl _) vStart hVStart hResNz
      have hProdGe : NormSqGe (mul (evalCurveMonic ringEval P tStart valStart)
          (pow (ofGaussian (outDen.eval (fun _ => tStart))) d)) gap :=
        BallValue.NormSqGe.congr (approxEq_trans hResEq (BallValue.mul_comm _ _)) hResGe
      exact normSqGe_of_mul_normSqLe hGapPos hDenPowPos hProdGe
        (normSqLe_pow_ofGaussian (outDen.eval (fun _ => tStart)) d)

/-- **Quantitative Apartness Bring–Jerrard Unsolvability Theorem**:
Uniformly for every tower height `h`, every 1-parameter radical formula `Phi : RadicalFormula 1 h`,
and EVERY Gaussian-rational parameter `tStart` avoiding
`curveFormulaExceptionalPoly Phi bringJerrardCoeffs`, constructively compute an explicit positive
rational margin `eta > 0` (independent of branch choice) such that `|val^5 + val + tStart|² ≥ eta`
for EVERY valid `BallValue` evaluation `(u, val)` of `Phi` at `tStart`. -/
def bring_jerrard_apartness {h : Nat} (Phi : RadicalFormula 1 h)
    (tStart : Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi bringJerrardCoeffs).eval (fun _ => tStart) ≠ 0) :
    { eta : Rational // 0 < eta ∧
        ∀ (uStart : Fin h → BallValue) (valStart : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian tStart) uStart →
          Phi.output.EvalIn ringEval.toEvalStructure
            (combineEnv (fun _ => ofGaussian tStart) uStart) valStart →
          NormSqGe (evalBringJerrard ringEval tStart valStart) eta } :=
  curve_apartness_of_not_root bringJerrardCoeffs Phi tStart hEp
    (fun uStart valStart hValStart hOutStart =>
      bring_jerrard_pointwise_unsolvable Phi tStart hEp uStart valStart hValStart hOutStart)

/-- **No Zariski-Open Radical Root Branch for the Bring–Jerrard Quintic**:
For every height `h` and `Phi : RadicalFormula 1 h`, there is no nonzero exceptional polynomial
`E : BasePoly 1` outside which `Phi` validly evaluates in `BallValue` to a root of `z^5 + z + t = 0`. -/
theorem bring_jerrard_no_zariski_root_branch {h : Nat} (Phi : RadicalFormula 1 h) :
    ¬ ∃ E : BasePoly 1, E ≠ 0 ∧
      ∀ t : Canonical, E.eval (fun _ => t) ≠ 0 →
        ∃ (u : Fin h → BallValue) (val : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t) u ∧
          Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun _ => ofGaussian t) u) val ∧
          IsZero (evalBringJerrard ringEval t val) := by
  rintro ⟨Euser, hEuserNz, hRep⟩
  let Ecomb := Euser * curveFormulaExceptionalPoly Phi bringJerrardCoeffs
  have hEcombNz : Ecomb ≠ 0 :=
    basePoly_mul_ne_zero hEuserNz (curveFormulaExceptionalPoly_ne_zero Phi bringJerrardCoeffs)
  let pt := avoidBoxes Ecomb (terms_ne_nil_of_ne_zero hEcombNz)
    (fun _ => Box.unit) (fun _ => ⟨by decide, by decide⟩)
  have hEcombPt : Ecomb.eval (fun _ => pt.val 0) ≠ 0 := by
    have hEq := Ecomb.eval_congr pt.val (fun _ => pt.val 0) fun i => by
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega0)
      rw [hi]
    rw [← hEq]
    exact pt.property.2
  obtain ⟨u, val, hVal, hOut, hRoot⟩ := hRep (pt.val 0) (eval_ne_zero_left_of_mul hEcombPt)
  exact bring_jerrard_pointwise_unsolvable Phi (pt.val 0) (eval_ne_zero_right_of_mul hEcombPt)
    u val hVal hOut hRoot

/-- A 1-parameter finite radical formula `Phi : RadicalFormula 1 h` represents a local root branch
of the Bring–Jerrard quintic `z^5 + z + t = 0` on the open disk `B(center, radius)` if there exists
a nonzero exceptional locus `E : BasePoly 1` such that at every Gaussian-rational point `t` inside
the disk avoiding `E`, `Phi` has a valid `BallValue` evaluation solving `z^5 + z + t = 0`. -/
@[expose] def RepresentsLocalBringJerrardBranch {h : Nat} (Phi : RadicalFormula 1 h)
    (center : Canonical) (radius : Rational) : Prop :=
  ∃ E : BasePoly 1, E ≠ 0 ∧
    ∀ t : Canonical, normSq (t - center) < radius → E.eval (fun _ => t) ≠ 0 →
      ∃ (u : Fin h → BallValue) (val : BallValue),
        Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t) u ∧
        Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun _ => ofGaussian t) u) val ∧
        IsZero (evalBringJerrard ringEval t val)

/-- **Constructive Bring–Jerrard Unsolvability by Radicals**:
Uniformly for every tower height `h`, every 1-parameter radical formula `Phi : RadicalFormula 1 h`,
every center `center : Canonical`, and every radius `0 < radius`, `Phi` does not represent a local
root branch of the Bring–Jerrard quintic `z^5 + z + t = 0` on `B(center, radius)`. -/
theorem bring_jerrard_unsolvable_by_radicals {h : Nat} (Phi : RadicalFormula 1 h)
    (center : Canonical) {radius : Rational} (hRad : 0 < radius) :
    ¬ RepresentsLocalBringJerrardBranch Phi center radius := by
  rintro ⟨Euser, hEuserNz, hRep⟩
  let Ecomb := Euser * curveFormulaExceptionalPoly Phi bringJerrardCoeffs
  have hEcombNz : Ecomb ≠ 0 :=
    basePoly_mul_ne_zero hEuserNz (curveFormulaExceptionalPoly_ne_zero Phi bringJerrardCoeffs)
  let s := sideForRadius radius
  have hs : 0 < s := sideForRadius_pos hRad
  let pt := avoidBoxes Ecomb (terms_ne_nil_of_ne_zero hEcombNz)
    (fun _ => squareBox center hs) (fun _ => squareBox_proper center hs)
  have hNear : normSq (pt.val 0 - center) < radius :=
    lt_of_lt_of_le (normSq_sub_lt_of_squareBox hs (pt.property.1 0)) (two_mul_sideForRadius_sq_le hRad)
  have hEcombPt : Ecomb.eval (fun _ => pt.val 0) ≠ 0 := by
    have hEq := Ecomb.eval_congr pt.val (fun _ => pt.val 0) fun i => by
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega0)
      rw [hi]
    rw [← hEq]
    exact pt.property.2
  obtain ⟨u, val, hVal, hOut, hRoot⟩ := hRep (pt.val 0) hNear (eval_ne_zero_left_of_mul hEcombPt)
  exact bring_jerrard_pointwise_unsolvable Phi (pt.val 0) (eval_ne_zero_right_of_mul hEcombPt)
    u val hVal hOut hRoot

end Purelib.Algebra.Radical.BringJerrard
