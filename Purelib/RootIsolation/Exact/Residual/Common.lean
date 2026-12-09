module

public import Purelib.RootIsolation.Exact.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Clearance.Box.Boundary.Factor
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Simultaneously small polynomial residuals characterize common-factor winding in a rectangle. -/

public section

namespace Purelib.RootIsolation.Exact

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic Fraction.Order.Field
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Factorization.Identity
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)

variable {p g t : CoefficientPolynomial} {box : Box}

/-- On a zero-winding box the certified boundary floor bounds the residual on the whole closed rectangle. -/
theorem boundary_floor_of_zero_winding (clear : BoundaryClearance p box)
    (zero : quadrupledBoxWinding p box = 0) {z : Canonical} (inside : box.Contains z) :
    clear.bound ≤ (p.eval z).normSq := by
  apply le_of_not_gt
  intro small
  have four := winding_ge_four_of_small_residual clear inside small
  rw [zero] at four
  exact (by decide : ¬ (4 : Int) ≤ 0) four

/-- A single rational tolerance controls multiplication by the values of a fixed polynomial
throughout a closed box. -/
theorem product_tolerance (p : CoefficientPolynomial) (box : Box) {ε : Rational} (positive : 0 < ε) :
    ∃ δ : Rational, 0 < δ ∧ ∀ z : Canonical, box.Contains z → ∀ v : Canonical,
      v.normSq < δ → (v * p.eval z).normSq < ε := by
  let M := Dense.Gaussian.Bounds.Box.denseEvalNormMajorant p box
  have mp := Dense.Gaussian.Bounds.Box.denseEvalNormMajorant_pos p box
  refine ⟨ε / M, div_pos_direct positive mp, fun z inside v small => ?_⟩
  have bound := Dense.Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormMajorant p inside
  rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical] at bound
  rw [Canonical.normSq_mul]
  exact (mul_le_mul_of_nonneg_left_direct bound (Canonical.normSq_nonneg v)).trans_lt ((lt_div_iff_pos mp).mp small)

/-- In a winding-one region, a factor of nonzero winding has arbitrarily small residual
wherever the original polynomial is sufficiently small. Its complementary factor has
a uniform positive floor on the entire rectangle. -/
theorem factor_tolerance (proper : box.Proper) (clear : BoundaryClearance p box)
    (one : quadrupledBoxWinding p box = 4) (factor : ProductIdentity p g t)
    (nonzero : quadrupledBoxWinding g box ≠ 0) {ε : Rational} (positive : 0 < ε) :
    ∃ δ : Rational, 0 < δ ∧ ∀ z : Canonical, box.Contains z →
      (p.eval z).normSq < δ → (g.eval z).normSq < ε := by
  let tc := clear.ofFactor (factorization_swap factor)
  have zero := (factor_windings_of_nonzero proper clear one factor nonzero).2
  refine ⟨ε * tc.bound, mul_pos_direct positive tc.positive, fun z inside small => ?_⟩
  rw [eval_factorization factor z, Canonical.normSq_mul] at small
  have floor := boundary_floor_of_zero_winding tc zero inside
  exact lt_of_mul_lt_mul_right_direct
    ((mul_le_mul_of_nonneg_left_direct floor (Canonical.normSq_nonneg (g.eval z))).trans_lt small) tc.positive

/-- For every positive tolerance a single strict interior rational point makes both residual quadrances small. -/
@[expose] def CommonResidual (p q : CoefficientPolynomial) (box : Box) : Prop :=
  ∀ ε : Rational, 0 < ε → ∃ z : Canonical, box.StrictContains z ∧ (p.eval z).normSq < ε ∧ (q.eval z).normSq < ε

private theorem norm_sum_lt {u v : Canonical} {bound : Rational}
    (hu : u.normSq < bound / 4) (hv : v.normSq < bound / 4) : (u + v).normSq < bound := by
  have triangle := Purelib.Data.Gaussian.Norm.Bounds.normSq_add_le_two u v
  rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical, Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical,
    Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical] at triangle
  have sum := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) (add_lt_add_direct hu hv)
  have cancel : 2 * (bound / 4 + bound / 4) = bound :=
    (show 2 * (bound / 4 + bound / 4) = (bound / 4) * 4 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact triangle.trans_lt (sum.trans_eq cancel)

/-- Common small residuals are equivalent to nonzero winding of the Gaussian gcd. Both
directions use exact polynomial identities and finite box majorants. -/
theorem gcd_winding_iff (p q : CoefficientPolynomial) (proper : box.Proper)
    (clear : BoundaryClearance (Dense.Gaussian.GCD.extendedGCD p q).gcd box) :
    quadrupledBoxWinding (Dense.Gaussian.GCD.extendedGCD p q).gcd box ≠ 0 ↔ CommonResidual p q box := by
  let d := Dense.Gaussian.GCD.extendedGCD p q
  constructor
  · intro nonzero ε ep
    obtain ⟨a, ap, smallP⟩ := product_tolerance d.pFactor box ep
    obtain ⟨b, bp, smallQ⟩ := product_tolerance d.qFactor box ep
    obtain ⟨z, inside, small⟩ := exists_small_residual proper clear nonzero (Fraction.Order.Basic.lt_min ap bp)
    refine ⟨z, inside, ?_, ?_⟩
    · rw [d.pIdentity]
      exact smallP z inside.contains _ (small.trans_le (Fraction.Order.Basic.min_le_left _ _))
    · rw [d.qIdentity]
      exact smallQ z inside.contains _ (small.trans_le (Fraction.Order.Basic.min_le_right _ _))
  · intro common zero
    let ε := clear.bound / 4
    have ep : 0 < ε := div_pos_direct clear.positive (by decide)
    obtain ⟨a, ap, smallP⟩ := product_tolerance d.left box ep
    obtain ⟨b, bp, smallQ⟩ := product_tolerance d.right box ep
    obtain ⟨z, inside, l, r⟩ := common _ (Fraction.Order.Basic.lt_min ap bp)
    have sl := smallP z inside.contains _ (l.trans_le (Fraction.Order.Basic.min_le_left _ _))
    have sr := smallQ z inside.contains _ (r.trans_le (Fraction.Order.Basic.min_le_right _ _))
    have small : (d.gcd.eval z).normSq < clear.bound := by
      rw [d.identity, mul_comm (d.left.eval z), mul_comm (d.right.eval z)]
      exact norm_sum_lt sl sr
    exact small.not_ge (boundary_floor_of_zero_winding clear zero inside.contains)

end Purelib.RootIsolation.Exact

end
