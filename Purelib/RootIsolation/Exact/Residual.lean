module

public import Purelib.RootIsolation.Exact.PolynomialCount
import Purelib.RootIsolation.Subdivision.Raw.Request
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.Polynomial.Winding.Affine.Interior
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Clearance.Box.Boundary.Factor
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega

/-! Rational residual samples and winding comparison for nested complex rectangles. -/

public section

namespace Purelib.RootIsolation.Exact

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Winding.Box
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)
open Purelib.Polynomial.Winding.Affine.Interior (strictContains_of_winding_ne_zero)

variable {p : CoefficientPolynomial} {box : Box}

/-- Nonzero winding provides a rational point strictly inside the original box with
residual quadrance below any prescribed positive rational. The subdivision stops at a
squared diagonal computed from the tolerance and the polynomial's Horner bound. -/
theorem exists_small_residual (proper : box.Proper) (clear : BoundaryClearance p box)
    (w : quadrupledBoxWinding p box ≠ 0) {ε : Rational} (positive : 0 < ε) :
    ∃ z : Canonical, box.StrictContains z ∧ (p.eval z).normSq < ε := by
  have nz := clear.isZero_false
  have deg := degree_pos_of_winding nz w
  let elim := Elimination.Axis.Separated.separatedAxisEliminationCertificate p nz deg
  let state : State.Raw.RawWindingState p box := ⟨box, Box.refines_refl _, proper, clear, w⟩
  let goal := min ε clear.bound / 2
  have minPos := Fraction.Order.Basic.lt_min positive clear.positive
  have gp : 0 < goal := Fraction.Order.Field.div_pos_direct minPos (by decide)
  let L := Dense.Gaussian.Bounds.Box.denseLipschitzBound p box
  have lp := Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos p box
  let next := Subdivision.Raw.Request.refineTo elim state (goal / L)
  have diag := Subdivision.Raw.Request.refineTo_diagonalSq_le elim state (Fraction.Order.Field.div_pos_direct gp lp)
  have cap := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct diag lp.le
  have bound : Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound p box next.box ≤ goal := by
    change L * next.box.diagonalSq ≤ goal
    exact cap.trans_eq ((mul_comm L (goal / L)).trans (Fraction.Field.div_mul_cancel_of_ne _ _ lp.ne'))
  have residual := Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero
    p deg next.refinesAmbient next.proper next.rawWinding_ne
  rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical] at residual
  have small := (residual.trans bound).trans_lt (Fraction.Order.Field.half_lt_self minPos)
  have contained := next.refinesAmbient.contains next.box.contains_anchor
  exact ⟨_, clear.strictContains_of_small contained (small.trans_le (Fraction.Order.Basic.min_le_right _ _)),
    small.trans_le (Fraction.Order.Basic.min_le_left _ _)⟩

/-- A clear rectangle containing a nonzero-winding clear subbox has winding at least four.
The statement includes repeated roots and factors of arbitrary degree. -/
theorem winding_ge_four_of_nested {inner outer : Box} (ip : inner.Proper)
    (ic : BoundaryClearance p inner) (oc : BoundaryClearance p outer)
    (nested : inner.Refines outer) (nonzero : quadrupledBoxWinding p inner ≠ 0) :
    4 ≤ quadrupledBoxWinding p outer := by
  obtain ⟨z, inside, small⟩ := exists_small_residual ip ic nonzero oc.positive
  exact winding_ge_four_of_small_residual oc (nested.contains inside.contains) small

/-- In a winding-one box, every sufficiently small residual lies inside each nested
clear box of nonzero winding. Both original boundary floors suffice, even for repeated roots
of the perturbed polynomial. -/
theorem inside_nested_of_small_residual {inner outer : Box} (ip : inner.Proper)
    (ic : BoundaryClearance p inner) (oc : BoundaryClearance p outer) (nested : inner.Refines outer)
    (innerWinding : quadrupledBoxWinding p inner ≠ 0) (outerWinding : quadrupledBoxWinding p outer = 4)
    {z : Canonical} (inside : outer.Contains z) (smallInner : (p.eval z).normSq < ic.bound)
    (smallOuter : (p.eval z).normSq < oc.bound) : inner.StrictContains z := by
  have strict := oc.strictContains_of_small inside smallOuter
  have op : outer.Proper := ⟨strict.1.trans strict.2.1, strict.2.2.1.trans strict.2.2.2⟩
  let shifted := p + DensePolynomial.constant (-(p.eval z))
  obtain ⟨⟨ci⟩, wi⟩ := subtract_constant ip ic smallInner
  obtain ⟨⟨co⟩, wo⟩ := subtract_constant op oc smallOuter
  have root : shifted.eval z = 0 := by rw [DensePolynomial.eval_add, DensePolynomial.eval_constant, add_neg_cancel]
  have factors := Dense.Gaussian.Factorization.Identity.of_root root
  have swap := Dense.Gaussian.Factorization.Identity.factorization_swap factors
  have innerSum := Product.quadrupledBoxWinding_of_productIdentity
    inner ip factors (ci.ofFactor factors) (ci.ofFactor swap)
  have outerSum := Product.quadrupledBoxWinding_of_productIdentity
    outer op factors (co.ofFactor factors) (co.ofFactor swap)
  rw [wo, outerWinding, Affine.quadrupledBoxWinding_translatedCoordinate
    z strict.1 strict.2.1 strict.2.2.1 strict.2.2.2] at outerSum
  apply strictContains_of_winding_ne_zero z ip (ci.ofFactor factors)
  intro zero
  rw [wi, zero, Int.zero_add] at innerSum
  have pos := winding_ge_four_of_nested ip (ci.ofFactor swap) (co.ofFactor swap) nested
    (fun h => innerWinding (innerSum.trans h))
  omega0

end Purelib.RootIsolation.Exact

end
