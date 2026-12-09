module

public import Purelib.Polynomial.Winding.Polygon.Product
public import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Polynomial.Winding.Edge.Constant
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Constant factors on open polynomial-image chains

One retained nonzero constant and the actual edge clearances construct the
original product formulas. Their two endpoint corrections remain visible
on an open word.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Product

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- A nonzero constant polynomial has zero raw winding along every ordered affine chain.

Each occurrence retains its original endpoints. The existing constant-edge
formula applies separately even to stationary and repeated segments.
-/
private theorem chainRaw_constant (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0) :
    ∀ (start : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical),
      Winding.Polygon.Basic.chainRaw (Constants.gaussianConstant scalar) start vertices = 0
  | _, [] => rfl
  | start, finish :: remaining => by
      change (Path.Segment.segment (Constants.gaussianConstant scalar) start finish).doubledWinding +
        Winding.Polygon.Basic.chainRaw (Constants.gaussianConstant scalar) finish remaining = 0
      rewrite [chainRaw_constant scalar nonzero finish remaining]
      have edge := Edge.Constant.gaussianConstant_edge_winding_zero nonzero start (finish - start) 0 1
      exact (congrArg (fun value : Int => value + 0) edge).trans (by rfl)

namespace ChainProductFormula

/-- Actual edge clearances construct the original product telescope with a fixed nonzero right factor.

The same constant supplies its positive quadrance on every interval.
Both polynomial endpoint witnesses are derived from the supplied edge
clearance; no product or winding certificate is supplied by the caller.
-/
private theorem constant_right (polynomial : CoefficientPolynomial)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0)
    (start : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical)
    (clearances : ∀ edge, List.Mem edge (Polygon.Chain.edges start vertices) →
      Clearance.Pair.Basic.Certificate
        (Path.Components.pathReal polynomial edge.1 (edge.2 - edge.1))
        (Path.Components.pathImag polynomial edge.1 (edge.2 - edge.1))
        { lower := 0, upper := 1, valid := by decide }) :
    ChainProductFormula polynomial (Constants.gaussianConstant scalar) start vertices := by
  apply ChainProductFormula.ofEdges
  intro edge member
  let original := clearances edge member
  let fixed : Clearance.Pair.Basic.Certificate
      (Path.Components.pathReal (Constants.gaussianConstant scalar) edge.1 (edge.2 - edge.1))
      (Path.Components.pathImag (Constants.gaussianConstant scalar) edge.1 (edge.2 - edge.1))
      { lower := 0, upper := 1, valid := by decide } :=
    { bound := Gaussian.Norm.Basic.normSq scalar
      positive := Gaussian.Norm.Basic.normSq_pos nonzero
      lower := by
        intro time _inside
        rewrite [Path.Components.eval_pathReal, Path.Components.eval_pathImag,
          Constants.gaussianConstant_eval]
        exact Rat.Fraction.Order.Basic.le_refl _ }
  have sourceNonzero (time : Rat.Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      polynomial.eval (Affine.line edge.1 (edge.2 - edge.1) time) ≠ 0 := by
    intro zero
    have bounded := original.positive.trans_le (original.lower time inside)
    rewrite [Path.Components.eval_pathReal, Path.Components.eval_pathImag, zero] at bounded
    change (0 : Rat.Fraction.Rational) < 0 ^ 2 + 0 ^ 2 at bounded
    have scalarZero : (0 : Rat.Fraction.Rational) ^ 2 + 0 ^ 2 = 0 := by decide
    exact (by decide : ¬ (0 : Rat.Fraction.Rational) < 0) (bounded.trans_eq scalarZero)
  exact Edge.Product.lineProductFormula_of_clearances polynomial (Constants.gaussianConstant scalar)
    edge.1 (edge.2 - edge.1) (by decide) original fixed
    (sourceNonzero 0 ⟨Rat.Fraction.Order.Basic.le_refl _, by decide⟩)
    (by rewrite [Constants.gaussianConstant_eval]; exact nonzero)
    (sourceNonzero 1 ⟨by decide, Rat.Fraction.Order.Basic.le_refl _⟩)
    (by rewrite [Constants.gaussianConstant_eval]; exact nonzero)

end ChainProductFormula

/-- Multiplying an open polynomial-image word by a nonzero constant retains exactly its endpoint corrections.

The constant contributes zero raw winding. The original product formulas
are constructed from the actual edge clearances, so the displayed start
and terminal corrections are the only remaining multiplication terms.
-/
theorem chainRaw_mul_constant (polynomial : CoefficientPolynomial)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0)
    (start : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical)
    (clearances : ∀ edge, List.Mem edge (Polygon.Chain.edges start vertices) →
      Clearance.Pair.Basic.Certificate
        (Path.Components.pathReal polynomial edge.1 (edge.2 - edge.1))
        (Path.Components.pathImag polynomial edge.1 (edge.2 - edge.1))
        { lower := 0, upper := 1, valid := by decide }) :
    Winding.Polygon.Basic.chainRaw (polynomial * Constants.gaussianConstant scalar) start vertices =
      Winding.Polygon.Basic.chainRaw polynomial start vertices -
        (Edge.Product.vertexProductCorrection2 polynomial (Constants.gaussianConstant scalar) start : Int) +
          Edge.Product.vertexProductCorrection2 polynomial (Constants.gaussianConstant scalar)
            (Polygon.Chain.terminal start vertices) := by
  have product := chainRaw_mul_of_formula polynomial (Constants.gaussianConstant scalar) start vertices
    (ChainProductFormula.constant_right polynomial scalar nonzero start vertices clearances)
  rewrite [chainRaw_constant scalar nonzero] at product
  exact product.trans (by ring1)

/-- A nonzero left constant times the same polynomial word retains the original right-factor endpoint corrections.

Both actual multiplication outputs satisfy their own normalization
readbacks. Finite Gaussian coefficient extensionality identifies them
pointwise; the original right-constant formula then supplies the two
unchanged endpoint corrections on the same ordered word.
-/
theorem chainRaw_constant_mul (polynomial : CoefficientPolynomial)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0)
    (start : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical)
    (clearances : ∀ edge, List.Mem edge (Polygon.Chain.edges start vertices) →
      Clearance.Pair.Basic.Certificate
        (Path.Components.pathReal polynomial edge.1 (edge.2 - edge.1))
        (Path.Components.pathImag polynomial edge.1 (edge.2 - edge.1))
        { lower := 0, upper := 1, valid := by decide }) :
    Winding.Polygon.Basic.chainRaw (Constants.gaussianConstant scalar * polynomial) start vertices =
      Winding.Polygon.Basic.chainRaw polynomial start vertices -
        (Edge.Product.vertexProductCorrection2 polynomial (Constants.gaussianConstant scalar) start : Int) +
          Edge.Product.vertexProductCorrection2 polynomial (Constants.gaussianConstant scalar)
            (Polygon.Chain.terminal start vertices) := by
  have commuted : Constants.gaussianConstant scalar * polynomial =
      polynomial * Constants.gaussianConstant scalar := by
    apply Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_mul _ _) (DensePolynomial.normalize_mul _ _)
    intro point
    simpa only [-eq_self, -iff_self, DensePolynomial.eval_mul, Constants.gaussianConstant_eval] using
      (Gaussian.Basic.mul_comm scalar (polynomial.eval point))
  exact (congrArg (fun value : CoefficientPolynomial => Winding.Polygon.Basic.chainRaw value start vertices)
    commuted).trans (chainRaw_mul_constant polynomial scalar nonzero start vertices clearances)

end Purelib.Polynomial.Winding.Polygon.Product
