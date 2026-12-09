module
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Winding.Polygon.Basic
public import Purelib.Polynomial.Winding.Polygon.Product
import Purelib.Polynomial.Winding.Edge.Product
import Purelib.Tactic.Ring
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Geometry.Rational.Affine

open Purelib.Polynomial.Dense.Gaussian.Monomial

/-!
# Positive coordinate powers on polygonal chains

Original affine edge product identities retain both endpoint corrections on
an open chain. The closed-chain certificate cancels those two corrections
and scales raw winding by the displayed positive integer power.
-/

namespace Purelib.Polynomial.Winding.Polygon.Power

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Power

/-! ## Positive coordinate powers -/

/-- The finite product data needed to build the positive coordinate power
on every edge of one closed polygon.

Its successor retains the previous exponent certificate and the next multiplication identity for the same closed vertex
list. -/
public inductive ClosedPositivePowerFormula (base : Gaussian.Basic.Canonical)
    (vertices : List Gaussian.Basic.Canonical) : Nat → Prop
  /-- The first positive power is the coordinate polynomial itself. -/ | zero :
    Power.ClosedPositivePowerFormula base vertices 0
  /-- Retain the previous power certificate and the next multiplication's closed-chain product formula. -/ | succ
    {exponent : Nat}
      (previous : Power.ClosedPositivePowerFormula base vertices exponent)
      (product : Product.ClosedProductFormula
        (Dense.Gaussian.Power.Coordinate.coordinatePositivePower exponent)
        Coordinate.coordinatePolynomial base vertices) :
      Power.ClosedPositivePowerFormula base vertices (exponent + 1)

/-- A positive coordinate quadrance floor certifies every positive power on the same actual affine edge.

The displayed clearance is that same floor raised to the original positive
exponent. The Gaussian power norm law pays it throughout the whole edge.
-/
public def edgePowerClearance (floor : Fraction.Rational) (positive : 0 < floor)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      floor ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time)) (exponent : Nat) :
    Clearance.Pair.Basic.Certificate
      (Dense.Gaussian.Path.Components.pathReal (Coordinate.coordinatePositivePower exponent) edge.1 (edge.2 - edge.1))
      (Dense.Gaussian.Path.Components.pathImag (Coordinate.coordinatePositivePower exponent) edge.1 (edge.2 - edge.1))
      { lower := 0, upper := 1, valid := by decide } where
  bound := floor ^ (exponent + 1)
  positive := Fraction.Order.Arithmetic.pow_pos_direct positive _
  lower := by
    intro time inside
    have powered := Fraction.Order.Arithmetic.pow_le_pow_direct positive.le (lower time inside) (exponent + 1)
    rewrite [← Gaussian.Power.normSq_pow] at powered
    simpa only [-eq_self, -iff_self, Dense.Gaussian.Path.Components.eval_pathReal,
      Dense.Gaussian.Path.Components.eval_pathImag, Coordinate.coordinatePositivePower_eval,
      Gaussian.Norm.Basic.normSq] using powered

/-- A positive coordinate floor constructs the product formula for one positive power and its next coordinate factor.

Both retained factors use powers of the same positive coordinate bound.
Their finite edge clearances construct the original product correction,
including its nonvanishing endpoint conditions.
-/
public theorem edgeProductFormula (floor : Fraction.Rational) (positive : 0 < floor)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      floor ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time)) (exponent : Nat) :
    Edge.Product.LineProductFormula (Coordinate.coordinatePositivePower exponent)
      Coordinate.coordinatePolynomial edge.1 (edge.2 - edge.1) 0 1 := by
  have nonzero {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      Affine.line edge.1 (edge.2 - edge.1) time ≠ 0 := by
    intro zero
    have impossible := positive.trans_le (lower time inside)
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at impossible
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) impossible
  have poweredNonzero (power : Nat) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      (Coordinate.coordinatePositivePower power).eval (Affine.line edge.1 (edge.2 - edge.1) time) ≠ 0 := by
    rewrite [Coordinate.coordinatePositivePower_eval]
    exact Gaussian.Power.pow_ne_zero_direct _ (nonzero inside) _
  exact Edge.Product.lineProductFormula_of_clearances _ _ edge.1 (edge.2 - edge.1) (by decide)
    (edgePowerClearance floor positive edge lower exponent) (edgePowerClearance floor positive edge lower 0)
    (poweredNonzero exponent ⟨Fraction.Order.Basic.le_refl _, by decide⟩)
    (poweredNonzero 0 ⟨Fraction.Order.Basic.le_refl _, by decide⟩)
    (poweredNonzero exponent ⟨by decide, Fraction.Order.Basic.le_refl _⟩)
    (poweredNonzero 0 ⟨by decide, Fraction.Order.Basic.le_refl _⟩)

/-- One uniform positive coordinate floor constructs every finite multiplication certificate on the same closed word.

Each exponent uses the original ordered edges, including the closing edge.
The common floor supplies all coordinate powers and product clearances;
no product or winding certificate is supplied separately.
-/
public theorem ClosedPositivePowerFormula.ofEdges (base : Gaussian.Basic.Canonical)
    (vertices : List Gaussian.Basic.Canonical) (floor : Fraction.Rational) (positive : 0 < floor)
    (lower : ∀ edge, edge ∈ Polygon.Chain.edges base (vertices ++ [base]) →
      ∀ time, 0 ≤ time ∧ time ≤ 1 →
        floor ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time)) (exponent : Nat) :
    ClosedPositivePowerFormula base vertices exponent := by
  induction exponent with
  | zero => exact .zero
  | succ exponent ih =>
      exact .succ ih (Product.ChainProductFormula.ofEdges _ _ base (vertices ++ [base])
        (fun edge member => edgeProductFormula floor positive edge (lower edge member) exponent))

/-- Sum the original doubled product corrections for a positive coordinate power at one retained vertex.

Exponent zero denotes the original coordinate polynomial. Each successor
adds the correction for multiplying the preceding power by that same
coordinate; the integer sum is used only at the two open-chain endpoints.
-/
@[expose] public def vertexPowerCorrection2 : Nat → Gaussian.Basic.Canonical → Int
  | 0, _ => 0
  | exponent + 1, point => vertexPowerCorrection2 exponent point +
      (Edge.Product.vertexProductCorrection2
        (Coordinate.coordinatePositivePower exponent) Coordinate.coordinatePolynomial point : Int)

/-- Every positive coordinate power has the expected open-chain winding with its actual endpoint corrections.

The original ordered affine edges retain one positive coordinate floor.
That floor constructs each finite product formula internally. Their
corrections telescope at all intermediate vertices while the original
source and terminal corrections remain in the displayed identity.
-/
public theorem chainRaw_coordinatePositivePower
    (base : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical)
    (floor : Fraction.Rational) (positive : 0 < floor)
    (lower : ∀ edge, List.Mem edge (Polygon.Chain.edges base vertices) →
      ∀ time, 0 ≤ time ∧ time ≤ 1 →
        floor ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time)) :
    ∀ (exponent : Nat),
      Basic.chainRaw (Coordinate.coordinatePositivePower exponent) base vertices =
        ((exponent + 1 : Nat) : Int) * Basic.chainRaw Coordinate.coordinatePolynomial base vertices -
          vertexPowerCorrection2 exponent base +
          vertexPowerCorrection2 exponent (Polygon.Chain.terminal base vertices) := by
  intro exponent
  induction exponent with
  | zero =>
      change Basic.chainRaw Coordinate.coordinatePolynomial base vertices =
        (1 : Int) * Basic.chainRaw Coordinate.coordinatePolynomial base vertices - 0 + 0
      ring1
  | succ exponent previous =>
      have products := Product.ChainProductFormula.ofEdges
        (Coordinate.coordinatePositivePower exponent) Coordinate.coordinatePolynomial base vertices
        (fun edge member => edgeProductFormula floor positive edge (lower edge member) exponent)
      have productWinding := Product.chainRaw_mul_of_formula
        (Coordinate.coordinatePositivePower exponent) Coordinate.coordinatePolynomial base vertices products
      change Basic.chainRaw (Coordinate.coordinatePositivePower exponent * Coordinate.coordinatePolynomial)
          base vertices =
        ((exponent + 1 + 1 : Nat) : Int) * Basic.chainRaw Coordinate.coordinatePolynomial base vertices -
          (vertexPowerCorrection2 exponent base + (Edge.Product.vertexProductCorrection2
            (Coordinate.coordinatePositivePower exponent) Coordinate.coordinatePolynomial base : Int)) +
          (vertexPowerCorrection2 exponent (Polygon.Chain.terminal base vertices) +
            (Edge.Product.vertexProductCorrection2 (Coordinate.coordinatePositivePower exponent)
              Coordinate.coordinatePolynomial (Polygon.Chain.terminal base vertices) : Int))
      rewrite [productWinding, previous]
      simp only [Algebra.NatCast.add, Nat.cast_one]
      ring1

/-- Raising every vertex path value to the displayed positive power
multiplies the raw closed-walk winding by that power.

The product identities telescope on the same closed chain. Induction on the retained exponent certificate identifies the
exact natural cast multiplying its coordinate winding. -/
public theorem closedRaw_coordinatePositivePower
    (base : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical) :
    ∀ (exponent : Nat), ClosedPositivePowerFormula base vertices exponent →
      Basic.closedRaw
          (Dense.Gaussian.Power.Coordinate.coordinatePositivePower exponent)
          base vertices =
        ((exponent + 1 : Nat) : Int) *
          Basic.closedRaw Coordinate.coordinatePolynomial base vertices := by
  intro exponent formula
  induction formula with
  | zero =>
      change Basic.closedRaw Coordinate.coordinatePolynomial
          base vertices = (1 : Int) *
            Basic.closedRaw Coordinate.coordinatePolynomial base vertices
      ring1
  | @succ exponent previous product inductionHypothesis =>
      have productWinding := Product.closedRaw_mul_of_formula
        (Dense.Gaussian.Power.Coordinate.coordinatePositivePower exponent)
        Coordinate.coordinatePolynomial base vertices product
      change Basic.closedRaw
          (Dense.Gaussian.Power.Coordinate.coordinatePositivePower exponent *
            Coordinate.coordinatePolynomial) base vertices =
        (((exponent + 1 + 1 : Nat) : Int) *
          Basic.closedRaw Coordinate.coordinatePolynomial base vertices)
      rw [productWinding, inductionHypothesis]
      simp only [Algebra.NatCast.add, Nat.cast_one]
      ring1

end Purelib.Polynomial.Winding.Polygon.Power
