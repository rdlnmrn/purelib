module

public import Purelib.Curves.Hyperelliptic.Preparation.Nodal
public import Purelib.Curves.Legendre.Degeneration
public import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Evaluation
import Purelib.Tactic.Ring

/-! Intrinsic simple-nodal hyperelliptic families and the two explicit Legendre nodal fibres. -/

public section

namespace Purelib.Curves.Hyperelliptic.Family

open Purelib.Curves.Hyperelliptic.Preparation
open Purelib.Curves.Legendre
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

set_option genInjectivity false in
/-- Intrinsic finite data for a one-parameter simple-nodal hyperelliptic degeneration.

Retains only the exact bivariate coefficients, identified critical parameter
and affine node, exact simple-node factorization (order two with squarefree
cofactor) and nonzero transverse smoothing derivative.
-/
structure SimpleNodalHyperellipticFamily where
  /-- The fixed genus of nearby smooth fibres. -/
  genus : Nat
  /-- Exact bivariate polynomial coefficients in `x` (outer) and parameter `t` (inner). -/
  coefficients : GaussianBivariate
  /-- The critical parameter value of the nodal fibre. -/
  criticalParameter : Canonical
  /-- The affine spatial coordinate of the unique simple node. -/
  nodePoint : Canonical
  /-- Fixed odd (`2g + 1`) or even (`2g + 2`) outer degree shape. -/
  degreeShape :
    coefficients.coeffs.length - 1 = 2 * genus + 1 ∨
      coefficients.coeffs.length - 1 = 2 * genus + 2
  /-- The leading coefficient survives specialization at the critical parameter. -/
  leading_nonzero : (coefficients.coeffs.headD 0).eval criticalParameter ≠ 0
  /-- Exact order-two node with squarefree cofactor on the critical fibre. -/
  node : Nodal.Node (atInner criticalParameter coefficients) genus nodePoint
  /-- Nonzero transverse smoothing derivative at the node. -/
  transverse : Nodal.smoothingDerivative coefficients criticalParameter nodePoint ≠ 0

namespace SimpleNodalHyperellipticFamily

/-- The exact specialized polynomial on the critical fibre. -/
@[expose] def criticalPolynomial (family : SimpleNodalHyperellipticFamily) :
    CoefficientPolynomial :=
  atInner family.criticalParameter family.coefficients

/-- The critical fibre factors through `(x - nodePoint)^2` and its retained squarefree cofactor. -/
theorem critical_eval (family : SimpleNodalHyperellipticFamily) (point : Canonical) :
    family.criticalPolynomial.eval point =
      (point - family.nodePoint) ^ 2 * family.node.power.quotient.eval point :=
  family.node.eval point

/-- The retained cofactor does not vanish at the node. -/
theorem cofactor_nonzero (family : SimpleNodalHyperellipticFamily) :
    family.node.power.quotient.eval family.nodePoint ≠ 0 :=
  family.node.power.quotient_nonzero

end SimpleNodalHyperellipticFamily

/-- The exact bivariate Legendre polynomial `x^3 - (1 + λ) x^2 + λ x` over `GaussianBivariate`. -/
@[expose] def legendreBivariate : GaussianBivariate :=
  ⟨[DensePolynomial.constant 1, ⟨[-1, -1]⟩, ⟨[1, 0]⟩, 0]⟩

set_option genInjectivity false in
/-- Intrinsic data for either labelled Legendre nodal collision (`λ = 0` or `λ = 1`).

Unlike a transverse simple node (winding `1`), the Legendre parameter `λ` has
vanishing first smoothing derivative and computed smoothing-parameter winding
`2` (`Degeneration.smoothing_winding`), which drives the squared twist action.
-/
structure LegendreNodalFamily (site : Fin 2) where
  /-- Exact node certificate at `Degeneration.criticalValue site`. -/
  node : Nodal.Node (atInner (Degeneration.criticalValue site) legendreBivariate) 1
    (Degeneration.criticalValue site)
  /-- The labelled parameter derivative vanishes at the node. -/
  nontransverse :
    Nodal.smoothingDerivative legendreBivariate (Degeneration.criticalValue site)
      (Degeneration.criticalValue site) = 0
  /-- Computed smoothing-parameter winding around the critical value is two. -/
  smoothingWinding : Nat
  /-- The retained smoothing winding equals two. -/
  smoothingWinding_eq : smoothingWinding = 2

/-- Construct the squarefree certificate for a monic linear polynomial `x - c`. -/
private def linearSquarefree (root : Canonical)
    (nonzero : (Gaussian.LinearFactor.linearFactor root).isZero = false) :
    Gaussian.Squarefree.Basic.SquarefreeCertificate (Gaussian.LinearFactor.linearFactor root) :=
  Gaussian.Squarefree.Evaluation.ofEvalBezoutUnit (Gaussian.LinearFactor.linearFactor root)
    nonzero 1 Purelib.Data.Gaussian.BoundaryCanonical.one_ne_zero 0 (DensePolynomial.constant 1) (by
      intro point
      have d_eq : (Gaussian.GCD.derivative (Gaussian.LinearFactor.linearFactor root)).eval point = 1 := by
        change (Derivative.derivative (Gaussian.LinearFactor.linearFactor root)).eval point = 1
        rw [Derivative.eval_derivative]
        change (0 * point + 0) * point + (0 * point + 1) = 1
        ring1
      have z_eq : (0 : CoefficientPolynomial).eval point = 0 := rfl
      have o_eq : (DensePolynomial.constant (1 : Canonical)).eval point = 1 := by
        change 0 * point + 1 = 1; ring1
      rw [z_eq, o_eq, d_eq]
      ring1)

/-- Assemble the intrinsic `LegendreNodalFamily` at either critical site from its cofactor root. -/
private def mkLegendreNodal (site : Fin 2) (cofactorRoot : Canonical)
    (cofactorNonzero : (Gaussian.LinearFactor.linearFactor cofactorRoot).isZero = false)
    (quotientNonzero :
      (Gaussian.LinearFactor.linearFactor cofactorRoot).eval (Degeneration.criticalValue site) ≠ 0)
    (identity : Gaussian.Factorization.Identity.ProductIdentity
      (atInner (Degeneration.criticalValue site) legendreBivariate)
      (Power.power (Gaussian.LinearFactor.linearFactor (Degeneration.criticalValue site)) 2)
      (Gaussian.LinearFactor.linearFactor cofactorRoot))
    (degreeOdd : (atInner (Degeneration.criticalValue site) legendreBivariate).natDegree = 2 * 1 + 1)
    (nontransverse :
      Nodal.smoothingDerivative legendreBivariate (Degeneration.criticalValue site)
        (Degeneration.criticalValue site) = 0) :
    LegendreNodalFamily site :=
  let power : Gaussian.LinearFactor.RootPower
      (atInner (Degeneration.criticalValue site) legendreBivariate) (Degeneration.criticalValue site) :=
    { order := 2
      factor := Power.power (Gaussian.LinearFactor.linearFactor (Degeneration.criticalValue site)) 2
      factor_eq := rfl
      quotient := Gaussian.LinearFactor.linearFactor cofactorRoot
      quotient_nonzero := quotientNonzero
      identity := identity
      order_le := degreeOdd ▸ Nat.le_succ 2 }
  let node : Nodal.Node (atInner (Degeneration.criticalValue site) legendreBivariate) 1
      (Degeneration.criticalValue site) :=
    { degreeShape := .odd degreeOdd
      power := power
      order_eq := rfl
      cofactorSquarefree := linearSquarefree cofactorRoot cofactorNonzero }
  ⟨node, nontransverse, 2, rfl⟩

/-- Construct the intrinsic `LegendreNodalFamily` at site `0` (`λ = 0`). -/
private def legendreNodalZero : LegendreNodalFamily 0 :=
  mkLegendreNodal 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [Nodal.smoothingDerivative_eq]; decide +kernel)

/-- Construct the intrinsic `LegendreNodalFamily` at site `1` (`λ = 1`). -/
private def legendreNodalOne : LegendreNodalFamily 1 :=
  mkLegendreNodal 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [Nodal.smoothingDerivative_eq]; decide +kernel)

/-- Construct the intrinsic `LegendreNodalFamily` at `site = 0` or `site = 1`. -/
def legendreNodalFamily (site : Fin 2) : LegendreNodalFamily site :=
  match site with
  | ⟨0, _⟩ => legendreNodalZero
  | ⟨1, _⟩ => legendreNodalOne

end Purelib.Curves.Hyperelliptic.Family

end
