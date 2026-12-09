module

public import Purelib.Geometry.Rational.Box.Polynomial.Integral.Subdivision
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Integral programs for the actual coordinate restrictions of a source -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {horizontal vertical : Sparse Rational 2}

/-- Restrict the original boundary cache to the two child boxes.

The original exterior coefficient restrictions are reused. The only new
coefficient restriction is the shared cut bank, used in opposite directions
by the two children.
-/
public def cut (parent : PolynomialBoundary box horizontal vertical) (split : CoordinateCut box) :
    (index : Fin 2) → PolynomialBoundary (split.child index) horizontal vertical :=
  match split with
  | .vertical coordinate _ =>
    let bank := Sparse.vertical coordinate vertical
    Fin.cases ⟨parent.bottom, bank, parent.top, parent.left,
        ⟨parent.bottom_eq, rfl, parent.top_eq, parent.left_eq⟩⟩
      (fun _ => ⟨parent.bottom, parent.right, parent.top, bank,
        ⟨parent.bottom_eq, parent.right_eq, parent.top_eq, rfl⟩⟩)
  | .horizontal coordinate _ =>
    let bank := Sparse.horizontal coordinate horizontal
    Fin.cases ⟨parent.bottom, parent.right, bank, parent.left,
        ⟨parent.bottom_eq, parent.right_eq, rfl, parent.left_eq⟩⟩
      (fun _ => ⟨bank, parent.right, parent.top, parent.left,
        ⟨rfl, parent.right_eq, parent.top_eq, parent.left_eq⟩⟩)

namespace Family.Integrates

variable {horizontal vertical : Nat → Sparse Rational 2}
  {family : Family (box := box) horizontal vertical}
  {integrand : Canonical → Rational} {scale : Rational} {parent : CachedProgram}

/-- Build the exact child integrator from the original parent and same source coefficient residuals.

The child uses original coordinates and the same original coefficient family.
Its scale pays both pointwise residuals and the exact local curl moment
movement. Its initial model, sample and center bound are retained by the
ordinary cached boundary-family program.
-/
public def cutProgram (integrates : Integrates family integrand scale parent) (split : CoordinateCut box)
    (index : Fin 2) :
    { child : CachedProgram // Integrates (fun depth => (family depth).cut split index) integrand scale child } := by
  let child := split.child index
  let area := (child.xUpper - child.xLower) * (child.yUpper - child.yLower)
  let movement := 16 * scale * area ^ 2
  let allowance := scale + movement
  let pieces : Family (box := child) horizontal vertical := fun depth => (family depth).cut split index
  have movementNonnegative : 0 ≤ movement :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) integrates.nonnegative)
      (Arithmetic.sq_nonneg_direct area)
  have paid : scale ≤ allowance := by
    change scale ≤ scale + movement
    simpa only [zero_add, add_comm movement scale] using Arithmetic.add_le_add_right_direct movementNonnegative scale
  have nonnegative : 0 ≤ allowance := integrates.nonnegative.trans paid
  have residual depth point inside :=
    integrates.residual depth point ((split.child_refines index).contains inside)
  have coherent : Coherent pieces allowance := by
    intro earlier later order
    have controlled := coherent_of_residual pieces integrand scale integrates.nonnegative residual order
    apply controlled.trans
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    have movementPaid : movement ≤ allowance := by
      change movement ≤ scale + movement
      simpa only [zero_add] using Arithmetic.add_le_add_right_direct integrates.nonnegative movement
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct movementPaid (Arithmetic.pow_nonneg_direct (by decide) _)
  let retained := program pieces allowance nonnegative coherent
  exact ⟨retained, ofProgram pieces integrand scale integrates.nonnegative allowance nonnegative coherent paid
    retained rfl residual⟩

end Family.Integrates

end Purelib.Geometry.Rational.Box.PolynomialBoundary
