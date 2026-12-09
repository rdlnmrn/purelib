module

public import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exact polynomial Green on an original rational box

The retained four polynomial restrictions follow the actual original lower,
right, upper and left sides. Their endpoint parameters retain that positive
boundary order, including the descending upper and left sides. The original
coefficient FTC identifies their exact sum with the original polynomial curl
moment on the same original box.
-/

public section

namespace Purelib.Geometry.Rational.Box

open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data

set_option genInjectivity false in
/-- The specification equalities retained by a `PolynomialBoundary`. -/
structure PolynomialBoundaryLaws (box : Box) (horizontal vertical : Sparse Rational 2)
    (bottom right top left : CoefficientPolynomial) : Prop where
  /-- The bottom cache is the actual original lower-side restriction. -/
  bottom_eq : bottom = Sparse.horizontal box.yLower horizontal
  /-- The right cache is the actual original right-side restriction. -/
  right_eq : right = Sparse.vertical box.xUpper vertical
  /-- The top cache is the actual original upper-side restriction. -/
  top_eq : top = Sparse.horizontal box.yUpper horizontal
  /-- The left cache is the actual original left-side restriction. -/
  left_eq : left = Sparse.vertical box.xLower vertical

set_option genInjectivity false in
/-- Cached actual side polynomials of the same original rational box and original polynomial one-form components.

Each cached restriction is indexed by the original box and component tables.
The four sides use their actual original coordinate lines; their orientation
is supplied by the original endpoint order in the integral reading.
-/
structure PolynomialBoundary (box : Box) (horizontal vertical : Sparse Rational 2) where
  /-- The retained original horizontal component on the lower side. -/
  bottom : CoefficientPolynomial
  /-- The retained original vertical component on the right side. -/
  right : CoefficientPolynomial
  /-- The retained original horizontal component on the upper side. -/
  top : CoefficientPolynomial
  /-- The retained original vertical component on the left side. -/
  left : CoefficientPolynomial
  /-- The retained specification equalities for the four side restrictions. -/
  laws : PolynomialBoundaryLaws box horizontal vertical bottom right top left

constructive_injectivity PolynomialBoundary

namespace PolynomialBoundary

/-- The bottom cache is the actual original lower-side restriction. -/
theorem bottom_eq {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.bottom = Sparse.horizontal box.yLower horizontal :=
  boundary.laws.bottom_eq

/-- The right cache is the actual original right-side restriction. -/
theorem right_eq {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.right = Sparse.vertical box.xUpper vertical :=
  boundary.laws.right_eq

/-- The top cache is the actual original upper-side restriction. -/
theorem top_eq {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.top = Sparse.horizontal box.yUpper horizontal :=
  boundary.laws.top_eq

/-- The left cache is the actual original left-side restriction. -/
theorem left_eq {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.left = Sparse.vertical box.xLower vertical :=
  boundary.laws.left_eq

/-- Compute the actual four original side restrictions once and retain their original box and component identities. -/
@[expose] def ofPolynomials (box : Box) (horizontal vertical : Sparse Rational 2) :
    PolynomialBoundary box horizontal vertical :=
  let bottom := Sparse.horizontal box.yLower horizontal
  let right := Sparse.vertical box.xUpper vertical
  let top := Sparse.horizontal box.yUpper horizontal
  let left := Sparse.vertical box.xLower vertical
  ⟨bottom, right, top, left, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Read the exact integral on the four actual original side occurrences in their original positive boundary order. -/
@[expose] def integral {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) : Canonical :=
  Integral.definiteIntegral boundary.bottom ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩ +
    Integral.definiteIntegral boundary.right ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ +
      Integral.definiteIntegral boundary.top ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩ +
        Integral.definiteIntegral boundary.left ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩

/-- The actual retained lower-side polynomial reads the original component at the actual original coordinate point. -/
theorem bottom_eval {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (abscissa : Rational) :
    GaussianEvaluation.eval boundary.bottom ⟨abscissa, 0⟩ =
      ⟨Sparse.eval (fun index => if index.val = 0 then abscissa else box.yLower) horizontal, 0⟩ := by
  rewrite [boundary.bottom_eq]
  exact Sparse.horizontal_eval box.yLower abscissa horizontal

/-- The actual retained right-side polynomial reads the original component at the actual original coordinate point. -/
theorem right_eval {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (ordinate : Rational) :
    GaussianEvaluation.eval boundary.right ⟨ordinate, 0⟩ =
      ⟨Sparse.eval (fun index => if index.val = 0 then box.xUpper else ordinate) vertical, 0⟩ := by
  rewrite [boundary.right_eq]
  exact Sparse.vertical_eval box.xUpper ordinate vertical

/-- The actual retained upper-side polynomial reads the original component at the actual original coordinate point. -/
theorem top_eval {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (abscissa : Rational) :
    GaussianEvaluation.eval boundary.top ⟨abscissa, 0⟩ =
      ⟨Sparse.eval (fun index => if index.val = 0 then abscissa else box.yUpper) horizontal, 0⟩ := by
  rewrite [boundary.top_eq]
  exact Sparse.horizontal_eval box.yUpper abscissa horizontal

/-- The actual retained left-side polynomial reads the original component at the actual original coordinate point. -/
theorem left_eval {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (ordinate : Rational) :
    GaussianEvaluation.eval boundary.left ⟨ordinate, 0⟩ =
      ⟨Sparse.eval (fun index => if index.val = 0 then box.xLower else ordinate) vertical, 0⟩ := by
  rewrite [boundary.left_eq]
  exact Sparse.vertical_eval box.xLower ordinate vertical

/-- The same retained actual boundary integral equals the exact original polynomial curl moment.

The four cached restrictions are consumed at their actual original ordered
endpoints. Coefficient FTC and the original sparse derivative moments prove
the equality, including descending top and left sides and degenerate boxes.
-/
theorem green {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) : boundary.integral =
      ⟨Sparse.rectangleIntegral box
        (Sparse.sub (Sparse.derivative 0 vertical) (Sparse.derivative 1 horizontal)), 0⟩ := by
  dsimp only [integral]
  rewrite [Integral.definiteIntegral_reverse boundary.top ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩,
    Integral.definiteIntegral_reverse boundary.left ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩,
    boundary.bottom_eq, boundary.right_eq, boundary.top_eq, boundary.left_eq,
    Sparse.horizontal_integral, Sparse.vertical_integral, Sparse.horizontal_integral, Sparse.vertical_integral]
  apply Gaussian.Basic.ext
  · change Sparse.horizontalIntegral box.xLower box.xUpper box.yLower horizontal +
      Sparse.verticalIntegral box.yLower box.yUpper box.xUpper vertical -
        Sparse.horizontalIntegral box.xLower box.xUpper box.yUpper horizontal -
          Sparse.verticalIntegral box.yLower box.yUpper box.xLower vertical = _
    exact (Sparse.rectangle_green box horizontal vertical).symm
  · change (0 : Rational) + 0 + -0 + -0 = 0
    ring1

section Scalar

open Purelib.Polynomial

/-- Nonzero scalar multiplication preserves the ordered canonical monomials of the same finite coefficient list. -/
private theorem scaled_canonical (factor : Rational) (nonzero : factor ≠ 0)
    (terms : List (Multivariate.Term Rational 2)) (canonical : Multivariate.Terms.Canonical terms) :
    Multivariate.Terms.Canonical (terms.map (fun term => ⟨term.monomial, factor * term.coefficient⟩)) := by
  have above (lower : Multivariate.Monomial 2) (values : List (Multivariate.Term Rational 2))
      (held : Multivariate.Terms.Above lower values) :
      Multivariate.Terms.Above lower (values.map (fun term => ⟨term.monomial, factor * term.coefficient⟩)) := by
    induction values with
    | nil => exact True.intro
    | cons first remaining ih => exact ⟨held.1, ih held.2⟩
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih =>
      exact ⟨Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct nonzero canonical.1,
        above first.monomial remaining canonical.2.1, ih canonical.2.2⟩

/-- Scaling the retained coefficient occurrences scales their same finite monomial-weighted sum. -/
private theorem scaled_weight (factor : Rational) (weight : Multivariate.Monomial 2 → Rational) :
    ∀ terms : List (Multivariate.Term Rational 2),
    Multivariate.Terms.weightedSum weight
      (terms.map (fun term => ⟨term.monomial, factor * term.coefficient⟩)) =
      factor * Multivariate.Terms.weightedSum weight terms
  | [] => (Purelib.Data.Rat.Fraction.Field.mul_zero_direct factor).symm
  | first :: remaining => by
      change factor * first.coefficient * weight first.monomial + _ = factor * (_ + _)
      rewrite [scaled_weight factor weight remaining]
      dsimp only [Multivariate.Term.weighted]
      ring1

/-- The actual canonical scalar product has exactly the original term order with its nonzero scaled coefficients. -/
private theorem scalar_terms (factor : Rational) (nonzero : factor ≠ 0) (polynomial : Sparse Rational 2) :
    (Sparse.mul (Sparse.constant factor) polynomial).terms =
      polynomial.terms.map (fun term => ⟨term.monomial, factor * term.coefficient⟩) := by
  let mapped : Sparse Rational 2 := ⟨_, scaled_canonical factor nonzero polynomial.terms polynomial.canonical⟩
  have same : mapped = Sparse.mul (Sparse.constant factor) polynomial := by
    apply Sparse.ext_weightedSum
    intro weight
    have monomials := Sparse.weightedSum_congr polynomial
      (fun monomial => weight (Multivariate.Monomial.add (Multivariate.Monomial.zero 2) monomial)) weight
      (fun monomial => congrArg weight (Multivariate.Monomial.zero_add monomial))
    rewrite [Sparse.weightedSum_mul, Sparse.weightedSum_constant]
    exact (scaled_weight factor weight polynomial.terms).trans (congrArg (factor * ·) monomials.symm)
  exact congrArg Sparse.terms same.symm

/-- Scalar multiplication distributes over the exact ascending table addition, retaining every displayed zero. -/
private theorem scale_add_coefficients (factor : Rational) : ∀ first last : List Rational,
    (Basic.addCoefficients first last).map (factor * ·) =
      Basic.addCoefficients (first.map (factor * ·)) (last.map (factor * ·))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | first :: remaining, last :: tail =>
      congrArg₂ List.cons (by change factor * (first + last) = factor * first + factor * last; ring1)
        (scale_add_coefficients factor remaining tail)

/-- Scalar multiplication commutes with exact ascending addition without normalizing either table. -/
private theorem scale_add (factor : Rational) (first last : CoefficientPolynomial) :
    Basic.scale factor (Basic.add first last) = Basic.add (Basic.scale factor first) (Basic.scale factor last) :=
  congrArg CoefficientPolynomial.mk (scale_add_coefficients factor first.coefficients last.coefficients)

/-- Scaling a displayed monomial retains its exact zero prefix and scales its original coefficient. -/
private theorem scale_monomial (factor : Rational) (degree : Nat) (coefficient : Rational) :
    Basic.scale factor (Monomial.monomial degree coefficient) = Monomial.monomial degree (factor * coefficient) := by
  apply congrArg CoefficientPolynomial.mk
  induction degree with
  | zero => rfl
  | succ degree ih =>
      exact congrArg₂ List.cons (Purelib.Data.Rat.Fraction.Field.mul_zero_direct factor) ih

/-- The horizontal restriction of each scaled original term is its exact scaled ascending table. -/
private theorem horizontal_scaled (factor ordinate : Rational) : ∀ terms : List (Multivariate.Term Rational 2),
    Multivariate.Terms.horizontal ordinate
      (terms.map (fun term => ⟨term.monomial, factor * term.coefficient⟩)) =
      Basic.scale factor (Multivariate.Terms.horizontal ordinate terms)
  | [] => rfl
  | first :: remaining => by
      change Basic.add
        (Monomial.monomial _ ((factor * first.coefficient) * ordinate ^ _)) _ = _
      have term : Monomial.monomial (first.monomial.exponent 0)
          ((factor * first.coefficient) * ordinate ^ first.monomial.exponent 1) =
          Basic.scale factor (first.horizontal ordinate) := by
        rewrite [Multivariate.Term.horizontal, scale_monomial]
        exact congrArg (Monomial.monomial _) (by ring1)
      rewrite [term, horizontal_scaled factor ordinate remaining]
      exact (scale_add factor _ _).symm

/-- The vertical restriction of each scaled original term is its exact scaled ascending table. -/
private theorem vertical_scaled (factor abscissa : Rational) : ∀ terms : List (Multivariate.Term Rational 2),
    Multivariate.Terms.vertical abscissa
      (terms.map (fun term => ⟨term.monomial, factor * term.coefficient⟩)) =
      Basic.scale factor (Multivariate.Terms.vertical abscissa terms)
  | [] => rfl
  | first :: remaining => by
      change Basic.add
        (Monomial.monomial _ ((factor * first.coefficient) * abscissa ^ _)) _ = _
      have term : Monomial.monomial (first.monomial.exponent 1)
          ((factor * first.coefficient) * abscissa ^ first.monomial.exponent 0) =
          Basic.scale factor (first.vertical abscissa) := by
        rewrite [Multivariate.Term.vertical, scale_monomial]
        exact congrArg (Monomial.monomial _) (by ring1)
      rewrite [term, vertical_scaled factor abscissa remaining]
      exact (scale_add factor _ _).symm

/-- A nonzero scalar preserves the exact cached coordinate restriction tables of the original sparse polynomial.

The original canonical sparse multiplication retains the same monomial
order and scales only its nonzero coefficients. Consequently its literal
ascending restrictions keep every original entry, including trailing zeros.
The nonzero hypothesis is essential for this nominal table equality.
-/
theorem scalar_restrictions (factor : Rational) (nonzero : factor ≠ 0) (polynomial : Sparse Rational 2)
    (coordinate : Rational) :
    Sparse.horizontal coordinate (Sparse.mul (Sparse.constant factor) polynomial) =
        Basic.scale factor (Sparse.horizontal coordinate polynomial) ∧
      Sparse.vertical coordinate (Sparse.mul (Sparse.constant factor) polynomial) =
        Basic.scale factor (Sparse.vertical coordinate polynomial) := by
  constructor
  · change Multivariate.Terms.horizontal coordinate _ = _
    rewrite [scalar_terms factor nonzero polynomial]
    exact horizontal_scaled factor coordinate polynomial.terms
  · change Multivariate.Terms.vertical coordinate _ = _
    rewrite [scalar_terms factor nonzero polynomial]
    exact vertical_scaled factor coordinate polynomial.terms

/-- Scale the same four retained side tables by a nonzero rational without recomputing their sparse restrictions.

The original box and oriented side positions remain unchanged. Exact
coordinate-restriction laws certify the four scaled cached tables against
the actual canonical sparse scalar products, retaining trailing zeros.
-/
@[expose] def scale {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (factor : Rational) (nonzero : factor ≠ 0) :
    PolynomialBoundary box (Sparse.mul (Sparse.constant factor) horizontal)
      (Sparse.mul (Sparse.constant factor) vertical) where
  bottom := Basic.scale factor boundary.bottom
  right := Basic.scale factor boundary.right
  top := Basic.scale factor boundary.top
  left := Basic.scale factor boundary.left
  laws :=
    { bottom_eq := (congrArg (Basic.scale factor) boundary.bottom_eq).trans
        (scalar_restrictions factor nonzero horizontal box.yLower).1.symm
      right_eq := (congrArg (Basic.scale factor) boundary.right_eq).trans
        (scalar_restrictions factor nonzero vertical box.xUpper).2.symm
      top_eq := (congrArg (Basic.scale factor) boundary.top_eq).trans
        (scalar_restrictions factor nonzero horizontal box.yUpper).1.symm
      left_eq := (congrArg (Basic.scale factor) boundary.left_eq).trans
        (scalar_restrictions factor nonzero vertical box.xLower).2.symm }

/-- The scaled boundary retains all four exact scaled original side-polynomial values. -/
theorem scale_original {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (factor : Rational) (nonzero : factor ≠ 0) :
    (boundary.scale factor nonzero).bottom = Basic.scale factor boundary.bottom ∧
      (boundary.scale factor nonzero).right = Basic.scale factor boundary.right ∧
      (boundary.scale factor nonzero).top = Basic.scale factor boundary.top ∧
      (boundary.scale factor nonzero).left = Basic.scale factor boundary.left := ⟨rfl, rfl, rfl, rfl⟩

/-- Scaling the actual four oriented side caches scales their original finite Green integral by the same real factor. -/
theorem scale_integral {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (factor : Rational) (nonzero : factor ≠ 0) :
    (boundary.scale factor nonzero).integral = (⟨factor, 0⟩ : Canonical) * boundary.integral := by
  dsimp only [integral, scale]
  rewrite [Integral.definiteIntegral_scale, Integral.definiteIntegral_scale,
    Integral.definiteIntegral_scale, Integral.definiteIntegral_scale]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

end Scalar

end PolynomialBoundary

end Purelib.Geometry.Rational.Box
