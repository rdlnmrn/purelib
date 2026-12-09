module

public import Purelib.Polynomial.Laurent.Toeplitz.Deformation
import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
public import Purelib.Polynomial.Dense.Division.Synthetic
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Polynomial.Winding.Circle.Operations
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Certified boundary-crossing events and index jumps for scalar Laurent paths

Defines affine parameter subintervals, radial polynomial scalings, exact
multiplicity factoring and radial crossing velocity, actual `Toeplitz.Comparison`
endpoint ledgers, clear segments, isolated transverse crossing events, and the
global index-jump theorem `laurent_index_jump_eq_signedCrossings`.
-/

public section

namespace Purelib.Polynomial.Laurent.Crossing

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Derivative (derivative)
open Purelib.Polynomial.Dense.Gaussian.Substitution.Affine (composeLine eval_composeLineGaussian)
open Purelib.Polynomial.Dense.Division.Synthetic (syntheticAux syntheticAux_spec)
open Purelib.Polynomial.Laurent.Basic (LaurentTerm LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Laurent.Circle.Deformation (Uniform)
open Purelib.Polynomial.Winding.Circle.Comparison (raw_eq_of_eval_eq)

/-! ## Parameter subinterval reparameterization and radial scaling -/

/-- Reparameterize a `Laurent.Path` onto the closed subinterval `[lo, hi]` via `u ↦ lo + u * (hi - lo)`.

At `u = 0` the reparameterized path specializes to `path.symbol lo`; at `u = 1` it specializes
to `path.symbol hi`. Displayed exponents and raw shift are preserved identically. -/
def reparamSubinterval (path : Laurent.Path) (lo hi : Rational) : Laurent.Path :=
  ⟨path.terms.map fun term =>
    ⟨composeLine term.coefficient ⟨lo, 0⟩ ⟨hi - lo, 0⟩, term.exponent⟩⟩

/-- Evaluating a single reparameterized term at `u` equals evaluating the original term at `lo + u * (hi - lo)`. -/
private theorem reparamTerm_specialize (term : Laurent.Path.Term) (lo hi u : Rational) :
    (Laurent.Path.Term.mk (composeLine term.coefficient ⟨lo, 0⟩ ⟨hi - lo, 0⟩) term.exponent).specialize u =
      term.specialize (lo + u * (hi - lo)) := by
  unfold Laurent.Path.Term.specialize
  apply congrArg (LaurentTerm.mk · term.exponent)
  rw [eval_composeLineGaussian]
  apply congrArg term.coefficient.eval
  apply Gaussian.Basic.ext
  · change lo + (u * (hi - lo) - 0 * 0) = lo + u * (hi - lo); ring1
  · change 0 + (u * 0 + 0 * (hi - lo)) = 0; ring1

/-- Specializing `reparamSubinterval path lo hi` at `u` produces the exact same `LaurentPolynomial`
as `path.symbol (lo + u * (hi - lo))`. -/
theorem reparamSubinterval_symbol (path : Laurent.Path) (lo hi u : Rational) :
    (reparamSubinterval path lo hi).symbol u = path.symbol (lo + u * (hi - lo)) := by
  cases path with
  | mk terms =>
      unfold reparamSubinterval Laurent.Path.symbol
      dsimp only
      apply congrArg LaurentPolynomial.mk
      induction terms with
      | nil => rfl
      | cons head tail ih =>
          simp only [List.map_cons]
          exact congrArg₂ List.cons (reparamTerm_specialize head lo hi u) ih

/-- Reparameterization preserves the displayed exponent `rawShift`. -/
theorem reparamSubinterval_rawShift (path : Laurent.Path) (lo hi : Rational) :
    (reparamSubinterval path lo hi).shape.rawShift = path.shape.rawShift := by
  cases path with
  | mk terms =>
      unfold reparamSubinterval Laurent.Path.shape LaurentPolynomial.rawShift
      dsimp only
      induction terms with
      | nil => rfl
      | cons head tail ih =>
          simp only [List.map_cons]
          change Nat.max head.exponent.negativeMagnitude _ = Nat.max head.exponent.negativeMagnitude _
          exact congrArg (Nat.max head.exponent.negativeMagnitude) ih

/-- At `u = 0`, `reparamSubinterval path lo hi` equals `path.symbol lo`. -/
theorem reparamSubinterval_symbol_zero (path : Laurent.Path) (lo hi : Rational) :
    (reparamSubinterval path lo hi).symbol 0 = path.symbol lo := by
  rw [reparamSubinterval_symbol]
  exact congrArg path.symbol (by ring1)

/-- At `u = 1`, `reparamSubinterval path lo hi` equals `path.symbol hi`. -/
theorem reparamSubinterval_symbol_one (path : Laurent.Path) (lo hi : Rational) :
    (reparamSubinterval path lo hi).symbol 1 = path.symbol hi := by
  rw [reparamSubinterval_symbol]
  exact congrArg path.symbol (by ring1)

/-- Scale the variable of a dense Gaussian polynomial by a rational radius `r`: `w ↦ p(r · w)`. -/
def scalePoly (r : Rational) (p : CoefficientPolynomial) : CoefficientPolynomial :=
  composeLine p 0 ⟨r, 0⟩

/-- Evaluating `scalePoly r p` at `w` equals `p.eval (⟨r, 0⟩ * w)`. -/
theorem eval_scalePoly (r : Rational) (p : CoefficientPolynomial) (w : Canonical) :
    (scalePoly r p).eval w = p.eval (⟨r, 0⟩ * w) := by
  unfold scalePoly
  rw [eval_composeLineGaussian]
  apply congrArg p.eval
  ring1

/-- Natural power of a dense Gaussian polynomial. -/
@[expose] def polyPow (p : CoefficientPolynomial) : Nat → CoefficientPolynomial
  | 0 => DensePolynomial.constant 1
  | k + 1 => polyPow p k * p

/-- Evaluation of `polyPow p k` at `z` equals `(p.eval z) ^ k`. -/
theorem eval_polyPow (p : CoefficientPolynomial) (k : Nat) (z : Canonical) :
    (polyPow p k).eval z = (p.eval z) ^ k := by
  induction k with
  | zero =>
      unfold polyPow
      rw [DensePolynomial.eval_constant, pow_zero]
  | succ m ih =>
      unfold polyPow
      rw [DensePolynomial.eval_mul, ih, pow_succ]

/-- Rational power cast into Gaussian rationals: `⟨r ^ k, 0⟩ = (⟨r, 0⟩ : Canonical) ^ k`. -/
private theorem ratPow_gaussian (r : Rational) (k : Nat) :
    (⟨r ^ k, 0⟩ : Canonical) = (⟨r, 0⟩ : Canonical) ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      apply Gaussian.Basic.ext
      · change r ^ m * r = r ^ m * r - 0 * 0; ring1
      · change (0 : Rational) = r ^ m * 0 + 0 * r; ring1

/-- Quotient-free power-of-product identity for Gaussian rationals: `(a * b) ^ k = a ^ k * b ^ k`. -/
private theorem gaussian_mul_pow (a b : Canonical) (k : Nat) :
    (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring1

/-- Fixed-radius `Laurent.Path` obtained by scaling `z ↦ r · w` on the common polynomialization
`(path.symbol t).polynomialize shift`. -/
def scalePath (path : Laurent.Path) (shift : Nat) (r : Rational) : Laurent.Path :=
  ⟨path.terms.map fun term =>
    ⟨DensePolynomial.scale ⟨r ^ term.exponent.shifted shift, 0⟩ term.coefficient,
      .nonnegative (term.exponent.shifted shift)⟩⟩

/-- `scalePath` has no negative exponents (`rawShift = 0`). -/
theorem scalePath_rawShift (path : Laurent.Path) (shift : Nat) (r : Rational) :
    (scalePath path shift r).shape.rawShift = 0 := by
  cases path with
  | mk terms =>
      unfold scalePath Laurent.Path.shape LaurentPolynomial.rawShift
      dsimp only
      induction terms with
      | nil => rfl
      | cons head tail ih =>
          simp only [List.map_cons]
          change Nat.max 0 _ = 0
          rw [ih]; rfl

/-- Evaluating `(scalePath path shift r).symbol t` polynomialized at `0` equals the scaled common polynomial. -/
theorem scalePath_polynomialize_eval (path : Laurent.Path) (shift : Nat) (r t : Rational) (w : Canonical) :
    (((scalePath path shift r).symbol t).polynomialize 0).eval w =
      ((path.symbol t).polynomialize shift).eval (⟨r, 0⟩ * w) := by
  cases path with
  | mk terms =>
      unfold scalePath Laurent.Path.symbol LaurentPolynomial.polynomialize
      dsimp only
      induction terms with
      | nil =>
          change (0 : CoefficientPolynomial).eval w = (0 : CoefficientPolynomial).eval (⟨r, 0⟩ * w)
          rw [DensePolynomial.eval_zero, DensePolynomial.eval_zero]
      | cons head tail ih =>
          simp only [List.map_cons, LaurentPolynomial.polynomializeTerms]
          rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
            DensePolynomial.eval_shift, DensePolynomial.eval_shift,
            DensePolynomial.eval_constant, DensePolynomial.eval_constant, ih]
          apply congrArg (· + _)
          unfold Laurent.Path.Term.specialize
          dsimp only
          rw [DensePolynomial.eval_scale, ratPow_gaussian]
          have hExp : (Data.Int.Exponent.nonnegative (head.exponent.shifted shift)).shifted 0 =
              head.exponent.shifted shift := by
            unfold Data.Int.Exponent.shifted; exact Nat.zero_add _
          rw [hExp, gaussian_mul_pow]
          ring1

/-- Evaluating `(scalePath path shift r).symbol t` at unit `w` equals the scaled common polynomialization. -/
theorem scalePath_symbol_eval (path : Laurent.Path) (shift : Nat) (r t : Rational)
    (w : Canonical) (unit : w.normSq = 1) :
    ((scalePath path shift r).symbol t).eval w =
      ((path.symbol t).polynomialize shift).eval (⟨r, 0⟩ * w) := by
  have hSuf : ((scalePath path shift r).symbol t).rawShift ≤ 0 := by
    rw [Laurent.Path.rawShift_symbol, scalePath_rawShift]
  have hDef : ((scalePath path shift r).symbol t).DefinedAt w :=
    LaurentPolynomial.definedAt_of_nonzero _ (Circle.Substitutions.unit_ne_zero unit)
  have hPoly := LaurentPolynomial.eval_polynomialize ((scalePath path shift r).symbol t) 0 hSuf w hDef
  rw [pow_zero, one_mul] at hPoly
  exact hPoly.symm.trans (scalePath_polynomialize_eval path shift r t w)

/-- Helper building the nonnegative-exponent radial `Laurent.Path.Term` list from descending coefficients. -/
def radialTerms (r₁ r₂ : Rational) : List Canonical → List Laurent.Path.Term
  | [] => []
  | c :: cs =>
      let lin : CoefficientPolynomial := ⟨[⟨r₂ - r₁, 0⟩, ⟨r₁, 0⟩]⟩
      ⟨DensePolynomial.scale c (polyPow lin cs.length), .nonnegative cs.length⟩ ::
        radialTerms r₁ r₂ cs

/-- Fixed-time radial `Laurent.Path` on `s ∈ [0, 1]` tracing `w ↦ p((r₁ + s * (r₂ - r₁)) · w)`. -/
def radialPath (p : CoefficientPolynomial) (r₁ r₂ : Rational) : Laurent.Path :=
  ⟨radialTerms r₁ r₂ p.coeffs⟩

/-- `radialPath` has no negative exponents (`rawShift = 0`). -/
theorem radialPath_rawShift (p : CoefficientPolynomial) (r₁ r₂ : Rational) :
    (radialPath p r₁ r₂).shape.rawShift = 0 := by
  unfold radialPath Laurent.Path.shape LaurentPolynomial.rawShift
  dsimp only
  induction p.coeffs with
  | nil => rfl
  | cons c cs ih =>
      simp only [radialTerms, List.map_cons]
      change Nat.max 0 _ = 0
      rw [ih]; rfl

/-- Evaluating the linear radial polynomial `r₁ + s * (r₂ - r₁)` at `Gaussian.Cast.Path.ofCoordinate s`. -/
private theorem eval_radialLin (r₁ r₂ s : Rational) :
    (⟨[⟨r₂ - r₁, 0⟩, ⟨r₁, 0⟩]⟩ : CoefficientPolynomial).eval (Gaussian.Cast.Path.ofCoordinate s) =
      ⟨r₁ + s * (r₂ - r₁), 0⟩ := by
  change (0 * (⟨s, 0⟩ : Canonical) + ⟨r₂ - r₁, 0⟩) * ⟨s, 0⟩ + ⟨r₁, 0⟩ = ⟨r₁ + s * (r₂ - r₁), 0⟩
  apply Gaussian.Basic.ext
  · change ((0 * s - 0 * 0 + (r₂ - r₁)) * s - (0 * 0 + 0 * s + 0) * 0) + r₁ = r₁ + s * (r₂ - r₁)
    ring1
  · change ((0 * s - 0 * 0 + (r₂ - r₁)) * 0 + (0 * 0 + 0 * s + 0) * s) + 0 = 0
    ring1

/-- Evaluating `(radialPath p r₁ r₂).symbol s` polynomialized at shift `0` equals `p.eval ((r₁ + s*(r₂-r₁)) · w)`. -/
theorem radialPath_polynomialize_eval (p : CoefficientPolynomial) (r₁ r₂ s : Rational) (w : Canonical) :
    (((radialPath p r₁ r₂).symbol s).polynomialize 0).eval w =
      p.eval (⟨r₁ + s * (r₂ - r₁), 0⟩ * w) := by
  cases p with
  | mk coeffs =>
      unfold radialPath Laurent.Path.symbol LaurentPolynomial.polynomialize
      dsimp only
      change (LaurentPolynomial.polynomializeTerms 0
        ((radialTerms r₁ r₂ coeffs).map fun term => term.specialize s)).eval w =
        DensePolynomial.evalCoeffs (⟨r₁ + s * (r₂ - r₁), 0⟩ * w) coeffs
      induction coeffs with
      | nil =>
          change (0 : CoefficientPolynomial).eval w = 0
          exact DensePolynomial.eval_zero w
      | cons c cs ih =>
          simp only [radialTerms, List.map_cons, LaurentPolynomial.polynomializeTerms]
          rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
            ih, DensePolynomial.evalCoeffs_cons_expansion]
          apply congrArg (· + _)
          unfold Laurent.Path.Term.specialize
          dsimp only
          rw [DensePolynomial.eval_scale, eval_polyPow, eval_radialLin]
          have hExp : (Data.Int.Exponent.nonnegative cs.length).shifted 0 = cs.length := by
            unfold Data.Int.Exponent.shifted; exact Nat.zero_add _
          rw [hExp, gaussian_mul_pow]
          ring1

/-- Evaluating `(radialPath p r₁ r₂).symbol s` at unit `w` equals `p.eval ((r₁ + s*(r₂-r₁)) · w)`. -/
theorem radialPath_symbol_eval (p : CoefficientPolynomial) (r₁ r₂ s : Rational)
    (w : Canonical) (unit : w.normSq = 1) :
    ((radialPath p r₁ r₂).symbol s).eval w = p.eval (⟨r₁ + s * (r₂ - r₁), 0⟩ * w) := by
  have hSuf : ((radialPath p r₁ r₂).symbol s).rawShift ≤ 0 := by
    rw [Laurent.Path.rawShift_symbol, radialPath_rawShift]
  have hDef : ((radialPath p r₁ r₂).symbol s).DefinedAt w :=
    LaurentPolynomial.definedAt_of_nonzero _ (Circle.Substitutions.unit_ne_zero unit)
  have hPoly := LaurentPolynomial.eval_polynomialize ((radialPath p r₁ r₂).symbol s) 0 hSuf w hDef
  rw [pow_zero, one_mul] at hPoly
  exact hPoly.symm.trans (radialPath_polynomialize_eval p r₁ r₂ s w)

/-! ## Exact multiplicity factoring and radial crossing velocity -/

/-- Repeated `k`-th formal derivative of a Gaussian polynomial. -/
@[expose] def iterDeriv : Nat → CoefficientPolynomial → CoefficientPolynomial
  | 0, p => p
  | k + 1, p => derivative (iterDeriv k p)

/-- Exact time-derivative polynomial `∂_t P(t, z)` along a `Laurent.Path` at rational parameter `t`. -/
@[expose] def pathTimeDeriv (path : Laurent.Path) (shift : Nat) (t : Rational) : CoefficientPolynomial :=
  LaurentPolynomial.polynomializeTerms shift
    (path.terms.map fun term => ⟨(derivative term.coefficient).eval ⟨t, 0⟩, term.exponent⟩)

/-- Exact radial crossing velocity `Re(-conj(z₀) * ∂_t P^{(m-1)}(t, z₀) / ∂_z P^{(m-1)}(t, z₀))`.

Positive values indicate an inside-to-outside unit-circle crossing (increasing the Toeplitz index),
negative values indicate an outside-to-inside crossing (decreasing the Toeplitz index), and zero
identifies a tangential unit-circle touch. -/
@[expose] def radialVelocity (path : Laurent.Path) (shift : Nat) (t : Rational)
    (z₀ : Canonical) (m : Nat) : Rational :=
  let pz := (iterDeriv m ((path.symbol t).polynomialize shift)).eval z₀
  let pt := (iterDeriv (m - 1) (pathTimeDeriv path shift t)).eval z₀
  (conj z₀ * (-(pt * pz⁻¹))).re

/-- Repeated exact synthetic division by `(z - z₀)`, structurally bounded by `fuel`. -/
@[expose] def factorRootGo (z₀ : Canonical) : Nat → CoefficientPolynomial → Nat × CoefficientPolynomial
  | 0, p => (0, p)
  | fuel + 1, p =>
      match p.coeffs with
      | [] => (0, p)
      | leading :: rest =>
          let res := syntheticAux z₀ leading rest
          if res.2 = 0 then
            let tail := factorRootGo z₀ fuel ⟨res.1⟩
            (tail.1 + 1, tail.2)
          else
            (0, p)

/-- Factor `p(z) = (z - z₀)^m * cofactor(z)` by repeated exact synthetic division. -/
@[expose] def factorAtRoot (p : CoefficientPolynomial) (z₀ : Canonical) : Nat × CoefficientPolynomial :=
  factorRootGo z₀ p.coeffs.length p

/-- Evaluation identity for `factorRootGo`: `p.eval z = (z - z₀)^m * cofactor.eval z`. -/
theorem eval_factorRootGo (z₀ : Canonical) (fuel : Nat) (p : CoefficientPolynomial) (z : Canonical) :
    p.eval z = (z - z₀) ^ (factorRootGo z₀ fuel p).1 * (factorRootGo z₀ fuel p).2.eval z := by
  induction fuel generalizing p with
  | zero =>
      unfold factorRootGo
      change p.eval z = (z - z₀) ^ 0 * p.eval z
      rw [pow_zero, one_mul]
  | succ fuel ih =>
      cases p with
      | mk coeffs =>
          cases coeffs with
          | nil =>
              unfold factorRootGo
              change (⟨[]⟩ : CoefficientPolynomial).eval z = (z - z₀) ^ 0 * (⟨[]⟩ : CoefficientPolynomial).eval z
              rw [pow_zero, one_mul]
          | cons leading rest =>
              have hSpec := syntheticAux_spec z₀ leading rest
              let res := syntheticAux z₀ leading rest
              unfold factorRootGo
              dsimp only
              by_cases hRem : res.2 = 0
              · rw [ite_eq_left hRem]
                have hEval : (⟨leading :: rest⟩ : CoefficientPolynomial).eval z =
                    (z - z₀) * (⟨res.1⟩ : CoefficientPolynomial).eval z := by
                  have h := hSpec.2.2 z
                  change (⟨leading :: rest⟩ : CoefficientPolynomial).eval z =
                    (z - z₀) * (⟨res.1⟩ : CoefficientPolynomial).eval z + res.2 at h
                  rw [hRem, add_zero] at h
                  exact h
                have hTail := ih ⟨res.1⟩
                change (⟨leading :: rest⟩ : CoefficientPolynomial).eval z =
                  (z - z₀) ^ ((factorRootGo z₀ fuel ⟨res.1⟩).1 + 1) *
                    (factorRootGo z₀ fuel ⟨res.1⟩).2.eval z
                rw [hEval, hTail, pow_succ]
                rw [mul_comm ((z - z₀) ^ (factorRootGo z₀ fuel ⟨res.1⟩).1) (z - z₀), mul_assoc]
              · rw [ite_eq_right hRem]
                change (⟨leading :: rest⟩ : CoefficientPolynomial).eval z =
                  (z - z₀) ^ 0 * (⟨leading :: rest⟩ : CoefficientPolynomial).eval z
                rw [pow_zero, one_mul]

/-- Exact evaluation factorization for `factorAtRoot`: `p.eval z = (z - z₀)^m * cofactor.eval z`. -/
theorem eval_factorAtRoot (p : CoefficientPolynomial) (z₀ z : Canonical) :
    p.eval z = (z - z₀) ^ (factorAtRoot p z₀).1 * (factorAtRoot p z₀).2.eval z :=
  eval_factorRootGo z₀ p.coeffs.length p z

/-- Whenever `p.coeffs.length ≤ fuel` and `p` is nonzero (evaluates nonzero somewhere),
the cofactor produced by `factorRootGo` does not vanish at `z₀`. -/
theorem cofactor_ne_zero_of_factorRootGo (z₀ : Canonical) :
    ∀ (fuel : Nat) (p : CoefficientPolynomial),
      p.coeffs.length ≤ fuel → (∃ w, p.eval w ≠ 0) →
      (factorRootGo z₀ fuel p).2.eval z₀ ≠ 0
  | 0, p, hLen, ⟨w, hw⟩ => by
      cases hp : p with
      | mk coeffs =>
          cases coeffs with
          | nil =>
              rw [hp] at hw
              exact (hw rfl).elim
          | cons _ _ =>
              rw [hp] at hLen
              exact (Nat.not_succ_le_zero _ hLen).elim
  | fuel + 1, p, hLen, ⟨w, hw⟩ => by
      cases hp : p with
      | mk coeffs =>
          cases coeffs with
          | nil =>
              rw [hp] at hw
              exact (hw rfl).elim
          | cons leading rest =>
              have hSpec := syntheticAux_spec z₀ leading rest
              let res := syntheticAux z₀ leading rest
              unfold factorRootGo
              dsimp only
              by_cases hRem : res.2 = 0
              · rw [ite_eq_left hRem]
                have hLenSub : (⟨res.1⟩ : CoefficientPolynomial).coeffs.length ≤ fuel := by
                  have hEq : res.1.length = rest.length := hSpec.1
                  rw [hp] at hLen
                  change res.1.length ≤ fuel
                  rw [hEq]
                  exact Nat.le_of_succ_le_succ hLen
                have hNonzeroSub : ∃ u, (⟨res.1⟩ : CoefficientPolynomial).eval u ≠ 0 := by
                  refine ⟨w, ?_⟩
                  intro h0
                  have h := hSpec.2.2 w
                  change (⟨leading :: rest⟩ : CoefficientPolynomial).eval w =
                    (w - z₀) * (⟨res.1⟩ : CoefficientPolynomial).eval w + res.2 at h
                  rw [h0, mul_zero, hRem, add_zero] at h
                  rw [hp] at hw
                  exact hw h
                exact cofactor_ne_zero_of_factorRootGo z₀ fuel ⟨res.1⟩ hLenSub hNonzeroSub
              · rw [ite_eq_right hRem]
                have hR : res.2 = (⟨leading :: rest⟩ : CoefficientPolynomial).eval z₀ := hSpec.2.1
                change (⟨leading :: rest⟩ : CoefficientPolynomial).eval z₀ ≠ 0
                rw [← hR]
                exact hRem

/-- Whenever `p` evaluates nonzero at some point, `(factorAtRoot p z₀).2.eval z₀ ≠ 0`. -/
theorem cofactor_ne_zero_of_factorAtRoot (p : CoefficientPolynomial) (z₀ : Canonical)
    (hNz : ∃ w, p.eval w ≠ 0) :
    (factorAtRoot p z₀).2.eval z₀ ≠ 0 :=
  cofactor_ne_zero_of_factorRootGo z₀ p.coeffs.length p (Nat.le_refl _) hNz

/-- If `p.eval z₀ = 0` and `p` is nonzero at some point, then `(factorAtRoot p z₀).1 ≥ 1`. -/
theorem multiplicity_pos_of_root (p : CoefficientPolynomial) (z₀ : Canonical)
    (hZero : p.eval z₀ = 0) (hNz : ∃ w, p.eval w ≠ 0) :
    0 < (factorAtRoot p z₀).1 := by
  have hCof := cofactor_ne_zero_of_factorAtRoot p z₀ hNz
  have hFac := eval_factorAtRoot p z₀ z₀
  cases hM : (factorAtRoot p z₀).1 with
  | zero =>
      rw [hM, pow_zero, one_mul] at hFac
      exact (hCof (hFac.symm.trans hZero)).elim
  | succ k => exact Nat.zero_lt_succ k

/-! ## Actual endpoint Toeplitz recurrence ledgers -/

set_option genInjectivity false in
/-- Retained actual `Toeplitz.Comparison` recurrence ledger at a boundary-clear parameter `t`.

Stores the symbol's normalization, complete circle substitutions, boundary clearance, and the
actual `Toeplitz.Comparison.prepare` ledger without replaying or replacing the original owner. -/
structure EndpointLedger (path : Laurent.Path) (t : Rational) where
  /-- Minimal Laurent normalization of `path.symbol t`. -/
  normalized : Normalized (path.symbol t)
  /-- Complete unit-circle chart substitutions for `normalized.polynomial`. -/
  paths : Boundary.Substitutions normalized.polynomial
  /-- The substitutions come from the standard constructor. -/
  paths_eq : paths = Boundary.Substitutions.prepare normalized.polynomial
  /-- Whole-boundary unit-circle clearance certificate. -/
  clearance : Boundary.Clearance paths
  /-- Actual Toeplitz recurrence boundary ledger. -/
  ledger : Toeplitz.Comparison normalized paths clearance
  /-- The ledger is the exact automatic `Toeplitz.Comparison.prepare` output. -/
  ledger_eq : ledger = Toeplitz.Comparison.prepare normalized paths clearance

constructive_injectivity EndpointLedger

namespace EndpointLedger

/-- Construct an `EndpointLedger` once from a normalized symbol and its boundary clearance. -/
@[expose] def prepare {path : Laurent.Path} {t : Rational}
    (normalized : Normalized (path.symbol t))
    (paths : Boundary.Substitutions normalized.polynomial)
    (pathsEq : paths = Boundary.Substitutions.prepare normalized.polynomial)
    (clearance : Boundary.Clearance paths) : EndpointLedger path t :=
  { normalized, paths, paths_eq := pathsEq, clearance
    ledger := Toeplitz.Comparison.prepare normalized paths clearance, ledger_eq := rfl }

/-- Whole-circle `Certificate` for the common polynomialization `(path.symbol t).polynomialize path.shape.rawShift`. -/
def commonCertificate {path : Laurent.Path} {t : Rational} (ep : EndpointLedger path t) :
    Certificate ((path.symbol t).polynomialize path.shape.rawShift) :=
  let margin : Certificate ep.normalized.polynomial :=
    { bound := min ep.clearance.primary.bound ep.clearance.reciprocal.bound /
        (4 : Rational) ^ ep.normalized.polynomial.coeffs.length
      positive := Rat.Fraction.Order.Field.div_pos_direct
        (Rat.Fraction.Order.Basic.lt_min ep.clearance.primary.positive ep.clearance.reciprocal.positive)
        (pow_pos_direct (by decide : (0 : Rational) < 4) _)
      lower := fun point unit => Clearance.Circle.lower ep.paths ep.clearance point unit }
  { bound := margin.bound
    positive := margin.positive
    lower := fun point unit => by
      have hSuf : (path.symbol t).rawShift ≤ path.shape.rawShift := by
        rw [Laurent.Path.rawShift_symbol]
      have hPole : ep.normalized.poleOrder ≤ path.shape.rawShift := by
        rw [ep.normalized.poleOrder_spec, ep.normalized.rawShift_spec]
        exact (Nat.sub_le _ _).trans hSuf
      have hEq := ep.normalized.polynomialize_eq_shift path.shape.rawShift hSuf
      have hEval : ((path.symbol t).polynomialize path.shape.rawShift).eval point =
          point ^ (path.shape.rawShift - ep.normalized.poleOrder) * ep.normalized.polynomial.eval point := by
        have hNorm := congrArg (fun q => q.eval point) hEq
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_shift] at hNorm
        exact hNorm.trans (mul_comm _ _)
      rw [hEval, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
        Gaussian.Norm.Basic.normSq_eq_canonical, unit, one_pow, one_mul]
      exact margin.lower point unit }

/-- Exact raw-winding identity linking the common polynomialization `(path.symbol t).polynomialize shift`
to the actual `Toeplitz.Comparison.index` (handling arbitrary pole-order and support changes). -/
theorem common_raw_eq {path : Laurent.Path} {t : Rational} (ep : EndpointLedger path t)
    (common : Boundary.Substitutions ((path.symbol t).polynomialize path.shape.rawShift)) :
    Winding.Circle.raw common = 4 * ((path.shape.rawShift : Int) - ep.ledger.index) := by
  let shift := path.shape.rawShift
  have sufficient : (path.symbol t).rawShift ≤ shift := by
    rw [Laurent.Path.rawShift_symbol]
  have poleBound : ep.normalized.poleOrder ≤ shift := by
    rw [ep.normalized.poleOrder_spec, ep.normalized.rawShift_spec]
    exact (Nat.sub_le _ _).trans sufficient
  let extra := shift - ep.normalized.poleOrder
  let shifted := Boundary.Substitutions.prepare (DensePolynomial.shift extra ep.normalized.polynomial)
  have same := raw_eq_of_eval_eq ep.commonCertificate common shifted (fun point _ => by
    rw [← ep.normalized.polynomialize_eq_shift shift sufficient, DensePolynomial.eval_normalize])
  let normMargin : Certificate ep.normalized.polynomial :=
    { bound := min ep.clearance.primary.bound ep.clearance.reciprocal.bound /
        (4 : Rational) ^ ep.normalized.polynomial.coeffs.length
      positive := Rat.Fraction.Order.Field.div_pos_direct
        (Rat.Fraction.Order.Basic.lt_min ep.clearance.primary.positive ep.clearance.reciprocal.positive)
        (pow_pos_direct (by decide : (0 : Rational) < 4) _)
      lower := fun point unit => Clearance.Circle.lower ep.paths ep.clearance point unit }
  have shiftedRaw := Winding.Circle.raw_shift normMargin ep.paths extra shifted
  have castBalance : (extra : Int) + (ep.normalized.poleOrder : Int) = (shift : Int) := by
    rw [← _root_.Int.natCast_add, Nat.sub_add_cancel poleBound]
  have hIndex : ep.ledger.index = -ep.ledger.circle.reading.winding := ep.ledger.index_eq_neg_winding
  have hWind : ep.ledger.circle.reading.winding =
      (ep.ledger.circle.polynomial.inventory.insideCount : Int) - (ep.normalized.poleOrder : Int) :=
    ep.ledger.circle.winding_eq
  have hRawPoly : Winding.Circle.raw ep.paths =
      4 * (ep.ledger.circle.polynomial.inventory.insideCount : Int) :=
    ep.ledger.circle.polynomial.raw_eq
  calc
    Winding.Circle.raw common = Winding.Circle.raw ep.paths + 4 * (extra : Int) :=
      same.symm.trans shiftedRaw
    _ = 4 * (ep.ledger.circle.polynomial.inventory.insideCount : Int) + 4 * (extra : Int) := by
      rw [hRawPoly]
    _ = 4 * ((shift : Int) - ep.ledger.index) := by
      rw [hIndex, hWind, ← castBalance]
      ring1

end EndpointLedger

/-! ## Clear segments, isolated crossing events, and global index-jump theorem -/

/-- Crossing direction of a root traversing the unit circle `|z| = 1`. -/
inductive CrossingDirection where
  /-- Root moves from inside `|z| < 1` to outside `|z| > 1`, increasing `Toeplitz.Comparison.index`. -/
  | insideToOutside
  /-- Root moves from outside `|z| > 1` to inside `|z| < 1`, decreasing `Toeplitz.Comparison.index`. -/
  | outsideToInside
  deriving DecidableEq, Repr

/-- Signed unit contribution of a crossing direction (`+1` for inside-to-outside, `-1` for outside-to-inside). -/
@[expose] def CrossingDirection.sign : CrossingDirection → Int
  | .insideToOutside => 1
  | .outsideToInside => -1

set_option genInjectivity false in
/-- A certified boundary-clear subinterval `[lo, hi]` with uniform unit-circle margin.

No unit-circle crossing occurs anywhere in `[lo, hi]`, and the common polynomialization winding
(hence the actual `Toeplitz.Comparison.index`) is constant across `[lo, hi]`. -/
structure ClearSegment (path : Laurent.Path) (lo hi : Rational) where
  /-- Strict interval ordering `lo < hi`. -/
  proper : lo < hi
  /-- Uniform whole-circle clearance along the reparameterized subinterval path. -/
  uniform : Uniform (reparamSubinterval path lo hi)

constructive_injectivity ClearSegment

namespace ClearSegment

/-- No unit-circle zero occurs at any rational parameter `t ∈ [lo, hi]`. -/
theorem no_crossing {path : Laurent.Path} {lo hi : Rational} (seg : ClearSegment path lo hi)
    {t : Rational} (hLo : lo ≤ t) (hHi : t ≤ hi) (z : Canonical) (unit : z.normSq = 1) :
    (path.symbol t).eval z ≠ 0 := by
  have hDiffPos : 0 < hi - lo := sub_pos_direct seg.proper
  let u : Rational := (t - lo) / (hi - lo)
  have hU0 : 0 ≤ u := Rat.Fraction.Order.Field.div_nonneg_direct (sub_nonneg_direct hLo) hDiffPos.le
  have hU1 : u ≤ 1 := by
    apply (Rat.Fraction.Order.Field.div_le_iff_pos hDiffPos).mpr
    rw [one_mul]
    exact sub_le_sub_right_direct hHi lo
  have hParam : lo + u * (hi - lo) = t := by
    dsimp only [u]
    rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hDiffPos.ne.symm]
    ring1
  have hLow := seg.uniform.lower u ⟨hU0, hU1⟩ z unit
  rw [reparamSubinterval_symbol, hParam] at hLow
  intro hZero
  rw [hZero, Gaussian.Norm.Basic.normSq_zero] at hLow
  exact (not_lt_of_ge hLow) seg.uniform.positive

/-- Common polynomialization raw winding is constant across any `ClearSegment`. -/
theorem common_raw_eq {path : Laurent.Path} {lo hi : Rational} (seg : ClearSegment path lo hi)
    (leftCommon : Boundary.Substitutions ((path.symbol lo).polynomialize path.shape.rawShift))
    (rightCommon : Boundary.Substitutions ((path.symbol hi).polynomialize path.shape.rawShift)) :
    Winding.Circle.raw rightCommon = Winding.Circle.raw leftCommon := by
  let prep := Circle.Deformation.prepare seg.uniform
  have hShift : prep.path.shift = path.shape.rawShift := by
    rw [prep.path_eq]
    exact reparamSubinterval_rawShift path lo hi
  let p0 : Boundary.Substitutions
      (((reparamSubinterval path lo hi).symbol 0).polynomialize prep.path.shift) :=
    Boundary.Substitutions.prepare _
  let p1 : Boundary.Substitutions
      (((reparamSubinterval path lo hi).symbol 1).polynomialize prep.path.shift) :=
    Boundary.Substitutions.prepare _
  have hEq01 : Winding.Circle.raw p1 = Winding.Circle.raw p0 :=
    prep.raw_eq ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p0 p1
  have hCert0 : Certificate (((reparamSubinterval path lo hi).symbol 0).polynomialize prep.path.shift) :=
    seg.uniform.atParameter prep.path 0 ⟨by decide, by decide⟩
  have hCert1 : Certificate (((reparamSubinterval path lo hi).symbol 1).polynomialize prep.path.shift) :=
    seg.uniform.atParameter prep.path 1 ⟨by decide, by decide⟩
  have hLeftEq : Winding.Circle.raw leftCommon = Winding.Circle.raw p0 :=
    raw_eq_of_eval_eq hCert0 p0 leftCommon (fun z _ => by
      rw [reparamSubinterval_symbol_zero, hShift])
  have hRightEq : Winding.Circle.raw rightCommon = Winding.Circle.raw p1 :=
    raw_eq_of_eval_eq hCert1 p1 rightCommon (fun z _ => by
      rw [reparamSubinterval_symbol_one, hShift])
  rw [hRightEq, hLeftEq, hEq01]

/-- Actual `Toeplitz.Comparison.index` is constant across any `ClearSegment`. -/
theorem index_eq {path : Laurent.Path} {lo hi : Rational} (seg : ClearSegment path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index = left.ledger.index := by
  let leftCommon := Boundary.Substitutions.prepare ((path.symbol lo).polynomialize path.shape.rawShift)
  let rightCommon := Boundary.Substitutions.prepare ((path.symbol hi).polynomialize path.shape.rawShift)
  have hRaw := seg.common_raw_eq leftCommon rightCommon
  rw [left.common_raw_eq leftCommon, right.common_raw_eq rightCommon] at hRaw
  have hDiff := Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hRaw
  omega0

end ClearSegment

/-- Raw winding invariance across a uniform `scalePath` on `[lo, hi]` at fixed radius `r`. -/
theorem scalePath_raw_eq {path : Laurent.Path} {lo hi r : Rational}
    (u : Uniform (scalePath (reparamSubinterval path lo hi) path.shape.rawShift r))
    (leftPaths : Boundary.Substitutions (scalePoly r ((path.symbol lo).polynomialize path.shape.rawShift)))
    (rightPaths : Boundary.Substitutions (scalePoly r ((path.symbol hi).polynomialize path.shape.rawShift))) :
    Winding.Circle.raw rightPaths = Winding.Circle.raw leftPaths := by
  let prep := Circle.Deformation.prepare u
  have hShift0 : prep.path.shift = 0 := by
    rw [prep.path_eq]
    exact scalePath_rawShift _ _ _
  let p0 := Boundary.Substitutions.prepare
    (((scalePath (reparamSubinterval path lo hi) path.shape.rawShift r).symbol 0).polynomialize prep.path.shift)
  let p1 := Boundary.Substitutions.prepare
    (((scalePath (reparamSubinterval path lo hi) path.shape.rawShift r).symbol 1).polynomialize prep.path.shift)
  have h01 : Winding.Circle.raw p1 = Winding.Circle.raw p0 :=
    prep.raw_eq ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p0 p1
  have hCert0 := u.atParameter prep.path 0 ⟨by decide, by decide⟩
  have hCert1 := u.atParameter prep.path 1 ⟨by decide, by decide⟩
  have hL : Winding.Circle.raw leftPaths = Winding.Circle.raw p0 :=
    raw_eq_of_eval_eq hCert0 p0 leftPaths (fun z _ => by
      rw [hShift0, scalePath_polynomialize_eval, reparamSubinterval_symbol_zero, eval_scalePoly])
  have hR : Winding.Circle.raw rightPaths = Winding.Circle.raw p1 :=
    raw_eq_of_eval_eq hCert1 p1 rightPaths (fun z _ => by
      rw [hShift0, scalePath_polynomialize_eval, reparamSubinterval_symbol_one, eval_scalePoly])
  rw [hR, hL, h01]

/-- Raw winding invariance across a uniform `radialPath p r₁ r₂` between radii `r₁` and `r₂`. -/
theorem radialPath_raw_eq {p : CoefficientPolynomial} {r₁ r₂ : Rational}
    (u : Uniform (radialPath p r₁ r₂))
    (paths1 : Boundary.Substitutions (scalePoly r₁ p))
    (paths2 : Boundary.Substitutions (scalePoly r₂ p)) :
    Winding.Circle.raw paths2 = Winding.Circle.raw paths1 := by
  let prep := Circle.Deformation.prepare u
  have hShift0 : prep.path.shift = 0 := by
    rw [prep.path_eq]
    exact radialPath_rawShift _ _ _
  let p0 := Boundary.Substitutions.prepare (((radialPath p r₁ r₂).symbol 0).polynomialize prep.path.shift)
  let p1 := Boundary.Substitutions.prepare (((radialPath p r₁ r₂).symbol 1).polynomialize prep.path.shift)
  have h01 : Winding.Circle.raw p1 = Winding.Circle.raw p0 :=
    prep.raw_eq ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p0 p1
  have hCert0 := u.atParameter prep.path 0 ⟨by decide, by decide⟩
  have hCert1 := u.atParameter prep.path 1 ⟨by decide, by decide⟩
  have hL : Winding.Circle.raw paths1 = Winding.Circle.raw p0 :=
    raw_eq_of_eval_eq hCert0 p0 paths1 (fun z _ => by
      rw [hShift0, radialPath_polynomialize_eval, eval_scalePoly]
      have h0 : r₁ + 0 * (r₂ - r₁) = r₁ := by ring1
      rw [h0])
  have hR : Winding.Circle.raw paths2 = Winding.Circle.raw p1 :=
    raw_eq_of_eval_eq hCert1 p1 paths2 (fun z _ => by
      rw [hShift0, radialPath_polynomialize_eval, eval_scalePoly]
      have h1 : r₁ + 1 * (r₂ - r₁) = r₂ := by ring1
      rw [h1])
  rw [hR, hL, h01]

/-- `scalePoly 1 p` has the exact same raw circle winding as `p` when clear on `S¹`. -/
theorem scalePoly_one_raw_eq {p : CoefficientPolynomial}
    (cert : Certificate p)
    (paths : Boundary.Substitutions p)
    (scaledPaths : Boundary.Substitutions (scalePoly 1 p)) :
    Winding.Circle.raw scaledPaths = Winding.Circle.raw paths :=
  raw_eq_of_eval_eq cert paths scaledPaths (fun z _ => by
    rw [eval_scalePoly]
    change p.eval (1 * z) = p.eval z
    rw [one_mul])

set_option genInjectivity false in
/-- Interval ordering, unit-circle vanishing, positivity, and cofactor factorization laws for `CrossingContact`. -/
structure CrossingContactLaws (path : Laurent.Path) (lo hi time : Rational) (point : Canonical)
    (multiplicity : Nat) (cofactor : CoefficientPolynomial) : Prop where
  /-- Strict cell ordering `lo < hi`. -/
  proper : lo < hi
  /-- `lo < time`. -/
  lo_lt_time : lo < time
  /-- `time < hi`. -/
  time_lt_hi : time < hi
  /-- `z₀` lies on the exact rational unit circle. -/
  point_unit : point.normSq = 1
  /-- The original Laurent symbol vanishes at `(time, point)`. -/
  vanishes : (path.symbol time).eval point = 0
  /-- Positive multiplicity `0 < m`. -/
  mult_pos : 0 < multiplicity
  /-- Exact polynomial factorization at `time`. -/
  factorization : ∀ z : Canonical,
    ((path.symbol time).polynomialize path.shape.rawShift).eval z =
      (z - point) ^ multiplicity * cofactor.eval z
  /-- The cofactor does not vanish at `point`. -/
  cofactor_ne_zero : cofactor.eval point ≠ 0

set_option genInjectivity false in
/-- Exact unit-circle contact parameter, root, algebraic multiplicity, and cofactor factorization on `[lo, hi]`. -/
structure CrossingContact (path : Laurent.Path) (lo hi : Rational) where
  /-- Exact crossing parameter `time ∈ (lo, hi)`. -/
  time : Rational
  /-- Exact unit-circle crossing root `z₀`. -/
  point : Canonical
  /-- Exact algebraic multiplicity `m ≥ 1` of `z₀` at `time`. -/
  multiplicity : Nat
  /-- Retained cofactor polynomial `q(z)` with `P_{time}(z) = (z - z₀)^m * q(z)`. -/
  cofactor : CoefficientPolynomial
  /-- Ordering, vanishing, multiplicity, and factorization laws for the crossing contact. -/
  laws : CrossingContactLaws path lo hi time point multiplicity cofactor

constructive_injectivity CrossingContact

namespace CrossingContact

/-- Strict cell ordering `lo < hi`. -/
theorem proper {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) : lo < hi :=
  c.laws.proper

/-- `lo < time`. -/
theorem lo_lt_time {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) : lo < c.time :=
  c.laws.lo_lt_time

/-- `time < hi`. -/
theorem time_lt_hi {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) : c.time < hi :=
  c.laws.time_lt_hi

/-- `z₀` lies on the exact rational unit circle. -/
theorem point_unit {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) :
    c.point.normSq = 1 :=
  c.laws.point_unit

/-- The original Laurent symbol vanishes at `(time, point)`. -/
theorem vanishes {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) :
    (path.symbol c.time).eval c.point = 0 :=
  c.laws.vanishes

/-- Positive multiplicity `0 < m`. -/
theorem mult_pos {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) :
    0 < c.multiplicity :=
  c.laws.mult_pos

/-- Exact polynomial factorization at `time`. -/
theorem factorization {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) (z : Canonical) :
    ((path.symbol c.time).polynomialize path.shape.rawShift).eval z =
      (z - c.point) ^ c.multiplicity * c.cofactor.eval z :=
  c.laws.factorization z

/-- The cofactor does not vanish at `point`. -/
theorem cofactor_ne_zero {path : Laurent.Path} {lo hi : Rational} (c : CrossingContact path lo hi) :
    c.cofactor.eval c.point ≠ 0 :=
  c.laws.cofactor_ne_zero

end CrossingContact

set_option genInjectivity false in
/-- Uniform annulus and endpoint radial clearances certifying the local winding jump on `[lo, hi]`. -/
structure CrossingAnnulus (path : Laurent.Path) (lo hi : Rational)
    (direction : CrossingDirection) (multiplicity : Nat) where
  /-- Inner annulus radius `0 < innerRadius < 1`. -/
  innerRadius : Rational
  /-- Outer annulus radius `1 < outerRadius`. -/
  outerRadius : Rational
  /-- Positivity of `innerRadius`. -/
  inner_pos : 0 < innerRadius
  /-- `innerRadius < 1`. -/
  inner_lt_one : innerRadius < 1
  /-- `1 < outerRadius`. -/
  one_lt_outer : 1 < outerRadius
  /-- Uniform circle clearance at radius `innerRadius` across the entire cell `[lo, hi]`. -/
  innerUniform : Uniform (scalePath (reparamSubinterval path lo hi) path.shape.rawShift innerRadius)
  /-- Uniform circle clearance at radius `outerRadius` across the entire cell `[lo, hi]`. -/
  outerUniform : Uniform (scalePath (reparamSubinterval path lo hi) path.shape.rawShift outerRadius)
  /-- Radial clearance at endpoint `lo` connecting `|z| = 1` to the pre-crossing annulus boundary. -/
  radialLeft : match direction with
    | .insideToOutside => Uniform (radialPath ((path.symbol lo).polynomialize path.shape.rawShift) 1 outerRadius)
    | .outsideToInside => Uniform (radialPath ((path.symbol lo).polynomialize path.shape.rawShift) innerRadius 1)
  /-- Radial clearance at endpoint `hi` connecting `|z| = 1` to the post-crossing annulus boundary. -/
  radialRight : match direction with
    | .insideToOutside => Uniform (radialPath ((path.symbol hi).polynomialize path.shape.rawShift) innerRadius 1)
    | .outsideToInside => Uniform (radialPath ((path.symbol hi).polynomialize path.shape.rawShift) 1 outerRadius)
  /-- Certified annulus winding count at `lo`: `raw(r_out) - raw(r_in) = 4 * multiplicity`. -/
  annulus_raw_diff :
    Winding.Circle.raw (Boundary.Substitutions.prepare
      (scalePoly outerRadius ((path.symbol lo).polynomialize path.shape.rawShift))) -
    Winding.Circle.raw (Boundary.Substitutions.prepare
      (scalePoly innerRadius ((path.symbol lo).polynomialize path.shape.rawShift))) =
      4 * (multiplicity : Int)

constructive_injectivity CrossingAnnulus

set_option genInjectivity false in
/-- Certified isolated transverse unit-circle crossing event on `[lo, hi]`.

Retains the exact crossing contact root and factorization, strictly signed radial crossing
velocity, and uniform inner/outer annulus clearances proving the exact index jump `±multiplicity`. -/
structure CrossingEvent (path : Laurent.Path) (lo hi : Rational) where
  /-- Exact crossing parameter, unit-circle root, algebraic multiplicity, and cofactor factorization. -/
  contact : CrossingContact path lo hi
  /-- Certified radial crossing direction (`insideToOutside` or `outsideToInside`). -/
  direction : CrossingDirection
  /-- Strictly signed radial crossing velocity matching `direction`. -/
  radial_sign : match direction with
    | .insideToOutside =>
        0 < radialVelocity path path.shape.rawShift contact.time contact.point contact.multiplicity
    | .outsideToInside =>
        radialVelocity path path.shape.rawShift contact.time contact.point contact.multiplicity < 0
  /-- Uniform annulus and endpoint radial clearances certifying the winding jump. -/
  annulus : CrossingAnnulus path lo hi direction contact.multiplicity

constructive_injectivity CrossingEvent

namespace CrossingEvent

/-- Signed index jump contributed by this crossing event (`+m` inside-to-outside, `-m` outside-to-inside). -/
@[expose] def signedJump {path : Laurent.Path} {lo hi : Rational} (ev : CrossingEvent path lo hi) : Int :=
  ev.direction.sign * (ev.contact.multiplicity : Int)

/-- Extract a unit-circle clearance `Certificate p` from `Uniform (radialPath p 1 r)` at `s = 0`. -/
def radialPath_unit_cert_start {p : CoefficientPolynomial} {r : Rational}
    (u : Uniform (radialPath p 1 r)) : Certificate p where
  bound := u.bound
  positive := u.positive
  lower := fun z unit => by
    have hLow := u.lower 0 ⟨Rat.Fraction.Order.Basic.le_refl 0, by decide⟩ z unit
    rw [radialPath_symbol_eval p 1 r 0 z unit] at hLow
    have hOne : (⟨(1 : Rational) + 0 * (r - 1), 0⟩ : Canonical) * z = z := by
      have hR : (1 : Rational) + 0 * (r - 1) = 1 := by ring1
      rw [hR]
      exact one_mul z
    rwa [hOne] at hLow

/-- Extract a unit-circle clearance `Certificate p` from `Uniform (radialPath p r 1)` at `s = 1`. -/
def radialPath_unit_cert_end {p : CoefficientPolynomial} {r : Rational}
    (u : Uniform (radialPath p r 1)) : Certificate p where
  bound := u.bound
  positive := u.positive
  lower := fun z unit => by
    have hLow := u.lower 1 ⟨by decide, Rat.Fraction.Order.Basic.le_refl 1⟩ z unit
    rw [radialPath_symbol_eval p r 1 1 z unit] at hLow
    have hOne : (⟨r + 1 * (1 - r), 0⟩ : Canonical) * z = z := by
      have hR : r + (1 : Rational) * (1 - r) = 1 := by ring1
      rw [hR]
      exact one_mul z
    rwa [hOne] at hLow

/-- Exact common-polynomialization raw winding jump across a certified `CrossingEvent`
(endpoint unit-circle clearances are derived directly from `ev.annulus.radialLeft` and `ev.annulus.radialRight`). -/
theorem common_raw_jump {path : Laurent.Path} {lo hi : Rational} (ev : CrossingEvent path lo hi)
    (leftCommon : Boundary.Substitutions ((path.symbol lo).polynomialize path.shape.rawShift))
    (rightCommon : Boundary.Substitutions ((path.symbol hi).polynomialize path.shape.rawShift)) :
    Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon = 4 * ev.signedJump := by
  cases ev with
  | mk contact dir _ annulus =>
      cases contact with
      | mk _ _ mult _ _ =>
          cases annulus with
          | mk rIn rOut _ _ _ uIn uOut radL radR annDiff =>
              let shift := path.shape.rawShift
              let pL := (path.symbol lo).polynomialize shift
              let pR := (path.symbol hi).polynomialize shift
              let pL1 := Boundary.Substitutions.prepare (scalePoly 1 pL)
              let pR1 := Boundary.Substitutions.prepare (scalePoly 1 pR)
              let pLIn := Boundary.Substitutions.prepare (scalePoly rIn pL)
              let pLOut := Boundary.Substitutions.prepare (scalePoly rOut pL)
              let pRIn := Boundary.Substitutions.prepare (scalePoly rIn pR)
              let pROut := Boundary.Substitutions.prepare (scalePoly rOut pR)
              have hInEq : Winding.Circle.raw pRIn = Winding.Circle.raw pLIn :=
                scalePath_raw_eq uIn pLIn pRIn
              have hOutEq : Winding.Circle.raw pROut = Winding.Circle.raw pLOut :=
                scalePath_raw_eq uOut pLOut pROut
              cases dir with
              | insideToOutside =>
                  have hL1 : Winding.Circle.raw pL1 = Winding.Circle.raw leftCommon :=
                    scalePoly_one_raw_eq (radialPath_unit_cert_start radL) leftCommon pL1
                  have hR1 : Winding.Circle.raw pR1 = Winding.Circle.raw rightCommon :=
                    scalePoly_one_raw_eq (radialPath_unit_cert_end radR) rightCommon pR1
                  have hLeftToOut : Winding.Circle.raw pLOut = Winding.Circle.raw pL1 :=
                    radialPath_raw_eq radL pL1 pLOut
                  have hRightToIn : Winding.Circle.raw pR1 = Winding.Circle.raw pRIn :=
                    radialPath_raw_eq radR pRIn pR1
                  change Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon =
                    4 * ((1 : Int) * (mult : Int))
                  rw [← hL1, ← hR1, ← hLeftToOut, hRightToIn, hInEq, one_mul]
                  exact annDiff
              | outsideToInside =>
                  have hL1 : Winding.Circle.raw pL1 = Winding.Circle.raw leftCommon :=
                    scalePoly_one_raw_eq (radialPath_unit_cert_end radL) leftCommon pL1
                  have hR1 : Winding.Circle.raw pR1 = Winding.Circle.raw rightCommon :=
                    scalePoly_one_raw_eq (radialPath_unit_cert_start radR) rightCommon pR1
                  have hLeftToIn : Winding.Circle.raw pL1 = Winding.Circle.raw pLIn :=
                    radialPath_raw_eq radL pLIn pL1
                  have hRightToOut : Winding.Circle.raw pROut = Winding.Circle.raw pR1 :=
                    radialPath_raw_eq radR pR1 pROut
                  change Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon =
                    4 * ((-1 : Int) * (mult : Int))
                  rw [← hL1, ← hR1, hLeftToIn, ← hRightToOut, hOutEq]
                  have hAnn : Winding.Circle.raw pLOut - Winding.Circle.raw pLIn = 4 * (mult : Int) := annDiff
                  omega0

/-- Exact actual `Toeplitz.Comparison.index` jump across a certified `CrossingEvent`. -/
theorem index_jump {path : Laurent.Path} {lo hi : Rational} (ev : CrossingEvent path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index - left.ledger.index = ev.signedJump := by
  let leftCommon := Boundary.Substitutions.prepare ((path.symbol lo).polynomialize path.shape.rawShift)
  let rightCommon := Boundary.Substitutions.prepare ((path.symbol hi).polynomialize path.shape.rawShift)
  have hRaw := ev.common_raw_jump leftCommon rightCommon
  rw [left.common_raw_eq leftCommon, right.common_raw_eq rightCommon] at hRaw
  have hEq : 4 * (right.ledger.index - left.ledger.index) = 4 * ev.signedJump := by
    calc
      4 * (right.ledger.index - left.ledger.index)
          = 4 * ((path.shape.rawShift : Int) - left.ledger.index) -
              4 * ((path.shape.rawShift : Int) - right.ledger.index) := by ring1
      _ = 4 * ev.signedJump := hRaw
  exact Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hEq

end CrossingEvent

set_option genInjectivity false in
/-- Complete finite partition of `[lo, hi]` into certified clear segments and isolated crossing events. -/
inductive CrossingInventory (path : Laurent.Path) : Rational → Rational → Type 1 where
  /-- One uniformly clear subinterval `[lo, hi]` with zero index change. -/
  | clear {lo hi : Rational} (seg : ClearSegment path lo hi) : CrossingInventory path lo hi
  /-- One certified isolated transverse crossing cell `[lo, hi]`. -/
  | crossing {lo hi : Rational} (event : CrossingEvent path lo hi) : CrossingInventory path lo hi
  /-- Join two adjacent inventories at an intermediate boundary-clear cut `mid`. -/
  | join {lo mid hi : Rational} (midClear : EndpointLedger path mid)
      (left : CrossingInventory path lo mid) (right : CrossingInventory path mid hi) :
      CrossingInventory path lo hi

constructive_injectivity CrossingInventory

namespace CrossingInventory

/-- Total number of certified crossing events in the inventory. -/
@[expose] def eventCount {path : Laurent.Path} : {lo hi : Rational} → CrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .crossing _ => 1
  | _, _, .join _ left right => left.eventCount + right.eventCount

/-- Net signed boundary-crossing index jump summed across all listed crossing events. -/
@[expose] def signedCrossings {path : Laurent.Path} : {lo hi : Rational} → CrossingInventory path lo hi → Int
  | _, _, .clear _ => 0
  | _, _, .crossing ev => ev.signedJump
  | _, _, .join _ left right => left.signedCrossings + right.signedCrossings

/-- Total inside-to-outside crossing multiplicity. -/
@[expose] def totalOutward {path : Laurent.Path} : {lo hi : Rational} → CrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .crossing ev => match ev.direction with
      | .insideToOutside => ev.contact.multiplicity
      | .outsideToInside => 0
  | _, _, .join _ left right => left.totalOutward + right.totalOutward

/-- Total outside-to-inside crossing multiplicity. -/
@[expose] def totalInward {path : Laurent.Path} : {lo hi : Rational} → CrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .crossing ev => match ev.direction with
      | .insideToOutside => 0
      | .outsideToInside => ev.contact.multiplicity
  | _, _, .join _ left right => left.totalInward + right.totalInward

/-- `signedCrossings` equals `totalOutward - totalInward`. -/
theorem signedCrossings_eq_outward_sub_inward {path : Laurent.Path} :
    {lo hi : Rational} → (inv : CrossingInventory path lo hi) →
    inv.signedCrossings = (inv.totalOutward : Int) - (inv.totalInward : Int)
  | _, _, .clear _ => rfl
  | _, _, .crossing ev => by
      unfold signedCrossings totalOutward totalInward CrossingEvent.signedJump
      cases ev.direction <;> dsimp only [CrossingDirection.sign] <;> ring1
  | _, _, .join _ left right => by
      unfold signedCrossings totalOutward totalInward
      rw [signedCrossings_eq_outward_sub_inward left, signedCrossings_eq_outward_sub_inward right]
      change _ = ((left.totalOutward : Int) + (right.totalOutward : Int)) -
        ((left.totalInward : Int) + (right.totalInward : Int))
      ring1

/-- Global Laurent boundary-crossing index-jump theorem:
the difference between the actual endpoint `Toeplitz.Comparison` indices equals the exact
signed crossing sum across the complete certified inventory. -/
theorem laurent_index_jump_eq_signedCrossings {path : Laurent.Path} :
    {lo hi : Rational} → (inv : CrossingInventory path lo hi) →
    (left : EndpointLedger path lo) → (right : EndpointLedger path hi) →
    right.ledger.index - left.ledger.index = inv.signedCrossings
  | _, _, .clear seg, left, right => by
      unfold signedCrossings
      rw [seg.index_eq left right]
      ring1
  | _, _, .crossing ev, left, right => ev.index_jump left right
  | _, _, .join midClear leftInv rightInv, left, right => by
      unfold signedCrossings
      have hL := laurent_index_jump_eq_signedCrossings leftInv left midClear
      have hR := laurent_index_jump_eq_signedCrossings rightInv midClear right
      calc
        right.ledger.index - left.ledger.index
            = (midClear.ledger.index - left.ledger.index) + (right.ledger.index - midClear.ledger.index) := by ring1
        _ = leftInv.signedCrossings + rightInv.signedCrossings := by rw [hL, hR]

/-- Clean dot-notation alias for `laurent_index_jump_eq_signedCrossings`. -/
theorem index_jump_eq_signedCrossings {path : Laurent.Path} {lo hi : Rational}
    (inv : CrossingInventory path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index - left.ledger.index = inv.signedCrossings :=
  laurent_index_jump_eq_signedCrossings inv left right

end CrossingInventory

end Purelib.Polynomial.Laurent.Crossing
