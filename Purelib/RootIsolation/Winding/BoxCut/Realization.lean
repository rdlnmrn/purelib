module

public import Purelib.RootIsolation.Winding.BoxCut.Basic
public import Purelib.Algebra.Galois.OrderedExtension.Taylor
public import Purelib.Algebra.Galois.Gaussian
import Purelib.Algebra.Galois.OrderedExtension.Sampling
import Purelib.Polynomial.Dense.Bivariate.GaussianCoordinates.Quadrance
import Purelib.RootIsolation.Exact.PolynomialCount
import Purelib.Algebra.Quadratic.Pair.ImaginaryField
import Purelib.Polynomial.Clearance.Box.Boundary.Factor
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Exact complex root tests in imaginary quadratic extensions of explicit Archimedean ordered fields. -/

public section

namespace Purelib.RootIsolation.Winding.BoxCut

open Purelib.Algebra.Galois
open ArchimedeanOrderedField (OrderEmbedding rationalArchimedeanOrderedField rationalArchimedeanOrderedField_lt_iff
  rationalArchimedeanOrderedField_pos_iff)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Bivariate.GaussianCoordinates
open Dense.Gaussian.Factorization.Identity
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)

variable {K : Type*} [ExplicitField K] [DecidableEq K] {ord : ArchimedeanOrderedField K}

/-- Both extension coordinates belong to the closed intervals of the rational rectangle. -/
def Contains (φ : OrderEmbedding rationalArchimedeanOrderedField ord) (box : Box) (z : Pair K (1 : K)) : Prop :=
  ord.Le (φ.ringMap.toFun box.xLower) z.re ∧ ord.Le z.re (φ.ringMap.toFun box.xUpper) ∧
    ord.Le (φ.ringMap.toFun box.yLower) z.im ∧ ord.Le z.im (φ.ringMap.toFun box.yUpper)

/-- A root in a closed boundary-clear rectangle over an explicit Archimedean ordered extension
forces raw winding at least four. -/
theorem winding_ge_four_of_extension_root (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    {p : CoefficientPolynomial} {box : Box} (clear : BoundaryClearance p box)
    {z : Pair K (1 : K)} (inside : Contains φ box z) (zero : evalPolyRing φ.ringMap.gaussian p z = 0) :
    4 ≤ quadrupledBoxWinding p box := by
  let norm := quadrancePolynomial φ.ringMap p
  let test := Dense.Bivariate.Basic.sub (Dense.Bivariate.Basic.constant (φ.ringMap.toFun clear.bound)) norm
  have reading (x y : K) : Dense.Bivariate.Basic.eval test x y =
      φ.ringMap.toFun clear.bound - Dense.Bivariate.Basic.eval norm x y := by
    rw [Dense.Bivariate.Basic.eval_sub, Dense.Bivariate.Basic.eval_constant]
  have pos : ord.Pos (Dense.Bivariate.Basic.eval test z.re z.im) := by
    rw [reading, eval_quadrancePolynomial, zero]
    change ord.Pos (φ.ringMap.toFun clear.bound - ((0 : K) ^ 2 + (0 : K) ^ 2))
    exact (show φ.ringMap.toFun clear.bound - ((0 : K) ^ 2 + (0 : K) ^ 2) = φ.ringMap.toFun clear.bound
      by ring1).symm ▸ φ.map_pos ((rationalArchimedeanOrderedField_pos_iff _).mpr clear.positive)
  obtain ⟨s, t, sl, su, tl, tu, small⟩ := φ.exists_positive_pair_closed test
    inside.1 inside.2.1 inside.2.2.1 inside.2.2.2 pos
  let v : Canonical := ⟨s, t⟩
  have reflect {a b : Rational} (h : ord.Lt (φ.ringMap.toFun a) (φ.ringMap.toFun b)) : a < b :=
    (rationalArchimedeanOrderedField_lt_iff _ _).mp ((φ.lt_iff a b).mp h)
  apply Exact.winding_ge_four_of_small_residual clear (z := v) ⟨sl, su, tl, tu⟩
  rw [reading, eval_quadrancePolynomial_scalar φ.ringMap p v] at small
  exact reflect small

include ord in
private theorem no_imaginary_scalar : Purelib.Algebra.Field.Squares.NoSquareRootOfNegativeOne (K := K) := by
  intro x eq
  have nn : ord.Nonneg (x ^ 2) := by
    by_cases h : x = 0
    · exact .inl (h ▸ (by ring1 : (0 : K) ^ 2 = 0))
    · rw [pow_two]; exact .inr (ord.pos_sq h)
  have pos := ord.pos_add_nonneg ord.pos_one nn
  rw [eq, add_neg_cancel] at pos
  exact ord.not_pos_zero pos

omit [DecidableEq K] in
private theorem product_at (φ : RingMap Canonical (Pair K (1 : K))) (z : Pair K (1 : K))
    {p a b : CoefficientPolynomial} (identity : ∀ t, p.eval t = a.eval t * b.eval t) :
    evalPolyRing φ p z = evalPolyRing φ a z * evalPolyRing φ b z :=
  (evalPolyRing_eval_congr charZero_canonical φ z (fun t =>
    (identity t).trans (DensePolynomial.eval_mul a b t).symm)).trans
    (evalPolyRing_mul charZero_canonical φ a b z)

include ord in
/-- A certified radical has the same zeros as its source polynomial in the imaginary quadratic extension
of any explicit Archimedean ordered field. -/
theorem evalPolyRing_radical_zero_iff {p : CoefficientPolynomial} (r : Dense.Gaussian.Squarefree.Radical p)
    (φ : RingMap Canonical (Pair K (1 : K))) (z : Pair K (1 : K)) :
    evalPolyRing φ r.polynomial z = 0 ↔ evalPolyRing φ p z = 0 := by
  constructor
  · intro zero
    rw [product_at φ z (eval_factorization r.divides), zero, zero_mul]
  · intro zero
    have power := product_at φ z (eval_factorization r.dividesPower)
    rw [zero, zero_mul] at power
    by_cases h : evalPolyRing φ r.polynomial z = 0
    · exact h
    · have nonzero (n : Nat) : evalPolyRing φ (Dense.Gaussian.Power.polynomialPower r.polynomial n) z ≠ 0 := by
        induction n with
        | zero =>
          change evalPolyRing φ (DensePolynomial.constant 1) z ≠ 0
          rw [evalPolyRing_constant, φ.map_one]
          exact fun eq => ord.pos_ne_zero ord.pos_one (congrArg Pair.re eq)
        | succ n ih =>
          rw [Dense.Gaussian.Power.polynomialPower, evalPolyRing_mul charZero_canonical]
          exact Purelib.Algebra.Quadratic.Pair.ImaginaryField.mul_ne_zero (no_imaginary_scalar (ord := ord)) h ih
      exact (nonzero r.exponent power).elim

namespace SingletonBox

/-- The common-factor winding test is exact at every root in the closed rectangle over an explicit
Archimedean ordered extension of the rationals. Boundary clearance supplies interiority. -/
theorem isZeroAt_spec (b : SingletonBox) (q : CoefficientPolynomial)
    (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    {z : Pair K 1} (inside : Contains φ b.box z)
    (root : evalPolyRing φ.ringMap.gaussian b.poly z = 0) :
    b.isZeroAt q = true ↔ evalPolyRing φ.ringMap.gaussian q z = 0 := by
  let ψ := φ.ringMap.gaussian
  let g := Dense.Gaussian.GCD.extendedGCD b.squarefree q
  have id := factorizationOfCandidateEvals b.squarefree g.gcd g.pFactor (fun t _ => g.pIdentity t)
  have left := b.owner.clearance.ofFactor id
  have right := b.owner.clearance.ofFactor (factorization_swap id)
  have sum := Purelib.Polynomial.Winding.Box.Product.quadrupledBoxWinding_of_productIdentity
    b.box b.proper id left right
  rw [b.singleton] at sum
  have rz := (evalPolyRing_radical_zero_iff (ord := ord) b.radical ψ z).mpr root
  change evalPolyRing ψ b.squarefree z = 0 at rz
  apply (b.isZeroAt_iff_winding q).trans
  change quadrupledBoxWinding g.gcd b.box = 4 ↔ evalPolyRing ψ q z = 0
  constructor
  · intro accepted
    by_cases common : evalPolyRing ψ g.gcd z = 0
    · rw [product_at ψ z g.qIdentity, common, zero_mul]
    · have remainder : evalPolyRing ψ g.pFactor z = 0 := by
        by_cases remains : evalPolyRing ψ g.pFactor z = 0
        · exact remains
        · exact (Purelib.Algebra.Quadratic.Pair.ImaginaryField.mul_ne_zero (no_imaginary_scalar (ord := ord))
            common remains ((product_at ψ z g.pIdentity).symm.trans rz)).elim
      have greater := winding_ge_four_of_extension_root φ (box := b.box) right inside remainder
      exact False.elim (by omega0)
  · intro queryZero
    have bezout := evalPolyRing_eval_congr charZero_canonical ψ
      (q := g.left * b.squarefree + g.right * q) z (fun t => by
      rw [g.identity t, DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul])
    rw [evalPolyRing_add charZero_canonical, evalPolyRing_mul charZero_canonical, evalPolyRing_mul charZero_canonical,
      rz, queryZero, mul_zero, mul_zero, add_zero] at bezout
    have positive := winding_ge_four_of_extension_root φ (box := b.box) left inside bezout
    have nn := Exact.winding_nonnegative _ b.proper right
    omega0

end SingletonBox

end Purelib.RootIsolation.Winding.BoxCut

end
