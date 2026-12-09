module

public import Purelib.Polynomial.Winding.Box.Basic
public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
public import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.RootIsolation.Exact.Divisibility
import Purelib.RootIsolation.FTA.Squarefree.Prepare
import Purelib.Polynomial.Clearance.Box.Boundary.Factor
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Winding.Affine.Interior
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Winding.Box.Rouche
import Purelib.Polynomial.Clearance.Box.Dominance.Sum
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-! Natural winding counts with multiplicities for arbitrary boundary-clear Gaussian polynomials. -/

public section

namespace Purelib.RootIsolation.Exact

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian
open Squarefree.Decomposition.Basic (Factor factorProduct)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Factorization.Identity
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Winding.Box.Basic (quadrupledBoxWinding)

variable {box : Box}

private theorem linear_count {p : CoefficientPolynomial} (deg : p.natDegree = 1)
    (proper : box.Proper) (clear : BoundaryClearance p box) :
    ∃ m : Nat, quadrupledBoxWinding p box = 4 * (m : Int) := by
  let data := Roots.Linear.rootData deg
  have translated := clear.ofFactor (factorization_swap data.factorization)
  have sum := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity box proper data.factorization
    (clear.ofFactor data.factorization) translated
  rw [Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant data.leadingNonzero box, Int.zero_add] at sum
  by_cases zero : quadrupledBoxWinding (Linear.Translated.translatedCoordinate data.point) box = 0
  · exact ⟨0, sum.trans zero⟩
  · have inside := Winding.Affine.Interior.strictContains_of_winding_ne_zero data.point proper translated zero
    exact ⟨1, sum.trans (Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate data.point
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2)⟩

private theorem factor_count (f : Factor)
    (proper : box.Proper) (clear : BoundaryClearance f.polynomial box) :
    ∃ m : Nat, quadrupledBoxWinding f.polynomial box = 4 * (m : Int) := by
  by_cases higher : 2 ≤ f.polynomial.natDegree
  · let input : FTA.Squarefree.Input f.polynomial := ⟨f.squarefree, higher⟩
    exact Divisibility.raw_eq_four_mul higher f.squarefree input.elimination
      ⟨box, Box.refines_refl box, proper, clear⟩
  · have pos := f.degreePositive
    exact linear_count (by omega0) proper clear

private theorem product_count (proper : box.Proper) (fs : List Factor)
    (clear : BoundaryClearance (factorProduct fs) box) :
    ∃ m : Nat, quadrupledBoxWinding (factorProduct fs) box = 4 * (m : Int) := by
  induction fs with
  | nil =>
    exact ⟨0, Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant
      (by decide +kernel : (1 : Canonical) ≠ 0) box⟩
  | cons f fs ih =>
    let tail := factorProduct fs
    have identity := factorizationOfCandidateEvals (f.polynomial * tail) f.polynomial tail
      (fun z _ => DensePolynomial.eval_mul _ _ z)
    have left := clear.ofFactor identity
    have right := clear.ofFactor (factorization_swap identity)
    obtain ⟨a, ha⟩ := factor_count f proper left
    obtain ⟨b, hb⟩ := ih right
    refine ⟨a + b, ?_⟩
    change quadrupledBoxWinding (f.polynomial * tail) box = _
    rw [Winding.Box.Product.quadrupledBoxWinding_mul_of_boundaryClearances _ _ box proper left right, ha]
    change quadrupledBoxWinding tail box = _ at hb
    rw [hb]
    omega0

/-- The winding of a boundary-clear polynomial, counted with all repetitions, is four times a natural number. -/
theorem winding_eq_four_mul_count (p : CoefficientPolynomial) (proper : box.Proper) (clear : BoundaryClearance p box) :
    quadrupledBoxWinding p box = 4 * (((quadrupledBoxWinding p box).toNat / 4 : Nat) : Int) := by
  suffices ex : ∃ n : Nat, quadrupledBoxWinding p box = 4 * (n : Int) by
    obtain ⟨n, h⟩ := ex
    rw [h]
    change _ = 4 * (((4 * n) / 4 : Nat) : Int)
    rw [Purelib.Data.Nat.Division.mul_div_cancel_left n (by decide : 0 < 4)]
  cases Squarefree.Decomposition.Compute.preprocess p with
  | zero hz =>
    let corner : Canonical := ⟨box.xLower, box.yLower⟩
    have boundary : Purelib.Geometry.Rational.Box.Boundary.OnBoxBoundary box corner :=
      ⟨⟨le_refl _, box.x_valid, le_refl _, box.y_valid⟩, Or.inl rfl⟩
    exact False.elim (clear.eval_ne_zero boundary (DensePolynomial.eval_eq_zero_of_isZero hz corner))
  | constant nz deg =>
    refine ⟨0, (Winding.Box.Basic.quadrupledBoxWinding_normalize p box).symm.trans ?_⟩
    rw [DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nz deg]
    exact Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant (DensePolynomial.leadingCoeff_ne_zero nz) box
  | positive input =>
    let fs := input.decomposition.factors
    let prod := factorProduct fs
    have same : p.normalize = prod.normalize := by
      apply Extensionality.gaussian_normalized_eq_of_eval_eq (DensePolynomial.normalize_normalize p)
        (DensePolynomial.normalize_normalize prod)
      intro z
      exact (input.decomposition.evalIdentity z).trans (DensePolynomial.eval_normalize prod z).symm
    have evalEq (z : Canonical) : prod.eval z = p.eval z :=
      (input.decomposition.evalIdentity z).symm.trans (DensePolynomial.eval_normalize p z)
    have prodClear : BoundaryClearance prod box :=
      ⟨clear.bound, clear.positive, fun z h => (evalEq z) ▸ clear.lower z h⟩
    obtain ⟨n, hn⟩ := product_count proper fs prodClear
    exact ⟨n, (Winding.Box.Basic.quadrupledBoxWinding_normalize p box).symm.trans
      ((congrArg (fun q => quadrupledBoxWinding q box) same).trans
        ((Winding.Box.Basic.quadrupledBoxWinding_normalize prod box).trans hn))⟩

/-- Every boundary-clear Gaussian polynomial has nonnegative winding on a proper rectangle. -/
theorem winding_nonnegative (p : CoefficientPolynomial) (proper : box.Proper) (clear : BoundaryClearance p box) :
    0 ≤ quadrupledBoxWinding p box := by
  have nn (n : Nat) : (0 : Int) ≤ 4 * (n : Int) := by omega0
  exact (winding_eq_four_mul_count p proper clear).symm ▸ nn _

/-- Nonzero winding of a nonzero polynomial excludes degree zero. -/
theorem degree_pos_of_winding {p : CoefficientPolynomial} (nz : p.isZero = false)
    (w : quadrupledBoxWinding p box ≠ 0) : 0 < p.natDegree := by
  apply Nat.pos_of_ne_zero
  intro zero
  apply w
  have eq := (Winding.Box.Basic.quadrupledBoxWinding_normalize p box).symm
  rw [DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nz zero] at eq
  exact eq.trans (Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant
    (DensePolynomial.leadingCoeff_ne_zero nz) box)

/-- If a product has winding four, a nonzero-winding factor accounts for the whole count.
Its cofactor has winding zero on the same rectangle. -/
theorem factor_windings_of_nonzero {p g t : CoefficientPolynomial} (proper : box.Proper)
    (clear : BoundaryClearance p box) (one : quadrupledBoxWinding p box = 4)
    (factor : ProductIdentity p g t) (nonzero : quadrupledBoxWinding g box ≠ 0) :
    quadrupledBoxWinding g box = 4 ∧ quadrupledBoxWinding t box = 0 := by
  let left := clear.ofFactor factor
  let right := clear.ofFactor (factorization_swap factor)
  have sum := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity box proper factor left right
  have count := winding_eq_four_mul_count g proper left
  have nonnegative := winding_nonnegative t proper right
  rw [one] at sum
  have split_count (a b : Int) (n : Nat) (count : a = 4 * (n : Int)) (nz : a ≠ 0)
      (nn : 0 ≤ b) (sum : 4 = a + b) : a = 4 ∧ b = 0 := by
    constructor <;> omega0
  exact split_count _ _ _ count nonzero nonnegative sum

/-- An exact Gaussian root in a closed boundary-clear rectangle contributes at least four to its raw winding. -/
theorem winding_ge_four_of_gaussian_root {p : CoefficientPolynomial} (clear : BoundaryClearance p box)
    {z : Canonical} (inside : box.Contains z) (root : p.eval z = 0) : 4 ≤ quadrupledBoxWinding p box := by
  have strict := clear.strictContains_of_small inside (by rw [root, Canonical.normSq_zero]; exact clear.positive)
  have proper : box.Proper := ⟨strict.1.trans strict.2.1, strict.2.2.1.trans strict.2.2.2⟩
  have id := of_root root
  have tail := clear.ofFactor (factorization_swap id)
  have sum := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity box proper id (clear.ofFactor id) tail
  rw [Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate z
    strict.1 strict.2.1 strict.2.2.1 strict.2.2.2] at sum
  have nn := winding_nonnegative _ proper tail
  omega0

/-- Subtracting a Gaussian constant whose quadrance is below the boundary floor
preserves clearance and the exact winding on that rectangle. -/
theorem subtract_constant (proper : box.Proper) (clear : BoundaryClearance p box) {v : Canonical}
    (small : v.normSq < clear.bound) :
    Nonempty (BoundaryClearance (p + DensePolynomial.constant (-v)) box) ∧
      quadrupledBoxWinding (p + DensePolynomial.constant (-v)) box = quadrupledBoxWinding p box := by
  let q := DensePolynomial.constant (-v)
  have uniform (t : Canonical) (_ : Box.Boundary.OnBoxBoundary box t) : (q.eval t).normSq ≤ v.normSq := by
    rw [DensePolynomial.eval_constant, Canonical.normSq_neg]
  exact ⟨⟨Clearance.Box.Dominance.Sum.boundaryClearance_add_of_uniformBound p q box proper clear _ small uniform⟩,
    Winding.Box.Rouche.quadrupledBoxWinding_add_eq_of_uniformBound p q box proper clear _ small uniform⟩

/-- A Gaussian rational value in the closed rectangle with quadrance below the certified boundary floor
forces positive winding. Subtracting this single value preserves winding and gives an exact root. -/
theorem winding_ge_four_of_small_residual {p : CoefficientPolynomial}
    (clear : BoundaryClearance p box) {z : Canonical} (inside : box.Contains z)
    (small : Canonical.normSq (p.eval z) < clear.bound) :
    4 ≤ quadrupledBoxWinding p box := by
  have strict := clear.strictContains_of_small inside small
  obtain ⟨⟨perturbed⟩, shift⟩ := subtract_constant ⟨strict.1.trans strict.2.1, strict.2.2.1.trans strict.2.2.2⟩
    clear small
  rw [← shift]
  apply winding_ge_four_of_gaussian_root perturbed inside
  rw [DensePolynomial.eval_add, DensePolynomial.eval_constant, add_neg_cancel]

end Purelib.RootIsolation.Exact

end
