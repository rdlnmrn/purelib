module

public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Radical
public import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Exact.PolynomialCount
import Purelib.Polynomial.Clearance.Box.Boundary.Factor
import Purelib.Polynomial.Clearance.Box.Boundary.Power
import Purelib.Polynomial.Clearance.Box.Boundary.Translated
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated.Squarefree
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Winding.Box.Power
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite complex root boxes with a certified squarefree representative and multiplicity in the original polynomial. -/

public section

namespace Purelib.RootIsolation.Winding.BoxCut

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Squarefree (Radical)
open Dense.Gaussian.Factorization.Identity
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Winding.Box
open Basic (quadrupledBoxWinding)
open Purelib.RootIsolation.Owner.Local.Basic (LocalOwner)

set_option genInjectivity false in
/-- An original polynomial, its certified radical, and a clear box of winding one for that radical. -/
structure SingletonBox where
  /-- Polynomial whose roots are counted with multiplicity. -/
  poly : CoefficientPolynomial
  /-- A squarefree factor with exactly the same geometric zeros as the original polynomial. -/
  radical : Radical poly
  /-- The radical's proper, boundary-clear rectangle with winding four. -/
  owner : LocalOwner radical.polynomial

constructive_injectivity SingletonBox

namespace SingletonBox

variable (b : SingletonBox)

/-- The squarefree representative retained by this box. -/
abbrev squarefree := b.radical.polynomial

/-- The original rational isolating rectangle. -/
abbrev box := b.owner.box

/-- The rectangle has positive width and height. -/
theorem proper : b.box.Proper := b.owner.proper

/-- The reduced winding counts exactly one distinct root. -/
theorem singleton : quadrupledBoxWinding b.squarefree b.box = 4 := b.owner.rawWindingFour

/-- The reduced winding is nonzero. -/
theorem winding_ne_zero : quadrupledBoxWinding b.squarefree b.box ≠ 0 :=
  fun zero => (by decide : (4 : Int) ≠ 0) (b.singleton.symm.trans zero)

/-- The retained squarefree representative is nonzero. -/
theorem squarefree_nonzero : b.squarefree.isZero = false := b.owner.clearance.isZero_false

/-- The retained squarefree representative has positive degree. -/
theorem squarefree_degree_pos : 0 < b.squarefree.natDegree :=
  Exact.degree_pos_of_winding b.squarefree_nonzero b.winding_ne_zero

/-- Transfer radical clearance to the original polynomial on any rectangle. -/
def sourceClearance {p : CoefficientPolynomial} (r : Radical p) {box : Box}
    (c : BoundaryClearance r.polynomial box) : BoundaryClearance p box :=
  (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance c r.exponent).ofFactor r.dividesPower

/-- A radical-free clear box contributes zero winding to the original polynomial. -/
theorem winding_zero_of_radical {p : CoefficientPolynomial} (r : Radical p) {box : Box}
    (proper : box.Proper) (c : BoundaryClearance r.polynomial box) (zero : quadrupledBoxWinding r.polynomial box = 0) :
    quadrupledBoxWinding p box = 0 := by
  let pc := Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance c r.exponent
  let left := sourceClearance r c
  let right := pc.ofFactor (factorization_swap r.dividesPower)
  have sum := Product.quadrupledBoxWinding_of_productIdentity
    box proper r.dividesPower left right
  rw [Power.quadrupledBoxWinding_polynomialPower proper c, zero, mul_zero] at sum
  have a := Exact.winding_nonnegative _ proper left
  have d := Exact.winding_nonnegative _ proper right
  omega0

/-- The two divisibility certificates transfer clearance to the original polynomial on the same boundary. -/
def clear : BoundaryClearance b.poly b.box :=
  sourceClearance b.radical b.owner.clearance

/-- Algebraic multiplicity read from the winding of the original polynomial. -/
def multiplicity : Nat := (quadrupledBoxWinding b.poly b.box).toNat / 4

/-- The raw source winding is four times a strictly positive multiplicity.

The radical contributes one root. Every remaining factor contributes a nonnegative integer winding. -/
theorem multiplicity_spec : 0 < b.multiplicity ∧ quadrupledBoxWinding b.poly b.box = 4 * (b.multiplicity : Int) := by
  have h : quadrupledBoxWinding b.poly b.box = 4 * (b.multiplicity : Int) :=
    Exact.winding_eq_four_mul_count b.poly b.proper b.clear
  have rest := b.clear.ofFactor (factorization_swap b.radical.divides)
  have total := Product.quadrupledBoxWinding_of_productIdentity
    b.box b.proper b.radical.divides b.owner.clearance rest
  have nonnegative := Exact.winding_nonnegative b.radical.cofactor b.proper rest
  change quadrupledBoxWinding b.poly b.box = quadrupledBoxWinding b.squarefree b.box + _ at total
  rw [b.singleton] at total
  have pos (m : Nat) (w : Int) (nn : 0 ≤ w) (eqn : 4 * (m : Int) = 4 + w) : 0 < m := by omega0
  exact ⟨pos _ _ nonnegative (h.symm.trans total), h⟩

/-- Regard an existing winding-one owner of a squarefree polynomial as a singleton box. -/
@[expose] def ofSquarefree {p : CoefficientPolynomial} (cert : Squarefree.Basic.SquarefreeCertificate p)
    (owner : LocalOwner p) : SingletonBox := ⟨p, Radical.ofSquarefree p cert, owner⟩

/-- A positive power has the same isolated root and the original squarefree winding-one owner. -/
@[expose] def ofPower {p : CoefficientPolynomial} (cert : Squarefree.Basic.SquarefreeCertificate p)
    (owner : LocalOwner p) (n : Nat) : SingletonBox :=
  ⟨Power.polynomialPower p (n + 1), Radical.ofPower p cert n, owner⟩

/-- Embed a Gaussian rational as the root of its translated coordinate on the square of radius one. -/
def ofGaussian (z : Canonical) : SingletonBox :=
  let pos : (0 : Rational) < 1 := by decide
  ofSquarefree (Linear.Translated.Squarefree.certificate z)
    ⟨Box.Square.Centered.Affine.centeredSquare z 1 pos.le, Box.Square.Centered.centeredSquare_proper z pos,
      Clearance.Box.Boundary.Translated.translatedCoordinate_boundaryClearance z pos,
      Affine.quadrupledBoxWinding_translatedCoordinate_centeredSquare z pos⟩

/-- Test a polynomial at the isolated root by counting the common factor on the same box. -/
def isZeroAt (q : CoefficientPolynomial) : Bool :=
  decide (quadrupledBoxWinding (GCD.extendedGCD b.squarefree q).gcd b.box = 4)

/-- The positive result certifies winding four for the common factor on this rectangle. -/
theorem isZeroAt_iff_winding (q : CoefficientPolynomial) :
    b.isZeroAt q = true ↔ quadrupledBoxWinding (GCD.extendedGCD b.squarefree q).gcd b.box = 4 :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- At a Gaussian-rational realization the common-factor winding test is equivalent to exact evaluation. -/
theorem isZeroAt_gaussian_iff (q : CoefficientPolynomial) {z : Canonical} (inside : b.box.Contains z)
    (root : b.poly.eval z = 0) : b.isZeroAt q = true ↔ q.eval z = 0 := by
  let g := GCD.extendedGCD b.squarefree q
  have id := factorizationOfCandidateEvals b.squarefree g.gcd g.pFactor (fun t _ => g.pIdentity t)
  have left := b.owner.clearance.ofFactor id
  have right := b.owner.clearance.ofFactor (factorization_swap id)
  have sum := Product.quadrupledBoxWinding_of_productIdentity
    b.box b.proper id left right
  rw [b.singleton] at sum
  have hz := (b.radical.eval_eq_zero_iff z).mpr root
  change b.squarefree.eval z = 0 at hz
  change decide (quadrupledBoxWinding g.gcd b.box = 4) = true ↔ _
  constructor
  · intro test
    have four := of_decide_eq_true test
    by_cases zero : g.gcd.eval z = 0
    · rw [g.qIdentity z, zero, zero_mul]
    · have tailZero : g.pFactor.eval z = 0 := by
        by_cases h : g.pFactor.eval z = 0
        · exact h
        · exact (Purelib.Data.Gaussian.Basic.Canonical.mul_ne_zero zero h ((g.pIdentity z).symm.trans hz)).elim
      have positive := Exact.winding_ge_four_of_gaussian_root (box := b.box) right inside tailZero
      omega0
  · intro zero
    apply decide_eq_true
    have both := g.identity z
    rw [hz, zero, mul_zero, mul_zero, add_zero] at both
    have positive := Exact.winding_ge_four_of_gaussian_root (box := b.box) left inside both
    have nn := Exact.winding_nonnegative _ b.proper right
    omega0

/-- A squarefree singleton box has multiplicity one. -/
theorem ofSquarefree_multiplicity {p : CoefficientPolynomial} (cert : Squarefree.Basic.SquarefreeCertificate p)
    (owner : LocalOwner p) : (ofSquarefree cert owner).multiplicity = 1 := by
  have spec := (ofSquarefree cert owner).multiplicity_spec.2
  change quadrupledBoxWinding p owner.box = _ at spec
  rw [owner.rawWindingFour] at spec
  omega0

/-- A positive power of a squarefree singleton box has multiplicity equal to its exponent. -/
theorem ofPower_multiplicity {p : CoefficientPolynomial} (cert : Squarefree.Basic.SquarefreeCertificate p)
    (owner : LocalOwner p) (n : Nat) : (ofPower cert owner n).multiplicity = n + 1 := by
  have spec := (ofPower cert owner n).multiplicity_spec.2
  change quadrupledBoxWinding (Power.polynomialPower p (n + 1)) owner.box = _ at spec
  rw [Power.quadrupledBoxWinding_polynomialPower owner.proper owner.clearance,
    owner.rawWindingFour] at spec
  omega0

/-- An embedded Gaussian rational has multiplicity one. -/
theorem ofGaussian_multiplicity (z : Canonical) : (ofGaussian z).multiplicity = 1 :=
  ofSquarefree_multiplicity _ _

/-- Testing a polynomial at an embedded Gaussian rational is equivalent to exact evaluation. -/
theorem ofGaussian_isZeroAt_iff (z : Canonical) (q : CoefficientPolynomial) :
    (ofGaussian z).isZeroAt q = true ↔ q.eval z = 0 := by
  apply (ofGaussian z).isZeroAt_gaussian_iff q (z := z)
  · exact Box.Square.Centered.centeredSquare_contains_center z (1 : Rational) (by decide : (0 : Rational) ≤ 1)
  · change (Linear.Translated.translatedCoordinate z).eval z = 0
    rw [Linear.Translated.translatedCoordinate_eval, sub_self]

end SingletonBox

end Purelib.RootIsolation.Winding.BoxCut

end
