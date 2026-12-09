module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.ScalarAtlas
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.Data.Rat.Sign.Variation
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.PrincipalVariation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Algebra.Ring.Multiplication
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Finite rational Jacobi operators and their symplectic transfer recurrence. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical sub_re mul_re mul_im)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian

private def upperCoupling {n : Nat} (c : Fin (n - 1) → Rational) (i j : Fin n) : Rational :=
  if edge : i.val + 1 = j.val then c ⟨i.val, by have := j.isLt; omega0⟩ else 0

/-- The real symmetric Jacobi matrix with diagonal `b` and adjacent couplings `c`. -/
def jacobiMatrix {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) : SquareMatrix Canonical n :=
  matrixOfFn fun i j =>
    ⟨(if i = j then b i else 0) + (upperCoupling c i j + upperCoupling c j i), 0⟩

/-- The same coupling occurs on both sides of the diagonal and all entries are real. -/
theorem jacobiMatrix_hermitian {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) :
    IsHermitian (jacobiMatrix b c) := by
  intro i j
  unfold jacobiMatrix
  rw [matrixOfFn_apply, matrixOfFn_apply]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (if i = j then b i else 0) + _ = (if j = i then b j else 0) + _
    by_cases equal : i = j
    · subst j
      rfl
    · rw [ite_eq_right equal, ite_eq_right (Ne.symm equal), add_comm (upperCoupling c i j)]
  · exact neg_zero.symm

/-- Read a diagonal entry of a Jacobi matrix. -/
theorem jacobiMatrix_diagonal {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (i : Fin n) :
    jacobiMatrix b c i i = ⟨b i, 0⟩ := by
  rw [jacobiMatrix, matrixOfFn_apply, ite_eq_left rfl, upperCoupling,
    dite_eq_right (show i.val + 1 ≠ i.val by omega0), zero_add, add_zero]

/-- Read the two adjacent off-diagonal entries of a Jacobi matrix. -/
theorem jacobiMatrix_edge {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (i j : Fin n)
    (adj : i.val + 1 = j.val) :
    let edge : Fin (n - 1) := ⟨i.val, by have := j.isLt; omega0⟩
    jacobiMatrix b c i j = ⟨c edge, 0⟩ ∧ jacobiMatrix b c j i = ⟨c edge, 0⟩ := by
  have ne : i ≠ j := fun eq => by have v := congrArg Fin.val eq; omega0
  have backwards : j.val + 1 ≠ i.val := by omega0
  have a : upperCoupling c i j = c ⟨i.val, by have := j.isLt; omega0⟩ := by
    rw [upperCoupling, dite_eq_left adj]
  have z : upperCoupling c j i = 0 := by rw [upperCoupling, dite_eq_right backwards]
  constructor
  · rw [jacobiMatrix, matrixOfFn_apply, ite_eq_right ne, a, z, add_zero, zero_add]
  · rw [jacobiMatrix, matrixOfFn_apply, ite_eq_right (Ne.symm ne), a, z, zero_add, zero_add]

/-- Non-adjacent entries of a Jacobi matrix vanish. -/
theorem jacobiMatrix_sparse {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (i j : Fin n)
    (far : i.val + 1 < j.val ∨ j.val + 1 < i.val) : jacobiMatrix b c i j = 0 := by
  have gaps : i.val ≠ j.val ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val := by
    rcases far with lt | gt <;> exact ⟨by omega0, by omega0, by omega0⟩
  have ne : i ≠ j := fun eq => gaps.1 (congrArg Fin.val eq)
  rw [jacobiMatrix, matrixOfFn_apply, ite_eq_right ne, upperCoupling, upperCoupling,
    dite_eq_right gaps.2.1, dite_eq_right gaps.2.2,
    zero_add, zero_add]
  rfl

namespace Jacobi

open Purelib.Data.Rat
open Fraction.Order.Arithmetic (add_lt_add_direct neg_lt_neg_direct exact_rational_sq_pos mul_pos_direct)

/-- Propagate the value and incoming flux to the next site at rational spectral parameter `energy`.
The incoming flux at site `k` is the preceding coupling times the preceding value. -/
def transfer (b c energy : Rational) (state : Rational × Rational) : Rational × Rational :=
  (((energy - b) * state.1 - state.2) / c, c * state.1)

/-- Shifting the diagonal by `-energy` at energy `0` equals the unshifted transfer at `energy`. -/
theorem transfer_shift (b c energy : Rational) (u : Rational × Rational) :
    transfer (b - energy) c 0 u = transfer b c energy u := by
  unfold transfer
  have h : (0 - (b - energy)) * u.1 - u.2 = (energy - b) * u.1 - u.2 := by ring1
  rw [h]

/-- Left Robin initial state `(1, γL)` at site `(b0, c0)` equals the Dirichlet step at `(b0 + γL, c0)`. -/
theorem transfer_robin (b0 c0 energy γL : Rational) :
    transfer b0 c0 energy (1, γL) = transfer (b0 + γL) c0 energy (1, 0) := by
  unfold transfer
  have h : (energy - b0) * 1 - γL = (energy - (b0 + γL)) * 1 - 0 := by ring1
  rw [h]

/-- The propagated value solves the original three-term Jacobi equation. -/
theorem transfer_equation (b c energy : Rational) (hc : c ≠ 0) (u : Rational × Rational) :
    u.2 + b * u.1 + c * (transfer b c energy u).1 = energy * u.1 := by
  unfold transfer
  rw [mul_comm c, Fraction.Field.div_mul_cancel_of_ne _ _ hc]
  ring1

/-- The transfer preserves the alternating flux pairing, also for negative couplings. -/
theorem transfer_symplectic (b c energy : Rational) (hc : c ≠ 0) (u v : Rational × Rational) :
    (transfer b c energy u).1 * (transfer b c energy v).2 -
      (transfer b c energy u).2 * (transfer b c energy v).1 = u.1 * v.2 - u.2 * v.1 := by
  let f (w : Rational × Rational) := (energy - b) * w.1 - w.2
  change f u / c * (c * v.1) - (c * u.1) * (f v / c) = _
  rw [← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ hc,
    mul_comm (c * u.1), ← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ hc]
  dsimp only [f]
  ring1

open Purelib.LinearAlgebra.Symplectic (ScalarShear LagrangianPath)

/-- Three elementary shears rotate and rescale the value and flux after adding the site potential. -/
def rotationShears (c : Rational) : List ScalarShear := [.upper (-c⁻¹), .lower c, .upper (-c⁻¹)]

/-- The four elementary symplectic segments give exactly the value and flux of the transfer recurrence. -/
theorem spatial_step (b c energy : Rational) (hc : c ≠ 0) (u : Rational × Rational) :
    ((.lower (b - energy) :: rotationShears c) : List ScalarShear).foldl (fun w s => s.act 1 w) u =
      transfer b c energy u := by
  let v := u.2 + (b - energy) * u.1
  have unit := Fraction.Field.mul_inv_cancel c hc
  have mid : v + c * (u.1 + -c⁻¹ * v) = c * u.1 := by
    calc
      _ = c * u.1 + (1 - c * c⁻¹) * v := by ring1
      _ = _ := by rw [unit]; ring1
  have finish : u.1 + -c⁻¹ * v + -c⁻¹ * (c * u.1) = ((energy - b) * u.1 - u.2) / c := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (1 - c * c⁻¹) * u.1 - v * c⁻¹ := by ring1
      _ = _ := by rw [unit]; dsimp only [v]; ring1
  dsimp only [rotationShears, List.foldl, ScalarShear.act, ScalarShear.velocity, transfer]
  simp only [-eq_self, -iff_self, one_mul, add_zero]
  change (u.1 + -c⁻¹ * v + -c⁻¹ * (v + c * (u.1 + -c⁻¹ * v)), v + c * (u.1 + -c⁻¹ * v)) = _
  rw [mid, finish]

open Sign.Basic (sign sign_mul sign_of_pos sign_of_neg sign_zero)
open Sign.Jump (signJump)

/-- The two upper shears of an oriented rotation contribute the doubled sign distance
between the incoming and outgoing horizontal coordinates, including zero endpoints. -/
private theorem rotation_jump (x y c : Rational) (hc : c < 0) :
    (sign ((-c * y) * (x + y)) - sign ((-c * y) * x)) +
      (sign ((c * x) * y) - sign ((c * x) * (x + y))) = (signJump x y : Int) := by
  have expr : (sign ((-c * y) * (x + y)) - sign ((-c * y) * x)) +
      (sign ((c * x) * y) - sign ((c * x) * (x + y))) =
        (sign x + sign y) * sign (x + y) - 2 * sign x * sign y := by
    simp only [sign_mul, Sign.Basic.sign_neg, sign_of_neg hc]
    ring1
  rw [expr, signJump]
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · have both := add_lt_add_direct hx hy
    rw [zero_add] at both
    rw [sign_of_neg both, sign_of_neg hx, sign_of_neg hy]
    decide +kernel
  · rw [add_zero, sign_zero, sign_of_neg hx]
    decide +kernel
  · rw [sign_of_neg hx, sign_of_pos hy, show (-1 : Int) + 1 = 0 by decide, zero_mul]
    decide +kernel
  · rw [zero_add, sign_zero, sign_of_neg hy]
    decide +kernel
  · rw [zero_add, sign_zero]
    decide +kernel
  · rw [zero_add, sign_zero, sign_of_pos hy]
    decide +kernel
  · rw [sign_of_pos hx, sign_of_neg hy, show (1 : Int) + -1 = 0 by decide, zero_mul]
    decide +kernel
  · rw [add_zero, sign_zero, sign_of_pos hx]
    decide +kernel
  · have both := add_lt_add_direct hx hy
    rw [zero_add] at both
    rw [sign_of_pos both, sign_of_pos hx, sign_of_pos hy]
    decide +kernel

/-- The doubled Maslov count through one oriented site is determined by the signs of its two
boundary values. Intermediate shear endpoints may be vertical. -/
theorem spatial_step_jump (b c energy : Rational) (hc : c < 0) (u : Rational × Rational) :
    scalarShearTotalTwice u (.lower (b - energy) :: rotationShears c) =
      (signJump u.1 (transfer b c energy u).1 : Int) := by
  let w := u.2 + (b - energy) * u.1
  let y := (transfer b c energy u).1
  have scaled : -c⁻¹ * w = y := by
    dsimp only [y, transfer, w]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have incoming : w = -c * y := by
    have eq := transfer_equation b c energy hc.ne u
    change u.2 + b * u.1 + c * y = energy * u.1 at eq
    calc
      w = (u.2 + b * u.1 + c * y) - energy * u.1 - c * y := by dsimp only [w]; ring1
      _ = -c * y := by rw [eq]; ring1
  have vertical : w + c * (u.1 + y) = c * u.1 := by rw [incoming]; ring1
  have finalX : u.1 + y + -c⁻¹ * (c * u.1) = y := by
    have unit := Fraction.Field.mul_inv_cancel c hc.ne
    calc
      _ = y + (1 - c * c⁻¹) * u.1 := by ring1
      _ = y := by rw [unit]; ring1
  dsimp only [rotationShears, scalarShearTotalTwice, scalarShearJumpTwice, ScalarShear.act, ScalarShear.velocity]
  simp only [-eq_self, -iff_self, one_mul, add_zero, zero_add]
  change (sign (w * (u.1 + -c⁻¹ * w)) - sign (w * u.1)) +
    (sign ((w + c * (u.1 + -c⁻¹ * w)) * (u.1 + -c⁻¹ * w + -c⁻¹ * (w + c * (u.1 + -c⁻¹ * w)))) -
      sign ((w + c * (u.1 + -c⁻¹ * w)) * (u.1 + -c⁻¹ * w))) = _
  rw [scaled, vertical, finalX, incoming]
  exact rotation_jump u.1 y c hc

/-- The negative off-diagonal convention fixes the orientation of the spatial lift at every site. -/
@[expose] def orientedCoupling (c : Rational) : Rational := if c < 0 then c else -c

/-- Orienting a nonzero edge leaves its magnitude nonzero. -/
theorem orientedCoupling_ne {c : Rational} (hc : c ≠ 0) : orientedCoupling c ≠ 0 := by
  unfold orientedCoupling
  split
  · exact hc
  · exact fun zero => hc (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero zero)

/-- At positive coupling the oriented transfer differs from the original by a common minus sign
on both frame coordinates. Thus both propagate the same projective Lagrangian line. -/
theorem oriented_transfer (b c energy : Rational) (u : Rational × Rational) :
    let raw := transfer b c energy u
    transfer b (orientedCoupling c) energy u = if c < 0 then raw else (-raw.1, -raw.2) := by
  dsimp only
  unfold orientedCoupling
  split
  · rfl
  · unfold transfer
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Purelib.Data.Rat.Fraction.inv_neg, mul_neg, Purelib.Algebra.Ring.Multiplication.neg_mul]

/-- Read a site together with its oriented outgoing coupling, including the right Dirichlet edge. -/
@[expose] def siteAt {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (i : Fin n) :
    Rational × Rational :=
  (b i, if edge : i.val + 1 < n then orientedCoupling (c ⟨i.val, by omega0⟩) else -1)

/-- Site potential and outgoing coupling. The right Dirichlet boundary uses unit negative coupling. -/
@[expose] def siteData {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) :
    List (Rational × Rational) :=
  List.ofFn (siteAt b c)

private theorem siteAt_negative {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) (i : Fin n) : (siteAt b c i).2 < 0 := by
  dsimp only [siteAt]
  split
  · unfold orientedCoupling
    split
    · assumption
    · rename_i nonnegative
      have positive := lt_of_le_of_ne (le_of_not_gt nonnegative) (Ne.symm (hc _))
      have neg := neg_lt_neg_direct positive
      rwa [neg_zero] at neg
  · decide +kernel

/-- Every outgoing coupling in the oriented chain is strictly negative, including the Dirichlet boundary. -/
theorem siteData_negative {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) : ∀ a ∈ siteData b c, a.2 < 0 := by
  intro a member
  obtain ⟨i, eq⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member
  subst a
  exact siteAt_negative b c hc i

/-- Every retained site has a nonzero outgoing coupling, including the Dirichlet boundary. -/
theorem siteData_nonzero {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) (a : Rational × Rational) (m : a ∈ siteData b c) : a.2 ≠ 0 :=
  (siteData_negative b c hc a m).ne

private def steps (energy : Rational) : List (Rational × Rational) → List ScalarShear
  | [] => []
  | (b, c) :: tail => .lower (b - energy) :: rotationShears c ++ steps energy tail

/-- Composing all spatial shears agrees with the recurrence on the same list of sites. -/
private theorem steps_read (energy : Rational) : ∀ (sites : List (Rational × Rational)) (u : Rational × Rational),
    (∀ a ∈ sites, a.2 ≠ 0) → (steps energy sites).foldl (fun w s => s.act 1 w) u =
      sites.foldl (fun w a => transfer a.1 a.2 energy w) u
  | [], _, _ => rfl
  | (b, c) :: tail, u, nz => by
    change (((.lower (b - energy) :: rotationShears c) : List ScalarShear) ++ steps energy tail).foldl _ u = _
    rw [Purelib.Data.List.Fold.foldl_append, spatial_step b c energy (nz _ (.head _)) u]
    exact steps_read energy tail _ (fun a m => nz a (.tail _ m))

/-- Nonempty spatial shear sequence. Only the zero-site operator needs a stationary segment. -/
def spatialSteps (energy : Rational) (sites : List (Rational × Rational)) : ScalarShear × List ScalarShear :=
  match sites with
  | [] => (.upper 0, [])
  | (b, c) :: tail => (.lower (b - energy), rotationShears c ++ steps energy tail)

private theorem spatialSteps_read (energy : Rational) (sites : List (Rational × Rational))
    (nz : ∀ a ∈ sites, a.2 ≠ 0) :
    let seq := spatialSteps energy sites
    seq.2.foldl (fun w s => s.act 1 w) (seq.1.act 1 (1, 0)) =
      sites.foldl (fun w a => transfer a.1 a.2 energy w) (1, 0) := by
  cases sites with
  | nil =>
    change ((1 : Rational) + 1 * (0 * 0), (0 : Rational) + 1 * 0) = (1, 0)
    rw [mul_zero, one_mul, add_zero, add_zero]
  | cons site rest =>
    obtain ⟨b, c⟩ := site
    exact steps_read energy ((b, c) :: rest) (1, 0) nz

/-- Horizontal values after each successive Jacobi transfer at the supplied energy, in site order. -/
@[expose] def propagatedValues (energy : Rational) (u : Rational × Rational) :
    List (Rational × Rational) → List Rational
  | [] => []
  | (b, c) :: rest =>
    let next := transfer b c energy u
    next.1 :: propagatedValues energy next rest

private theorem steps_variation (energy : Rational) : ∀ (sites : List (Rational × Rational)) (u : Rational × Rational),
    (∀ a ∈ sites, a.2 < 0) → scalarShearTotalTwice u (steps energy sites) =
      (Sign.Variation.variation2 (u.1 :: propagatedValues energy u sites) : Int)
  | [], _, _ => rfl
  | (b, c) :: rest, u, negative => by
    have hc := negative (b, c) (.head _)
    let next := transfer b c energy u
    change scalarShearTotalTwice u ((.lower (b - energy) :: rotationShears c) ++ steps energy rest) =
      ((signJump u.1 next.1 + Sign.Variation.variation2 (next.1 :: propagatedValues energy next rest) : Nat) : Int)
    rw [scalarShearTotalTwice_append, spatial_step_jump b c energy hc, spatial_step b c energy hc.ne,
      Int.natCast_add, steps_variation energy rest next (fun a m => negative a (.tail _ m))]

/-- The whole oriented spatial lift counts the doubled node variation at any rational energy
for any initial rational boundary state `u`. -/
theorem spatialSteps_variation_from (energy : Rational) (u : Rational × Rational)
    (sites : List (Rational × Rational)) (negative : ∀ a ∈ sites, a.2 < 0) :
    let seq := spatialSteps energy sites
    scalarShearTotalTwice u (seq.1 :: seq.2) =
      (Sign.Variation.variation2 (u.1 :: propagatedValues energy u sites) : Int) := by
  cases sites with
  | nil =>
    change scalarShearTotalTwice u [.upper 0] = 0
    unfold scalarShearTotalTwice scalarShearJumpTwice
    change (sign (u.2 * (u.1 + 1 * (0 * u.2))) - sign (u.2 * u.1)) + 0 = 0
    have h0 : u.1 + 1 * (0 * u.2) = u.1 := by ring1
    rw [h0, Int.sub_self, Int.add_zero]
  | cons site rest =>
    obtain ⟨b, c⟩ := site
    exact steps_variation energy ((b, c) :: rest) u negative

/-- The whole oriented spatial lift counts the doubled node variation at any rational energy. -/
theorem spatialSteps_variation (energy : Rational) (sites : List (Rational × Rational))
    (negative : ∀ a ∈ sites, a.2 < 0) :
    let seq := spatialSteps energy sites
    scalarShearTotalTwice (1, 0) (seq.1 :: seq.2) =
      (Sign.Variation.variation2 (1 :: propagatedValues energy (1, 0) sites) : Int) :=
  spatialSteps_variation_from energy (1, 0) sites negative

open Matrix.Hermitian (leadingPrincipal leadingPrincipal_tridiagonal_step)
open Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_one)
open Algebraic (leadingMinor followingMinors)

private theorem first_minor {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (positive : 0 < n) :
    leadingMinor (jacobiMatrix b c) 1 positive = b ⟨0, positive⟩ := by
  rw [leadingMinor, scalarDeterminant_one, leadingPrincipal, matrixOfFn_apply, jacobiMatrix_diagonal]
  rfl

/-- Successive leading principal determinants satisfy the Jacobi recurrence with the original squared edge. -/
private theorem minor_recurrence {n k : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (bound : k + 2 ≤ n) :
    let A := jacobiMatrix b c
    let edge := c ⟨k, by omega0⟩
    leadingMinor A (k + 2) bound = b ⟨k + 1, by omega0⟩ * leadingMinor A (k + 1) (by omega0) -
      edge * edge * leadingMinor A k (by omega0) := by
  let prev : Fin n := ⟨k, by omega0⟩
  let last : Fin n := ⟨k + 1, by omega0⟩
  have entries := jacobiMatrix_edge b c prev last rfl
  have det := leadingPrincipal_tridiagonal_step (jacobiMatrix b c) bound (jacobiMatrix_sparse b c)
  dsimp only at det
  rw [jacobiMatrix_diagonal, entries.1, entries.2] at det
  have re := congrArg Canonical.re det
  simp only [sub_re, mul_re, mul_im, zero_mul, mul_zero,
    add_zero, Purelib.Algebra.Ring.Normalization.sub_zero] at re
  exact re

private theorem opposite_at_zero {n k : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ i, c i ≠ 0) (bound : k + 2 ≤ n) (reg : leadingMinor (jacobiMatrix b c) k (by omega0) ≠ 0)
    (zero : leadingMinor (jacobiMatrix b c) (k + 1) (by omega0) = 0) :
    leadingMinor (jacobiMatrix b c) k (by omega0) * leadingMinor (jacobiMatrix b c) (k + 2) bound < 0 := by
  let x := leadingMinor (jacobiMatrix b c) k (by omega0)
  let edge := c ⟨k, by omega0⟩
  have recur := minor_recurrence b c bound
  dsimp only at recur
  rw [zero, mul_zero] at recur
  rw [recur]
  change x * (0 - edge * edge * x) < 0
  rw [show x * (0 - edge * edge * x) = -((edge * x) * (edge * x)) by ring1]
  have product := exact_rational_sq_pos
    (Fraction.mul_ne_zero (hc ⟨k, by omega0⟩) reg)
  rw [pow_two] at product
  have neg := neg_lt_neg_direct product
  rwa [neg_zero] at neg

private def remainingSites {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (k len : Nat) (bound : k + len ≤ n) : List (Rational × Rational) :=
  List.ofFn fun i : Fin len => siteAt b c ⟨k + i.val, by have := i.isLt; omega0⟩

private theorem remaining_cons {n k len : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (bound : k + (len + 1) ≤ n) :
    remainingSites b c k (len + 1) bound =
      siteAt b c ⟨k, by omega0⟩ :: remainingSites b c (k + 1) len (by omega0) := by
  rw [remainingSites, Purelib.Data.List.OfFn.Basic.ofFn_succ]
  apply congrArg₂ List.cons
  · rfl
  · apply Purelib.Data.List.OfFn.Basic.ofFn_congr
    intro i
    apply congrArg (siteAt b c)
    apply Fin.ext
    change k + (i.val + 1) = k + 1 + i.val
    omega0

/-- Positive scaling carries a transfer state to the two adjacent values in the continuant recurrence. -/
private theorem transfer_scale (b c : Rational) (hc : c ≠ 0) (u : Rational × Rational) (p : Rational) :
    let v := transfer b c 0 u
    (p * -c) * v.1 = p * (b * u.1 + u.2) ∧ (p * -c) * v.2 = -(c * c) * (p * u.1) := by
  let v := transfer b c 0 u
  have eq := transfer_equation b c 0 hc u
  change u.2 + b * u.1 + c * v.1 = 0 * u.1 at eq
  rw [zero_mul] at eq
  constructor
  · change (p * -c) * v.1 = _
    calc
      _ = p * (b * u.1 + u.2) - p * (u.2 + b * u.1 + c * v.1) := by ring1
      _ = _ := by rw [eq]; ring1
  · change (p * -c) * (c * u.1) = _
    ring1

private theorem minor_eq {n a b : Nat} (A : SquareMatrix Canonical n) (e : a = b)
    (ha : a ≤ n) (hb : b ≤ n) : leadingMinor A a ha = leadingMinor A b hb := by
  subst e; rfl

private theorem node_signs {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) :
    ∀ (len k : Nat) (bound : k + len ≤ n) (u : Rational × Rational) (p : Rational), 0 < p →
    leadingMinor (jacobiMatrix b c) k (by omega0) = p * u.1 →
    (∀ h : k < n, leadingMinor (jacobiMatrix b c) (k + 1) h = p * (b ⟨k, h⟩ * u.1 + u.2)) →
      List.Forall₂ (fun x y => sign x = sign y)
        (propagatedValues 0 u (remainingSites b c k len bound)) (followingMinors (jacobiMatrix b c) k len bound) ∧
      ∃ q : Rational, 0 < q ∧
        leadingMinor (jacobiMatrix b c) (k + len) bound =
          q * ((remainingSites b c k len bound).foldl (fun w a => transfer a.1 a.2 0 w) u).1
  | 0, _, _, u, p, hp, current, _ => ⟨.nil, p, hp, current⟩
  | len + 1, k, bound, u, p, hp, current, next => by
    let i : Fin n := ⟨k, by omega0⟩
    let e := (siteAt b c i).2
    let v := transfer (b i) e 0 u
    let q := p * -e
    have he : e < 0 := siteAt_negative b c hc i
    have pos := neg_lt_neg_direct he
    rw [neg_zero] at pos
    have hq : 0 < q := mul_pos_direct hp pos
    have scales := transfer_scale (b i) e he.ne u p
    have middle : leadingMinor (jacobiMatrix b c) (k + 1) (by omega0) = q * v.1 :=
      (next i.isLt).trans scales.1.symm
    have further (h : k + 1 < n) :
        leadingMinor (jacobiMatrix b c) (k + 2) h = q * (b ⟨k + 1, h⟩ * v.1 + v.2) := by
      let raw := c ⟨k, by omega0⟩
      have sq : e * e = raw * raw := by
        dsimp only [e, siteAt]
        rw [dite_eq_left h]
        unfold orientedCoupling
        split
        · rfl
        · ring1
      have recur := minor_recurrence b c h
      dsimp only at recur
      rw [recur, middle, current]
      have flux : q * v.2 = -(raw * raw) * (p * u.1) := by
        have fluxEq : q * v.2 = -(e * e) * (p * u.1) := scales.2
        exact (fluxEq.trans (congrArg (fun z => -z * (p * u.1)) sq))
      change b _ * (q * v.1) - raw * raw * (p * u.1) = _
      rw [mul_add, flux]
      ring1
    have ih := node_signs b c hc len (k + 1) (by omega0) v q hq middle further
    rw [remaining_cons]
    refine ⟨?_, ?_⟩
    · change List.Forall₂ _ (v.1 :: propagatedValues 0 v (remainingSites b c (k + 1) len (by omega0)))
        (leadingMinor (jacobiMatrix b c) (k + 1) _ :: followingMinors (jacobiMatrix b c) (k + 1) len _)
      refine .cons ?_ ih.1
      rw [middle, sign_mul, sign_of_pos hq, Int.one_mul]
    · obtain ⟨r, hr, hEnd⟩ := ih.2
      exact ⟨r, hr,
        (minor_eq (jacobiMatrix b c) (by omega0 : k + (len + 1) = k + 1 + len) bound (by omega0)).trans hEnd⟩

private theorem nodes_eq_minors {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) :
    Sign.Variation.variation2 (1 :: propagatedValues 0 (1, 0) (siteData b c)) =
      Sign.Variation.variation2 (1 :: followingMinors (jacobiMatrix b c) 0 n (by omega0)) := by
  have initial (h : 0 < n) : leadingMinor (jacobiMatrix b c) 1 h = 1 * (b ⟨0, h⟩ * 1 + 0) := by
    rw [first_minor, mul_one, add_zero, one_mul]
  have eq := (node_signs b c hc n 0 (by omega0) (1, 0) 1 (by decide)
    (by change (1 : Rational) = 1 * 1; decide) initial).1
  have sites : remainingSites b c 0 n (by omega0) = siteData b c := by
    apply Purelib.Data.List.OfFn.Basic.ofFn_congr
    intro i
    apply congrArg (siteAt b c)
    apply Fin.ext
    exact Nat.zero_add _
  rw [sites] at eq
  exact Sign.Variation.variation2_congr_of_forall₂_sign (.cons rfl eq)

private theorem end_value_scales_det {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ i, c i ≠ 0) :
    ∃ q : Rational, 0 < q ∧
      (Matrix.Determinant.Laplace.scalarDeterminant n (jacobiMatrix b c)).re =
        q * ((siteData b c).foldl (fun w a => transfer a.1 a.2 0 w) (1, 0)).1 := by
  have initial (h : 0 < n) : leadingMinor (jacobiMatrix b c) 1 h = 1 * (b ⟨0, h⟩ * 1 + 0) := by
    rw [first_minor, mul_one, add_zero, one_mul]
  obtain ⟨q, hq, hEnd⟩ := (node_signs b c hc n 0 (by omega0) (1, 0) 1 (by decide)
    (by change (1 : Rational) = 1 * 1; decide) initial).2
  have sites : remainingSites b c 0 n (by omega0) = siteData b c := by
    apply Purelib.Data.List.OfFn.Basic.ofFn_congr
    intro i
    apply congrArg (siteAt b c)
    apply Fin.ext
    exact Nat.zero_add _
  rw [sites] at hEnd
  have hFull : leadingMinor (jacobiMatrix b c) (0 + n) (by omega0) =
      (Matrix.Determinant.Laplace.scalarDeterminant n (jacobiMatrix b c)).re := by
    rw [minor_eq (jacobiMatrix b c) (Nat.zero_add n) (by omega0) (Nat.le_refl n)]
    unfold leadingMinor
    rw [Matrix.Hermitian.leadingPrincipal_self]
  exact ⟨q, hq, hFull.symm.trans hEnd⟩

/-- The initial Dirichlet solution has value one and incoming flux zero. -/
private theorem initial_ne : (1 : Rational) ≠ 0 ∨ (0 : Rational) ≠ 0 := .inl (by decide)

end Jacobi

open Purelib.LinearAlgebra.Symplectic (ScalarShear LagrangianPath)

/-- Spatial Lagrangian path at energy zero for a finite Jacobi operator with Dirichlet boundary conditions.

Each site applies its potential shear and a three-shear rotation with the original coupling magnitude.
A change of sign of an edge only changes the representative of the propagated line. -/
def sturmLiouvillePath {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (_hc : ∀ k, c k ≠ 0) :
    let seq := Jacobi.spatialSteps 0 (Jacobi.siteData b c)
    LagrangianPath (ScalarShear.pieces (1, 0) (.inl (by decide)) 0 (seq.1 :: seq.2)) :=
  ScalarShear.path _ _ _ _ _

/-- Finite Sturm-clear charts for the same ordered sequence of spatial Jacobi shears. -/
def sturmLiouvilleAtlas {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (_hc : ∀ k, c k ≠ 0) :
    SymplecticAtlas 1 :=
  let seq := Jacobi.spatialSteps 0 (Jacobi.siteData b c)
  scalarAtlas (1, 0) Jacobi.initial_ne 0 seq.1 seq.2

/-- Signed spatial crossing count with all internal chart changes and endpoint half-signatures included. -/
def sturmLiouvilleMaslovTotal {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (hc : ∀ k, c k ≠ 0) :
    Int := atlasMaslovTotalTwice (sturmLiouvilleAtlas b c hc) / 2

/-- The spatial Maslov count is half the doubled vertical atlas count. -/
theorem sturmLiouvilleMaslovTotal_eq_atlas {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ k, c k ≠ 0) :
    sturmLiouvilleMaslovTotal b c hc = atlasMaslovTotalTwice (sturmLiouvilleAtlas b c hc) / 2 := by
  unfold sturmLiouvilleMaslovTotal
  rfl

/-- Read the actual spatial atlas index as signed changes along its elementary transfers. -/
theorem sturmLiouvilleMaslovTotal_eq_shear_sum {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) :
    let seq := Jacobi.spatialSteps 0 (Jacobi.siteData b c)
    sturmLiouvilleMaslovTotal b c hc = scalarShearTotalTwice (1, 0) (seq.1 :: seq.2) / 2 := by
  let seq := Jacobi.spatialSteps 0 (Jacobi.siteData b c)
  exact congrArg (fun v : Int => v / 2) (scalarAtlas_totalTwice (1, 0) Jacobi.initial_ne 0 seq.1 seq.2)

/-- The spatial Maslov index is half the doubled sign variation of the Dirichlet solution.
A zero at an intermediate site contributes one half at each adjacent edge. -/
theorem sturmLiouvilleMaslovTotal_eq_node_variation {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ k, c k ≠ 0) :
    sturmLiouvilleMaslovTotal b c hc =
      (Purelib.Data.Rat.Sign.Variation.variation2
        (1 :: Jacobi.propagatedValues 0 (1, 0) (Jacobi.siteData b c)) : Int) / 2 := by
  rw [sturmLiouvilleMaslovTotal_eq_shear_sum]
  exact congrArg (fun count : Int => count / 2)
    (Jacobi.spatialSteps_variation 0 (Jacobi.siteData b c) (Jacobi.siteData_negative b c hc))

/-- The spatial Maslov index of a regular finite Dirichlet Jacobi operator equals its negative inertia.
The two half-crossings at an interior zero of the Dirichlet solution together contribute one negative direction. -/
theorem discrete_morse_maslov_eq_negative_inertia {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0)
    (reg : Matrix.Determinant.Laplace.scalarDeterminant n (jacobiMatrix b c) ≠ 0) :
    sturmLiouvilleMaslovTotal b c hc =
      ((Diagonalization.build (jacobiMatrix b c) (jacobiMatrix_hermitian b c)).signCounts.negative : Int) := by
  have inertia := Algebraic.leadingMinor_variation_eq_twice_negative (jacobiMatrix_hermitian b c) reg
    (fun _ bound => Jacobi.opposite_at_zero b c hc bound)
  rw [sturmLiouvilleMaslovTotal_eq_node_variation, Jacobi.nodes_eq_minors b c hc, inertia]
  rw [Int.natCast_mul, show ((2 : Nat) : Int) = 2 by decide]
  omega0

/-- The end frame of the spatial path reads the actual finite transfer recurrence at zero energy. -/
theorem sturmLiouvillePath_stop {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) :
    let p := sturmLiouvillePath b c hc
    let v := (Jacobi.siteData b c).foldl (fun w a => Jacobi.transfer a.1 a.2 0 w) (1, 0)
    p.stopX = ScalarShear.coordinate v.1 ∧ p.stopY = ScalarShear.coordinate v.2 := by
  let sites := Jacobi.siteData b c
  let seq := Jacobi.spatialSteps 0 sites
  have read := ScalarShear.path_stop (1, 0) Jacobi.initial_ne 0 seq.1 seq.2
  have same := Jacobi.spatialSteps_read 0 sites (Jacobi.siteData_nonzero b c hc)
  change seq.2.foldl (fun w s => s.act 1 w) (seq.1.act 1 (1, 0)) = _ at same
  rw [same] at read
  exact read

/-- The assembled atlas starts at the Dirichlet frame and ends at the frame of the Jacobi spatial path. -/
theorem sturmLiouvilleAtlas_endpoints {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) :
    let p := sturmLiouvillePath b c hc
    let atlas := sturmLiouvilleAtlas b c hc
    atlas.path.startX = ScalarShear.coordinate 1 ∧ atlas.path.stopX = p.stopX ∧ atlas.path.stopY = p.stopY := by
  let seq := Jacobi.spatialSteps 0 (Jacobi.siteData b c)
  let atlas := sturmLiouvilleAtlas b c hc
  let p := sturmLiouvillePath b c hc
  have ends := scalarAtlas_endpoints (1, 0) Jacobi.initial_ne 0 seq.1 seq.2
  change atlas.first.piece = _ ∧ atlas.path.lastPiece = p.lastPiece at ends
  refine ⟨?_, congrArg (fun q => q.evalX q.stop) ends.2, congrArg (fun q => q.evalY q.stop) ends.2⟩
  change atlas.first.piece.evalX atlas.first.piece.start = _
  rw [ends.1]
  exact (seq.1.piece_start (1, 0) Jacobi.initial_ne 0).1

open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_one) in
/-- A regular finite Dirichlet Jacobi operator yields a nonsingular terminal horizontal block on its spatial atlas. -/
theorem sturmLiouvilleAtlas_stopX_ne_zero {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) (reg : scalarDeterminant n (jacobiMatrix b c) ≠ 0) :
    scalarDeterminant 1 (sturmLiouvilleAtlas b c hc).path.stopX ≠ 0 := by
  obtain ⟨q, _, hDet⟩ := Jacobi.end_value_scales_det b c hc
  have hStop : (sturmLiouvilleAtlas b c hc).path.stopX =
      ScalarShear.coordinate ((Jacobi.siteData b c).foldl (fun w a => Jacobi.transfer a.1 a.2 0 w) (1, 0)).1 :=
    (sturmLiouvilleAtlas_endpoints b c hc).2.1.trans (sturmLiouvillePath_stop b c hc).1
  rw [hStop, scalarDeterminant_one, ScalarShear.coordinate, Matrix.matrixOfFn_apply]
  intro zero
  have hV : ((Jacobi.siteData b c).foldl (fun w a => Jacobi.transfer a.1 a.2 0 w) (1, 0)).1 = 0 :=
    congrArg Data.Gaussian.Basic.Canonical.re zero
  rw [hV, mul_zero] at hDet
  exact reg (Data.Gaussian.Basic.Canonical.ext hDet
    (Algebraic.hermitian_determinant_im_zero (jacobiMatrix_hermitian b c)))

end Purelib.LinearAlgebra.SpectralFlow.Maslov
