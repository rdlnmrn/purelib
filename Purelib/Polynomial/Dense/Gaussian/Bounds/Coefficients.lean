module

public import Purelib.Data.Gaussian.List.NormBounds
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
public import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Multiplication
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Coefficient ceilings for the retained dense polynomial arithmetic -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.List.NormBounds (CoefficientsNormLe)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {bound : Rational}

/-- Every member of a finite coefficient list obeys its common bound. -/
public theorem norm_le_of_mem : ∀ {values : List Canonical} {entry : Canonical},
    CoefficientsNormLe values bound → entry ∈ values → normSq entry ≤ bound
  | _ :: _, _, paid, .head _ => paid.1
  | _ :: _, _, paid, .tail _ rest => norm_le_of_mem paid.2 rest

/-- A bound on members applies to the original finite coefficient list. -/
public theorem of_members : ∀ {values : List Canonical},
    (∀ entry ∈ values, normSq entry ≤ bound) → CoefficientsNormLe values bound
  | [], _ => True.intro
  | _ :: tail, paid => ⟨paid _ (.head tail), of_members fun entry mem => paid entry (.tail _ mem)⟩

/-- Dropping a finite prefix retains the coefficient ceiling on every remaining entry. -/
private theorem dropWhile_le (predicate : Canonical → Bool) : ∀ {values : List Canonical},
    CoefficientsNormLe values bound → CoefficientsNormLe (values.dropWhile predicate) bound
  | [], _ => True.intro
  | value :: rest, paid => by
      cases remove : predicate value with
      | false => simpa only [List.dropWhile, remove, Bool.false_eq_true, ↓reduceIte] using paid
      | true =>
          simpa only [List.dropWhile, remove, ↓reduceIte] using dropWhile_le predicate paid.2

/-- Every entry of a finite zero list satisfies any nonnegative coefficient ceiling. -/
private theorem zeros_le (width : Nat) (nonnegative : 0 ≤ bound) :
    CoefficientsNormLe (List.replicate width (0 : Canonical)) bound :=
  of_members fun _ mem =>
    (congrArg normSq (Purelib.Data.List.Membership.eq_of_mem_replicate mem)).trans_le
      (normSq_zero.trans_le nonnegative)

/-- The same bound applies after padding a retained coefficient list on the left by zeros. -/
public theorem padLeft_le (width : Nat) {values : List Canonical}
    (nonnegative : 0 ≤ bound) (paid : CoefficientsNormLe values bound) :
    CoefficientsNormLe (List.replicate width 0 ++ values) bound :=
  of_members fun value mem => by
    cases Purelib.Data.List.Membership.mem_append.mp mem with
    | inl zero => exact norm_le_of_mem (zeros_le width nonnegative) zero
    | inr original => exact norm_le_of_mem paid original

/-- Aligned pairwise addition obeys the Gaussian sum quadrance bound. -/
private theorem zipAdd_le {left right : Rational} :
    ∀ {xs ys : List Canonical}, CoefficientsNormLe xs left → CoefficientsNormLe ys right →
      CoefficientsNormLe (List.zipWith (· + ·) xs ys) (2 * (left + right))
  | [], _, _, _ => True.intro
  | _ :: _, [], _, _ => True.intro
  | x :: _, y :: _, xp, yp =>
      ⟨(Gaussian.Norm.Bounds.normSq_add_le_two x y).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct xp.1 yp.1) (by decide)),
        zipAdd_le xp.2 yp.2⟩

/-- Dense addition obeys the coefficientwise bound over its original padded and trimmed arrays. -/
public theorem add_le {p q : CoefficientPolynomial} {left right : Rational}
    (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (first : CoefficientsNormLe p.coeffs left) (last : CoefficientsNormLe q.coeffs right) :
    CoefficientsNormLe (p + q).coeffs (2 * (left + right)) := by
  let length := max p.coeffs.length q.coeffs.length
  change CoefficientsNormLe
    ((List.zipWith (· + ·) (List.replicate (length - p.coeffs.length) 0 ++ p.coeffs)
      (List.replicate (length - q.coeffs.length) 0 ++ q.coeffs)).dropWhile (· = 0)) _
  exact dropWhile_le _ (zipAdd_le (padLeft_le _ leftNonnegative first) (padLeft_le _ rightNonnegative last))

/-- Trimming the leading zero prefix preserves the coefficient ceiling. -/
private theorem normalize_le {p : CoefficientPolynomial} (paid : CoefficientsNormLe p.coeffs bound) :
    CoefficientsNormLe p.normalize.coeffs bound :=
  dropWhile_le _ paid

/-- The original dense scaling multiplies each coefficient quadrance by the scalar quadrance. -/
public theorem scale_le (a : Canonical) {p : CoefficientPolynomial}
    (paid : CoefficientsNormLe p.coeffs bound) :
    CoefficientsNormLe (DensePolynomial.scale a p).coeffs (normSq a * bound) := by
  change CoefficientsNormLe ((p.coeffs.map (a * ·)).dropWhile (· = 0)) _
  apply dropWhile_le
  apply of_members
  intro value mem
  obtain ⟨entry, belongs, read⟩ := Purelib.Data.List.Map.mem_map.mp mem
  exact (congrArg normSq read.symm).trans_le ((normSq_mul a entry).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (norm_le_of_mem paid belongs) (normSq_nonneg a)))

/-- The exact degree shift changes the coefficient list by normalization and appended zeros. -/
public theorem shift_le (width : Nat) {p : CoefficientPolynomial} (nonnegative : 0 ≤ bound)
    (paid : CoefficientsNormLe p.coeffs bound) :
    CoefficientsNormLe (DensePolynomial.shift width p).coeffs bound := by
  cases zero : p.isZero with
  | true =>
      unfold DensePolynomial.shift
      rw [ite_eq_left zero]
      exact True.intro
  | false =>
      have nonzero : ¬ p.isZero = true := by rw [zero]; decide
      unfold DensePolynomial.shift
      rw [ite_eq_right nonzero]
      exact of_members fun value mem => by
        cases Purelib.Data.List.Membership.mem_append.mp mem with
        | inl original => exact norm_le_of_mem (normalize_le paid) original
        | inr zero => exact norm_le_of_mem (zeros_le width nonnegative) zero

/-- Bound each retained dense multiplication update by four times its current ceiling. -/
private theorem multiply_fold_le (q : CoefficientPolynomial) {left right : Rational}
    (rightNonnegative : 0 ≤ right) (rightPaid : CoefficientsNormLe q.coeffs right) :
    ∀ (entries : List Canonical) (saved : CoefficientPolynomial) (seed : Rational),
      0 ≤ seed → left * right ≤ seed →
      CoefficientsNormLe entries left → CoefficientsNormLe saved.coeffs seed →
      CoefficientsNormLe ((entries.foldl
        (fun acc a => DensePolynomial.shift 1 acc + DensePolynomial.scale a q) saved).coeffs)
        ((4 : Rational) ^ entries.length * seed)
  | [], saved, seed, _, _, _, paid => by
      change CoefficientsNormLe saved.coeffs (1 * seed)
      rw [Rat.Fraction.Field.one_mul]
      exact paid
  | head :: tail, saved, seed, nonnegative, below, entriesPaid, savedPaid => by
      let next := DensePolynomial.shift 1 saved + DensePolynomial.scale head q
      have seedNext : 0 ≤ 4 * seed := Arithmetic.mul_nonneg_direct (by decide) nonnegative
      have seedIncreasing : seed ≤ 4 * seed := by
        have le := Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by decide : (1 : Rational) ≤ 4) nonnegative
        simpa only [Rat.Fraction.Field.one_mul] using le
      have scaled := scale_le head rightPaid
      have coefficientBound := (Arithmetic.mul_le_mul_of_nonneg_right_direct entriesPaid.1 rightNonnegative).trans below
      have combined : 2 * (seed + normSq head * right) ≤ 4 * seed := by
        have sum := Arithmetic.add_le_add_direct (Rat.Fraction.Order.Basic.le_refl seed) coefficientBound
        have le := Arithmetic.mul_le_mul_of_nonneg_left_direct sum (by decide : (0 : Rational) ≤ 2)
        exact le.trans_eq (show 2 * (seed + seed) = 4 * seed by ring1)
      have nextPaid : CoefficientsNormLe next.coeffs (4 * seed) :=
        .mono (add_le nonnegative (Arithmetic.mul_nonneg_direct (normSq_nonneg head) rightNonnegative)
          (shift_le 1 nonnegative savedPaid) scaled) combined
      have continued := multiply_fold_le q rightNonnegative rightPaid tail next (4 * seed)
        seedNext (below.trans seedIncreasing) entriesPaid.2 nextPaid
      change CoefficientsNormLe ((tail.foldl
        (fun acc a => DensePolynomial.shift 1 acc + DensePolynomial.scale a q) next).coeffs)
        ((4 : Rational) ^ (tail.length + 1) * seed)
      rw [pow_succ, Rat.Fraction.Field.mul_assoc]
      exact continued

/-- The multiplier bounds the same dense Horner product from any upper bound on the left coefficient count. -/
public theorem mul_le {p q : CoefficientPolynomial} {left right : Rational} {width : Nat}
    (count : p.coeffs.length ≤ width) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (pPaid : CoefficientsNormLe p.coeffs left) (qPaid : CoefficientsNormLe q.coeffs right) :
    CoefficientsNormLe (p * q).coeffs ((4 : Rational) ^ width * (1 + left * right)) := by
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.mul_nonneg_direct leftNonnegative rightNonnegative)
  have below : left * right ≤ 1 + left * right := by
    have order := Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1)
      (Rat.Fraction.Order.Basic.le_refl (left * right))
    simpa only [Rat.Fraction.Field.zero_add] using order
  have counted : (4 : Rational) ^ p.coeffs.length ≤ 4 ^ width := by
    induction count with
    | refl => exact Rat.Fraction.Order.Basic.le_refl _
    | @step n _ ih =>
        have nonnegative : 0 ≤ (4 : Rational) ^ n :=
          Arithmetic.pow_nonneg_direct (by decide) _
        have adjoining : (4 : Rational) ^ n ≤ 4 ^ (n + 1) := by
          rw [pow_succ]
          exact (Rat.Fraction.Field.mul_one_direct _).symm.trans_le
            (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 4) nonnegative)
        exact ih.trans adjoining
  have actual := multiply_fold_le q rightNonnegative qPaid p.coeffs 0 (1 + left * right)
    positive.le below pPaid True.intro
  exact actual.mono (Arithmetic.mul_le_mul_of_nonneg_right_direct counted positive.le)

/-- The original dense product has at most the total number of raw coefficients of its two inputs. -/
public theorem mul_length_le (p q : CoefficientPolynomial) :
    (p * q).coeffs.length ≤ p.coeffs.length + q.coeffs.length := by
  have count : (p * q).degreeCount = (p * q).coeffs.length :=
    congrArg (fun polynomial : CoefficientPolynomial => polynomial.coeffs.length) (DensePolynomial.normalize_mul p q)
  rw [← count]
  exact (DensePolynomial.degreeCount_mul_le p q).trans ((Nat.sub_le _ _).trans
    (Nat.add_le_add (DensePolynomial.degreeCount_le_coeffs_length p) (DensePolynomial.degreeCount_le_coeffs_length q)))

end Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients
