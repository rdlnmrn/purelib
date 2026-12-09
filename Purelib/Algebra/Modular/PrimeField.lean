module
import Purelib.Data.Nat.Remainder

public import Init.Data.Fin.Basic
public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Modular.Fin
public import Purelib.Data.Nat.GCD.Extended
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Remainder.Arithmetic
import Purelib.NumberTheory.Prime.Factor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Executable prime finite fields `𝔽_p` (`Fin p`)

Equips Lean's bounded residue type `Fin p` (for any `NumberTheory.Prime p`) with
an executable `ExplicitField (Fin p)` extending `Purelib.Algebra.Modular.Fin.finCommRing`,
explicit Bezout multiplicative inverses via `Purelib.Data.Nat.GCD.Extended`,
exhaustive finite enumeration `List.finRange p`, integer/polynomial reduction mod `p`,
Freshman's Dream `(a + b)^p = a^p + b^p` in characteristic `p`, and Fermat's Little Theorem.
-/

public section

namespace Purelib.Algebra.Modular.PrimeField

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Algebra.Modular.Fin (finCommRing natCast_eq_ofNat intCast_eq)
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.NumberTheory.Prime
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Any prime modulus is nonzero. -/
theorem primeNeZero {p : Nat} (hp : Purelib.NumberTheory.Prime p) : NeZero p :=
  ⟨Nat.ne_of_gt hp.pos⟩

/-- Reduce an integer to `Fin p` using canonical non-negative remainder. -/
@[expose] def reduceInt {p : Nat} (hp : Purelib.NumberTheory.Prime p) (z : Int) : Fin p :=
  letI : NeZero p := primeNeZero hp
  Fin.intCast z

/-- Executable Bezout multiplicative inverse on `Fin p` for prime `p` (sending `0 ↦ 0`). -/
@[expose] def primeInv {p : Nat} (hp : Purelib.NumberTheory.Prime p) (a : Fin p) : Fin p :=
  if a.val = 0 then ⟨0, hp.pos⟩
  else reduceInt hp (Extended.compute a.val p).left

/-- `reduceInt` agrees with the integer cast of `finCommRing p`. -/
theorem reduceInt_eq_intCast {p : Nat} (hp : Purelib.NumberTheory.Prime p) (z : Int) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    reduceInt hp z = (z : Fin p) := by
  let : NeZero p := primeNeZero hp
  exact intCast_eq p z

/-- `reduceInt` maps `0` to `0`. -/
theorem reduceInt_zero {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    let : NeZero p := primeNeZero hp
    reduceInt hp 0 = 0 := by
  let : NeZero p := primeNeZero hp
  apply Fin.ext
  change 0 % p = 0 % p; rfl

/-- `reduceInt` maps `1` to `1`. -/
theorem reduceInt_one {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    let : NeZero p := primeNeZero hp
    reduceInt hp 1 = 1 := by
  let : NeZero p := primeNeZero hp
  apply Fin.ext
  change 1 % p = 1 % p; rfl

/-- `reduceInt` preserves addition. -/
theorem reduceInt_add {p : Nat} (hp : Purelib.NumberTheory.Prime p) (a b : Int) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    reduceInt hp (a + b) = reduceInt hp a + reduceInt hp b := by
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  rw [reduceInt_eq_intCast, reduceInt_eq_intCast, reduceInt_eq_intCast]
  exact Purelib.Algebra.Ring.IntCast.add a b

/-- `reduceInt` preserves negation. -/
theorem reduceInt_neg {p : Nat} (hp : Purelib.NumberTheory.Prime p) (a : Int) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    reduceInt hp (-a) = -(reduceInt hp a) := by
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  rw [reduceInt_eq_intCast, reduceInt_eq_intCast]
  exact Purelib.Algebra.Ring.IntCast.neg a

/-- `reduceInt` preserves subtraction. -/
theorem reduceInt_sub {p : Nat} (hp : Purelib.NumberTheory.Prime p) (a b : Int) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    reduceInt hp (a - b) = reduceInt hp a - reduceInt hp b := by
  dsimp only
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  have hSub : a - b = a + -b := Int.sub_eq_add_neg
  rw [hSub, reduceInt_add hp, reduceInt_neg hp]
  apply Fin.ext
  change ((reduceInt hp a).val + (p - (reduceInt hp b).val) % p) % p =
    (p - (reduceInt hp b).val + (reduceInt hp a).val) % p
  rw [Remainder.Arithmetic.add_mod_right, Nat.add_comm]

/-- `reduceInt` preserves multiplication. -/
theorem reduceInt_mul {p : Nat} (hp : Purelib.NumberTheory.Prime p) (a b : Int) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    reduceInt hp (a * b) = reduceInt hp a * reduceInt hp b := by
  dsimp only
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  rw [reduceInt_eq_intCast, reduceInt_eq_intCast, reduceInt_eq_intCast]
  exact Purelib.Algebra.Ring.IntCast.intCast_mul a b

/-- `reduceInt` maps any multiple of `p` to `0`. -/
theorem reduceInt_prime {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    let : NeZero p := primeNeZero hp
    reduceInt hp (p : Int) = 0 := by
  dsimp only
  let : NeZero p := primeNeZero hp
  apply Fin.ext
  change p % p = 0 % p
  rw [Nat.mod_self, Nat.zero_mod]

/-- Natural cast of `p` in `finCommRing p` is `0`. -/
theorem fin_natCast_prime {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    (p : Fin p) = 0 := by
  dsimp only
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  rw [natCast_eq_ofNat]
  apply Fin.ext
  change p % p = 0 % p
  rw [Nat.mod_self, Nat.zero_mod]

/-- Nonzero residues in `Fin p` (`p` prime) cancel their Bezout inverse `primeInv`. -/
theorem primeInv_mul_cancel {p : Nat} (hp : Purelib.NumberTheory.Prime p) (a : Fin p)
    (ha : let : NeZero p := primeNeZero hp; a ≠ 0) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    a * primeInv hp a = 1 := by
  dsimp only
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  have ha0 : a.val ≠ 0 := by
    intro h0
    apply ha
    apply Fin.ext
    change a.val = 0 % p
    rw [h0, Nat.zero_mod]
  have hInvEq : primeInv hp a = reduceInt hp (Extended.compute a.val p).left := by
    unfold primeInv
    rw [ite_eq_right ha0]
  rw [hInvEq]
  have ⟨hBez, hDvdA, hDvdP⟩ := Extended.compute_spec a.val p
  have hGcd1 : (Extended.compute a.val p).gcd = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hDvdP with h1 | hP
    · exact h1
    · rw [hP] at hDvdA
      have hLe := Divisibility.le_of_dvd (Nat.pos_of_ne_zero ha0) hDvdA
      omega0
  rw [hGcd1] at hBez
  have hRed := congrArg (reduceInt hp) hBez
  change reduceInt hp 1 =
      reduceInt hp ((Extended.compute a.val p).left * (a.val : Int) +
        (Extended.compute a.val p).right * (p : Int)) at hRed
  rw [reduceInt_one hp, reduceInt_add hp, reduceInt_mul hp, reduceInt_mul hp,
    reduceInt_prime hp, mul_zero, add_zero] at hRed
  have hA : reduceInt hp (a.val : Int) = a := by
    apply Fin.ext
    change a.val % p = a.val
    exact Remainder.mod_eq_of_lt a.isLt
  rw [hA, mul_comm] at hRed
  exact hRed.symm

/-- The product of two nonzero residues modulo a prime `p` is nonzero. -/
theorem fin_mul_ne_zero {p : Nat} (hp : Purelib.NumberTheory.Prime p) {a b : Fin p}
    (ha : let : NeZero p := primeNeZero hp; a ≠ 0)
    (hb : let : NeZero p := primeNeZero hp; b ≠ 0) :
    let : NeZero p := primeNeZero hp
    let := finCommRing p
    a * b ≠ 0 := by
  dsimp only
  let : NeZero p := primeNeZero hp
  let := finCommRing p
  have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext (by change a.val = 0 % p; rw [h, Nat.zero_mod]))
  have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext (by change b.val = 0 % p; rw [h, Nat.zero_mod]))
  intro h0
  have hMod : (a.val * b.val) % p = 0 := by
    have hV := congrArg Fin.val h0
    change (a.val * b.val) % p = 0 % p at hV
    rw [Nat.zero_mod] at hV; exact hV
  have hDvd : p ∣ a.val * b.val := Divisibility.of_mod_eq_zero hMod
  have hNotA : ¬p ∣ a.val := fun hD =>
    Nat.not_lt_of_le (Divisibility.le_of_dvd (Nat.pos_of_ne_zero ha0) hD) a.isLt
  have hDvdB : p ∣ b.val := Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotA hDvd
  exact Nat.not_lt_of_le (Divisibility.le_of_dvd (Nat.pos_of_ne_zero hb0) hDvdB) b.isLt

/-- Executable `ExplicitField (Fin p)` for any prime `p`, extending `finCommRing p`. -/
@[expose, instance_reducible] def primeFinField {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    ExplicitField (Fin p) :=
  letI : NeZero p := primeNeZero hp
  letI : CommRing (Fin p) := finCommRing p
  have hOneNeZero : (1 : Fin p) ≠ 0 := fun h => by
    have hV := congrArg Fin.val h
    change 1 % p = 0 % p at hV
    rw [Remainder.mod_eq_of_lt hp.one_lt, Nat.zero_mod] at hV
    exact Nat.noConfusion hV
  have hInvZero : primeInv hp (0 : Fin p) = 0 := by
    unfold primeInv
    have h0 : (0 : Fin p).val = 0 := by change 0 % p = 0; exact Nat.zero_mod p
    rw [ite_eq_left h0]
    apply Fin.ext; change 0 = 0 % p; exact (Nat.zero_mod p).symm
  { toCommRing := finCommRing p
    inv := primeInv hp
    div := fun a b => a * primeInv hp b
    div_eq_mul_inv := fun _ _ => rfl
    mul_inv_cancel := fun a ha => primeInv_mul_cancel hp a ha
    mul_ne_zero := fun ha hb => fin_mul_ne_zero hp ha hb
    inv_ne_zero := fun {a} ha h0 => by
      have h1 := primeInv_mul_cancel hp a ha
      rw [h0, mul_zero] at h1
      exact hOneNeZero h1.symm
    inv_neg := fun a => by
      by_cases ha : a = 0
      · subst ha
        have hNeg0 : -(0 : Fin p) = 0 := by ring1
        rw [hNeg0, hInvZero, hNeg0]
      · have hNegNz : -a ≠ 0 := fun h0 => ha (by
          calc a = -(-a) := by ring1
            _ = -0 := by rw [h0]
            _ = 0 := by ring1)
        have h1 := primeInv_mul_cancel hp (-a) hNegNz
        have h2 := primeInv_mul_cancel hp a ha
        calc primeInv hp (-a)
            = primeInv hp (-a) * (a * primeInv hp a) := by rw [h2, mul_one]
          _ = -((-a) * primeInv hp (-a)) * primeInv hp a := by ring1
          _ = -(1 : Fin p) * primeInv hp a := by rw [h1]
          _ = -(primeInv hp a) := by ring1 }

/-- Exhaustive executable list of all elements of `Fin p`. -/
def primeFieldElems (p : Nat) : List (Fin p) :=
  List.ofFn (fun i : Fin p => i)

/-- Every element of `Fin p` belongs to `primeFieldElems p`. -/
theorem mem_primeFieldElems {p : Nat} (x : Fin p) : x ∈ primeFieldElems p :=
  Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨x, rfl⟩

private theorem nodup_ofFn_id {α : Type*} :
    {n : Nat} → (f : Fin n → α) → (∀ i j, f i = f j → i = j) → (List.ofFn f).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, f, hInj => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      refine List.Pairwise.cons (fun y hy hEq => ?_)
        (nodup_ofFn_id (fun i => f i.succ) (fun i j h =>
          Fin.ext (Nat.succ.inj (congrArg Fin.val (hInj i.succ j.succ h)))))
      obtain ⟨j, hj⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp hy
      exact Nat.noConfusion (congrArg Fin.val (hInj 0 j.succ (hEq.trans hj.symm)))

/-- `primeFieldElems p` has no duplicate elements. -/
theorem primeFieldElems_nodup (p : Nat) : (primeFieldElems p).Nodup :=
  nodup_ofFn_id (fun i : Fin p => i) (fun _ _ h => h)

/-- `primeFieldElems p` has length `p`. -/
theorem primeFieldElems_length (p : Nat) : (primeFieldElems p).length = p :=
  Purelib.Data.List.OfFn.Basic.length_ofFn

/-- Reduce a descending list of integer coefficients to a dense polynomial over `𝔽_p`. -/
@[expose] def reducePolyInt {p : Nat} (hp : Purelib.NumberTheory.Prime p) (coeffs : List Int) :
    DensePolynomial (Fin p) :=
  ⟨coeffs.map (reduceInt hp)⟩

/-! ## Binomial coefficients, Freshman's Dream, and Fermat's Little Theorem -/

/-- Structural binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Binomial coefficient `choose n 0 = 1`. -/
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

/-- Binomial coefficient `choose n n = 1`. -/
theorem choose_self : (n : Nat) → choose n n = 1
  | 0 => rfl
  | n + 1 => by
      change choose n n + choose n (n + 1) = 1
      have hGt : ∀ a b : Nat, a < b → choose a b = 0 := by
        intro a
        induction a with
        | zero =>
            intro b hb
            cases b with
            | zero => omega0
            | succ _ => rfl
        | succ a ih =>
            intro b hb
            cases b with
            | zero => omega0
            | succ b =>
                change choose a b + choose a (b + 1) = 0
                rw [ih b (by omega0), ih (b + 1) (by omega0)]
      rw [choose_self n, hGt n (n + 1) (Nat.lt_succ_self n)]

private theorem choose_gt_zero : (a b : Nat) → a < b → choose a b = 0
  | 0, 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
      change choose a b + choose a (b + 1) = 0
      rw [choose_gt_zero a b (by omega0), choose_gt_zero a (b + 1) (by omega0)]

/-- Absorption identity `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_succ : (n k : Nat) →
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
      change (k + 2) * (choose 0 (k + 1) + choose 0 (k + 2)) = 1 * choose 0 (k + 1)
      rfl
  | n + 1, 0 => by
      change 1 * (choose (n + 1) 0 + choose (n + 1) 1) = (n + 2) * choose (n + 1) 0
      have h1 : choose (n + 1) 1 = n + 1 := by
        have hRec : ∀ m : Nat, choose m 1 = m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              change choose m 0 + choose m 1 = m + 1
              rw [choose_zero_right, ih, Nat.add_comm]
        exact hRec (n + 1)
      rw [choose_zero_right, h1]
      omega0
  | n + 1, k + 1 => by
      change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (n + 2) * (choose n k + choose n (k + 1))
      have ih1 := succ_mul_choose_succ n k
      have ih2 := succ_mul_choose_succ n (k + 1)
      have hDist1 : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
          (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) +
            (k + 2) * choose (n + 1) (k + 2) := by
        rw [Multiplication.left_distrib, Nat.mul_comm (k + 2) (choose (n + 1) (k + 1)),
          Nat.mul_succ, Nat.mul_comm (choose (n + 1) (k + 1)) (k + 1)]
      have hDist2 : (n + 2) * (choose n k + choose n (k + 1)) =
          (n + 1) * choose n k + (n + 1) * choose n (k + 1) +
            (choose n k + choose n (k + 1)) := by
        rw [Multiplication.left_distrib, Nat.mul_comm (n + 2) (choose n k), Nat.mul_succ,
          Nat.mul_comm (choose n k) (n + 1), Nat.mul_comm (n + 2) (choose n (k + 1)),
          Nat.mul_succ, Nat.mul_comm (choose n (k + 1)) (n + 1)]
        omega0
      have hC : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [hDist1, hDist2, ih1, ih2, hC]
      omega0

/-- For prime `p` and `0 < k < p`, `p` divides `choose p k`. -/
theorem prime_dvd_choose {p : Nat} (hp : Purelib.NumberTheory.Prime p) {k : Nat} (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => omega0
  | succ p' =>
      cases k with
      | zero => omega0
      | succ k' =>
          have hAbs := succ_mul_choose_succ p' k'
          have hDvd : (p' + 1) ∣ (k' + 1) * choose (p' + 1) (k' + 1) :=
            ⟨choose p' k', hAbs⟩
          have hNotK : ¬(p' + 1) ∣ (k' + 1) := fun hD =>
            Nat.not_lt_of_le (Divisibility.le_of_dvd (Nat.zero_lt_succ k') hD) hkp
          exact Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotK hDvd

private theorem sumFin_add_fn {R : Type*} [CommRing R] :
    {m : Nat} → (f g : Fin m → R) →
      sumFin (fun i : Fin m => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => by change (0 : R) = 0 + 0; ring1
  | m + 1, f, g => by
      rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_add_fn (fun i => f i.succ) (fun i => g i.succ)]
      ring1

private theorem sumFin_mul_left_fn {R : Type*} [CommRing R] (c : R) :
    {m : Nat} → (f : Fin m → R) →
      c * sumFin f = sumFin (fun i : Fin m => c * f i)
  | 0, _ => mul_zero c
  | m + 1, f => by
      rw [sumFin_succ, sumFin_succ, mul_add, sumFin_mul_left_fn c (fun i => f i.succ)]

private theorem sumFin_castSucc {R : Type*} [CommRing R] :
    {m : Nat} → (f : Fin (m + 1) → R) →
      sumFin f = sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩
  | 0, f => by
      rw [sumFin_succ]
      change f 0 + 0 = 0 + f 0; ring1
  | m + 1, f => by
      rw [sumFin_succ f, sumFin_succ (fun i : Fin (m + 1) => f i.castSucc)]
      have hRec := sumFin_castSucc (fun i : Fin (m + 1) => f i.succ)
      have hMid : sumFin (fun i : Fin m => f i.castSucc.succ) =
          sumFin (fun i : Fin m => f i.succ.castSucc) :=
        sumFin_congr fun i => rfl
      have hLast : f (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      change f 0 + sumFin (fun i : Fin (m + 1) => f i.succ) =
        (f 0 + sumFin (fun i : Fin m => f i.succ.castSucc)) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      rw [hRec, hMid, hLast]; ring1

/-- Binomial theorem in any commutative ring `R`. -/
theorem add_pow_binomial {R : Type*} [CommRing R] (a b : R) :
    (n : Nat) →
      (a + b) ^ n = sumFin (fun i : Fin (n + 1) => (choose n i.val : R) * a ^ i.val * b ^ (n - i.val))
  | 0 => by
      rw [pow_zero, sumFin_succ]
      change (1 : R) = (choose 0 0 : R) * a ^ 0 * b ^ 0 + 0
      rw [choose_zero_right, Nat.cast_one, pow_zero, pow_zero]; ring1
  | n + 1 => by
      have ih := add_pow_binomial a b n
      rw [pow_succ, ih, mul_add]
      have hA : (sumFin fun i : Fin (n + 1) => (choose n i.val : R) * a ^ i.val * b ^ (n - i.val)) * a =
          sumFin fun i : Fin (n + 1) => (choose n i.val : R) * a ^ (i.val + 1) * b ^ (n - i.val) := by
        rw [mul_comm, sumFin_mul_left_fn]
        apply sumFin_congr; intro i
        rw [pow_succ]; ring1
      have hB : (sumFin fun i : Fin (n + 1) => (choose n i.val : R) * a ^ i.val * b ^ (n - i.val)) * b =
          sumFin fun i : Fin (n + 1) => (choose n i.val : R) * a ^ i.val * b ^ (n + 1 - i.val) := by
        rw [mul_comm, sumFin_mul_left_fn]
        apply sumFin_congr; intro i
        have hSub : n + 1 - i.val = (n - i.val) + 1 := by omega0
        rw [hSub, pow_succ]; ring1
      rw [hA, hB]
      rw [sumFin_succ (fun i : Fin (n + 2) => (choose (n + 1) i.val : R) * a ^ i.val * b ^ (n + 1 - i.val))]
      rw [sumFin_castSucc (fun i : Fin (n + 1) =>
        (choose (n + 1) i.succ.val : R) * a ^ i.succ.val * b ^ (n + 1 - i.succ.val))]
      rw [sumFin_castSucc (fun i : Fin (n + 1) => (choose n i.val : R) * a ^ (i.val + 1) * b ^ (n - i.val))]
      rw [sumFin_succ (fun i : Fin (n + 1) => (choose n i.val : R) * a ^ i.val * b ^ (n + 1 - i.val))]
      have hMid :
          (sumFin fun i : Fin n => (choose n i.val : R) * a ^ (i.val + 1) * b ^ (n - i.val)) +
          (sumFin fun i : Fin n => (choose n i.succ.val : R) * a ^ i.succ.val * b ^ (n + 1 - i.succ.val)) =
          sumFin fun i : Fin n => (choose (n + 1) i.castSucc.succ.val : R) *
            a ^ i.castSucc.succ.val * b ^ (n + 1 - i.castSucc.succ.val) := by
        rw [← sumFin_add_fn]
        apply sumFin_congr; intro i
        have hV : i.castSucc.succ.val = i.val + 1 := rfl
        have hV2 : i.succ.val = i.val + 1 := rfl
        have hSub : n + 1 - (i.val + 1) = n - i.val := by omega0
        have hCh : choose (n + 1) (i.val + 1) = choose n i.val + choose n (i.val + 1) := rfl
        rw [hV, hV2, hSub, hCh, Purelib.Algebra.NatCast.add]; ring1
      have h0 : choose (n + 1) 0 = choose n 0 := by rw [choose_zero_right, choose_zero_right]
      have hTop : choose (n + 1) (n + 1) = choose n n := by rw [choose_self, choose_self]
      change ((sumFin fun i : Fin n => (choose n i.val : R) * a ^ (i.val + 1) * b ^ (n - i.val)) +
            (choose n n : R) * a ^ (n + 1) * b ^ (n - n)) +
          ((choose n 0 : R) * a ^ 0 * b ^ (n + 1 - 0) +
            sumFin fun i : Fin n => (choose n i.succ.val : R) * a ^ i.succ.val * b ^ (n + 1 - i.succ.val)) =
        (choose (n + 1) 0 : R) * a ^ 0 * b ^ (n + 1 - 0) +
          ((sumFin fun i : Fin n => (choose (n + 1) i.castSucc.succ.val : R) *
              a ^ i.castSucc.succ.val * b ^ (n + 1 - i.castSucc.succ.val)) +
            (choose (n + 1) (n + 1) : R) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)))
      have hSubN : n + 1 - (n + 1) = n - n := by rw [Nat.sub_self, Nat.sub_self]
      rw [h0, hTop, hSubN, ← hMid]; ring1

/-- **Freshman's Dream**: in any commutative ring `R` of characteristic `p` (`(p : R) = 0`),
`(a + b) ^ p = a ^ p + b ^ p`. -/
theorem add_pow_prime {R : Type*} [CommRing R] {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (hChar : (p : R) = 0) (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p := by
  rw [add_pow_binomial a b p]
  cases hpEq : p with
  | zero => exact False.elim (Nat.ne_of_gt hp.pos hpEq)
  | succ p' =>
      rw [sumFin_succ (fun i : Fin (p' + 2) => (choose (p' + 1) i.val : R) * a ^ i.val * b ^ (p' + 1 - i.val))]
      rw [sumFin_castSucc (fun i : Fin (p' + 1) =>
        (choose (p' + 1) i.succ.val : R) * a ^ i.succ.val * b ^ (p' + 1 - i.succ.val))]
      have hMidZero : (sumFin fun i : Fin p' =>
          (choose (p' + 1) i.castSucc.succ.val : R) *
            a ^ i.castSucc.succ.val * b ^ (p' + 1 - i.castSucc.succ.val)) = 0 := by
        have hZ : ∀ {m : Nat} (f : Fin m → R), (∀ i, f i = 0) → sumFin f = 0 := by
          intro m f hf
          induction m with
          | zero => rfl
          | succ m ih => rw [sumFin_succ, hf 0, ih (fun i => f i.succ) (fun i => hf i.succ), zero_add]
        apply hZ; intro i
        have hp' : Purelib.NumberTheory.Prime (p' + 1) := hpEq ▸ hp
        have hV : i.castSucc.succ.val = i.val + 1 := rfl
        have hDvd := prime_dvd_choose hp' (Nat.zero_lt_succ i.val) (Nat.succ_lt_succ i.isLt)
        obtain ⟨q, hq⟩ := hDvd
        have hCh0 : (choose (p' + 1) i.castSucc.succ.val : R) = 0 := by
          rw [hV, hq, Purelib.Algebra.NatCast.mul, ← hpEq, hChar, zero_mul]
        rw [hCh0, zero_mul, zero_mul]
      have hZero : (choose (p' + 1) 0 : R) * a ^ 0 * b ^ (p' + 1 - 0) = b ^ (p' + 1) := by
        rw [choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero]; ring1
      have hTop : (choose (p' + 1) (p' + 1) : R) * a ^ (p' + 1) * b ^ (p' + 1 - (p' + 1)) = a ^ (p' + 1) := by
        rw [choose_self, Nat.cast_one, Nat.sub_self, pow_zero]; ring1
      change (choose (p' + 1) 0 : R) * a ^ 0 * b ^ (p' + 1 - 0) +
          ((sumFin fun i : Fin p' =>
            (choose (p' + 1) i.castSucc.succ.val : R) *
              a ^ i.castSucc.succ.val * b ^ (p' + 1 - i.castSucc.succ.val)) +
           (choose (p' + 1) (p' + 1) : R) * a ^ (p' + 1) * b ^ (p' + 1 - (p' + 1))) =
        a ^ (p' + 1) + b ^ (p' + 1)
      rw [hZero, hMidZero, hTop]; ring1

/-- **Fermat's Little Theorem**: for every `x : Fin p` (`p` prime), `x ^ p = x`. -/
theorem fermat_little {p : Nat} (hp : Purelib.NumberTheory.Prime p) (x : Fin p) :
    let := primeFinField hp
    x ^ p = x := by
  let : NeZero p := primeNeZero hp
  let := primeFinField hp
  have hChar : (p : Fin p) = 0 := fin_natCast_prime hp
  have h0Pow : ∀ m : Nat, 0 < m → (0 : Fin p) ^ m = 0 := fun m hm => by
    cases m with
    | zero => cases hm
    | succ _ => rw [pow_succ, mul_zero]
  have hNat : ∀ n : Nat, (n : Fin p) ^ p = (n : Fin p) := by
    intro n
    induction n with
    | zero =>
        rw [Nat.cast_zero]
        exact h0Pow p hp.pos
    | succ n ih =>
        rw [Nat.cast_succ, add_pow_prime hp hChar, ih, one_pow]
  have hX : x = (x.val : Fin p) := by
    rw [natCast_eq_ofNat]
    apply Fin.ext
    change x.val = x.val % p
    exact (Remainder.mod_eq_of_lt x.isLt).symm
  rw [hX]
  exact hNat x.val

/-- Executable trial-division check confirming that no `d` with `2 ≤ d < bound` divides `p`. -/
@[expose] def noDivisorBelow (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | d + 1 => decide (p % d ≠ 0) && noDivisorBelow p d

private theorem mod_ne_zero_of_noDivisorBelow (p : Nat) :
    (bound : Nat) → noDivisorBelow p bound = true →
    ∀ d : Nat, 2 ≤ d → d < bound → p % d ≠ 0
  | 0, _, _, _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | 1, _, _, _, hLt => False.elim (by omega0)
  | 2, _, _, _, hLt => False.elim (by omega0)
  | (d + 2) + 1, hOk, k, hk2, hkLt => by
      change (decide (p % (d + 2) ≠ 0) && noDivisorBelow p (d + 2)) = true at hOk
      have ⟨hHead, hTail⟩ : decide (p % (d + 2) ≠ 0) = true ∧ noDivisorBelow p (d + 2) = true := by
        cases h1 : decide (p % (d + 2) ≠ 0) <;> cases h2 : noDivisorBelow p (d + 2) <;>
          rw [h1, h2] at hOk <;> first | exact ⟨rfl, rfl⟩ | cases hOk
      by_cases hEq : k = d + 2
      · rw [hEq]; exact of_decide_eq_true hHead
      · exact mod_ne_zero_of_noDivisorBelow p (d + 2) hTail k hk2 (by omega0)

/-- Certify `NumberTheory.Prime p` for any concrete natural `p ≥ 2` passing bounded trial division. -/
theorem prime_of_trialDiv {p : Nat} (hGe2 : 2 ≤ p) (hCheck : noDivisorBelow p p = true) :
    Purelib.NumberTheory.Prime p :=
  Purelib.NumberTheory.Prime.of_divisors hGe2 fun d hDvd => by
    have hLe := Divisibility.le_of_dvd (by omega0) hDvd
    cases d with
    | zero => obtain ⟨k, hk⟩ := hDvd; rw [Nat.zero_mul] at hk; omega0
    | succ d' =>
        cases d' with
        | zero => exact Or.inl rfl
        | succ d'' =>
            by_cases hEq : d'' + 2 = p
            · exact Or.inr hEq
            · exfalso
              have hMod0 : p % (d'' + 2) = 0 := Divisibility.mod_eq_zero_of_dvd hDvd
              exact mod_ne_zero_of_noDivisorBelow p p hCheck (d'' + 2) (by omega0) (by omega0) hMod0

/-- Primality witness for `2`. -/
theorem prime_two : Purelib.NumberTheory.Prime 2 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

/-- Primality witness for `3`. -/
theorem prime_three : Purelib.NumberTheory.Prime 3 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

/-- Primality witness for `5`. -/
theorem prime_five : Purelib.NumberTheory.Prime 5 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

/-- Primality witness for `7`. -/
theorem prime_seven : Purelib.NumberTheory.Prime 7 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

/-- Primality witness for `11`. -/
theorem prime_eleven : Purelib.NumberTheory.Prime 11 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

/-- Primality witness for `13`. -/
theorem prime_thirteen : Purelib.NumberTheory.Prime 13 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

/-- Primality witness for `17`. -/
theorem prime_seventeen : Purelib.NumberTheory.Prime 17 :=
  prime_of_trialDiv (by decide) (by decide +kernel)

end Purelib.Algebra.Modular.PrimeField

end
