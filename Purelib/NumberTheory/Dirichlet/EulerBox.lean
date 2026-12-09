module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Box
public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Algebra.Ring.Int
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.NumberTheory.Prime.Factor
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Data.List.Fold
import Purelib.Data.List.Membership
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Range.Nodup
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Box-arithmetic Euler products, definitional Möbius function, and Dirichlet convolution

Builds Tier 0 multiplicative number theory directly on top of the recursive signed box engine
`Purelib.Algebra.Box` (zero `ComplexVal`, zero quotients, zero axioms):

- **Level-2 multiplicative boxes**: `natBox n := [n]`, prime anti-boxes `primeAntiBox p := [1] - [p]`,
  prime geometric boxes `primeGeomTrunc p K := ∑_{j=0}^K [p^j]`, with exact single-prime
  annihilation `primeAntiBox p ∧ primeGeomTrunc p K = [1] - [p^{K+1}]` directly from
  `Box.antiBox_geom_annihilate`.
- **Definitional Möbius function**: `mobiusBoxUpTo P := ∏_{p ≤ P} ([1] - [p])` is a genuine
  recursive `Box`, and `mobius n := (mobiusBoxUpTo n).coeff (Box.ofNat n)` falls out by definition.
- **Sieve of Eratosthenes, Euler cancellation, and Möbius inversion**:
  - `coeff_mobiusBox_caret_zetaTrunc` proves the exact Sieve of Eratosthenes for all `P, N`.
  - `coeff_mobiusBox_caret_eulerBoxTrunc` proves exact Euler box cancellation on `≤ K`.
  - `mobius_conv_one` follows directly from the box caret product.
- **Universal finite Euler product homomorphism**: `evalNatBox φ` evaluates any `IsNatSupported`
  box into any commutative ring `R` along any completely multiplicative `φ : Nat → R`, giving
  `(∏_{p ≤ P} (1 - φ p)) * (∑_{n=1}^N φ n) = evalNatBox φ (mobiusBoxUpTo P ∧ zetaTrunc N)`.
- **Level-3 prime-factorization boxes**: `primeFactorBox n` maps `n ≥ 1` to the level-2 multiset
  of its prime factors so `Box.mul` at level 3 realizes multiplicative Dirichlet convolution.
- **Ongoing Dirichlet convolution**: `dirichletConv` with unit `deltaOne`, Möbius inversion,
  completely multiplicative twists, and `(χ · μ) * χ = δ₁`.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.Box
open Purelib.Algebra.FiniteSum
open Purelib.Data.Int
open Purelib.Data.Nat
open Purelib.NumberTheory

private theorem box_mul_eq (a b : Box) : a.mul b = a * b := rfl

private theorem caret_sub_right (A B1 B2 : Box) :
    Box.caret A (B1 - B2) = Box.caret A B1 - Box.caret A B2 :=
  Box.liftOp_sub_right Box.mul A B1 B2

/-! ### Level-2 multiplicative boxes and single-prime annihilation -/

/-- Level-2 singleton box `[n] = Box.wrap (Box.ofNat n)` representing the positive integer `n`. -/
@[expose] public def natBox (n : Nat) : Box :=
  Box.wrap (Box.ofNat n)

/-- Prime anti-box factor `[1] - [p]` in `Box`. -/
@[expose] public def primeAntiBox (p : Nat) : Box :=
  natBox 1 - natBox p

/-- Truncated prime geometric box `∑_{j=0}^K [p^j]` in `Box`. -/
@[expose] public def primeGeomTrunc (p K : Nat) : Box :=
  Box.geomBox Box.mul (Box.ofNat 1) (Box.ofNat p) K

/-- Truncated zeta box `∑_{n=1}^N [n]` in `Box`. -/
@[expose] public def zetaTrunc : Nat → Box
  | 0 => 0
  | n + 1 => zetaTrunc n + natBox (n + 1)

/-- `[1]` is the caret identity `Box.caretOne`. -/
@[simp] public theorem natBox_one : natBox 1 = Box.caretOne := rfl

/-- Caret of two natural boxes multiplies their indices: `[m] ∧ [n] = [m * n]`. -/
public theorem natBox_caret (m n : Nat) :
    Box.caret (natBox m) (natBox n) = natBox (m * n) := by
  unfold natBox Box.wrap
  rw [Box.caret_singleton, Box.ofNat_mul, Int.one_mul]

/-- Iterating `Box.mul` on `Box.ofNat p` yields `Box.ofNat (p ^ k)`. -/
public theorem iterOp_mul_ofNat (p : Nat) :
    ∀ k : Nat, Box.iterOp Box.mul (Box.ofNat 1) (Box.ofNat p) k = Box.ofNat (p ^ k)
  | 0 => rfl
  | k + 1 => by
      unfold Box.iterOp
      rw [iterOp_mul_ofNat p k, box_mul_eq, ← Box.ofNat_mul, Nat.mul_comm]
      rfl

/-- Single-prime box/anti-box annihilation: `([1] - [p]) ∧ (∑_{j=0}^K [p^j]) = [1] - [p^{K+1}]`. -/
public theorem primeAntiBox_caret_geom (p K : Nat) :
    Box.caret (primeAntiBox p) (primeGeomTrunc p K) = natBox 1 - natBox (p ^ (K + 1)) := by
  unfold primeAntiBox primeGeomTrunc Box.caret natBox
  rw [Box.antiBox_geom_annihilate Box.mul (Box.ofNat 1) (Box.ofNat p) Box.one_mul K,
    iterOp_mul_ofNat]

/-- Coefficient of `natBox m` at `Box.ofNat n`. -/
public theorem coeff_natBox (m n : Nat) :
    (natBox m).coeff (Box.ofNat n) = if n = m then 1 else 0 := by
  unfold natBox Box.wrap
  rw [Box.coeff_singleton]
  by_cases h : n = m
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · have hNe : Box.ofNat n ≠ Box.ofNat m := fun hEq => h (Box.ofNat_inj hEq)
    rw [ite_eq_right hNe, ite_eq_right h]

/-- Coefficient of `zetaTrunc N` at `Box.ofNat n`. -/
public theorem coeff_zetaTrunc :
    ∀ (N n : Nat), (zetaTrunc N).coeff (Box.ofNat n) = if 1 ≤ n ∧ n ≤ N then 1 else 0
  | 0, n => by
      change (0 : Box).coeff (Box.ofNat n) = if 1 ≤ n ∧ n ≤ 0 then 1 else 0
      rw [Box.coeff_zero]
      have hNot : ¬ (1 ≤ n ∧ n ≤ 0) := fun ⟨h1, h0⟩ =>
        Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le h1 h0)
      rw [ite_eq_right hNot]
  | N + 1, n => by
      unfold zetaTrunc
      rw [Box.coeff_add, coeff_zetaTrunc N n, coeff_natBox]
      by_cases hEq : n = N + 1
      · subst hEq
        have hNotPrev : ¬ (1 ≤ N + 1 ∧ N + 1 ≤ N) := fun ⟨_, h⟩ => Nat.not_succ_le_self N h
        have hIn : 1 ≤ N + 1 ∧ N + 1 ≤ N + 1 := ⟨Nat.succ_pos N, Nat.le_refl _⟩
        rw [ite_eq_right hNotPrev, ite_eq_left rfl, ite_eq_left hIn]; rfl
      · rw [ite_eq_right hEq]
        by_cases h1 : 1 ≤ n
        · by_cases hN : n ≤ N
          · have hIn : 1 ≤ n ∧ n ≤ N + 1 := ⟨h1, Nat.le_succ_of_le hN⟩
            rw [ite_eq_left ⟨h1, hN⟩, ite_eq_left hIn]; rfl
          · have hNotPrev : ¬ (1 ≤ n ∧ n ≤ N) := fun h => hN h.2
            have hOut : ¬ (1 ≤ n ∧ n ≤ N + 1) := fun ⟨_, hLe⟩ =>
              match Nat.lt_or_eq_of_le hLe with
              | Or.inl hLt => hN (Nat.le_of_lt_succ hLt)
              | Or.inr hE => hEq hE
            rw [ite_eq_right hNotPrev, ite_eq_right hOut]; rfl
        · have hNotPrev : ¬ (1 ≤ n ∧ n ≤ N) := fun h => h1 h.1
          have hOut : ¬ (1 ≤ n ∧ n ≤ N + 1) := fun h => h1 h.1
          rw [ite_eq_right hNotPrev, ite_eq_right hOut]; rfl

/-! ### Positive-integer support invariant (`IsNatSupported`) -/

/-- A box is supported on positive level-1 naturals if every nonzero child is `Box.ofNat n`
with `1 ≤ n`. -/
@[expose] public def IsNatSupported (A : Box) : Prop :=
  ∀ b : Box, A.coeff b ≠ 0 → ∃ n : Nat, 1 ≤ n ∧ b = Box.ofNat n

/-- `0` is naturally supported. -/
public theorem isNatSupported_zero : IsNatSupported 0 := by
  intro b h; rw [Box.coeff_zero] at h; exact False.elim (h rfl)

/-- `natBox n` is naturally supported for `1 ≤ n`. -/
public theorem isNatSupported_natBox {n : Nat} (hn : 1 ≤ n) : IsNatSupported (natBox n) := by
  intro b h
  unfold natBox Box.wrap at h
  rw [Box.coeff_singleton] at h
  by_cases hb : b = Box.ofNat n
  · exact ⟨n, hn, hb⟩
  · rw [ite_eq_right hb] at h; exact False.elim (h rfl)

/-- Box addition preserves positive-integer support. -/
public theorem isNatSupported_add {A B : Box}
    (hA : IsNatSupported A) (hB : IsNatSupported B) : IsNatSupported (A + B) := by
  intro b h
  rw [Box.coeff_add] at h
  by_cases ha : A.coeff b = 0
  · rw [ha] at h
    exact hB b (fun hb => h (by rw [hb]; rfl))
  · exact hA b ha

/-- Anti-box negation preserves positive-integer support. -/
public theorem isNatSupported_neg {A : Box} (hA : IsNatSupported A) : IsNatSupported (-A) := by
  intro b h
  rw [Box.coeff_neg] at h
  exact hA b (fun ha => h (by rw [ha]; rfl))

/-- Box subtraction preserves positive-integer support. -/
public theorem isNatSupported_sub {A B : Box}
    (hA : IsNatSupported A) (hB : IsNatSupported B) : IsNatSupported (A - B) :=
  isNatSupported_add hA (isNatSupported_neg hB)

/-- `primeAntiBox p` is naturally supported for `1 ≤ p`. -/
public theorem isNatSupported_primeAntiBox {p : Nat} (hp : 1 ≤ p) :
    IsNatSupported (primeAntiBox p) :=
  isNatSupported_sub (isNatSupported_natBox (Nat.le_refl 1)) (isNatSupported_natBox hp)

/-- `primeGeomTrunc p K` is naturally supported for `1 ≤ p`. -/
public theorem isNatSupported_primeGeomTrunc {p : Nat} (hp : 1 ≤ p) :
    ∀ K : Nat, IsNatSupported (primeGeomTrunc p K)
  | 0 => isNatSupported_natBox (Nat.le_refl 1)
  | k + 1 => by
      unfold primeGeomTrunc Box.geomBox
      apply isNatSupported_add (isNatSupported_primeGeomTrunc hp k)
      rw [iterOp_mul_ofNat]
      have hPos : 1 ≤ p ^ (k + 1) := Nat.pow_pos (by omega0)
      exact isNatSupported_natBox hPos

/-- `zetaTrunc N` is naturally supported. -/
public theorem isNatSupported_zetaTrunc : ∀ N : Nat, IsNatSupported (zetaTrunc N)
  | 0 => isNatSupported_zero
  | n + 1 => isNatSupported_add (isNatSupported_zetaTrunc n) (isNatSupported_natBox (by omega0))

private theorem coeff_sumBox (x : Box) (f : Box → Int → Box) (A : Box) :
    (Box.sumBox Box.add Box.zero f A).coeff x =
      Box.sumBox (· + ·) (0 : Int) (fun b c => (f b c).coeff x) A :=
  Box.map_sumBox Box.add Box.zero (· + ·) (0 : Int) (fun B => B.coeff x) rfl
    (fun X Y => Box.coeff_add X Y x) f A

private theorem coeff_foldEntries_zero_of_all {xs : RawEntries} {hxs : isCanonEntries xs = true}
    {f : Box → Int → Box} {x : Box}
    (hAll : ∀ b c, coeffEntries b.raw xs = c → c ≠ 0 → (f b c).coeff x = 0) :
    (Box.foldEntries Box.add Box.zero f xs hxs).coeff x = 0 := by
  have hS : Box.foldEntries Box.add Box.zero f xs hxs = Box.sumBox Box.add Box.zero f ⟨.mk xs, hxs⟩ := rfl
  rw [hS, coeff_sumBox]
  change Box.foldEntries (· + ·) (0 : Int) (fun b c => (f b c).coeff x) xs hxs = 0
  clear hS
  have go : ∀ (ys : RawEntries) (hys : isCanonEntries ys = true),
      (∀ b c, coeffEntries b.raw ys = c → c ≠ 0 → (f b c).coeff x = 0) →
      Box.foldEntries (· + ·) (0 : Int) (fun b c => (f b c).coeff x) ys hys = 0 := by
    intro ys
    exact ys.rec (motive_1 := fun _ => True)
      (motive_2 := fun ys => ∀ (hys : isCanonEntries ys = true),
        (∀ b c, coeffEntries b.raw ys = c → c ≠ 0 → (f b c).coeff x = 0) →
        Box.foldEntries (· + ·) (0 : Int) (fun b c => (f b c).coeff x) ys hys = 0)
      (fun _ _ => trivial)
      (fun _ _ => rfl)
      (fun b c t _ ih hys hCond => by
        have hys' := hys
        unfold isCanonEntries at hys'
        rcases bool_and_true.mp hys' with ⟨hy1, hyt⟩
        rcases bool_and_true.mp hy1 with ⟨hyb, hyc⟩
        change (f ⟨b, hyb⟩ c).coeff x +
          Box.foldEntries (· + ·) (0 : Int) (fun b' c' => (f b' c').coeff x) t
            (isCanonEntries_of_above hyt) = 0
        have hHeadEq : coeffEntries b (.cons b c t) = c := by
          unfold coeffEntries
          have hRefl : cmpBox b b = .eq := by
            have := Box.beq_eq_true.mpr (rfl : (⟨b, hyb⟩ : Box) = ⟨b, hyb⟩)
            unfold Box.beq at this
            cases hcmp : cmpBox b b with
            | eq => rfl
            | lt => rw [hcmp] at this; cases this
            | gt => rw [hcmp] at this; cases this
          rw [hRefl]
        have hHeadNZ : c ≠ 0 := by
          cases hC : c with
          | ofNat n =>
              cases n with
              | zero => rw [hC] at hyc; cases hyc
              | succ _ => intro hcontra; cases hcontra
          | negSucc _ => intro hcontra; cases hcontra
        have hHead0 : (f ⟨b, hyb⟩ c).coeff x = 0 := hCond ⟨b, hyb⟩ c hHeadEq hHeadNZ
        have hTail0 : Box.foldEntries (· + ·) (0 : Int) (fun b' c' => (f b' c').coeff x) t
            (isCanonEntries_of_above hyt) = 0 := by
          apply ih (isCanonEntries_of_above hyt)
          intro b' c' hC' hNZ'
          have hNotEq : cmpBox b'.raw b ≠ .eq := by
            intro hEq
            have hBEq : b' = ⟨b, hyb⟩ := Box.beq_eq_true.mp (by unfold Box.beq; rw [hEq]; rfl)
            subst hBEq
            have hT0 : coeffEntries b t = 0 := by
              have hA : (⟨.mk (.cons b c t), hys⟩ : Box) =
                  Box.singleton ⟨b, hyb⟩ c + ⟨.mk t, isCanonEntries_of_above hyt⟩ := by
                have hId := Box.sumBox_singleton_id ⟨.mk (.cons b c t), hys⟩
                change Box.singleton ⟨b, hyb⟩ c +
                  Box.sumBox Box.add Box.zero Box.singleton ⟨.mk t, isCanonEntries_of_above hyt⟩ =
                  ⟨.mk (.cons b c t), hys⟩ at hId
                rw [Box.sumBox_singleton_id] at hId
                exact hId.symm
              have hAt := congrArg (fun X : Box => X.coeff ⟨b, hyb⟩) hA
              rw [Box.coeff_add, Box.coeff_singleton, ite_eq_left rfl] at hAt
              change coeffEntries b (.cons b c t) = c + coeffEntries b t at hAt
              rw [hHeadEq] at hAt
              omega0
            rw [hT0] at hC'
            exact hNZ' hC'.symm
          have hInCons : coeffEntries b'.raw (.cons b c t) = c' := by
            unfold coeffEntries
            cases hcmp : cmpBox b'.raw b with
            | eq => exact False.elim (hNotEq hcmp)
            | lt => exact hC'
            | gt => exact hC'
          exact hCond b' c' hInCons hNZ'
        rw [hHead0, hTail0]; rfl)
  exact go xs hxs hAll

/-- Box caret preserves positive-integer support. -/
public theorem isNatSupported_caret {A B : Box}
    (hA : IsNatSupported A) (hB : IsNatSupported B) : IsNatSupported (Box.caret A B) := by
  intro x hNZ
  have hOfNatCoeff : ∀ k : Nat, (Box.ofNat k).coeff 0 = Int.ofNat k := fun k => by
    unfold Box.ofNat Box.ofInt
    rw [Box.coeff_singleton, ite_eq_left rfl]
  have hContradict : (∀ m k : Nat, 1 ≤ m → 1 ≤ k → x ≠ Box.ofNat (m * k)) → False := by
    intro hNeAll
    apply hNZ
    unfold Box.caret Box.liftOp
    apply coeff_foldEntries_zero_of_all
    intro a ca hCa hCaNZ
    rcases hA a (by change coeffEntries a.raw A.entries ≠ 0; rw [hCa]; exact hCaNZ) with ⟨m, hm, rfl⟩
    apply coeff_foldEntries_zero_of_all
    intro b cb hCb hCbNZ
    rcases hB b (by change coeffEntries b.raw B.entries ≠ 0; rw [hCb]; exact hCbNZ) with ⟨k, hk, rfl⟩
    rw [box_mul_eq, ← Box.ofNat_mul, Box.coeff_singleton, ite_eq_right (hNeAll m k hm hk)]
  cases hC : x.coeff 0 with
  | negSucc s =>
      exact False.elim (hContradict (fun m k _ _ hEq => by
        have h1 := congrArg (fun Z : Box => Z.coeff 0) hEq
        rw [hC, hOfNatCoeff] at h1
        cases h1))
  | ofNat r =>
      cases r with
      | zero =>
          exact False.elim (hContradict (fun m k hm hk hEq => by
            have h1 := congrArg (fun Z : Box => Z.coeff 0) hEq
            rw [hC, hOfNatCoeff] at h1
            have hPos : 0 < m * k := Nat.mul_pos hm hk
            have hZ : 0 = m * k := Int.ofNat.inj h1
            rw [← hZ] at hPos
            exact Nat.not_lt_zero 0 hPos))
      | succ r' =>
          cases hBeq : x.beq (Box.ofNat (r' + 1)) with
          | true => exact ⟨r' + 1, Nat.succ_pos r', Box.beq_eq_true.mp hBeq⟩
          | false =>
              exact False.elim (hContradict (fun m k _ _ hEq => by
                have h1 := congrArg (fun Z : Box => Z.coeff 0) hEq
                rw [hC, hOfNatCoeff] at h1
                have hR : r' + 1 = m * k := Int.ofNat.inj h1
                rw [← hR] at hEq
                have hT := Box.beq_eq_true.mpr hEq
                rw [hBeq] at hT
                cases hT))

/-- Coefficient of `A ∧ [m]` at `[n]` (for naturally supported `A` and `1 ≤ m`):
equals `A.coeff [n / m]` if `m ∣ n`, else `0`. -/
public theorem coeff_caret_natBox {A : Box} (hA : IsNatSupported A)
    {m : Nat} (hm : 1 ≤ m) (n : Nat) :
    (Box.caret A (natBox m)).coeff (Box.ofNat n) =
      if m ∣ n then A.coeff (Box.ofNat (n / m)) else 0 := by
  have hStep : Box.caret A (natBox m) =
      Box.sumBox Box.add Box.zero (fun a ca => Box.singleton (a * Box.ofNat m) ca) A := by
    unfold Box.caret Box.liftOp natBox Box.wrap
    apply Box.sumBox_congr; intro a ca
    rw [Box.sumBox_singleton Box.add Box.zero Box.add_zero
      (fun b cb => Box.singleton (a.mul b) (ca * cb))
      (fun b => by rw [Int.mul_zero]; rfl), Arithmetic.mul_one, box_mul_eq]
  rw [hStep]
  by_cases hDvd : m ∣ n
  · rw [ite_eq_left hDvd]
    set q := n / m
    have hqm : q * m = n := Division.div_mul_cancel hDvd
    have hDecomp : A = Box.singleton (Box.ofNat q) (A.coeff (Box.ofNat q)) +
        (A - Box.singleton (Box.ofNat q) (A.coeff (Box.ofNat q))) := by
      apply Box.ext_coeff; intro b
      rw [Box.coeff_add, Box.coeff_sub]; omega0
    set R := A - Box.singleton (Box.ofNat q) (A.coeff (Box.ofNat q))
    have hRq0 : R.coeff (Box.ofNat q) = 0 := by
      rw [Box.coeff_sub, Box.coeff_singleton, ite_eq_left rfl]; omega0
    have hRsupp : IsNatSupported R := by
      intro b hb
      rw [Box.coeff_sub] at hb
      by_cases hbq : b = Box.ofNat q
      · subst hbq; rw [Box.coeff_singleton, ite_eq_left rfl] at hb
        exact False.elim (hb (by omega0))
      · rw [Box.coeff_singleton, ite_eq_right hbq] at hb
        exact hA b (by omega0)
    have hLin : ∀ X Y : Box,
        Box.sumBox Box.add Box.zero (fun a ca => Box.singleton (a * Box.ofNat m) ca) (X + Y) =
          Box.sumBox Box.add Box.zero (fun a ca => Box.singleton (a * Box.ofNat m) ca) X +
          Box.sumBox Box.add Box.zero (fun a ca => Box.singleton (a * Box.ofNat m) ca) Y :=
      fun X Y => Box.sumBox_add Box.add Box.zero Box.add_assoc Box.add_comm Box.zero_add Box.add_zero
        (fun a ca => Box.singleton (a * Box.ofNat m) ca)
        (fun _ => rfl) (fun a c1 c2 => Box.singleton_add _ c1 c2) X Y
    conv_lhs => rw [hDecomp]
    rw [hLin, Box.coeff_add,
      Box.sumBox_singleton Box.add Box.zero Box.add_zero
        (fun a ca => Box.singleton (a * Box.ofNat m) ca) (fun _ => rfl),
      ← Box.ofNat_mul, hqm, Box.coeff_singleton, ite_eq_left rfl]
    have hR0 : (Box.sumBox Box.add Box.zero
        (fun a ca => Box.singleton (a * Box.ofNat m) ca) R).coeff (Box.ofNat n) = 0 := by
      apply coeff_foldEntries_zero_of_all
      intro a ca hCa hCaNZ
      rcases hRsupp a (by change coeffEntries a.raw R.entries ≠ 0; rw [hCa]; exact hCaNZ) with ⟨d, _, rfl⟩
      rw [← Box.ofNat_mul, Box.coeff_singleton]
      have hNe : Box.ofNat n ≠ Box.ofNat (d * m) := by
        intro hEqN
        have hdm : d * m = n := (Box.ofNat_inj hEqN).symm
        have hdq : d = q := by
          have : d * m = q * m := hdm.trans hqm.symm
          exact Nat.eq_of_mul_eq_mul_right hm this
        subst hdq
        have : R.coeff (Box.ofNat q) = ca := hCa
        rw [hRq0] at this
        exact hCaNZ this.symm
      rw [ite_eq_right hNe]
    rw [hR0]; omega0
  · rw [ite_eq_right hDvd]
    apply coeff_foldEntries_zero_of_all
    intro a ca hCa hCaNZ
    rcases hA a (by change coeffEntries a.raw A.entries ≠ 0; rw [hCa]; exact hCaNZ) with ⟨d, _, rfl⟩
    rw [← Box.ofNat_mul, Box.coeff_singleton]
    have hNe : Box.ofNat n ≠ Box.ofNat (d * m) := by
      intro hEqN
      have hdm : n = d * m := Box.ofNat_inj hEqN
      exact hDvd ⟨d, hdm.trans (Nat.mul_comm d m)⟩
    rw [ite_eq_right hNe]

/-- Coefficient recurrence for multiplying by a prime anti-box `[1] - [p]`:
`(A ∧ ([1] - [p])).coeff [n] = A.coeff [n] - (if p ∣ n then A.coeff [n / p] else 0)`. -/
public theorem coeff_caret_primeAntiBox {A : Box} (hA : IsNatSupported A)
    {p : Nat} (hp : 1 ≤ p) (n : Nat) :
    (Box.caret A (primeAntiBox p)).coeff (Box.ofNat n) =
      A.coeff (Box.ofNat n) - (if p ∣ n then A.coeff (Box.ofNat (n / p)) else 0) := by
  unfold primeAntiBox
  rw [caret_sub_right, natBox_one, Box.caret_caretOne, Box.coeff_sub, coeff_caret_natBox hA hp n]

/-- Coefficient recurrence for multiplying by a truncated prime geometric box `∑_{j=0}^K [p^j]`. -/
public theorem coeff_caret_primeGeomTrunc {A : Box} (hA : IsNatSupported A)
    {p : Nat} (hp : 1 ≤ p) (n : Nat) :
    ∀ K : Nat,
      (Box.caret A (primeGeomTrunc p K)).coeff (Box.ofNat n) =
        Prefix.prefixSum (K + 1) (fun j => if p ^ j ∣ n then A.coeff (Box.ofNat (n / p ^ j)) else 0)
  | 0 => by
      unfold primeGeomTrunc Box.geomBox
      change (Box.caret A Box.caretOne).coeff (Box.ofNat n) = _
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, Box.caret_caretOne, Nat.pow_zero,
        ite_eq_left (Nat.one_dvd n), Nat.div_one]; omega0
  | k + 1 => by
      change (Box.caret A (primeGeomTrunc p k +
        Box.wrap (Box.iterOp Box.mul (Box.ofNat 1) (Box.ofNat p) (k + 1)))).coeff (Box.ofNat n) = _
      rw [Box.caret_add, Box.coeff_add, coeff_caret_primeGeomTrunc hA hp n k, iterOp_mul_ofNat]
      have hPowPos : 1 ≤ p ^ (k + 1) := Nat.pow_pos (by omega0)
      change _ + (Box.caret A (natBox (p ^ (k + 1)))).coeff (Box.ofNat n) = _
      rw [coeff_caret_natBox hA hPowPos n, ← Prefix.prefixSum_succ_last]

/-! ### Ongoing Dirichlet convolution (`dirichletConv`) and box agreement -/

/-- Exact Dirichlet convolution `(f * g)(n) = ∑_{d=1}^n (if d ∣ n then f d * g (n / d) else 0)`
over any commutative ring `R`. -/
@[expose] public def dirichletConv {R : Type*} [CommRing R] (f g : Nat → R) (n : Nat) : R :=
  Prefix.prefixSum n (fun j =>
    let d := j + 1
    if d ∣ n then f d * g (n / d) else 0)

/-- Unit arithmetic function `δ₁(1) = 1`, `δ₁(n) = 0` for `n ≠ 1`. -/
@[expose] public def deltaOne {R : Type*} [CommRing R] (n : Nat) : R :=
  if n = 1 then 1 else 0

/-- Constant-one zeta arithmetic function `1(0) = 0`, `1(n) = 1` for `n ≥ 1`. -/
@[expose] public def zetaFn {R : Type*} [CommRing R] (n : Nat) : R :=
  if n = 0 then 0 else 1

/-- `dirichletConv f g 0 = 0`. -/
@[simp] public theorem dirichletConv_zero {R : Type*} [CommRing R] (f g : Nat → R) :
    dirichletConv f g 0 = 0 := rfl

/-- `dirichletConv f g 1 = f 1 * g 1`. -/
@[simp] public theorem dirichletConv_one {R : Type*} [CommRing R] (f g : Nat → R) :
    dirichletConv f g 1 = f 1 * g 1 := by
  unfold dirichletConv
  rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, ite_eq_left (Nat.one_dvd 1),
    Nat.div_one, _root_.add_zero]

/-- Pointwise congruence on `[1, n]` for `dirichletConv`. -/
public theorem dirichletConv_congr {R : Type*} [CommRing R] {f1 f2 g1 g2 : Nat → R} {n : Nat}
    (hf : ∀ d, 1 ≤ d → d ≤ n → f1 d = f2 d)
    (hg : ∀ d, 1 ≤ d → d ≤ n → g1 d = g2 d) :
    dirichletConv f1 g1 n = dirichletConv f2 g2 n := by
  unfold dirichletConv
  apply Prefix.prefixSum_congr
  intro j hj
  by_cases hDvd : j + 1 ∣ n
  · rw [ite_eq_left hDvd, ite_eq_left hDvd, hf (j + 1) (by omega0) (by omega0)]
    have hPos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
    have hQPos : 1 ≤ n / (j + 1) := by
      have hMul := Division.div_mul_cancel hDvd
      cases hq : n / (j + 1) with
      | zero => rw [hq, Nat.zero_mul] at hMul; omega0
      | succ _ => omega0
    have hQLe : n / (j + 1) ≤ n := Nat.div_le_self n (j + 1)
    rw [hg (n / (j + 1)) hQPos hQLe]
  · rw [ite_eq_right hDvd, ite_eq_right hDvd]

/-- `deltaOne` is a left identity for `dirichletConv` at every `n ≥ 1`. -/
public theorem dirichletConv_deltaOne_left {R : Type*} [CommRing R] (f : Nat → R)
    {n : Nat} (hn : 1 ≤ n) : dirichletConv deltaOne f n = f n := by
  unfold dirichletConv
  have hSplit : ∀ m : Nat, 1 ≤ m → m ≤ n →
      Prefix.prefixSum m (fun j => if j + 1 ∣ n then deltaOne (R := R) (j + 1) * f (n / (j + 1)) else 0) =
        f n := by
    intro m hm hmn
    induction m with
    | zero => exact False.elim (Nat.not_lt_zero 0 hm)
    | succ k ih =>
        cases k with
        | zero =>
            rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, ite_eq_left (Nat.one_dvd n)]
            unfold deltaOne
            rw [ite_eq_left rfl, Nat.div_one, _root_.one_mul, _root_.add_zero]
        | succ k' =>
            rw [Prefix.prefixSum_succ_last, ih (Nat.succ_pos k') (Nat.le_of_succ_le hmn)]
            have hNe : k' + 2 ≠ 1 := fun h => Nat.noConfusion (Nat.succ.inj h)
            by_cases hDvd : k' + 2 ∣ n
            · rw [ite_eq_left hDvd]; unfold deltaOne
              rw [ite_eq_right hNe, MulZeroClass.zero_mul, _root_.add_zero]
            · rw [ite_eq_right hDvd, _root_.add_zero]
  exact hSplit n hn (Nat.le_refl n)

/-- `deltaOne` is a right identity for `dirichletConv` at every `n ≥ 1`. -/
public theorem dirichletConv_deltaOne_right {R : Type*} [CommRing R] (f : Nat → R)
    {n : Nat} (hn : 1 ≤ n) : dirichletConv f deltaOne n = f n := by
  unfold dirichletConv
  have hTail : ∀ m : Nat, m < n →
      Prefix.prefixSum m (fun j => if j + 1 ∣ n then f (j + 1) * deltaOne (R := R) (n / (j + 1)) else 0) = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
        rw [Prefix.prefixSum_succ_last, ih (Nat.lt_of_succ_lt hm)]
        by_cases hDvd : k + 1 ∣ n
        · rw [ite_eq_left hDvd]
          have hQNe : n / (k + 1) ≠ 1 := by
            intro h1
            have hMul := Division.div_mul_cancel hDvd
            rw [h1, Nat.one_mul] at hMul
            exact Nat.ne_of_lt hm hMul
          unfold deltaOne; rw [ite_eq_right hQNe, MulZeroClass.mul_zero, _root_.add_zero]
        · rw [ite_eq_right hDvd, _root_.add_zero]
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ k =>
      rw [Prefix.prefixSum_succ_last, hTail k (Nat.lt_succ_self k), ite_eq_left (Divisibility.refl (k + 1)),
        Nat.div_self (Nat.succ_pos k)]
      unfold deltaOne
      rw [ite_eq_left rfl, _root_.mul_one, _root_.zero_add]

/-- Completely multiplicative twist distributes over `dirichletConv`:
`(χ · f) * (χ · g) = χ · (f * g)`. -/
public theorem dirichletConv_twist {R : Type*} [CommRing R]
    (χ f g : Nat → R) (hMul : ∀ m n, χ (m * n) = χ m * χ n) (n : Nat) :
    dirichletConv (fun k => χ k * f k) (fun k => χ k * g k) n =
      χ n * dirichletConv f g n := by
  unfold dirichletConv
  have hFactor : ∀ m : Nat,
      Prefix.prefixSum m (fun j =>
        if j + 1 ∣ n then (χ (j + 1) * f (j + 1)) * (χ (n / (j + 1)) * g (n / (j + 1)))
        else 0) =
      χ n * Prefix.prefixSum m (fun j =>
        if j + 1 ∣ n then f (j + 1) * g (n / (j + 1)) else 0) := by
    intro m
    induction m with
    | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, MulZeroClass.mul_zero]
    | succ k ih =>
        rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, ih, _root_.mul_add]
        by_cases hDvd : k + 1 ∣ n
        · rw [ite_eq_left hDvd, ite_eq_left hDvd]
          have hProd : (k + 1) * (n / (k + 1)) = n := by
            rw [Nat.mul_comm]; exact Division.div_mul_cancel hDvd
          have hChi : χ (k + 1) * χ (n / (k + 1)) = χ n := by
            rw [← hMul, hProd]
          have hTerm : (χ (k + 1) * f (k + 1)) * (χ (n / (k + 1)) * g (n / (k + 1))) =
              χ n * (f (k + 1) * g (n / (k + 1))) := by
            calc
              (χ (k + 1) * f (k + 1)) * (χ (n / (k + 1)) * g (n / (k + 1))) =
                  (χ (k + 1) * χ (n / (k + 1))) * (f (k + 1) * g (n / (k + 1))) := by ring1
              _ = χ n * (f (k + 1) * g (n / (k + 1))) := by rw [hChi]
          rw [hTerm]
        · rw [ite_eq_right hDvd, ite_eq_right hDvd, MulZeroClass.mul_zero]
  exact hFactor n

/-- Exact agreement between `Box.caret` on naturally supported boxes and `dirichletConv`. -/
public theorem coeff_caret_eq_dirichletConv {A B : Box}
    (hA : IsNatSupported A) (hB : IsNatSupported B) {n : Nat} (hn : 1 ≤ n) :
    (Box.caret A B).coeff (Box.ofNat n) =
      dirichletConv (fun d => A.coeff (Box.ofNat d)) (fun d => B.coeff (Box.ofNat d)) n := by
  have hConvAdd : ∀ (f1 f2 g : Nat → Int),
      dirichletConv (fun d => f1 d + f2 d) g n = dirichletConv f1 g n + dirichletConv f2 g n := by
    intro f1 f2 g
    unfold dirichletConv
    have hAux : ∀ k,
        Prefix.prefixSum k (fun j => if j + 1 ∣ n then (f1 (j + 1) + f2 (j + 1)) * g (n / (j + 1)) else 0) =
        Prefix.prefixSum k (fun j => if j + 1 ∣ n then f1 (j + 1) * g (n / (j + 1)) else 0) +
        Prefix.prefixSum k (fun j => if j + 1 ∣ n then f2 (j + 1) * g (n / (j + 1)) else 0) := by
      intro k; induction k with
      | zero => rfl
      | succ m ih =>
          rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, ih]
          by_cases hD : m + 1 ∣ n
          · rw [ite_eq_left hD, ite_eq_left hD, ite_eq_left hD]; ring1
          · rw [ite_eq_right hD, ite_eq_right hD, ite_eq_right hD]; ring1
    exact hAux n
  have hSingle : ∀ (m : Nat) (hm : 1 ≤ m) (c : Int),
      (Box.caret (Box.singleton (Box.ofNat m) c) B).coeff (Box.ofNat n) =
        dirichletConv (fun d => (Box.singleton (Box.ofNat m) c).coeff (Box.ofNat d))
          (fun d => B.coeff (Box.ofNat d)) n := by
    intro m hm c
    have hLHS : (Box.caret (Box.singleton (Box.ofNat m) c) B).coeff (Box.ofNat n) =
        c * (Box.caret B (natBox m)).coeff (Box.ofNat n) := by
      rw [Box.caret_comm]
      have hEq1 : Box.caret B (Box.singleton (Box.ofNat m) c) =
          Box.sumBox Box.add Box.zero (fun b cb => Box.singleton (b * Box.ofNat m) (cb * c)) B := by
        unfold Box.caret Box.liftOp
        apply Box.sumBox_congr; intro b cb
        rw [Box.sumBox_singleton Box.add Box.zero Box.add_zero
          (fun a ca => Box.singleton (b.mul a) (cb * ca))
          (fun _ => by rw [Int.mul_zero]; rfl), box_mul_eq]
      have hEq2 : Box.caret B (natBox m) =
          Box.sumBox Box.add Box.zero (fun b cb => Box.singleton (b * Box.ofNat m) cb) B := by
        unfold Box.caret Box.liftOp natBox Box.wrap
        apply Box.sumBox_congr; intro b cb
        rw [Box.sumBox_singleton Box.add Box.zero Box.add_zero
          (fun a ca => Box.singleton (b.mul a) (cb * ca))
          (fun _ => by rw [Int.mul_zero]; rfl), Arithmetic.mul_one, box_mul_eq]
      rw [hEq1, hEq2, coeff_sumBox, coeff_sumBox,
        Box.map_sumBox (· + ·) (0 : Int) (· + ·) (0 : Int) (fun z => c * z) (Int.mul_zero c)
          (fun x y => by ring1)]
      apply Box.sumBox_congr; intro b cb
      rw [Box.coeff_singleton, Box.coeff_singleton]
      by_cases hEqB : Box.ofNat n = b * Box.ofNat m
      · rw [ite_eq_left hEqB, ite_eq_left hEqB]; ring1
      · rw [ite_eq_right hEqB, ite_eq_right hEqB]; ring1
    rw [hLHS, coeff_caret_natBox hB hm n]
    unfold dirichletConv
    have hSumSingle : ∀ k,
        Prefix.prefixSum k (fun j => if j + 1 ∣ n then
          (Box.singleton (Box.ofNat m) c).coeff (Box.ofNat (j + 1)) * B.coeff (Box.ofNat (n / (j + 1)))
          else 0) =
        if m ≤ k ∧ m ∣ n then c * B.coeff (Box.ofNat (n / m)) else 0 := by
      intro k
      induction k with
      | zero =>
          rw [Prefix.prefixSum_zero]
          have hNot : ¬ (m ≤ 0 ∧ m ∣ n) := fun h => Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hm h.1)
          rw [ite_eq_right hNot]
      | succ j ih =>
          rw [Prefix.prefixSum_succ_last, ih, Box.coeff_singleton]
          by_cases hjm : j + 1 = m
          · subst hjm
            have hNotPrev : ¬ (j + 1 ≤ j ∧ j + 1 ∣ n) := fun h => Nat.not_succ_le_self j h.1
            rw [ite_eq_right hNotPrev, ite_eq_left rfl]
            by_cases hD : j + 1 ∣ n
            · rw [ite_eq_left hD, ite_eq_left ⟨Nat.le_refl (j + 1), hD⟩,
                Arithmetic.zero_add]
            · rw [ite_eq_right hD, ite_eq_right (fun h => hD h.2)]; rfl
          · have hNeBox : Box.ofNat (j + 1) ≠ Box.ofNat m := fun h => hjm (Box.ofNat_inj h)
            rw [ite_eq_right hNeBox]
            have hTerm0 : (if j + 1 ∣ n then (0 : Int) * B.coeff (Box.ofNat (n / (j + 1))) else 0) = 0 := by
              by_cases hD : j + 1 ∣ n
              · rw [ite_eq_left hD, Arithmetic.zero_mul]
              · rw [ite_eq_right hD]
            rw [hTerm0]
            by_cases hLe : m ≤ j
            · by_cases hD : m ∣ n
              · rw [ite_eq_left ⟨hLe, hD⟩, ite_eq_left ⟨Nat.le_succ_of_le hLe, hD⟩, Int.add_zero]
              · rw [ite_eq_right (fun h => hD h.2), ite_eq_right (fun h => hD h.2)]; rfl
            · have hNotPrev : ¬ (m ≤ j ∧ m ∣ n) := fun h => hLe h.1
              have hNow : ¬ (m ≤ j + 1 ∧ m ∣ n) := fun ⟨hLe1, _⟩ =>
                match Nat.lt_or_eq_of_le hLe1 with
                | Or.inl hLt => hLe (Nat.le_of_lt_succ hLt)
                | Or.inr hE => hjm hE.symm
              rw [ite_eq_right hNotPrev, ite_eq_right hNow]; rfl
    rw [hSumSingle n]
    by_cases hD : m ∣ n
    · have hmLe : m ≤ n := Divisibility.le_of_dvd hn hD
      rw [ite_eq_left hD, ite_eq_left ⟨hmLe, hD⟩]
    · rw [ite_eq_right hD, ite_eq_right (fun h => hD h.2), Int.mul_zero]
  have hEntries : ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      IsNatSupported ⟨.mk xs, hxs⟩ →
      (Box.caret ⟨.mk xs, hxs⟩ B).coeff (Box.ofNat n) =
        dirichletConv (fun d => (⟨.mk xs, hxs⟩ : Box).coeff (Box.ofNat d))
          (fun d => B.coeff (Box.ofNat d)) n := by
    intro xs
    exact xs.rec (motive_1 := fun _ => True)
      (motive_2 := fun ys => ∀ (hys : isCanonEntries ys = true),
        IsNatSupported ⟨.mk ys, hys⟩ →
        (Box.caret ⟨.mk ys, hys⟩ B).coeff (Box.ofNat n) =
          dirichletConv (fun d => (⟨.mk ys, hys⟩ : Box).coeff (Box.ofNat d))
            (fun d => B.coeff (Box.ofNat d)) n)
      (fun _ _ => trivial)
      (fun _ _ => by
        change (0 : Box).coeff (Box.ofNat n) = _
        rw [Box.coeff_zero]
        unfold dirichletConv
        have hZ : ∀ k, Prefix.prefixSum k (fun j =>
            if j + 1 ∣ n then (0 : Int) * B.coeff (Box.ofNat (n / (j + 1))) else 0) = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ j ih =>
              rw [Prefix.prefixSum_succ_last, ih]
              by_cases hD : j + 1 ∣ n
              · rw [ite_eq_left hD, Arithmetic.zero_mul]; rfl
              · rw [ite_eq_right hD]; rfl
        exact (hZ n).symm)
      (fun b c t _ ih hys hSupp => by
        have hys' := hys
        unfold isCanonEntries at hys'
        rcases bool_and_true.mp hys' with ⟨hy1, hyt⟩
        rcases bool_and_true.mp hy1 with ⟨hyb, hyc⟩
        have hDecomp : (⟨.mk (.cons b c t), hys⟩ : Box) =
            Box.singleton ⟨b, hyb⟩ c + ⟨.mk t, isCanonEntries_of_above hyt⟩ := by
          have hId := Box.sumBox_singleton_id ⟨.mk (.cons b c t), hys⟩
          change Box.singleton ⟨b, hyb⟩ c +
            Box.sumBox Box.add Box.zero Box.singleton ⟨.mk t, isCanonEntries_of_above hyt⟩ =
            ⟨.mk (.cons b c t), hys⟩ at hId
          rw [Box.sumBox_singleton_id] at hId
          exact hId.symm
        have hCNZ : c ≠ 0 := by
          cases hC : c with
          | ofNat k =>
              cases k with
              | zero => rw [hC] at hyc; cases hyc
              | succ _ => intro hc; cases hc
          | negSucc _ => intro hc; cases hc
        have hHeadCoeff : (⟨.mk (.cons b c t), hys⟩ : Box).coeff ⟨b, hyb⟩ = c := by
          change coeffEntries b (.cons b c t) = c
          unfold coeffEntries
          have hRefl : cmpBox b b = .eq := by
            have := Box.beq_eq_true.mpr (rfl : (⟨b, hyb⟩ : Box) = ⟨b, hyb⟩)
            unfold Box.beq at this
            cases hcmp : cmpBox b b with
            | eq => rfl
            | lt => rw [hcmp] at this; cases this
            | gt => rw [hcmp] at this; cases this
          rw [hRefl]
        rcases hSupp ⟨b, hyb⟩ (by rw [hHeadCoeff]; exact hCNZ) with ⟨m, hm, hbm⟩
        have hTsupp : IsNatSupported ⟨.mk t, isCanonEntries_of_above hyt⟩ := by
          intro x hx
          have hNe : x ≠ ⟨b, hyb⟩ := by
            intro hEq
            subst hEq
            have hAt := congrArg (fun Z : Box => Z.coeff ⟨b, hyb⟩) hDecomp
            rw [Box.coeff_add, Box.coeff_singleton, ite_eq_left rfl, hHeadCoeff] at hAt
            exact hx (by omega0)
          have hAt := congrArg (fun Z : Box => Z.coeff x) hDecomp
          rw [Box.coeff_add, Box.coeff_singleton, ite_eq_right hNe] at hAt
          exact hSupp x (by rw [hAt]; omega0)
        rw [hDecomp, Box.add_caret, Box.coeff_add]
        have hConvEq : dirichletConv (fun d => (Box.singleton ⟨b, hyb⟩ c +
            ⟨.mk t, isCanonEntries_of_above hyt⟩).coeff (Box.ofNat d))
            (fun d => B.coeff (Box.ofNat d)) n =
          dirichletConv (fun d => (Box.singleton ⟨b, hyb⟩ c).coeff (Box.ofNat d))
            (fun d => B.coeff (Box.ofNat d)) n +
          dirichletConv (fun d => (⟨.mk t, isCanonEntries_of_above hyt⟩ : Box).coeff (Box.ofNat d))
            (fun d => B.coeff (Box.ofNat d)) n := by
          rw [← hConvAdd]
          exact dirichletConv_congr (fun d _ _ => Box.coeff_add _ _ _) (fun _ _ _ => rfl)
        rw [hConvEq, hbm, hSingle m hm c, ih (isCanonEntries_of_above hyt) hTsupp])
  cases A with
  | mk r h =>
      cases r with
      | mk xs => exact hEntries xs h hA

/-! ### Executable primality, definitional Möbius box, Sieve, Euler cancellation, and Möbius inversion -/

/-- Executable primality test via bounded divisor scan (zero choice, zero axioms). -/
@[expose] public def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec check : Nat → Bool
      | 0 => true
      | 1 => true
      | d + 2 => if n % (d + 2) = 0 then false else check (d + 1)
    check (n - 1)

private theorem isPrimeBool_check_true {n : Nat} :
    ∀ k : Nat, isPrimeBool.check n k = true ↔ ∀ d, 2 ≤ d → d ≤ k → n % d ≠ 0
  | 0 => ⟨fun _ d h2 h0 => by omega0, fun _ => rfl⟩
  | 1 => ⟨fun _ d h2 h1 => by omega0, fun _ => rfl⟩
  | k + 2 => by
      unfold isPrimeBool.check
      by_cases hMod : n % (k + 2) = 0
      · rw [ite_eq_left hMod]
        constructor
        · intro h; cases h
        · intro hAll; exact False.elim (hAll (k + 2) (by omega0) (Nat.le_refl _) hMod)
      · rw [ite_eq_right hMod]
        constructor
        · intro h d h2 hd
          cases Nat.lt_or_eq_of_le hd with
          | inl hlt => exact (isPrimeBool_check_true (k + 1)).mp h d h2 (by omega0)
          | inr heq => subst heq; exact hMod
        · intro hAll
          exact (isPrimeBool_check_true (k + 1)).mpr (fun d h2 hd => hAll d h2 (by omega0))

/-- `isPrimeBool n = true` iff `NumberTheory.Prime n`. -/
public theorem isPrimeBool_eq_true {n : Nat} : isPrimeBool n = true ↔ NumberTheory.Prime n := by
  unfold isPrimeBool
  by_cases hLt : n < 2
  · rw [ite_eq_left hLt]
    constructor
    · intro h; cases h
    · intro hP; have := hP.two_le; omega0
  · rw [ite_eq_right hLt]
    constructor
    · intro h
      have hNoDvd := (isPrimeBool_check_true (n - 1)).mp h
      apply Prime.of_divisors (by omega0)
      intro d hDvd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hn : d = n
        · exact Or.inr hn
        · exfalso
          have hPos : 0 < d := by
            cases d with
            | zero =>
                rcases hDvd with ⟨k, hk⟩; rw [Nat.zero_mul] at hk; omega0
            | succ _ => omega0
          have hLe : d ≤ n := Divisibility.le_of_dvd (by omega0) hDvd
          exact hNoDvd d (by omega0) (by omega0) (Divisibility.mod_eq_zero_of_dvd hDvd)
    · intro hP
      apply (isPrimeBool_check_true (n - 1)).mpr
      intro d h2 hd hMod
      have hDvd : d ∣ n := Divisibility.of_mod_eq_zero hMod
      cases hP.eq_one_or_self_of_dvd d hDvd with
      | inl h1 => omega0
      | inr hn => omega0

/-- Executable list of all primes `p ≤ N` in ascending order. -/
@[expose] public def primesUpTo (N : Nat) : List Nat :=
  (List.range (N + 1)).filter isPrimeBool

/-- Membership in `primesUpTo N` is equivalent to `p ≤ N ∧ Prime p`. -/
public theorem mem_primesUpTo {N p : Nat} :
    p ∈ primesUpTo N ↔ p ≤ N ∧ NumberTheory.Prime p := by
  unfold primesUpTo
  constructor
  · intro h
    rcases Data.List.Filter.mem_filter.mp h with ⟨hR, hP⟩
    exact ⟨Nat.le_of_lt_succ (Data.List.Range.Basic.mem_range.mp hR), isPrimeBool_eq_true.mp hP⟩
  · rintro ⟨hLe, hP⟩
    exact Data.List.Filter.mem_filter.mpr
      ⟨Data.List.Range.Basic.mem_range.mpr (Nat.lt_succ_of_le hLe), isPrimeBool_eq_true.mpr hP⟩

/-- Caret product of a list of prime anti-boxes `∏_{p ∈ ps} ([1] - [p])`. -/
@[expose] public def antiBoxProd (ps : List Nat) : Box :=
  ps.foldl (fun acc p => Box.caret acc (primeAntiBox p)) (natBox 1)

/-- The Möbius box up to `P`: `M_P := ∏_{p ≤ P} ([1] - [p])`, a genuine recursive `Box`. -/
@[expose] public def mobiusBoxUpTo (P : Nat) : Box :=
  antiBoxProd (primesUpTo P)

/-- The Möbius function `μ(n)` falls out by definition as the coefficient of `[n]` in the
prime anti-box product `mobiusBoxUpTo n`. -/
@[expose] public def mobius (n : Nat) : Int :=
  (mobiusBoxUpTo n).coeff (Box.ofNat n)

/-- Caret product of truncated prime geometric boxes `∏_{p ∈ ps} (∑_{j=0}^K [p^j])`. -/
@[expose] public def geomBoxProd (ps : List Nat) (K : Nat) : Box :=
  ps.foldl (fun acc p => Box.caret acc (primeGeomTrunc p K)) (natBox 1)

/-- Truncated Euler product box `E_{P, K} := ∏_{p ≤ P} (∑_{j=0}^K [p^j])`. -/
@[expose] public def eulerBoxTrunc (P K : Nat) : Box :=
  geomBoxProd (primesUpTo P) K

private theorem foldl_caret_init (f : Nat → Box) (init : Box) :
    ∀ ps : List Nat,
      ps.foldl (fun acc p => Box.caret acc (f p)) init =
        Box.caret init (ps.foldl (fun acc p => Box.caret acc (f p)) (natBox 1))
  | [] => by change init = Box.caret init Box.caretOne; rw [Box.caret_caretOne]
  | p :: ps => by
      simp only [List.foldl_cons]
      rw [foldl_caret_init f (Box.caret init (f p)) ps,
        foldl_caret_init f (Box.caret (natBox 1) (f p)) ps,
        natBox_one, Box.caretOne_caret, Box.caret_assoc]

private theorem antiBoxProd_cons (p : Nat) (ps : List Nat) :
    antiBoxProd (p :: ps) = Box.caret (antiBoxProd ps) (primeAntiBox p) := by
  unfold antiBoxProd
  simp only [List.foldl_cons]
  rw [foldl_caret_init primeAntiBox (Box.caret (natBox 1) (primeAntiBox p)) ps,
    natBox_one, Box.caretOne_caret, Box.caret_comm]

private theorem geomBoxProd_cons (p : Nat) (ps : List Nat) (K : Nat) :
    geomBoxProd (p :: ps) K = Box.caret (geomBoxProd ps K) (primeGeomTrunc p K) := by
  unfold geomBoxProd
  simp only [List.foldl_cons]
  rw [foldl_caret_init (fun q => primeGeomTrunc q K)
      (Box.caret (natBox 1) (primeGeomTrunc p K)) ps,
    natBox_one, Box.caretOne_caret, Box.caret_comm]

/-- `antiBoxProd ps` is naturally supported whenever every `p ∈ ps` is `≥ 1`. -/
public theorem isNatSupported_antiBoxProd :
    ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) → IsNatSupported (antiBoxProd ps)
  | [], _ => isNatSupported_natBox (Nat.le_refl 1)
  | p :: ps, h => by
      rw [antiBoxProd_cons]
      exact isNatSupported_caret
        (isNatSupported_antiBoxProd ps (fun q hq => h q (List.mem_cons_of_mem p hq)))
        (isNatSupported_primeAntiBox (h p List.mem_cons_self))

/-- `mobiusBoxUpTo P` is naturally supported for every `P`. -/
public theorem isNatSupported_mobiusBoxUpTo (P : Nat) : IsNatSupported (mobiusBoxUpTo P) :=
  isNatSupported_antiBoxProd (primesUpTo P)
    (fun _ hp => Nat.le_trans (by decide : 1 ≤ 2) (mem_primesUpTo.mp hp).2.two_le)

/-- `geomBoxProd ps K` is naturally supported whenever every `p ∈ ps` is `≥ 1`. -/
public theorem isNatSupported_geomBoxProd :
    ∀ (ps : List Nat) (K : Nat), (∀ p ∈ ps, 1 ≤ p) → IsNatSupported (geomBoxProd ps K)
  | [], _, _ => isNatSupported_natBox (Nat.le_refl 1)
  | p :: ps, K, h => by
      rw [geomBoxProd_cons]
      exact isNatSupported_caret
        (isNatSupported_geomBoxProd ps K (fun q hq => h q (List.mem_cons_of_mem p hq)))
        (isNatSupported_primeGeomTrunc (h p List.mem_cons_self) K)

/-- `eulerBoxTrunc P K` is naturally supported for all `P, K`. -/
public theorem isNatSupported_eulerBoxTrunc (P K : Nat) : IsNatSupported (eulerBoxTrunc P K) :=
  isNatSupported_geomBoxProd (primesUpTo P) K
    (fun _ hp => Nat.le_trans (by decide : 1 ≤ 2) (mem_primesUpTo.mp hp).2.two_le)

/-- **Sieve of Eratosthenes (exact recursive box theorem)**:
For any list of distinct primes `ps` and any `1 ≤ n ≤ N`, the coefficient of `[n]` in
`(∏_{p ∈ ps} ([1] - [p])) ∧ (∑_{k=1}^N [k])` is `1` if no prime in `ps` divides `n`, and `0`
otherwise. -/
public theorem coeff_antiBoxProd_caret_zetaTrunc :
    ∀ (ps : List Nat), (∀ p ∈ ps, NumberTheory.Prime p) → ps.Nodup →
      ∀ (N n : Nat), 1 ≤ n → n ≤ N →
        (Box.caret (antiBoxProd ps) (zetaTrunc N)).coeff (Box.ofNat n) =
          if ∀ p ∈ ps, ¬ p ∣ n then 1 else 0
  | [], _, _, N, n, hn1, hnN => by
      change (Box.caret Box.caretOne (zetaTrunc N)).coeff (Box.ofNat n) = _
      rw [Box.caretOne_caret, coeff_zetaTrunc N n, ite_eq_left ⟨hn1, hnN⟩,
        ite_eq_left (fun _ h => by cases h)]
  | p :: ps, hPrimes, hNodup, N, n, hn1, hnN => by
      have hp : NumberTheory.Prime p := hPrimes p List.mem_cons_self
      have hps : ∀ q ∈ ps, NumberTheory.Prime q := fun q hq => hPrimes q (List.mem_cons_of_mem p hq)
      have hNodupParts := List.pairwise_cons.mp hNodup
      have hNotMem : p ∉ ps := fun hm => hNodupParts.1 p hm rfl
      rw [antiBoxProd_cons, Box.caret_comm (antiBoxProd ps), Box.caret_assoc,
        Box.caret_comm (primeAntiBox p)]
      have hSupp : IsNatSupported (Box.caret (antiBoxProd ps) (zetaTrunc N)) :=
        isNatSupported_caret
          (isNatSupported_antiBoxProd ps (fun q hq => Nat.le_trans (by decide) (hps q hq).two_le))
          (isNatSupported_zetaTrunc N)
      rw [coeff_caret_primeAntiBox hSupp (Nat.le_trans (by decide) hp.two_le) n,
        coeff_antiBoxProd_caret_zetaTrunc ps hps hNodupParts.2 N n hn1 hnN]
      by_cases hDvd : p ∣ n
      · rw [ite_eq_left hDvd]
        have hQPos : 1 ≤ n / p := by
          have hMul := Division.div_mul_cancel hDvd
          cases hq : n / p with
          | zero => rw [hq, Nat.zero_mul] at hMul; omega0
          | succ _ => omega0
        have hQLe : n / p ≤ N := Nat.le_trans (Nat.div_le_self n p) hnN
        rw [coeff_antiBoxProd_caret_zetaTrunc ps hps hNodupParts.2 N (n / p) hQPos hQLe]
        have hEquiv : (∀ q ∈ ps, ¬ q ∣ n) ↔ (∀ q ∈ ps, ¬ q ∣ n / p) := by
          constructor
          · intro hAll q hq hDq
            apply hAll q hq
            rcases hDq with ⟨k, hk⟩
            have hMul := Division.div_mul_cancel hDvd
            refine ⟨k * p, ?_⟩
            calc n = (n / p) * p := hMul.symm
              _ = (q * k) * p := by rw [hk]
              _ = q * (k * p) := Nat.mul_assoc q k p
          · intro hAll q hq hDn
            apply hAll q hq
            have hqPrime := hps q hq
            have hNe : q ≠ p := fun hEq => hNotMem (hEq ▸ hq)
            have hNotDvdP : ¬ q ∣ p := Prime.not_dvd_of_ne hqPrime hp hNe
            have hMul := Division.div_mul_cancel hDvd
            have hDvdProd : q ∣ p * (n / p) := by rw [Nat.mul_comm, hMul]; exact hDn
            exact Prime.Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hqPrime hNotDvdP hDvdProd
        have hFail : ¬ (∀ q ∈ p :: ps, ¬ q ∣ n) := fun hAll => hAll p List.mem_cons_self hDvd
        rw [ite_eq_right hFail]
        by_cases hRough : ∀ q ∈ ps, ¬ q ∣ n
        · rw [ite_eq_left hRough, ite_eq_left (hEquiv.mp hRough)]; omega0
        · rw [ite_eq_right hRough, ite_eq_right (fun h => hRough (hEquiv.mpr h))]; omega0
      · rw [ite_eq_right hDvd]
        by_cases hRough : ∀ q ∈ ps, ¬ q ∣ n
        · have hAll : ∀ q ∈ p :: ps, ¬ q ∣ n := by
            intro q hq
            rcases Data.List.Membership.mem_cons.mp hq with rfl | hqs
            · exact hDvd
            · exact hRough q hqs
          rw [ite_eq_left hRough, ite_eq_left hAll]; omega0
        · have hNotAll : ¬ (∀ q ∈ p :: ps, ¬ q ∣ n) := fun hAll =>
            hRough (fun q hq => hAll q (List.mem_cons_of_mem p hq))
          rw [ite_eq_right hRough, ite_eq_right hNotAll]; omega0

private theorem nodup_filter_aux {α : Type*} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
      cases hp : p x with
      | true =>
          rw [Data.List.Filter.filter_cons_of_pos hp]
          apply List.pairwise_cons.mpr
          refine ⟨?_, nodup_filter_aux p hxs⟩
          intro y hy
          exact hx y (Data.List.Filter.mem_filter.mp hy).1
      | false =>
          rw [Data.List.Filter.filter_cons_of_neg (by rw [hp]; intro hc; cases hc)]
          exact nodup_filter_aux p hxs

private theorem primesUpTo_nodup (P : Nat) : (primesUpTo P).Nodup :=
  nodup_filter_aux isPrimeBool (Data.List.Range.Nodup.range_nodup (P + 1))

private theorem all_not_dvd_iff (n : Nat) :
    ∀ ps : List Nat, ps.all (fun p => decide (¬ p ∣ n)) = true ↔ ∀ p ∈ ps, ¬ p ∣ n
  | [] => ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | p :: ps => by
      change (decide (¬ p ∣ n) && ps.all (fun q => decide (¬ q ∣ n))) = true ↔ _
      constructor
      · intro h q hq
        rcases bool_and_true.mp h with ⟨hp, hps⟩
        rcases Data.List.Membership.mem_cons.mp hq with rfl | hmem
        · exact of_decide_eq_true hp
        · exact (all_not_dvd_iff n ps).mp hps q hmem
      · intro h
        have hp : decide (¬ p ∣ n) = true := decide_eq_true (h p List.mem_cons_self)
        have hps : ps.all (fun q => decide (¬ q ∣ n)) = true :=
          (all_not_dvd_iff n ps).mpr (fun q hq => h q (List.mem_cons_of_mem p hq))
        rw [hp, hps]; rfl

/-- Executable prime-sieve test equivalence: `(primesUpTo P).all (fun p => decide (¬ p ∣ n)) = true`
iff no prime `p ≤ P` divides `n`. -/
public theorem all_primesUpTo_not_dvd_iff {P n : Nat} :
    (primesUpTo P).all (fun p => decide (¬ p ∣ n)) = true ↔
      ∀ p, p ≤ P → NumberTheory.Prime p → ¬ p ∣ n := by
  constructor
  · intro h p hp hP
    exact (all_not_dvd_iff n (primesUpTo P)).mp h p (mem_primesUpTo.mpr ⟨hp, hP⟩)
  · intro h
    exact (all_not_dvd_iff n (primesUpTo P)).mpr (fun p hp =>
      let ⟨hle, hP⟩ := mem_primesUpTo.mp hp
      h p hle hP)

/-- **Sieve of Eratosthenes for `mobiusBoxUpTo P ∧ zetaTrunc N`**:
for `1 ≤ n ≤ N`, the coefficient at `[n]` is `1` iff no prime `p ≤ P` divides `n`, else `0`. -/
public theorem coeff_mobiusBox_caret_zetaTrunc {P N n : Nat} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (Box.caret (mobiusBoxUpTo P) (zetaTrunc N)).coeff (Box.ofNat n) =
      if (primesUpTo P).all (fun p => decide (¬ p ∣ n)) then 1 else 0 := by
  unfold mobiusBoxUpTo
  rw [coeff_antiBoxProd_caret_zetaTrunc (primesUpTo P)
    (fun _ hp => (mem_primesUpTo.mp hp).2) (primesUpTo_nodup P) N n hn1 hnN]
  cases hAll : (primesUpTo P).all (fun p => decide (¬ p ∣ n)) with
  | true =>
      rw [ite_eq_left ((all_not_dvd_iff n (primesUpTo P)).mp hAll), ite_eq_left rfl]
  | false =>
      have hNot : ¬ (∀ p ∈ primesUpTo P, ¬ p ∣ n) := fun h => by
        have ht := (all_not_dvd_iff n (primesUpTo P)).mpr h
        rw [hAll] at ht; cases ht
      rw [ite_eq_right hNot, ite_eq_right (by intro hc; cases hc)]

private theorem primesUpTo_succ (P : Nat) :
    primesUpTo (P + 1) =
      if isPrimeBool (P + 1) then primesUpTo P ++ [P + 1] else primesUpTo P := by
  unfold primesUpTo
  rw [Data.List.Range.Basic.range_succ, Data.List.Filter.filter_append]
  cases hP : isPrimeBool (P + 1) with
  | true =>
      rw [ite_eq_left rfl, Data.List.Filter.filter_cons_of_pos hP]; rfl
  | false =>
      rw [ite_eq_right (by intro hc; cases hc),
        Data.List.Filter.filter_cons_of_neg (by rw [hP]; intro hc; cases hc)]
      change (List.range (P + 1)).filter isPrimeBool ++ [] = _
      rw [List.append_nil]

private theorem antiBoxProd_append (ps qs : List Nat) :
    antiBoxProd (ps ++ qs) = Box.caret (antiBoxProd ps) (antiBoxProd qs) := by
  unfold antiBoxProd
  rw [Data.List.Fold.foldl_append, foldl_caret_init]

/-- Adding a prime `p > n` does not change `(mobiusBoxUpTo P).coeff [n]`. -/
public theorem mobiusBoxUpTo_coeff_stable {n P : Nat} (hn : 1 ≤ n) (hLe : n ≤ P) :
    (mobiusBoxUpTo P).coeff (Box.ofNat n) = mobius n := by
  induction P with
  | zero => omega0
  | succ k ih =>
      cases Nat.lt_or_eq_of_le hLe with
      | inr hEq => subst hEq; rfl
      | inl hLt =>
          have hnk : n ≤ k := by omega0
          unfold mobiusBoxUpTo
          rw [primesUpTo_succ k]
          cases hP : isPrimeBool (k + 1) with
          | false =>
              rw [ite_eq_right (by intro hc; cases hc)]
              exact ih hnk
          | true =>
              rw [ite_eq_left rfl, antiBoxProd_append, antiBoxProd_cons]
              change (Box.caret (mobiusBoxUpTo k)
                (Box.caret Box.caretOne (primeAntiBox (k + 1)))).coeff (Box.ofNat n) = mobius n
              rw [Box.caretOne_caret, coeff_caret_primeAntiBox (isNatSupported_mobiusBoxUpTo k)
                (by omega0) n]
              have hNotDvd : ¬ (k + 1 ∣ n) := fun hDvd => by
                have hLeN := Divisibility.le_of_dvd (by omega0) hDvd; omega0
              rw [ite_eq_right hNotDvd]
              have := ih hnk
              omega0

/-- `mobius 0 = 0`. -/
@[simp] public theorem mobius_zero : mobius 0 = 0 := by
  unfold mobius
  by_cases h0 : (mobiusBoxUpTo 0).coeff (Box.ofNat 0) = 0
  · exact h0
  · rcases isNatSupported_mobiusBoxUpTo 0 (Box.ofNat 0) h0 with ⟨m, hm, hEq⟩
    have := Box.ofNat_inj hEq; omega0

/-- `mobius 1 = 1`. -/
@[simp] public theorem mobius_one : mobius 1 = 1 := by decide +kernel

/-- **Exact Möbius inversion (`μ * 1 = δ₁`)** for all `n : Nat`, falling directly out of the
recursive box product `mobiusBoxUpTo n ∧ zetaTrunc n`. -/
public theorem mobius_conv_one (n : Nat) :
    dirichletConv mobius (zetaFn (R := Int)) n = deltaOne n := by
  cases n with
  | zero => rfl
  | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      have hBox := coeff_caret_eq_dirichletConv (isNatSupported_mobiusBoxUpTo (m + 1))
        (isNatSupported_zetaTrunc (m + 1)) hn
      have hSieve := coeff_mobiusBox_caret_zetaTrunc (P := m + 1) (N := m + 1) hn (Nat.le_refl _)
      rw [hSieve] at hBox
      have hConvEq :
          dirichletConv (fun d => (mobiusBoxUpTo (m + 1)).coeff (Box.ofNat d))
            (fun d => (zetaTrunc (m + 1)).coeff (Box.ofNat d)) (m + 1) =
          dirichletConv mobius (zetaFn (R := Int)) (m + 1) := by
        apply dirichletConv_congr
        · intro d hd1 hdn; exact mobiusBoxUpTo_coeff_stable hd1 hdn
        · intro d hd1 hdn
          rw [coeff_zetaTrunc (m + 1) d, ite_eq_left ⟨hd1, hdn⟩]
          unfold zetaFn; rw [ite_eq_right (by omega0)]
      rw [hConvEq] at hBox
      rw [← hBox]
      unfold deltaOne
      cases Nat.lt_or_eq_of_le hn with
      | inr h1 =>
          have hAllT : (primesUpTo (m + 1)).all (fun p => decide (¬ p ∣ m + 1)) = true :=
            all_primesUpTo_not_dvd_iff.mpr (fun p _ hP => by rw [← h1]; exact hP.not_dvd_one)
          rw [← h1, ite_eq_left rfl]
          rw [h1, ite_eq_left hAllT]
      | inl hGt =>
          have hNe : m + 1 ≠ 1 := Nat.ne_of_gt hGt
          rw [ite_eq_right hNe]
          have hFac := Prime.Factor.compute (m + 1) hGt
          have hNotAll : ¬ ((primesUpTo (m + 1)).all (fun p => decide (¬ p ∣ m + 1)) = true) :=
            fun hT =>
              all_primesUpTo_not_dvd_iff.mp hT hFac.factor
                (Divisibility.le_of_dvd (Nat.succ_pos m) hFac.factorDivides)
                hFac.factorPrime hFac.factorDivides
          rw [ite_eq_right hNotAll]

private theorem two_pow_le_pow {p : Nat} (hp : 2 ≤ p) : ∀ k : Nat, 2 ^ k ≤ p ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (two_pow_le_pow hp k) hp

/-- **Box-arithmetic Euler cancellation**:
`(∏_{p ≤ P} ([1] - [p])) ∧ (∏_{p ≤ P} (∑_{j=0}^K [p^j]))` agrees with `[1]` on every
`n < 2 ^ (K + 1)` (exponentially sharp in `K`, including `n = 0`). -/
public theorem coeff_mobiusBox_caret_eulerBoxTrunc {P K n : Nat} (hnK : n < 2 ^ (K + 1)) :
    (Box.caret (mobiusBoxUpTo P) (eulerBoxTrunc P K)).coeff (Box.ofNat n) =
      if n = 1 then 1 else 0 := by
  cases n with
  | zero =>
      rw [ite_eq_right (by decide : 0 ≠ 1)]
      have hSupp := isNatSupported_caret (isNatSupported_mobiusBoxUpTo P) (isNatSupported_eulerBoxTrunc P K)
      by_cases h0 : (Box.caret (mobiusBoxUpTo P) (eulerBoxTrunc P K)).coeff (Box.ofNat 0) = 0
      · exact h0
      · rcases hSupp (Box.ofNat 0) h0 with ⟨m, hm1, hEq⟩
        have := Box.ofNat_inj hEq; omega0
  | succ m =>
      have hGo : ∀ ps : List Nat, (∀ p ∈ ps, 2 ≤ p) →
          (Box.caret (antiBoxProd ps) (geomBoxProd ps K)).coeff (Box.ofNat (m + 1)) =
            if m + 1 = 1 then 1 else 0 := by
        intro ps
        induction ps with
        | nil =>
            intro _
            change (Box.caret Box.caretOne Box.caretOne).coeff (Box.ofNat (m + 1)) = _
            rw [Box.caretOne_caret]
            exact coeff_natBox 1 (m + 1)
        | cons p ps ih =>
            intro h2
            have hp2 : 2 ≤ p := h2 p List.mem_cons_self
            have hps2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => h2 q (List.mem_cons_of_mem p hq)
            rw [antiBoxProd_cons, geomBoxProd_cons]
            have hRearr :
                Box.caret (Box.caret (antiBoxProd ps) (primeAntiBox p))
                  (Box.caret (geomBoxProd ps K) (primeGeomTrunc p K)) =
                Box.caret (Box.caret (antiBoxProd ps) (geomBoxProd ps K))
                  (Box.caret (primeAntiBox p) (primeGeomTrunc p K)) := by
              rw [Box.caret_assoc, ← Box.caret_assoc (primeAntiBox p),
                Box.caret_comm (primeAntiBox p) (geomBoxProd ps K),
                Box.caret_assoc (geomBoxProd ps K), ← Box.caret_assoc]
            rw [hRearr, primeAntiBox_caret_geom p K]
            have hSupp : IsNatSupported (Box.caret (antiBoxProd ps) (geomBoxProd ps K)) :=
              isNatSupported_caret
                (isNatSupported_antiBoxProd ps (fun q hq => Nat.le_trans (by decide) (hps2 q hq)))
                (isNatSupported_geomBoxProd ps K (fun q hq => Nat.le_trans (by decide) (hps2 q hq)))
            have hPowPos : 1 ≤ p ^ (K + 1) :=
              Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2)
            have hPowGe : 2 ^ (K + 1) ≤ p ^ (K + 1) := two_pow_le_pow hp2 (K + 1)
            rw [caret_sub_right, natBox_one, Box.caret_caretOne, Box.coeff_sub,
              coeff_caret_natBox hSupp hPowPos (m + 1)]
            have hNotDvd : ¬ (p ^ (K + 1) ∣ m + 1) := fun hDvd =>
              Nat.not_lt_of_le (Nat.le_trans hPowGe (Divisibility.le_of_dvd (Nat.succ_pos m) hDvd)) hnK
            rw [ite_eq_right hNotDvd, ih hps2, Arithmetic.sub_zero]
      exact hGo (primesUpTo P) (fun _ hp => (mem_primesUpTo.mp hp).2.two_le)

/-! ### Universal finite Euler product homomorphism (`evalNatBox`) -/

/-- Extract the level-1 natural from a box (`ofNat n ↦ n`, `0` otherwise). -/
@[expose] public def boxToNat (b : Box) : Nat :=
  match b.coeff 0 with
  | .ofNat n => n
  | .negSucc _ => 0

/-- `boxToNat (Box.ofNat n) = n`. -/
@[simp] public theorem boxToNat_ofNat (n : Nat) : boxToNat (Box.ofNat n) = n := by
  unfold boxToNat Box.ofNat Box.ofInt
  rw [Box.coeff_singleton, ite_eq_left rfl]

/-- Evaluate a naturally supported recursive `Box` into any commutative ring `R` along
`φ : Nat → R`: `evalNatBox φ (∑ c_n [n]) = ∑ c_n · φ(n)`. -/
@[expose] public def evalNatBox {R : Type*} [CommRing R] (φ : Nat → R) (A : Box) : R :=
  Box.evalBox (fun b => φ (boxToNat b)) A

/-- `evalNatBox φ 0 = 0`. -/
@[simp] public theorem evalNatBox_zero {R : Type*} [CommRing R] (φ : Nat → R) :
    evalNatBox φ 0 = 0 := rfl

/-- `evalNatBox φ (natBox n) = φ n`. -/
@[simp] public theorem evalNatBox_natBox {R : Type*} [CommRing R] (φ : Nat → R) (n : Nat) :
    evalNatBox φ (natBox n) = φ n := by
  unfold evalNatBox natBox
  rw [Box.evalBox_wrap, boxToNat_ofNat]

/-- `evalNatBox φ` preserves box addition. -/
public theorem evalNatBox_add {R : Type*} [CommRing R] (φ : Nat → R) (A B : Box) :
    evalNatBox φ (A + B) = evalNatBox φ A + evalNatBox φ B :=
  Box.evalBox_add _ A B

/-- `evalNatBox φ` preserves box subtraction. -/
public theorem evalNatBox_sub {R : Type*} [CommRing R] (φ : Nat → R) (A B : Box) :
    evalNatBox φ (A - B) = evalNatBox φ A - evalNatBox φ B :=
  Box.evalBox_sub _ A B

/-- `evalNatBox φ (primeAntiBox p) = φ 1 - φ p`. -/
public theorem evalNatBox_primeAntiBox {R : Type*} [CommRing R] (φ : Nat → R) (p : Nat) :
    evalNatBox φ (primeAntiBox p) = φ 1 - φ p := by
  unfold primeAntiBox
  rw [evalNatBox_sub, evalNatBox_natBox, evalNatBox_natBox]

/-- `evalNatBox φ (zetaTrunc N) = ∑_{n=1}^N φ(n)`. -/
public theorem evalNatBox_zetaTrunc {R : Type*} [CommRing R] (φ : Nat → R) :
    ∀ N : Nat, evalNatBox φ (zetaTrunc N) = Prefix.prefixSum N (fun j => φ (j + 1))
  | 0 => rfl
  | n + 1 => by
      unfold zetaTrunc
      rw [evalNatBox_add, evalNatBox_zetaTrunc φ n, evalNatBox_natBox, Prefix.prefixSum_succ_last]

/-- `evalNatBox φ` is a multiplicative homomorphism for `Box.caret` on naturally supported boxes
whenever `φ` is completely multiplicative (`∀ m n, φ (m * n) = φ m * φ n`). -/
public theorem evalNatBox_caret {R : Type*} [CommRing R] (φ : Nat → R)
    (hMul : ∀ m n, φ (m * n) = φ m * φ n) {A B : Box}
    (hA : IsNatSupported A) (hB : IsNatSupported B) :
    evalNatBox φ (Box.caret A B) = evalNatBox φ A * evalNatBox φ B := by
  have hEntries : ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      IsNatSupported ⟨.mk xs, hxs⟩ →
      evalNatBox φ (Box.caret ⟨.mk xs, hxs⟩ B) =
        evalNatBox φ ⟨.mk xs, hxs⟩ * evalNatBox φ B := by
    intro xs
    exact xs.rec (motive_1 := fun _ => True)
      (motive_2 := fun ys => ∀ (hys : isCanonEntries ys = true),
        IsNatSupported ⟨.mk ys, hys⟩ →
        evalNatBox φ (Box.caret ⟨.mk ys, hys⟩ B) =
          evalNatBox φ ⟨.mk ys, hys⟩ * evalNatBox φ B)
      (fun _ _ => trivial)
      (fun _ _ => by
        change evalNatBox φ (Box.caret 0 B) = evalNatBox φ 0 * evalNatBox φ B
        rw [Box.zero_caret, evalNatBox_zero, MulZeroClass.zero_mul])
      (fun a ca t _ ih hys hSupp => by
        have hys' := hys
        unfold isCanonEntries at hys'
        rcases bool_and_true.mp hys' with ⟨hy1, hyt⟩
        rcases bool_and_true.mp hy1 with ⟨hya, hyc⟩
        have hDecomp : (⟨.mk (.cons a ca t), hys⟩ : Box) =
            Box.singleton ⟨a, hya⟩ ca + ⟨.mk t, isCanonEntries_of_above hyt⟩ := by
          have hId := Box.sumBox_singleton_id ⟨.mk (.cons a ca t), hys⟩
          change Box.singleton ⟨a, hya⟩ ca +
            Box.sumBox Box.add Box.zero Box.singleton ⟨.mk t, isCanonEntries_of_above hyt⟩ =
            ⟨.mk (.cons a ca t), hys⟩ at hId
          rw [Box.sumBox_singleton_id] at hId
          exact hId.symm
        have hCNZ : ca ≠ 0 := by
          cases hC : ca with
          | ofNat k =>
              cases k with
              | zero => rw [hC] at hyc; cases hyc
              | succ _ => intro hc; cases hc
          | negSucc _ => intro hc; cases hc
        have hHeadCoeff : (⟨.mk (.cons a ca t), hys⟩ : Box).coeff ⟨a, hya⟩ = ca := by
          change coeffEntries a (.cons a ca t) = ca
          unfold coeffEntries
          have hRefl : cmpBox a a = .eq := by
            have := Box.beq_eq_true.mpr (rfl : (⟨a, hya⟩ : Box) = ⟨a, hya⟩)
            unfold Box.beq at this
            cases hcmp : cmpBox a a with
            | eq => rfl
            | lt => rw [hcmp] at this; cases this
            | gt => rw [hcmp] at this; cases this
          rw [hRefl]
        rcases hSupp ⟨a, hya⟩ (by rw [hHeadCoeff]; exact hCNZ) with ⟨m, _, ham⟩
        have hTsupp : IsNatSupported ⟨.mk t, isCanonEntries_of_above hyt⟩ := by
          intro x hx
          have hNe : x ≠ ⟨a, hya⟩ := by
            intro hEq; subst hEq
            have hAt := congrArg (fun Z : Box => Z.coeff ⟨a, hya⟩) hDecomp
            rw [Box.coeff_add, Box.coeff_singleton, ite_eq_left rfl, hHeadCoeff] at hAt
            exact hx (by omega0)
          have hAt := congrArg (fun Z : Box => Z.coeff x) hDecomp
          rw [Box.coeff_add, Box.coeff_singleton, ite_eq_right hNe] at hAt
          exact hSupp x (by rw [hAt]; omega0)
        rw [hDecomp, Box.add_caret, evalNatBox_add, evalNatBox_add, _root_.add_mul,
          ih (isCanonEntries_of_above hyt) hTsupp, ham]
        have hSingleB : ∀ (zs : RawEntries) (hzs : isCanonEntries zs = true),
            IsNatSupported ⟨.mk zs, hzs⟩ →
            evalNatBox φ (Box.caret (Box.singleton (Box.ofNat m) ca) ⟨.mk zs, hzs⟩) =
              evalNatBox φ (Box.singleton (Box.ofNat m) ca) * evalNatBox φ ⟨.mk zs, hzs⟩ := by
          intro zs
          exact zs.rec (motive_1 := fun _ => True)
            (motive_2 := fun ws => ∀ (hws : isCanonEntries ws = true),
              IsNatSupported ⟨.mk ws, hws⟩ →
              evalNatBox φ (Box.caret (Box.singleton (Box.ofNat m) ca) ⟨.mk ws, hws⟩) =
                evalNatBox φ (Box.singleton (Box.ofNat m) ca) * evalNatBox φ ⟨.mk ws, hws⟩)
            (fun _ _ => trivial)
            (fun _ _ => by
              change evalNatBox φ (Box.caret _ 0) = _ * evalNatBox φ 0
              rw [Box.caret_zero, evalNatBox_zero, MulZeroClass.mul_zero])
            (fun b cb tb _ ihB hws hSuppB => by
              have hws' := hws
              unfold isCanonEntries at hws'
              rcases bool_and_true.mp hws' with ⟨hw1, hwt⟩
              rcases bool_and_true.mp hw1 with ⟨hwb, hwc⟩
              have hDecompB : (⟨.mk (.cons b cb tb), hws⟩ : Box) =
                  Box.singleton ⟨b, hwb⟩ cb + ⟨.mk tb, isCanonEntries_of_above hwt⟩ := by
                have hId := Box.sumBox_singleton_id ⟨.mk (.cons b cb tb), hws⟩
                change Box.singleton ⟨b, hwb⟩ cb +
                  Box.sumBox Box.add Box.zero Box.singleton ⟨.mk tb, isCanonEntries_of_above hwt⟩ =
                  ⟨.mk (.cons b cb tb), hws⟩ at hId
                rw [Box.sumBox_singleton_id] at hId
                exact hId.symm
              have hCBNZ : cb ≠ 0 := by
                cases hC : cb with
                | ofNat k =>
                    cases k with
                    | zero => rw [hC] at hwc; cases hwc
                    | succ _ => intro hc; cases hc
                | negSucc _ => intro hc; cases hc
              have hHeadB : (⟨.mk (.cons b cb tb), hws⟩ : Box).coeff ⟨b, hwb⟩ = cb := by
                change coeffEntries b (.cons b cb tb) = cb
                unfold coeffEntries
                have hRefl : cmpBox b b = .eq := by
                  have := Box.beq_eq_true.mpr (rfl : (⟨b, hwb⟩ : Box) = ⟨b, hwb⟩)
                  unfold Box.beq at this
                  cases hcmp : cmpBox b b with
                  | eq => rfl
                  | lt => rw [hcmp] at this; cases this
                  | gt => rw [hcmp] at this; cases this
                rw [hRefl]
              rcases hSuppB ⟨b, hwb⟩ (by rw [hHeadB]; exact hCBNZ) with ⟨k, _, hbk⟩
              have hTBsupp : IsNatSupported ⟨.mk tb, isCanonEntries_of_above hwt⟩ := by
                intro x hx
                have hNe : x ≠ ⟨b, hwb⟩ := by
                  intro hEq; subst hEq
                  have hAt := congrArg (fun Z : Box => Z.coeff ⟨b, hwb⟩) hDecompB
                  rw [Box.coeff_add, Box.coeff_singleton, ite_eq_left rfl, hHeadB] at hAt
                  exact hx (by omega0)
                have hAt := congrArg (fun Z : Box => Z.coeff x) hDecompB
                rw [Box.coeff_add, Box.coeff_singleton, ite_eq_right hNe] at hAt
                exact hSuppB x (by rw [hAt]; omega0)
              rw [hDecompB, Box.caret_add, evalNatBox_add, evalNatBox_add, _root_.mul_add,
                ihB (isCanonEntries_of_above hwt) hTBsupp, hbk, Box.caret_singleton,
                ← Box.ofNat_mul]
              unfold evalNatBox
              rw [Box.evalBox_singleton, Box.evalBox_singleton, Box.evalBox_singleton,
                boxToNat_ofNat, boxToNat_ofNat, boxToNat_ofNat,
                Ring.IntCast.intCast_mul, hMul m k]
              ring1)
        have hBres : evalNatBox φ (Box.caret (Box.singleton (Box.ofNat m) ca) B) =
            evalNatBox φ (Box.singleton (Box.ofNat m) ca) * evalNatBox φ B := by
          cases B with
          | mk rB hBcanon =>
              cases rB with
              | mk zs => exact hSingleB zs hBcanon hB
        rw [hBres])
  cases A with
  | mk rA hAcanon =>
      cases rA with
      | mk xs => exact hEntries xs hAcanon hA

/-- **Exact finite Euler product identity** over any commutative ring `R` and any completely
multiplicative `φ : Nat → R` (`φ 1 = 1`, `φ (m * n) = φ m * φ n`):
`(∏_{p ≤ P} (1 - φ p)) * (∑_{n=1}^N φ n) = evalNatBox φ (mobiusBoxUpTo P ∧ zetaTrunc N)`. -/
public theorem finite_euler_product_eval {R : Type*} [CommRing R] (φ : Nat → R)
    (hOne : φ 1 = 1) (hMul : ∀ m n, φ (m * n) = φ m * φ n) (P N : Nat) :
    ((primesUpTo P).foldl (fun acc p => acc * (1 - φ p)) (1 : R)) *
        Prefix.prefixSum N (fun j => φ (j + 1)) =
      evalNatBox φ (Box.caret (mobiusBoxUpTo P) (zetaTrunc N)) := by
  rw [evalNatBox_caret φ hMul (isNatSupported_mobiusBoxUpTo P) (isNatSupported_zetaTrunc N),
    evalNatBox_zetaTrunc]
  have hProd : ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) →
      ps.foldl (fun acc p => acc * (1 - φ p)) (1 : R) = evalNatBox φ (antiBoxProd ps) := by
    intro ps
    induction ps with
    | nil =>
        intro _
        change (1 : R) = evalNatBox φ (natBox 1)
        rw [evalNatBox_natBox, hOne]
    | cons p ps ih =>
        intro h1
        have hps1 : ∀ q ∈ ps, 1 ≤ q := fun q hq => h1 q (List.mem_cons_of_mem p hq)
        have hFoldInit : ∀ (init : R) (qs : List Nat),
            qs.foldl (fun acc q => acc * (1 - φ q)) init =
              init * qs.foldl (fun acc q => acc * (1 - φ q)) (1 : R) := by
          intro init qs
          induction qs generalizing init with
          | nil => rw [List.foldl_nil, List.foldl_nil, _root_.mul_one]
          | cons q qs ihQ =>
              simp only [List.foldl_cons]
              rw [ihQ (init * (1 - φ q)), ihQ (1 * (1 - φ q)), _root_.one_mul, _root_.mul_assoc]
        simp only [List.foldl_cons]
        rw [hFoldInit (1 * (1 - φ p)) ps, _root_.one_mul, ih hps1, antiBoxProd_cons,
          evalNatBox_caret φ hMul (isNatSupported_antiBoxProd ps hps1)
            (isNatSupported_primeAntiBox (h1 p List.mem_cons_self)),
          evalNatBox_primeAntiBox, hOne, _root_.mul_comm]
  rw [hProd (primesUpTo P)
    (fun _ hp => Nat.le_trans (by decide : 1 ≤ 2) (mem_primesUpTo.mp hp).2.two_le)]
  rfl

/-! ### Level-3 prime-factorization boxes (Dirichlet multiplication as level-3 `Box.mul`) -/

/-- Prime-factorization multiset box `primeFactorBoxAux fuel n`: maps `n ≥ 1` to the level-2
box `∑ e_p · [p]` of its prime factors (structural recursion on `fuel`). -/
@[expose] public def primeFactorBoxAux : Nat → Nat → Box
  | 0, _ => 0
  | fuel + 1, n =>
      if h : 2 ≤ n then
        natBox (Prime.Factor.compute n h).factor +
          primeFactorBoxAux fuel (n / (Prime.Factor.compute n h).factor)
      else 0

/-- Level-2 prime-factorization multiset box of `n` (`1 ↦ 0`, `12 ↦ 2·[2] + [3]`). -/
@[expose] public def primeFactorBox (n : Nat) : Box :=
  primeFactorBoxAux n n

/-- Level-3 wrapped prime-factorization box `[[prime factors of n]]`. -/
@[expose] public def pfWrap (n : Nat) : Box :=
  Box.wrap (primeFactorBox n)

private theorem primeFactorBoxAux_eq_of_enough_fuel :
    ∀ (n fuel1 fuel2 : Nat), n ≤ fuel1 → n ≤ fuel2 →
      primeFactorBoxAux fuel1 n = primeFactorBoxAux fuel2 n
  | n, fuel1, fuel2, h1, h2 => by
      cases n with
      | zero =>
          cases fuel1 <;> cases fuel2
          · rfl
          · unfold primeFactorBoxAux; rw [dite_eq_right (by omega0)]
          · unfold primeFactorBoxAux; rw [dite_eq_right (by omega0)]
          · unfold primeFactorBoxAux; rw [dite_eq_right (by omega0), dite_eq_right (by omega0)]
      | succ k =>
          cases fuel1 with
          | zero => omega0
          | succ f1 =>
              cases fuel2 with
              | zero => omega0
              | succ f2 =>
                  unfold primeFactorBoxAux
                  by_cases h2le : 2 ≤ k + 1
                  · rw [dite_eq_left h2le, dite_eq_left h2le]
                    have hP2 : 2 ≤ (Prime.Factor.compute (k + 1) h2le).factor :=
                      (Prime.Factor.compute (k + 1) h2le).factorPrime.two_le
                    have hQLt : (k + 1) / (Prime.Factor.compute (k + 1) h2le).factor < k + 1 :=
                      Nat.div_lt_self (by omega0) hP2
                    rw [primeFactorBoxAux_eq_of_enough_fuel
                      ((k + 1) / (Prime.Factor.compute (k + 1) h2le).factor) f1 f2
                      (by omega0) (by omega0)]
                  · rw [dite_eq_right h2le, dite_eq_right h2le]

private theorem primeFactorBox_prime_mul_aux :
    ∀ N : Nat, ∀ p m : Nat, NumberTheory.Prime p → p * m ≤ N → 1 ≤ m →
      primeFactorBox (p * m) = natBox p + primeFactorBox m
  | 0, p, m, hp, hLe, hm => by
      have := hp.two_le; have : 1 ≤ p * m := Nat.mul_pos (by omega0) hm; omega0
  | N + 1, p, m, hp, hLe, hm => by
      have hp2 : 2 ≤ p := hp.two_le
      have hpm2 : 2 ≤ p * m := by
        have : 2 * 1 ≤ p * m := Nat.mul_le_mul hp2 hm
        omega0
      change primeFactorBoxAux (p * m) (p * m) = natBox p + primeFactorBox m
      cases hpm : p * m with
      | zero => omega0
      | succ k =>
          have hk2 : 2 ≤ k + 1 := by omega0
          unfold primeFactorBoxAux
          rw [dite_eq_left hk2]
          set out := Prime.Factor.compute (k + 1) hk2
          set q : Nat := out.factor
          have hqPrime : NumberTheory.Prime q := out.factorPrime
          have hqDvd : q ∣ p * m := hpm ▸ out.factorDivides
          by_cases hEq : q = p
          · have hDiv : (k + 1) / q = m := by
              rw [hEq, ← hpm, Division.mul_div_cancel_left m (by omega0)]
            have hMLeK : m ≤ k := by
              have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
              omega0
            rw [hDiv, hEq, primeFactorBoxAux_eq_of_enough_fuel m k m hMLeK (Nat.le_refl m)]
            rfl
          · have hNotDvdP : ¬ q ∣ p := Prime.not_dvd_of_ne hqPrime hp hEq
            have hqDvdM : q ∣ m :=
              Prime.Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hqPrime hNotDvdP hqDvd
            have hMDiv : m = (m / q) * q := (Division.div_mul_cancel hqDvdM).symm
            have hQPos : 1 ≤ m / q := by
              cases h : m / q with
              | zero => rw [h, Nat.zero_mul] at hMDiv; omega0
              | succ _ => omega0
            have hDiv : (k + 1) / q = p * (m / q) := by
              have hEq1 : k + 1 = q * (p * (m / q)) := by
                calc k + 1 = p * m := hpm.symm
                  _ = p * ((m / q) * q) := by rw [← hMDiv]
                  _ = q * (p * (m / q)) := by ring1
              rw [hEq1, Division.mul_div_cancel_left _ (by have := hqPrime.two_le; omega0)]
            have hSubLeK : p * (m / q) ≤ k := by
              have hLt1 : (k + 1) / q < k + 1 := Nat.div_lt_self (by omega0) hqPrime.two_le
              rw [hDiv] at hLt1
              omega0
            have hSubLt : p * (m / q) ≤ N := by omega0
            rw [hDiv,
              primeFactorBoxAux_eq_of_enough_fuel (p * (m / q)) k (p * (m / q))
                hSubLeK (Nat.le_refl _)]
            change natBox q + primeFactorBox (p * (m / q)) = natBox p + primeFactorBox m
            rw [primeFactorBox_prime_mul_aux N p (m / q) hp hSubLt hQPos]
            have hEqM : q * (m / q) = m := by rw [Nat.mul_comm]; exact hMDiv.symm
            have hMLt : q * (m / q) ≤ N := by
              have hMLtPM : m < p * m := by
                have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
                omega0
              omega0
            have hMFactor := primeFactorBox_prime_mul_aux N q (m / q) hqPrime hMLt hQPos
            rw [hEqM] at hMFactor
            rw [hMFactor, ← Box.add_assoc, Box.add_comm (natBox q) (natBox p),
              Box.add_assoc]

private theorem primeFactorBox_prime_mul {p m : Nat}
    (hp : NumberTheory.Prime p) (hm : 1 ≤ m) :
    primeFactorBox (p * m) = natBox p + primeFactorBox m :=
  primeFactorBox_prime_mul_aux (p * m) p m hp (Nat.le_refl _) hm

/-- `primeFactorBox 1 = 0`. -/
@[simp] public theorem primeFactorBox_one : primeFactorBox 1 = 0 := by
  unfold primeFactorBox primeFactorBoxAux
  rw [dite_eq_right (by omega0)]

/-- `primeFactorBox` is completely additive: `primeFactorBox (m * n) = primeFactorBox m + primeFactorBox n`. -/
public theorem primeFactorBox_mul {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    primeFactorBox (m * n) = primeFactorBox m + primeFactorBox n := by
  have go : ∀ N : Nat, ∀ m : Nat, m ≤ N → 1 ≤ m →
      primeFactorBox (m * n) = primeFactorBox m + primeFactorBox n := by
    intro N
    induction N with
    | zero => intro m hLe hm; omega0
    | succ N ih =>
        intro m hLe hm
        by_cases hm2 : 2 ≤ m
        · set out := Prime.Factor.compute m hm2
          have hDiv := (Division.div_mul_cancel out.factorDivides).symm
          have hQPos : 1 ≤ m / out.factor := by
            cases hq : m / out.factor with
            | zero => rw [hq, Nat.zero_mul] at hDiv; omega0
            | succ _ => omega0
          have hQLt : m / out.factor < m := Nat.div_lt_self (by omega0) out.factorPrime.two_le
          have hQLe : m / out.factor ≤ N := by omega0
          have hM : m = out.factor * (m / out.factor) := by rw [Nat.mul_comm]; exact hDiv
          rw [hM, Nat.mul_assoc,
            primeFactorBox_prime_mul out.factorPrime (Nat.mul_pos hQPos hn),
            primeFactorBox_prime_mul out.factorPrime hQPos,
            ih (m / out.factor) hQLe hQPos, Box.add_assoc]
        · have hm1 : m = 1 := by omega0
          subst hm1
          rw [Nat.one_mul, primeFactorBox_one, Box.zero_add]
  exact go m m (Nat.le_refl m) hm

/-- **Level-3 box multiplication IS multiplicative Dirichlet convolution**:
`pfWrap m * pfWrap n = pfWrap (m * n)` under `Box.mul` (`liftOp add`). -/
public theorem pfWrap_mul {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    pfWrap m * pfWrap n = pfWrap (m * n) := by
  unfold pfWrap Box.wrap
  rw [Box.mul_singleton, Int.one_mul, primeFactorBox_mul hm hn]

/-- Exact completely-multiplicative Dirichlet reciprocal `(χ · μ) * χ = δ₁` over any
commutative ring `R` and for all `n : Nat`: the algebraic form of
`1 / L(s, χ) = ∑ μ(n) χ(n) n^{-s}`. -/
public theorem dirichletConv_twist_mobius {R : Type*} [CommRing R] (χ : Nat → R)
    (hOne : χ 1 = 1) (hMul : ∀ m n, χ (m * n) = χ m * χ n) (n : Nat) :
    dirichletConv (fun k => χ k * (mobius k : R)) χ n = deltaOne n := by
  have hEq : dirichletConv (fun k => χ k * (mobius k : R)) χ n =
      dirichletConv (fun k => χ k * (mobius k : R)) (fun k => χ k * zetaFn (R := R) k) n := by
    apply dirichletConv_congr (fun _ _ _ => rfl)
    intro d hd _
    unfold zetaFn; rw [ite_eq_right (by omega0), _root_.mul_one]
  rw [hEq, dirichletConv_twist χ (fun k => (mobius k : R)) (zetaFn (R := R)) hMul n]
  have hCast : dirichletConv (fun k => (mobius k : R)) (zetaFn (R := R)) n =
      ((dirichletConv mobius (zetaFn (R := Int)) n : Int) : R) := by
    unfold dirichletConv
    have go : ∀ m,
        Prefix.prefixSum m (fun j =>
          if j + 1 ∣ n then (mobius (j + 1) : R) * zetaFn (R := R) (n / (j + 1)) else 0) =
        ((Prefix.prefixSum m (fun j =>
          if j + 1 ∣ n then mobius (j + 1) * zetaFn (R := Int) (n / (j + 1)) else 0) : Int) : R) := by
      intro m; induction m with
      | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, Ring.IntCast.cast_zero]
      | succ k ih =>
          rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, ih, Ring.IntCast.add]
          by_cases hD : k + 1 ∣ n
          · rw [ite_eq_left hD, ite_eq_left hD, Ring.IntCast.intCast_mul]
            unfold zetaFn
            by_cases hq : n / (k + 1) = 0
            · rw [ite_eq_left hq, ite_eq_left hq, Ring.IntCast.cast_zero]
            · rw [ite_eq_right hq, ite_eq_right hq, Int.cast_one]
          · rw [ite_eq_right hD, ite_eq_right hD, Ring.IntCast.cast_zero]
    exact go n
  rw [hCast, mobius_conv_one n]
  unfold deltaOne
  by_cases h1 : n = 1
  · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, Int.cast_one, hOne, _root_.mul_one]
  · rw [ite_eq_right h1, ite_eq_right h1, Ring.IntCast.cast_zero, MulZeroClass.mul_zero]

end Purelib.NumberTheory.Dirichlet
