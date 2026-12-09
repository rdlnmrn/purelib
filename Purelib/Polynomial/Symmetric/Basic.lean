module

public import Purelib.Algebra.Ring.Int
public import Purelib.Polynomial.Multivariate.Composition
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Multivariate.Monomial
public import Purelib.Polynomial.Multivariate.Renaming
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Multivariate.Sparse.Coefficients
public import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Membership
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Symmetric multivariate integer polynomials and elementary symmetric basis

Builds on `Purelib.Polynomial.Multivariate.Sparse` over `Int` to provide:
- coordinate access, total degree, zero-one indicator, non-increasing order,
  and explicit base-`(D + 1)` lexicographic rank on `Monomial m`;
- finite transpositions `swapFin`, `IsSymmetric` invariance under transpositions,
  and closure under the polynomial ring operations;
- leading-term readback on canonical sparse term lists and proof that the
  leading monomial of any symmetric polynomial is non-increasing;
- elementary symmetric polynomials `elemSym m k` with exact zero-one coefficient
  characterization, symmetry, homogeneity, and leading monomial `onesPrefix m k`;
- cross-ring evaluation `evalCast` of `Sparse Int m` into any commutative ring `K`.
-/

namespace Purelib.Polynomial.Symmetric.Basic

open Purelib.Algebra.Ring
open Purelib.Data.List.Membership (mem_cons)
open Purelib.Polynomial.Multivariate

/-! ## Elementary axiom-free arithmetic helpers -/

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-! ## Monomial coordinates, total degree, ordering, and lexicographic rank -/

public section

/-- Read the exponent of variable `i` in `mon : Monomial m`. -/
@[expose] def monGet : {m : Nat} → Monomial m → Fin m → Nat
  | 0, .nil, i => Fin.elim0 i
  | _ + 1, .cons a tail, i => Fin.cases a (fun j => monGet tail j) i

/-- Sum of all exponents in a monomial. -/
@[expose] def totalDegree : {m : Nat} → Monomial m → Nat
  | 0, .nil => 0
  | _ + 1, .cons a tail => a + totalDegree tail

/-- Return `true` iff every coordinate of `mon` is `0` or `1`. -/
@[expose] def isZeroOne : {m : Nat} → Monomial m → Bool
  | 0, .nil => true
  | _ + 1, .cons a tail => decide (a ≤ 1) && isZeroOne tail

/-- A monomial is non-increasing when earlier coordinates are at least later coordinates. -/
@[expose] def NonIncreasing {m : Nat} (mon : Monomial m) : Prop :=
  ∀ i j : Fin m, i.val ≤ j.val → monGet mon j ≤ monGet mon i

/-- The prefix monomial `(1, ..., 1, 0, ..., 0)` with `min k m` ones. -/
@[expose] def onesPrefix : (m k : Nat) → Monomial m
  | 0, _ => .nil
  | m + 1, 0 => .cons 0 (onesPrefix m 0)
  | m + 1, k + 1 => .cons 1 (onesPrefix m k)

/-- Explicit base-`(D + 1)` lexicographic rank of a monomial in `m` variables. -/
@[expose] def lexRank (D : Nat) : {m : Nat} → Monomial m → Nat
  | 0, .nil => 0
  | m + 1, .cons a tail => a * (D + 1) ^ m + lexRank D tail

/-- Finite transposition swapping indices `i` and `j` on `Fin m`. -/
@[expose] def swapFin {m : Nat} (i j k : Fin m) : Fin m :=
  if k = i then j else if k = j then i else k

end

public theorem monGet_zero (m : Nat) (i : Fin m) : monGet (Monomial.zero m) i = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases rfl (fun j => ih j) i

public theorem monGet_atom (m : Nat) (i j : Fin m) :
    monGet (Monomial.atom m i) j = if j = i then 1 else 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · rfl
        · intro j'
          change monGet (Monomial.zero m) j' = if j'.succ = (0 : Fin (m + 1)) then 1 else 0
          have hne : j'.succ ≠ (0 : Fin (m + 1)) := by
            intro h
            have hv := congrArg Fin.val h
            change j'.val + 1 = 0 at hv
            omega0
          rw [ite_eq_right hne, monGet_zero]
      · intro i'
        refine Fin.cases ?_ ?_ j
        · change 0 = if (0 : Fin (m + 1)) = i'.succ then 1 else 0
          have hne : (0 : Fin (m + 1)) ≠ i'.succ := by
            intro h
            have hv := congrArg Fin.val h
            change 0 = i'.val + 1 at hv
            omega0
          rw [ite_eq_right hne]
        · intro j'
          change monGet (Monomial.atom m i') j' = if j'.succ = i'.succ then 1 else 0
          rw [ih i' j']
          cases decEq j' i' with
          | isTrue h =>
              subst h
              rw [ite_eq_left rfl, ite_eq_left rfl]
          | isFalse h =>
              have hne : j'.succ ≠ i'.succ := fun hs => h (Fin.ext (Nat.succ.inj (congrArg Fin.val hs)))
              rw [ite_eq_right h, ite_eq_right hne]

public theorem monGet_add {m : Nat} : ∀ (a b : Monomial m) (i : Fin m),
    monGet (Monomial.add a b) i = monGet a i + monGet b i
  | .nil, .nil, i => Fin.elim0 i
  | .cons _ ta, .cons _ tb, i =>
      Fin.cases rfl (fun j => monGet_add ta tb j) i

public theorem monGet_power {m : Nat} (mon : Monomial m) (n : Nat) (i : Fin m) :
    monGet (Monomial.power mon n) i = n * monGet mon i := by
  induction n with
  | zero =>
      change monGet (Monomial.zero m) i = 0 * monGet mon i
      rw [monGet_zero, Nat.zero_mul]
  | succ n ih =>
      change monGet (Monomial.add (Monomial.power mon n) mon) i = (n + 1) * monGet mon i
      rw [monGet_add, ih, nat_add_mul, Nat.one_mul]

public theorem monomial_ext_get {m : Nat} : ∀ {a b : Monomial m},
    (∀ i : Fin m, monGet a i = monGet b i) → a = b
  | .nil, .nil, _ => rfl
  | .cons x tx, .cons y ty, h => by
      have h0 : x = y := h 0
      have ht : tx = ty := monomial_ext_get (fun j => h j.succ)
      rw [h0, ht]

public theorem totalDegree_zero (m : Nat) : totalDegree (Monomial.zero m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change 0 + totalDegree (Monomial.zero m) = 0
      rw [ih]

public theorem totalDegree_atom (m : Nat) (i : Fin m) : totalDegree (Monomial.atom m i) = 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ ?_ i
      · change 1 + totalDegree (Monomial.zero m) = 1
        rw [totalDegree_zero]
      · intro j
        change 0 + totalDegree (Monomial.atom m j) = 1
        rw [Nat.zero_add, ih j]

public theorem totalDegree_add {m : Nat} : ∀ (a b : Monomial m),
    totalDegree (Monomial.add a b) = totalDegree a + totalDegree b
  | .nil, .nil => rfl
  | .cons x tx, .cons y ty => by
      change (x + y) + totalDegree (Monomial.add tx ty) = (x + totalDegree tx) + (y + totalDegree ty)
      rw [totalDegree_add tx ty]
      omega0

public theorem totalDegree_power {m : Nat} (mon : Monomial m) :
    ∀ n : Nat, totalDegree (Monomial.power mon n) = n * totalDegree mon
  | 0 => by
      change totalDegree (Monomial.zero m) = 0 * totalDegree mon
      rw [totalDegree_zero, Nat.zero_mul]
  | n + 1 => by
      change totalDegree (Monomial.add (Monomial.power mon n) mon) = (n + 1) * totalDegree mon
      rw [totalDegree_add, totalDegree_power mon n, nat_add_mul, Nat.one_mul]

public theorem monGet_le_totalDegree {m : Nat} : ∀ (mon : Monomial m) (i : Fin m),
    monGet mon i ≤ totalDegree mon
  | .nil, i => Fin.elim0 i
  | .cons a tail, i =>
      Fin.cases (Nat.le_add_right a (totalDegree tail))
        (fun j => Nat.le_trans (monGet_le_totalDegree tail j) (Nat.le_add_left (totalDegree tail) a)) i

public theorem isZeroOne_iff {m : Nat} : ∀ (mon : Monomial m),
    isZeroOne mon = true ↔ ∀ i : Fin m, monGet mon i ≤ 1
  | .nil => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | .cons a tail => by
      constructor
      · intro h i
        change (decide (a ≤ 1) && isZeroOne tail) = true at h
        have ha : a ≤ 1 := by
          cases Nat.decLe a 1 with
          | isTrue h1 => exact h1
          | isFalse h1 =>
              have hd : decide (a ≤ 1) = false := decide_eq_false h1
              rw [hd] at h
              cases h
        have ht : isZeroOne tail = true := by
          have hd : decide (a ≤ 1) = true := decide_eq_true ha
          rw [hd] at h
          exact h
        exact Fin.cases ha (fun j => (isZeroOne_iff tail).mp ht j) i
      · intro h
        change (decide (a ≤ 1) && isZeroOne tail) = true
        have ha : decide (a ≤ 1) = true := decide_eq_true (h 0)
        have ht : isZeroOne tail = true := (isZeroOne_iff tail).mpr (fun j => h j.succ)
        rw [ha, ht]
        rfl

public theorem totalDegree_onesPrefix : ∀ (m k : Nat), k ≤ m → totalDegree (onesPrefix m k) = k
  | 0, 0, _ => rfl
  | 0, k + 1, hk => False.elim (by omega0)
  | m + 1, 0, _ => by
      change 0 + totalDegree (onesPrefix m 0) = 0
      rw [totalDegree_onesPrefix m 0 (Nat.zero_le m)]
  | m + 1, k + 1, hk => by
      change 1 + totalDegree (onesPrefix m k) = k + 1
      rw [totalDegree_onesPrefix m k (Nat.le_of_succ_le_succ hk), Nat.add_comm]

public theorem isZeroOne_onesPrefix : ∀ (m k : Nat), isZeroOne (onesPrefix m k) = true
  | 0, _ => rfl
  | m + 1, 0 => by
      change (decide (0 ≤ 1) && isZeroOne (onesPrefix m 0)) = true
      rw [isZeroOne_onesPrefix m 0]
      rfl
  | m + 1, k + 1 => by
      change (decide (1 ≤ 1) && isZeroOne (onesPrefix m k)) = true
      rw [isZeroOne_onesPrefix m k]
      rfl

public theorem onesPrefix_le_of_isZeroOne : ∀ {m k : Nat} (mon : Monomial m),
    isZeroOne mon = true → totalDegree mon = k →
      mon = onesPrefix m k ∨ Monomial.Less mon (onesPrefix m k)
  | 0, _, .nil, _, _ => Or.inl rfl
  | m + 1, 0, .cons a tail, hzo, hdeg => by
      have ha0 : a = 0 := by
        change a + totalDegree tail = 0 at hdeg
        omega0
      have htdeg : totalDegree tail = 0 := by
        change a + totalDegree tail = 0 at hdeg
        omega0
      have htzo : isZeroOne tail = true :=
        (isZeroOne_iff tail).mpr (fun j => (isZeroOne_iff (.cons a tail)).mp hzo j.succ)
      subst ha0
      cases onesPrefix_le_of_isZeroOne tail htzo htdeg with
      | inl heq => exact Or.inl (congrArg (Monomial.cons 0) heq)
      | inr hlt => exact Or.inr (Or.inr ⟨rfl, hlt⟩)
  | m + 1, k + 1, .cons a tail, hzo, hdeg => by
      have ha1 : a ≤ 1 := (isZeroOne_iff (.cons a tail)).mp hzo 0
      cases a with
      | zero => exact Or.inr (Or.inl (Nat.zero_lt_succ 0))
      | succ a' =>
          have ha'0 : a' = 0 := by omega0
          subst ha'0
          have htdeg : totalDegree tail = k := by
            change 1 + totalDegree tail = k + 1 at hdeg
            omega0
          have htzo : isZeroOne tail = true :=
            (isZeroOne_iff tail).mpr (fun j => (isZeroOne_iff (.cons 1 tail)).mp hzo j.succ)
          cases onesPrefix_le_of_isZeroOne tail htzo htdeg with
          | inl heq => exact Or.inl (congrArg (Monomial.cons 1) heq)
          | inr hlt => exact Or.inr (Or.inr ⟨rfl, hlt⟩)

public theorem less_add_left {m : Nat} : ∀ {a b : Monomial m} (c : Monomial m),
    Monomial.Less a b → Monomial.Less (Monomial.add c a) (Monomial.add c b)
  | .nil, .nil, .nil, h => False.elim h
  | .cons a ta, .cons b tb, .cons c tc, h => by
      cases h with
      | inl hlt => exact Or.inl (Nat.add_lt_add_left hlt c)
      | inr heq => exact Or.inr ⟨congrArg (c + ·) heq.1, less_add_left tc heq.2⟩

public theorem less_add_right {m : Nat} {a b : Monomial m} (c : Monomial m)
    (h : Monomial.Less a b) : Monomial.Less (Monomial.add a c) (Monomial.add b c) := by
  rw [Monomial.add_comm a c, Monomial.add_comm b c]
  exact less_add_left c h

public theorem lexRank_lt_pow (D : Nat) : ∀ {m : Nat} (mon : Monomial m),
    (∀ i : Fin m, monGet mon i ≤ D) → lexRank D mon < (D + 1) ^ m
  | 0, .nil, _ => Nat.zero_lt_succ 0
  | m + 1, .cons a tail, hle => by
      change a * (D + 1) ^ m + lexRank D tail < (D + 1) ^ (m + 1)
      have ha : a ≤ D := hle 0
      have ht : lexRank D tail < (D + 1) ^ m := lexRank_lt_pow D tail (fun j => hle j.succ)
      have h1 : a * (D + 1) ^ m + lexRank D tail < a * (D + 1) ^ m + (D + 1) ^ m :=
        Nat.add_lt_add_left ht _
      have h2 : a * (D + 1) ^ m + (D + 1) ^ m = (a + 1) * (D + 1) ^ m := by
        rw [nat_add_mul, Nat.one_mul]
      have h3 : (a + 1) * (D + 1) ^ m ≤ (D + 1) * (D + 1) ^ m :=
        Nat.mul_le_mul_right ((D + 1) ^ m) (Nat.succ_le_succ ha)
      have h4 : (D + 1) * (D + 1) ^ m = (D + 1) ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2] at h1
      rw [← h4]
      exact Nat.lt_of_lt_of_le h1 h3

public theorem lexRank_lt_of_less (D : Nat) : ∀ {m : Nat} {a b : Monomial m},
    (∀ i : Fin m, monGet a i ≤ D) → Monomial.Less a b → lexRank D a < lexRank D b
  | 0, .nil, .nil, _, h => False.elim h
  | m + 1, .cons x tx, .cons y ty, ha, h => by
      change x * (D + 1) ^ m + lexRank D tx < y * (D + 1) ^ m + lexRank D ty
      cases h with
      | inl hxy =>
          have ht : lexRank D tx < (D + 1) ^ m := lexRank_lt_pow D tx (fun j => ha j.succ)
          have h1 : x * (D + 1) ^ m + lexRank D tx < (x + 1) * (D + 1) ^ m := by
            rw [nat_add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left ht _
          have h2 : (x + 1) * (D + 1) ^ m ≤ y * (D + 1) ^ m :=
            Nat.mul_le_mul_right ((D + 1) ^ m) hxy
          exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
      | inr heq =>
          rw [heq.1]
          exact Nat.add_lt_add_left (lexRank_lt_of_less D (fun j => ha j.succ) heq.2) _

/-! ## Transpositions on `Fin m` and monomial renaming -/

public theorem swapFin_left {m : Nat} (i j : Fin m) : swapFin i j i = j := by
  unfold swapFin
  rw [ite_eq_left rfl]

public theorem swapFin_right {m : Nat} (i j : Fin m) : swapFin i j j = i := by
  unfold swapFin
  cases decEq j i with
  | isTrue h =>
      rw [ite_eq_left h]
      exact h
  | isFalse h =>
      rw [ite_eq_right h, ite_eq_left rfl]

public theorem swapFin_other {m : Nat} {i j k : Fin m} (hki : k ≠ i) (hkj : k ≠ j) :
    swapFin i j k = k := by
  unfold swapFin
  rw [ite_eq_right hki, ite_eq_right hkj]

public theorem swapFin_involutive {m : Nat} (i j k : Fin m) :
    swapFin i j (swapFin i j k) = k := by
  cases decEq k i with
  | isTrue h =>
      subst h
      rw [swapFin_left, swapFin_right]
  | isFalse hki =>
      cases decEq k j with
      | isTrue h =>
          subst h
          rw [swapFin_right, swapFin_left]
      | isFalse hkj =>
          rw [swapFin_other hki hkj, swapFin_other hki hkj]

public theorem swapFin_injective {m : Nat} (i j : Fin m) {a b : Fin m}
    (h : swapFin i j a = swapFin i j b) : a = b := by
  have := congrArg (swapFin i j) h
  rw [swapFin_involutive, swapFin_involutive] at this
  exact this

public theorem monGet_rename_bij {m : Nat} (σ : Fin m → Fin m) (σInv : Fin m → Fin m)
    (hLR : ∀ k, σ (σInv k) = k) (hRL : ∀ k, σInv (σ k) = k) :
    ∀ {s : Nat} (mon : Monomial s) (f : Fin s → Fin m),
      (∀ a b, f a = f b → a = b) → ∀ (target : Fin m),
      (∀ (a : Fin s), f a = target → monGet (Monomial.rename mon f) target = monGet mon a) ∧
      ((∀ a : Fin s, f a ≠ target) → monGet (Monomial.rename mon f) target = 0)
  | 0, .nil, _, _, target =>
      ⟨fun a => Fin.elim0 a, fun _ => monGet_zero m target⟩
  | s + 1, .cons e tail, f, hinj, target => by
      have htail := monGet_rename_bij σ σInv hLR hRL tail (fun j => f j.succ)
        (fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj a.succ b.succ hab)))) target
      constructor
      · intro a ha
        change monGet (Monomial.add (Monomial.power (Monomial.atom m (f 0)) e)
          (Monomial.rename tail (fun j => f j.succ))) target = monGet (.cons e tail) a
        rw [monGet_add, monGet_power, monGet_atom]
        refine Fin.cases ?_ ?_ a ha
        · intro h0
          rw [ite_eq_left h0.symm, Nat.mul_one]
          have hno : ∀ j : Fin s, f j.succ ≠ target := by
            intro j hj
            have hsame := hinj j.succ 0 (hj.trans h0.symm)
            have hv := congrArg Fin.val hsame
            change j.val + 1 = 0 at hv
            omega0
          rw [htail.2 hno, Nat.add_zero]
          rfl
        · intro a' ha'
          have hne : target ≠ f 0 := by
            intro h0
            have hsame := hinj a'.succ 0 (ha'.trans h0)
            have hv := congrArg Fin.val hsame
            change a'.val + 1 = 0 at hv
            omega0
          rw [ite_eq_right hne, Nat.mul_zero, Nat.zero_add]
          exact htail.1 a' ha'
      · intro hno
        change monGet (Monomial.add (Monomial.power (Monomial.atom m (f 0)) e)
          (Monomial.rename tail (fun j => f j.succ))) target = 0
        rw [monGet_add, monGet_power, monGet_atom]
        have hne : target ≠ f 0 := fun h0 => hno 0 h0.symm
        rw [ite_eq_right hne, Nat.mul_zero, Nat.zero_add]
        exact htail.2 (fun j => hno j.succ)

public theorem monGet_rename_swapFin {m : Nat} (i j : Fin m) (mon : Monomial m) (k : Fin m) :
    monGet (Monomial.rename mon (swapFin i j)) k = monGet mon (swapFin i j k) := by
  have h := monGet_rename_bij (swapFin i j) (swapFin i j) (swapFin_involutive i j)
    (swapFin_involutive i j) mon (swapFin i j) (fun _ _ hab => swapFin_injective i j hab) k
  exact h.1 (swapFin i j k) (swapFin_involutive i j k)

public theorem rename_swapFin_involutive {m : Nat} (i j : Fin m) (mon : Monomial m) :
    Monomial.rename (Monomial.rename mon (swapFin i j)) (swapFin i j) = mon := by
  apply monomial_ext_get
  intro k
  rw [monGet_rename_swapFin, monGet_rename_swapFin, swapFin_involutive]

public theorem totalDegree_rename_gen {m : Nat} : ∀ {s : Nat} (mon : Monomial s) (f : Fin s → Fin m),
    totalDegree (Monomial.rename mon f) = totalDegree mon
  | 0, .nil, _ => totalDegree_zero m
  | _ + 1, .cons e tail, f => by
      change totalDegree (Monomial.add (Monomial.power (Monomial.atom m (f 0)) e)
        (Monomial.rename tail (fun j => f j.succ))) = e + totalDegree tail
      rw [totalDegree_add, totalDegree_power, totalDegree_atom, Nat.mul_one, totalDegree_rename_gen]

public theorem isZeroOne_rename_swapFin {m : Nat} (i j : Fin m) (mon : Monomial m) :
    isZeroOne (Monomial.rename mon (swapFin i j)) = isZeroOne mon := by
  cases h : isZeroOne mon with
  | true =>
      exact (isZeroOne_iff _).mpr (fun k => by
        rw [monGet_rename_swapFin]
        exact (isZeroOne_iff mon).mp h (swapFin i j k))
  | false =>
      cases h2 : isZeroOne (Monomial.rename mon (swapFin i j)) with
      | false => rfl
      | true =>
          have h1 : isZeroOne mon = true := (isZeroOne_iff mon).mpr (fun k => by
            have := (isZeroOne_iff _).mp h2 (swapFin i j k)
            rw [monGet_rename_swapFin, swapFin_involutive] at this
            exact this)
          rw [h] at h1
          cases h1

public theorem rename_add_gen {m : Nat} : ∀ {s : Nat} (a b : Monomial s) (f : Fin s → Fin m),
    Monomial.rename (Monomial.add a b) f = Monomial.add (Monomial.rename a f) (Monomial.rename b f)
  | 0, .nil, .nil, _ => (Monomial.zero_add _).symm
  | _ + 1, .cons x tx, .cons y ty, f => by
      change Monomial.add (Monomial.power (Monomial.atom m (f 0)) (x + y))
          (Monomial.rename (Monomial.add tx ty) (fun j => f j.succ)) =
        Monomial.add
          (Monomial.add (Monomial.power (Monomial.atom m (f 0)) x)
            (Monomial.rename tx (fun j => f j.succ)))
          (Monomial.add (Monomial.power (Monomial.atom m (f 0)) y)
            (Monomial.rename ty (fun j => f j.succ)))
      have hpow : Monomial.power (Monomial.atom m (f 0)) (x + y) =
          Monomial.add (Monomial.power (Monomial.atom m (f 0)) x)
            (Monomial.power (Monomial.atom m (f 0)) y) := by
        apply monomial_ext_get
        intro k
        rw [monGet_add, monGet_power, monGet_power, monGet_power, nat_add_mul]
      rw [hpow, rename_add_gen tx ty]
      apply monomial_ext_get
      intro k
      rw [monGet_add, monGet_add, monGet_add, monGet_add, monGet_add, monGet_add]
      omega0

public theorem less_of_first_diff {m : Nat} : ∀ {a b : Monomial m} (i : Fin m),
    (∀ k : Fin m, k.val < i.val → monGet a k = monGet b k) →
    monGet a i < monGet b i →
    Monomial.Less a b
  | .nil, .nil, i, _, _ => Fin.elim0 i
  | .cons x tx, .cons y ty, i, hprev, hlt => by
      refine Fin.cases ?_ ?_ i hprev hlt
      · intro _ h0
        exact Or.inl h0
      · intro i' hprev' hlt'
        have h0 : x = y := hprev' 0 (Nat.zero_lt_succ i'.val)
        refine Or.inr ⟨h0, less_of_first_diff i' ?_ hlt'⟩
        intro k hk
        exact hprev' k.succ (Nat.succ_lt_succ hk)

public theorem less_rename_swapFin_of_lt {m : Nat} {mon : Monomial m} {i j : Fin m}
    (hij : i.val < j.val) (hlt : monGet mon i < monGet mon j) :
    Monomial.Less mon (Monomial.rename mon (swapFin i j)) := by
  apply less_of_first_diff i
  · intro k hk
    rw [monGet_rename_swapFin]
    have hki : k ≠ i := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
    have hkj : k ≠ j := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ (Nat.lt_trans hk hij)
    rw [swapFin_other hki hkj]
  · rw [monGet_rename_swapFin, swapFin_left]
    exact hlt

/-! ## Canonical term-list leading term and coefficient laws -/

public section

/-- Return the last (lexicographically largest) term of a term list, or `none` if empty. -/
@[expose] def leadingTerm? {R : Type} {m : Nat} : List (Term R m) → Option (Term R m)
  | [] => none
  | [t] => some t
  | _ :: rest => leadingTerm? rest

/-- Symmetry of a sparse integer polynomial: invariant under every coordinate transposition. -/
@[expose] def IsSymmetric {m : Nat} (p : Sparse Int m) : Prop :=
  ∀ i j : Fin m, p.rename (swapFin i j) = p

end

public theorem leadingTerm?_eq_none_iff {R : Type} {m : Nat} :
    ∀ terms : List (Term R m), leadingTerm? terms = none ↔ terms = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [_] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: b :: rest => by
      change leadingTerm? (b :: rest) = none ↔ _
      constructor
      · intro h
        have := (leadingTerm?_eq_none_iff (b :: rest)).mp h
        cases this
      · intro h
        cases h

public theorem leadingTerm?_spec {R : Type} [Zero R] {m : Nat} :
    ∀ {terms : List (Term R m)} {t : Term R m},
      Terms.Canonical terms →
      leadingTerm? terms = some t →
      t ∈ terms ∧ t.coefficient ≠ 0 ∧
        (∀ u ∈ terms, u = t ∨ Monomial.Less u.monomial t.monomial)
  | [], _, _, h => by cases h
  | [a], t, hcan, h => by
      have ha : a = t := Option.some.inj h
      subst ha
      refine ⟨List.mem_cons_self .., hcan.1, fun u hu => ?_⟩
      cases mem_cons.mp hu with
      | inl heq => exact Or.inl heq
      | inr hnil => cases hnil
  | a :: b :: rest, t, hcan, h => by
      change leadingTerm? (b :: rest) = some t at h
      obtain ⟨hmem, hne, hmax⟩ := leadingTerm?_spec hcan.2.2 h
      refine ⟨List.mem_cons_of_mem a hmem, hne, fun u hu => ?_⟩
      cases mem_cons.mp hu with
      | inl heq =>
          have habove : Terms.Above a.monomial (b :: rest) := hcan.2.1
          have haux : ∀ {l : List (Term R m)}, Terms.Above a.monomial l →
              ∀ v ∈ l, Monomial.Less a.monomial v.monomial := by
            intro l
            induction l with
            | nil => intro _ _ hv; cases hv
            | cons x xs ih =>
                intro hab v hv
                cases mem_cons.mp hv with
                | inl hvx => subst hvx; exact hab.1
                | inr hvs => exact ih hab.2 v hvs
          rw [heq]
          exact Or.inr (haux habove t hmem)
      | inr hrest => exact hmax u hrest

public theorem coefficient_of_mem_canonical {R : Type} [Zero R] {m : Nat} :
    ∀ {terms : List (Term R m)} {t : Term R m},
      Terms.Canonical terms → t ∈ terms → Terms.coefficient t.monomial terms = t.coefficient
  | [], _, _, hmem => by cases hmem
  | a :: rest, t, hcan, hmem => by
      cases mem_cons.mp hmem with
      | inl heq =>
          rw [heq]
          exact Terms.coefficient_head a rest
      | inr hrest =>
          have hlt : Monomial.Less a.monomial t.monomial := by
            have haux : ∀ {l : List (Term R m)}, Terms.Above a.monomial l →
                ∀ v ∈ l, Monomial.Less a.monomial v.monomial := by
              intro l
              induction l with
              | nil => intro _ _ hv; cases hv
              | cons x xs ih =>
                  intro hab v hv
                  cases mem_cons.mp hv with
                  | inl hvx => subst hvx; exact hab.1
                  | inr hvs => exact ih hab.2 v hvs
            exact haux hcan.2.1 t hrest
          have hne : t.monomial ≠ a.monomial := fun h => Monomial.less_irrefl _ (h ▸ hlt)
          change (if t.monomial = a.monomial then a.coefficient else Terms.coefficient t.monomial rest) = _
          rw [ite_eq_right hne]
          exact coefficient_of_mem_canonical hcan.2.2 hrest

public theorem mem_of_coefficient_ne_zero {R : Type} [Zero R] {m : Nat} :
    ∀ {terms : List (Term R m)} {mon : Monomial m},
      Terms.coefficient mon terms ≠ 0 → ∃ t ∈ terms, t.monomial = mon ∧ t.coefficient = Terms.coefficient mon terms
  | [], _, h => False.elim (h rfl)
  | a :: rest, mon, h => by
      change (if mon = a.monomial then a.coefficient else Terms.coefficient mon rest) ≠ 0 at h
      cases decEq mon a.monomial with
      | isTrue heq =>
          refine ⟨a, List.mem_cons_self .., heq.symm, ?_⟩
          change a.coefficient = if mon = a.monomial then a.coefficient else Terms.coefficient mon rest
          rw [ite_eq_left heq]
      | isFalse hne =>
          rw [ite_eq_right hne] at h
          obtain ⟨t, hmem, hm, hc⟩ := mem_of_coefficient_ne_zero h
          refine ⟨t, List.mem_cons_of_mem a hmem, hm, ?_⟩
          change t.coefficient = if mon = a.monomial then a.coefficient else Terms.coefficient mon rest
          rw [ite_eq_right hne]
          exact hc

public theorem coefficient_add {m : Nat} (p q : Sparse Int m) (mon : Monomial m) :
    (Sparse.add p q).coefficient mon = p.coefficient mon + q.coefficient mon := by
  rw [Sparse.coefficient_eq_weightedSum, Sparse.coefficient_eq_weightedSum, Sparse.coefficient_eq_weightedSum]
  exact Sparse.weightedSum_add _ p q

public theorem coefficient_neg {m : Nat} (p : Sparse Int m) (mon : Monomial m) :
    (Sparse.neg p).coefficient mon = -(p.coefficient mon) := by
  rw [Sparse.coefficient_eq_weightedSum, Sparse.coefficient_eq_weightedSum]
  exact Sparse.weightedSum_neg _ p

public theorem coefficient_sub {m : Nat} (p q : Sparse Int m) (mon : Monomial m) :
    (Sparse.sub p q).coefficient mon = p.coefficient mon - q.coefficient mon := by
  change (Sparse.add p (Sparse.neg q)).coefficient mon = _
  rw [coefficient_add, coefficient_neg]
  ring1

public theorem weightedSum_rename {m : Nat} (p : Sparse Int m) (f : Fin m → Fin m) (w : Monomial m → Int) :
    (p.rename f).weightedSum w = p.weightedSum (fun mon => w (Monomial.rename mon f)) := by
  unfold Sparse.rename
  rw [Sparse.weightedSum_ofTerms]
  have haux : ∀ terms : List (Term Int m),
      Terms.weightedSum w (Terms.renamed terms f) =
        Terms.weightedSum (fun mon => w (Monomial.rename mon f)) terms := by
    intro terms
    induction terms with
    | nil => rfl
    | cons a rest ih =>
        change a.coefficient * w (Monomial.rename a.monomial f) + Terms.weightedSum w (Terms.renamed rest f) =
          a.coefficient * w (Monomial.rename a.monomial f) +
            Terms.weightedSum (fun mon => w (Monomial.rename mon f)) rest
        rw [ih]
  exact haux p.terms

public theorem coefficient_rename_swapFin {m : Nat} (p : Sparse Int m) (i j : Fin m) (mon : Monomial m) :
    (p.rename (swapFin i j)).coefficient mon = p.coefficient (Monomial.rename mon (swapFin i j)) := by
  rw [Sparse.coefficient_eq_weightedSum, Sparse.coefficient_eq_weightedSum, weightedSum_rename]
  apply p.weightedSum_congr
  intro a
  cases decEq mon (Monomial.rename a (swapFin i j)) with
  | isTrue h =>
      have h' : Monomial.rename mon (swapFin i j) = a := by
        rw [h, rename_swapFin_involutive]
      rw [ite_eq_left h, ite_eq_left h']
  | isFalse h =>
      have h' : Monomial.rename mon (swapFin i j) ≠ a := by
        intro heq
        apply h
        rw [← heq, rename_swapFin_involutive]
      rw [ite_eq_right h, ite_eq_right h']

public theorem rename_add {m : Nat} (p q : Sparse Int m) (f : Fin m → Fin m) :
    (Sparse.add p q).rename f = Sparse.add (p.rename f) (q.rename f) := by
  apply Sparse.ext_weightedSum
  intro w
  rw [weightedSum_rename, Sparse.weightedSum_add, Sparse.weightedSum_add, weightedSum_rename, weightedSum_rename]

public theorem rename_neg {m : Nat} (p : Sparse Int m) (f : Fin m → Fin m) :
    (Sparse.neg p).rename f = Sparse.neg (p.rename f) := by
  apply Sparse.ext_weightedSum
  intro w
  rw [weightedSum_rename, Sparse.weightedSum_neg, Sparse.weightedSum_neg, weightedSum_rename]

public theorem rename_mul {m : Nat} (p q : Sparse Int m) (f : Fin m → Fin m) :
    (Sparse.mul p q).rename f = Sparse.mul (p.rename f) (q.rename f) := by
  apply Sparse.ext_weightedSum
  intro w
  rw [weightedSum_rename, Sparse.weightedSum_mul, Sparse.weightedSum_mul, weightedSum_rename]
  apply p.weightedSum_congr
  intro a
  rw [weightedSum_rename]
  apply q.weightedSum_congr
  intro b
  rw [rename_add_gen]

public theorem rename_constant {m : Nat} (c : Int) (f : Fin m → Fin m) :
    (Sparse.constant c : Sparse Int m).rename f = Sparse.constant c := by
  apply Sparse.ext_weightedSum
  intro w
  rw [weightedSum_rename, Sparse.weightedSum_constant, Sparse.weightedSum_constant]
  have hz : Monomial.rename (Monomial.zero m) f = Monomial.zero m := by
    apply monomial_ext_get
    intro k
    have htd : totalDegree (Monomial.rename (Monomial.zero m) f) = 0 := by
      rw [totalDegree_rename_gen, totalDegree_zero]
    have hle := monGet_le_totalDegree (Monomial.rename (Monomial.zero m) f) k
    rw [htd] at hle
    rw [monGet_zero]
    omega0
  rw [hz]

public theorem isSymmetric_zero (m : Nat) : IsSymmetric (Sparse.zero : Sparse Int m) := by
  intro i j
  apply Sparse.ext_weightedSum
  intro w
  rw [weightedSum_rename]
  rfl

public theorem isSymmetric_constant {m : Nat} (c : Int) : IsSymmetric (Sparse.constant c : Sparse Int m) := by
  intro i j
  exact rename_constant c (swapFin i j)

public theorem isSymmetric_add {m : Nat} {p q : Sparse Int m}
    (hp : IsSymmetric p) (hq : IsSymmetric q) : IsSymmetric (Sparse.add p q) := by
  intro i j
  rw [rename_add, hp i j, hq i j]

public theorem isSymmetric_neg {m : Nat} {p : Sparse Int m}
    (hp : IsSymmetric p) : IsSymmetric (Sparse.neg p) := by
  intro i j
  rw [rename_neg, hp i j]

public theorem isSymmetric_sub {m : Nat} {p q : Sparse Int m}
    (hp : IsSymmetric p) (hq : IsSymmetric q) : IsSymmetric (Sparse.sub p q) :=
  isSymmetric_add hp (isSymmetric_neg hq)

public theorem isSymmetric_mul {m : Nat} {p q : Sparse Int m}
    (hp : IsSymmetric p) (hq : IsSymmetric q) : IsSymmetric (Sparse.mul p q) := by
  intro i j
  rw [rename_mul, hp i j, hq i j]

public theorem isSymmetric_pow {m : Nat} {p : Sparse Int m} (hp : IsSymmetric p) :
    ∀ n : Nat, IsSymmetric (Sparse.pow p n)
  | 0 => isSymmetric_constant 1
  | n + 1 => isSymmetric_mul hp (isSymmetric_pow hp n)

/-- The leading monomial of any nonzero symmetric polynomial is non-increasing. -/
public theorem isSymmetric_leadingTerm_nonIncreasing {m : Nat} {p : Sparse Int m} {t : Term Int m}
    (hsym : IsSymmetric p) (hlead : leadingTerm? p.terms = some t) : NonIncreasing t.monomial := by
  obtain ⟨hmem, hne, hmax⟩ := leadingTerm?_spec p.canonical hlead
  intro i j hij
  cases Nat.decLe (monGet t.monomial j) (monGet t.monomial i) with
  | isTrue hle => exact hle
  | isFalse hnotle =>
      exfalso
      have hltVal : monGet t.monomial i < monGet t.monomial j := by omega0
      have hijStrict : i.val < j.val := by
        cases Nat.decEq i.val j.val with
        | isTrue heq =>
            have : i = j := Fin.ext heq
            rw [this] at hltVal
            exact False.elim (Nat.lt_irrefl _ hltVal)
        | isFalse hneIdx => omega0
      let swapped := Monomial.rename t.monomial (swapFin i j)
      have hltMon : Monomial.Less t.monomial swapped := less_rename_swapFin_of_lt hijStrict hltVal
      have hcoeff : p.coefficient swapped = t.coefficient := by
        have hs := congrArg (fun q : Sparse Int m => q.coefficient swapped) (hsym i j)
        rw [coefficient_rename_swapFin, rename_swapFin_involutive] at hs
        rw [← hs]
        exact coefficient_of_mem_canonical p.canonical hmem
      have hcoeffNe : Terms.coefficient swapped p.terms ≠ 0 := by
        change p.coefficient swapped ≠ 0
        rw [hcoeff]
        exact hne
      obtain ⟨u, huMem, huMon, _⟩ := mem_of_coefficient_ne_zero hcoeffNe
      cases hmax u huMem with
      | inl hut =>
          rw [hut] at huMon
          exact Monomial.less_irrefl t.monomial (huMon ▸ hltMon)
      | inr hult =>
          rw [huMon] at hult
          exact Monomial.less_irrefl t.monomial (Monomial.less_trans hltMon hult)

/-! ## Elementary symmetric polynomials `elemSym m k` -/

private theorem liftTail_above {m : Nat} (e : Nat) {lower : Monomial m} :
    ∀ {terms : List (Term Int m)}, Terms.Above lower terms →
      Terms.Above (.cons e lower) (terms.map fun t => ⟨.cons e t.monomial, t.coefficient⟩)
  | [], _ => True.intro
  | _ :: _, hab => ⟨Or.inr ⟨rfl, hab.1⟩, liftTail_above e hab.2⟩

/-- Prepending a uniform exponent preserves canonical strict order and nonzero coefficients. -/
public theorem liftTail_canonical {m : Nat} (e : Nat) :
    ∀ {terms : List (Term Int m)}, Terms.Canonical terms →
      Terms.Canonical (terms.map fun t => ⟨.cons e t.monomial, t.coefficient⟩)
  | [], _ => True.intro
  | _ :: _, hcan => ⟨hcan.1, liftTail_above e hcan.2.1, liftTail_canonical e hcan.2.2⟩

public section

/-- Embed an `m`-variable polynomial into `m + 1` variables by prepending exponent `0` to each monomial. -/
@[expose] def liftTail {m : Nat} (p : Sparse Int m) : Sparse Int (m + 1) :=
  ⟨p.terms.map (fun t => ⟨.cons 0 t.monomial, t.coefficient⟩), liftTail_canonical 0 p.canonical⟩

/-- Elementary symmetric polynomial `e_k(X_0, ..., X_{m-1}) ∈ ℤ[X_0, ..., X_{m-1}]`. -/
@[expose] def elemSym : (m k : Nat) → Sparse Int m
  | 0, 0 => Sparse.constant 1
  | 0, _ + 1 => Sparse.zero
  | _ + 1, 0 => Sparse.constant 1
  | m + 1, k + 1 =>
      Sparse.add (liftTail (elemSym m (k + 1)))
        (Sparse.mul (Sparse.atom 0) (liftTail (elemSym m k)))

end

private theorem weightedSum_liftTail {m : Nat} (p : Sparse Int m) (w : Monomial (m + 1) → Int) :
    (liftTail p).weightedSum w = p.weightedSum (fun mon => w (.cons 0 mon)) := by
  have haux : ∀ terms : List (Term Int m),
      Terms.weightedSum w (terms.map fun t => ⟨.cons 0 t.monomial, t.coefficient⟩) =
        Terms.weightedSum (fun mon => w (.cons 0 mon)) terms := by
    intro terms
    induction terms with
    | nil => rfl
    | cons a rest ih =>
        change a.coefficient * w (.cons 0 a.monomial) + _ = a.coefficient * w (.cons 0 a.monomial) + _
        rw [ih]
  exact haux p.terms

public theorem coefficient_liftTail {m : Nat} (p : Sparse Int m) (a : Nat) (tail : Monomial m) :
    (liftTail p).coefficient (.cons a tail) = if a = 0 then p.coefficient tail else 0 := by
  rw [Sparse.coefficient_eq_weightedSum, weightedSum_liftTail]
  cases a with
  | zero =>
      rw [ite_eq_left rfl, Sparse.coefficient_eq_weightedSum]
      apply p.weightedSum_congr
      intro mon
      cases decEq tail mon with
      | isTrue h =>
          subst h
          rw [ite_eq_left rfl, ite_eq_left rfl]
      | isFalse h =>
          have hne : Monomial.cons 0 tail ≠ Monomial.cons 0 mon := fun heq => by
            cases heq
            exact h rfl
          rw [ite_eq_right hne, ite_eq_right h]
  | succ a' =>
      have hne0 : a' + 1 ≠ 0 := by omega0
      rw [ite_eq_right hne0]
      have hzero : ∀ mon : Monomial m,
          (if Monomial.cons (a' + 1) tail = Monomial.cons 0 mon then (1 : Int) else 0) = 0 := by
        intro mon
        have hne : Monomial.cons (a' + 1) tail ≠ Monomial.cons 0 mon := fun heq => by
          cases heq
        rw [ite_eq_right hne]
      rw [p.weightedSum_congr _ (fun _ => 0) hzero]
      have haux : ∀ terms : List (Term Int m), Terms.weightedSum (fun _ => (0 : Int)) terms = 0 := by
        intro terms
        induction terms with
        | nil => rfl
        | cons t rest ih =>
            change t.coefficient * 0 + Terms.weightedSum (fun _ => 0) rest = 0
            rw [ih]
            ring1
      exact haux p.terms

private theorem coefficient_mul_atom0_liftTail {m : Nat} (p : Sparse Int m) (a : Nat) (tail : Monomial m) :
    (Sparse.mul (Sparse.atom (0 : Fin (m + 1))) (liftTail p)).coefficient (.cons a tail) =
      if a = 1 then p.coefficient tail else 0 := by
  rw [Sparse.coefficient_eq_weightedSum, Sparse.weightedSum_mul]
  have hatom : (Sparse.atom (0 : Fin (m + 1)) : Sparse Int (m + 1)).terms =
      [⟨Monomial.atom (m + 1) 0, 1⟩] := rfl
  change Terms.weightedSum _ [⟨Monomial.atom (m + 1) 0, 1⟩] = _
  change (1 : Int) * (liftTail p).weightedSum _ + 0 = _
  rw [weightedSum_liftTail]
  have hone : ∀ v : Int, (1 : Int) * v + 0 = v := fun v => by ring1
  rw [hone]
  have haddAtom : ∀ mon : Monomial m,
      Monomial.add (Monomial.atom (m + 1) 0) (.cons 0 mon) = .cons 1 mon := by
    intro mon
    change Monomial.cons (1 + 0) (Monomial.add (Monomial.zero m) mon) = _
    rw [Monomial.zero_add]
  rw [p.weightedSum_congr _ (fun mon => if Monomial.cons a tail = .cons 1 mon then (1 : Int) else 0)
    (fun mon => by rw [haddAtom mon])]
  cases a with
  | zero =>
      have hne : (0 : Nat) ≠ 1 := by decide
      rw [ite_eq_right hne]
      have hzero : ∀ mon : Monomial m,
          (if Monomial.cons 0 tail = Monomial.cons 1 mon then (1 : Int) else 0) = 0 := by
        intro mon
        rw [ite_eq_right (fun h => by cases h)]
      rw [p.weightedSum_congr _ (fun _ => 0) hzero]
      have haux : ∀ terms : List (Term Int m), Terms.weightedSum (fun _ => (0 : Int)) terms = 0 := by
        intro terms
        induction terms with
        | nil => rfl
        | cons t rest ih =>
            change t.coefficient * 0 + Terms.weightedSum (fun _ => 0) rest = 0
            rw [ih]
            ring1
      exact haux p.terms
  | succ a' =>
      cases a' with
      | zero =>
          rw [ite_eq_left rfl, Sparse.coefficient_eq_weightedSum]
          apply p.weightedSum_congr
          intro mon
          cases decEq tail mon with
          | isTrue h =>
              subst h
              rw [ite_eq_left rfl, ite_eq_left rfl]
          | isFalse h =>
              have hne : Monomial.cons 1 tail ≠ Monomial.cons 1 mon := fun heq => by
                cases heq
                exact h rfl
              rw [ite_eq_right hne, ite_eq_right h]
      | succ a'' =>
          have hne : a'' + 2 ≠ 1 := by omega0
          rw [ite_eq_right hne]
          have hzero : ∀ mon : Monomial m,
              (if Monomial.cons (a'' + 2) tail = Monomial.cons 1 mon then (1 : Int) else 0) = 0 := by
            intro mon
            rw [ite_eq_right (fun h => by cases h)]
          rw [p.weightedSum_congr _ (fun _ => 0) hzero]
          have haux : ∀ terms : List (Term Int m), Terms.weightedSum (fun _ => (0 : Int)) terms = 0 := by
            intro terms
            induction terms with
            | nil => rfl
            | cons t rest ih =>
                change t.coefficient * 0 + Terms.weightedSum (fun _ => 0) rest = 0
                rw [ih]
                ring1
          exact haux p.terms

/-- Exact coefficient characterization of `elemSym m k`: `1` on zero-one monomials of degree `k`, else `0`. -/
public theorem coefficient_elemSym : ∀ (m k : Nat) (mon : Monomial m),
    (elemSym m k).coefficient mon =
      if isZeroOne mon && decide (totalDegree mon = k) then 1 else 0
  | 0, 0, .nil => rfl
  | 0, k + 1, .nil => by
      have hne : ¬ (0 = k + 1) := by omega0
      change (0 : Int) = if true && decide (0 = k + 1) then 1 else 0
      rw [decide_eq_false hne]
      rfl
  | m + 1, 0, .cons a tail => by
      change (Sparse.constant (1 : Int) : Sparse Int (m + 1)).coefficient (.cons a tail) = _
      rw [Sparse.coefficient_eq_weightedSum, Sparse.weightedSum_constant]
      have hone : ∀ v : Int, (1 : Int) * v = v := fun v => by ring1
      rw [hone]
      cases decEq (Monomial.cons a tail) (Monomial.zero (m + 1)) with
      | isTrue h =>
          rw [h, ite_eq_left rfl, totalDegree_zero]
          have hzo : isZeroOne (Monomial.zero (m + 1)) = true :=
            (isZeroOne_iff _).mpr (fun i => by rw [monGet_zero]; decide)
          rw [hzo]
          rfl
      | isFalse h =>
          rw [ite_eq_right h]
          have htd : totalDegree (Monomial.cons a tail) ≠ 0 := by
            intro h0
            apply h
            apply monomial_ext_get
            intro i
            rw [monGet_zero]
            have hle := monGet_le_totalDegree (Monomial.cons a tail) i
            rw [h0] at hle
            omega0
          rw [decide_eq_false htd]
          cases isZeroOne (Monomial.cons a tail) <;> rfl
  | m + 1, k + 1, .cons a tail => by
      change (Sparse.add (liftTail (elemSym m (k + 1)))
        (Sparse.mul (Sparse.atom 0) (liftTail (elemSym m k)))).coefficient (.cons a tail) = _
      rw [coefficient_add, coefficient_liftTail, coefficient_mul_atom0_liftTail]
      cases a with
      | zero =>
          rw [ite_eq_left rfl, ite_eq_right (by decide : (0 : Nat) ≠ 1)]
          have hadd0 : (elemSym m (k + 1)).coefficient tail + 0 = (elemSym m (k + 1)).coefficient tail := by ring1
          rw [hadd0, coefficient_elemSym m (k + 1) tail]
          change (if isZeroOne tail && decide (totalDegree tail = k + 1) then (1 : Int) else 0) =
            if (decide (0 ≤ 1) && isZeroOne tail) && decide (0 + totalDegree tail = k + 1) then 1 else 0
          rw [Nat.zero_add]
          rfl
      | succ a' =>
          cases a' with
          | zero =>
              rw [ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_left rfl]
              have hadd0 : (0 : Int) + (elemSym m k).coefficient tail = (elemSym m k).coefficient tail := by ring1
              rw [hadd0, coefficient_elemSym m k tail]
              change (if isZeroOne tail && decide (totalDegree tail = k) then (1 : Int) else 0) =
                if (decide (1 ≤ 1) && isZeroOne tail) && decide (1 + totalDegree tail = k + 1) then 1 else 0
              cases Nat.decEq (totalDegree tail) k with
              | isTrue heq =>
                  have heq1 : 1 + totalDegree tail = k + 1 := by omega0
                  rw [decide_eq_true heq, decide_eq_true heq1]
                  rfl
              | isFalse hne =>
                  have hne1 : ¬ (1 + totalDegree tail = k + 1) := by omega0
                  rw [decide_eq_false hne, decide_eq_false hne1]
                  cases isZeroOne tail <;> rfl
          | succ a'' =>
              have hne0 : a'' + 2 ≠ 0 := by omega0
              have hne1 : a'' + 2 ≠ 1 := by omega0
              rw [ite_eq_right hne0, ite_eq_right hne1]
              have hnotLe : ¬ (a'' + 2 ≤ 1) := by omega0
              change (0 : Int) + 0 = if (decide (a'' + 2 ≤ 1) && isZeroOne tail) && _ then 1 else 0
              rw [decide_eq_false hnotLe]
              rfl

public theorem elemSym_isSymmetric (m k : Nat) : IsSymmetric (elemSym m k) := by
  intro i j
  apply Sparse.ext
  intro mon
  rw [coefficient_rename_swapFin, coefficient_elemSym, coefficient_elemSym,
    isZeroOne_rename_swapFin, totalDegree_rename_gen]

public theorem elemSym_terms_spec (m k : Nat) :
    ∀ t ∈ (elemSym m k).terms, isZeroOne t.monomial = true ∧ totalDegree t.monomial = k ∧ t.coefficient = 1 := by
  intro t ht
  have hc := coefficient_of_mem_canonical (elemSym m k).canonical ht
  have hne : t.coefficient ≠ 0 := by
    have haux : ∀ {l : List (Term Int m)}, Terms.Canonical l → ∀ u ∈ l, u.coefficient ≠ 0 := by
      intro l
      induction l with
      | nil => intro _ _ hu; cases hu
      | cons a rest ih =>
          intro hcan u hu
          cases mem_cons.mp hu with
          | inl h => subst h; exact hcan.1
          | inr hr => exact ih hcan.2.2 u hr
    exact haux (elemSym m k).canonical t ht
  have hchar : Terms.coefficient t.monomial (elemSym m k).terms =
      if isZeroOne t.monomial && decide (totalDegree t.monomial = k) then 1 else 0 :=
    coefficient_elemSym m k t.monomial
  rw [hc] at hchar
  cases hcond : (isZeroOne t.monomial && decide (totalDegree t.monomial = k)) with
  | false =>
      rw [hcond] at hchar
      exact False.elim (hne hchar)
  | true =>
      rw [hcond] at hchar
      have hzo : isZeroOne t.monomial = true := by
        cases h1 : isZeroOne t.monomial with
        | true => rfl
        | false => rw [h1] at hcond; cases hcond
      have hdeg : totalDegree t.monomial = k := by
        rw [hzo] at hcond
        exact of_decide_eq_true hcond
      exact ⟨hzo, hdeg, hchar⟩

public theorem elemSym_leading_coeff (m k : Nat) (hk : k ≤ m) :
    (elemSym m k).coefficient (onesPrefix m k) = 1 := by
  rw [coefficient_elemSym, isZeroOne_onesPrefix m k, totalDegree_onesPrefix m k hk, decide_eq_true rfl]
  rfl

public theorem elemSym_monomials_le (m k : Nat) :
    ∀ t ∈ (elemSym m k).terms, t.monomial = onesPrefix m k ∨ Monomial.Less t.monomial (onesPrefix m k) := by
  intro t ht
  obtain ⟨hzo, hdeg, _⟩ := elemSym_terms_spec m k t ht
  exact onesPrefix_le_of_isZeroOne t.monomial hzo hdeg

/-! ## Cross-ring evaluation `evalCast` of `Sparse Int m` into any `CommRing K` -/

public section

/-- Evaluate a term list over `Int` inside any commutative ring `K` via `IntCast`. -/
@[expose] def termsEvalCast {K : Type} [CommRing K] {m : Nat} (env : Fin m → K) :
    List (Term Int m) → K
  | [] => 0
  | t :: rest => (t.coefficient : K) * t.monomial.eval env + termsEvalCast env rest

/-- Evaluate a sparse integer polynomial `p : Sparse Int m` inside any commutative ring `K`. -/
@[expose] def evalCast {K : Type} [CommRing K] {m : Nat} (p : Sparse Int m) (env : Fin m → K) : K :=
  termsEvalCast env p.terms

end

private theorem termsEvalCast_insert {K : Type} [CommRing K] {m : Nat}
    (env : Fin m → K) (t : Term Int m) (terms : List (Term Int m)) :
    termsEvalCast env (Terms.insert t terms) =
      (t.coefficient : K) * t.monomial.eval env + termsEvalCast env terms := by
  induction terms with
  | nil =>
      unfold Terms.insert
      cases decEq t.coefficient 0 with
      | isTrue h0 =>
          rw [ite_eq_left h0, h0]
          change (0 : K) = ((0 : Int) : K) * t.monomial.eval env + 0
          rw [IntCast.cast_zero]
          ring0
      | isFalse hne =>
          rw [ite_eq_right hne]
          rfl
  | cons a rest ih =>
      unfold Terms.insert
      cases decEq t.coefficient 0 with
      | isTrue h0 =>
          rw [ite_eq_left h0, h0, IntCast.cast_zero]
          ring0
      | isFalse hne =>
          rw [ite_eq_right hne]
          cases (inferInstance : Decidable (Monomial.Less t.monomial a.monomial)) with
          | isTrue hlt =>
              rw [ite_eq_left hlt]
              rfl
          | isFalse hnlt =>
              rw [ite_eq_right hnlt]
              cases decEq t.monomial a.monomial with
              | isTrue heq =>
                  rw [ite_eq_left heq]
                  cases decEq (t.coefficient + a.coefficient) 0 with
                  | isTrue hsum0 =>
                      rw [ite_eq_left hsum0]
                      have hcancel : (t.coefficient : K) + (a.coefficient : K) = 0 := by
                        rw [← IntCast.add, hsum0, IntCast.cast_zero]
                      change termsEvalCast env rest =
                        (t.coefficient : K) * t.monomial.eval env +
                          ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest)
                      rw [heq]
                      calc termsEvalCast env rest
                          = 0 * a.monomial.eval env + termsEvalCast env rest := by ring0
                        _ = ((t.coefficient : K) + (a.coefficient : K)) * a.monomial.eval env +
                              termsEvalCast env rest := by rw [hcancel]
                        _ = (t.coefficient : K) * a.monomial.eval env +
                              ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest) := by ring0
                  | isFalse hsumNe =>
                      rw [ite_eq_right hsumNe]
                      change ((t.coefficient + a.coefficient : Int) : K) * a.monomial.eval env +
                          termsEvalCast env rest =
                        (t.coefficient : K) * t.monomial.eval env +
                          ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest)
                      rw [heq, IntCast.add]
                      ring0
              | isFalse hneq =>
                  rw [ite_eq_right hneq]
                  change (a.coefficient : K) * a.monomial.eval env + termsEvalCast env (Terms.insert t rest) = _
                  rw [ih]
                  change (a.coefficient : K) * a.monomial.eval env +
                      ((t.coefficient : K) * t.monomial.eval env + termsEvalCast env rest) =
                    (t.coefficient : K) * t.monomial.eval env +
                      ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest)
                  ring0

private theorem termsEvalCast_accumulate {K : Type} [CommRing K] {m : Nat}
    (env : Fin m → K) (input acc : List (Term Int m)) :
    termsEvalCast env (Terms.accumulate input acc) = termsEvalCast env input + termsEvalCast env acc := by
  induction input generalizing acc with
  | nil =>
      change termsEvalCast env acc = 0 + termsEvalCast env acc
      ring0
  | cons a rest ih =>
      change termsEvalCast env (Terms.accumulate rest (Terms.insert a acc)) =
        ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest) + termsEvalCast env acc
      rw [ih, termsEvalCast_insert]
      ring0

private theorem termsEvalCast_multiplyTerm {K : Type} [CommRing K] {m : Nat}
    (env : Fin m → K) (t : Term Int m) (input acc : List (Term Int m)) :
    termsEvalCast env (Terms.multiplyTerm t input acc) =
      ((t.coefficient : K) * t.monomial.eval env) * termsEvalCast env input + termsEvalCast env acc := by
  induction input generalizing acc with
  | nil =>
      change termsEvalCast env acc = _ * 0 + termsEvalCast env acc
      ring0
  | cons a rest ih =>
      change termsEvalCast env (Terms.multiplyTerm t rest
          (Terms.insert ⟨Monomial.add t.monomial a.monomial, t.coefficient * a.coefficient⟩ acc)) = _
      rw [ih, termsEvalCast_insert]
      change ((t.coefficient : K) * t.monomial.eval env) * termsEvalCast env rest +
          (((t.coefficient * a.coefficient : Int) : K) * (Monomial.add t.monomial a.monomial).eval env +
            termsEvalCast env acc) =
        ((t.coefficient : K) * t.monomial.eval env) *
          ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest) + termsEvalCast env acc
      rw [IntCast.intCast_mul, Monomial.eval_add]
      ring0

private theorem termsEvalCast_multiply {K : Type} [CommRing K] {m : Nat}
    (env : Fin m → K) (left right acc : List (Term Int m)) :
    termsEvalCast env (Terms.multiply left right acc) =
      termsEvalCast env left * termsEvalCast env right + termsEvalCast env acc := by
  induction left generalizing acc with
  | nil =>
      change termsEvalCast env acc = 0 * termsEvalCast env right + termsEvalCast env acc
      ring0
  | cons a rest ih =>
      change termsEvalCast env (Terms.multiply rest right (Terms.multiplyTerm a right acc)) = _
      rw [ih, termsEvalCast_multiplyTerm]
      change termsEvalCast env rest * termsEvalCast env right +
          (((a.coefficient : K) * a.monomial.eval env) * termsEvalCast env right + termsEvalCast env acc) =
        ((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest) * termsEvalCast env right +
          termsEvalCast env acc
      ring0

public theorem evalCast_zero {K : Type} [CommRing K] {m : Nat} (env : Fin m → K) :
    evalCast (Sparse.zero : Sparse Int m) env = 0 := rfl

public theorem evalCast_ofTerms {K : Type} [CommRing K] {m : Nat}
    (terms : List (Term Int m)) (env : Fin m → K) :
    evalCast (Sparse.ofTerms terms) env = termsEvalCast env terms := by
  change termsEvalCast env (Terms.accumulate terms []) = termsEvalCast env terms
  rw [termsEvalCast_accumulate]
  change termsEvalCast env terms + 0 = termsEvalCast env terms
  ring0

public theorem evalCast_constant {K : Type} [CommRing K] {m : Nat} (c : Int) (env : Fin m → K) :
    evalCast (Sparse.constant c : Sparse Int m) env = (c : K) := by
  unfold Sparse.constant
  rw [evalCast_ofTerms]
  change (c : K) * (Monomial.zero m).eval env + 0 = (c : K)
  rw [Monomial.eval_zero]
  ring0

private theorem intCast_one {K : Type} [CommRing K] : ((1 : Int) : K) = 1 :=
  (AddGroupWithOne.intCast_ofNat 1).trans
    ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))

public theorem evalCast_atom {K : Type} [CommRing K] {m : Nat} (i : Fin m) (env : Fin m → K) :
    evalCast (Sparse.atom i : Sparse Int m) env = env i := by
  unfold Sparse.atom
  rw [evalCast_ofTerms]
  change ((1 : Int) : K) * (Monomial.atom m i).eval env + 0 = env i
  rw [intCast_one, Monomial.eval_atom]
  ring0

public theorem evalCast_add {K : Type} [CommRing K] {m : Nat}
    (p q : Sparse Int m) (env : Fin m → K) :
    evalCast (Sparse.add p q) env = evalCast p env + evalCast q env := by
  change termsEvalCast env (Terms.merge p.terms q.terms) = _
  rw [Terms.merge_eq_accumulate p.canonical q.canonical]
  exact termsEvalCast_accumulate env p.terms q.terms

public theorem evalCast_neg {K : Type} [CommRing K] {m : Nat}
    (p : Sparse Int m) (env : Fin m → K) :
    evalCast (Sparse.neg p) env = -(evalCast p env) := by
  unfold Sparse.neg
  rw [evalCast_ofTerms]
  have haux : ∀ terms : List (Term Int m),
      termsEvalCast env (terms.map fun t => ⟨t.monomial, -t.coefficient⟩) = -(termsEvalCast env terms) := by
    intro terms
    induction terms with
    | nil => change (0 : K) = -0; ring0
    | cons a rest ih =>
        change ((Int.neg a.coefficient : Int) : K) * a.monomial.eval env +
            termsEvalCast env (rest.map fun t => ⟨t.monomial, -t.coefficient⟩) =
          -((a.coefficient : K) * a.monomial.eval env + termsEvalCast env rest)
        rw [IntCast.neg, ih]
        ring0
  exact haux p.terms

public theorem evalCast_sub {K : Type} [CommRing K] {m : Nat}
    (p q : Sparse Int m) (env : Fin m → K) :
    evalCast (Sparse.sub p q) env = evalCast p env - evalCast q env := by
  unfold Sparse.sub
  rw [evalCast_add, evalCast_neg]
  ring0

public theorem evalCast_mul {K : Type} [CommRing K] {m : Nat}
    (p q : Sparse Int m) (env : Fin m → K) :
    evalCast (Sparse.mul p q) env = evalCast p env * evalCast q env := by
  change termsEvalCast env (Terms.multiplyBalanced p.terms q.terms) = _
  rw [Terms.multiplyBalanced_hom Eq (0 : K) (· + ·) (fun _ => rfl) Eq.symm Eq.trans
    (fun h1 h2 => congrArg₂ (· + ·) h1 h2) add_zero add_assoc add_comm
    (termsEvalCast env) rfl (termsEvalCast_accumulate env)
    (fun t rs => ((t.coefficient : K) * t.monomial.eval env) * termsEvalCast env rs)
    (termsEvalCast_multiplyTerm env) p.terms q.terms q.canonical]
  rw [termsEvalCast_multiply]
  change evalCast p env * evalCast q env + 0 = _
  ring0

public theorem evalCast_pow {K : Type} [CommRing K] {m : Nat}
    (p : Sparse Int m) (env : Fin m → K) :
    ∀ n : Nat, evalCast (Sparse.pow p n) env = (evalCast p env) ^ n
  | 0 => by
      change evalCast (Sparse.constant 1) env = (evalCast p env) ^ 0
      rw [evalCast_constant, intCast_one, pow_zero]
  | n + 1 => by
      change evalCast (Sparse.mul p (Sparse.pow p n)) env = (evalCast p env) ^ (n + 1)
      rw [evalCast_mul, evalCast_pow p env n, pow_succ]
      ring0

public theorem evalCast_liftTail {K : Type} [CommRing K] {m : Nat}
    (p : Sparse Int m) (env : Fin (m + 1) → K) :
    evalCast (liftTail p) env = evalCast p (fun i => env i.succ) := by
  have haux : ∀ terms : List (Term Int m),
      termsEvalCast env (terms.map fun t => ⟨.cons 0 t.monomial, t.coefficient⟩) =
        termsEvalCast (fun i => env i.succ) terms := by
    intro terms
    induction terms with
    | nil => rfl
    | cons a rest ih =>
        change (a.coefficient : K) * (env 0 ^ 0 * a.monomial.eval (fun i => env i.succ)) +
            termsEvalCast env (rest.map fun t => ⟨.cons 0 t.monomial, t.coefficient⟩) =
          (a.coefficient : K) * a.monomial.eval (fun i => env i.succ) +
            termsEvalCast (fun i => env i.succ) rest
        rw [pow_zero, one_mul, ih]
  exact haux p.terms

public theorem evalCast_compose {K : Type} [CommRing K] {s t : Nat}
    (p : Sparse Int s) (coords : Fin s → Sparse Int t) (env : Fin t → K) :
    evalCast (Sparse.compose p coords) env = evalCast p (fun i => evalCast (coords i) env) := by
  have hmon : ∀ {a : Nat} (mon : Monomial a) (cs : Fin a → Sparse Int t),
      evalCast (Monomial.compose mon cs) env = mon.eval (fun i => evalCast (cs i) env) := by
    intro a mon
    induction mon with
    | nil =>
        intro _
        exact (evalCast_constant 1 env).trans intCast_one
    | cons e tail ih =>
        intro cs
        change evalCast (Sparse.mul (Sparse.pow (cs 0) e) (Monomial.compose tail (fun j => cs j.succ))) env =
          (evalCast (cs 0) env) ^ e * tail.eval (fun j => evalCast (cs j.succ) env)
        rw [evalCast_mul, evalCast_pow, ih]
  have hterms : ∀ terms : List (Term Int s),
      evalCast (Terms.compose coords terms) env = termsEvalCast (fun i => evalCast (coords i) env) terms := by
    intro terms
    induction terms with
    | nil => exact (evalCast_constant 0 env).trans IntCast.cast_zero
    | cons a rest ih =>
        change evalCast (Sparse.add (Sparse.mul (Sparse.constant a.coefficient) (Monomial.compose a.monomial coords))
            (Terms.compose coords rest)) env = _
        rw [evalCast_add, evalCast_mul, evalCast_constant, hmon, ih]
        rfl
  exact hterms p.terms

public theorem evalCast_rename {K : Type} [CommRing K] {s t : Nat}
    (p : Sparse Int s) (f : Fin s → Fin t) (env : Fin t → K) :
    evalCast (p.rename f) env = evalCast p (fun i => env (f i)) := by
  unfold Sparse.rename
  rw [evalCast_ofTerms]
  have haux : ∀ terms : List (Term Int s),
      termsEvalCast env (Terms.renamed terms f) = termsEvalCast (fun i => env (f i)) terms := by
    intro terms
    induction terms with
    | nil => rfl
    | cons a rest ih =>
        change (a.coefficient : K) * (Monomial.rename a.monomial f).eval env +
            termsEvalCast env (Terms.renamed rest f) =
          (a.coefficient : K) * a.monomial.eval (fun i => env (f i)) +
            termsEvalCast (fun i => env (f i)) rest
        rw [Monomial.eval_rename, ih]
  exact haux p.terms

public theorem evalCast_congr {K : Type} [CommRing K] {m : Nat}
    (p : Sparse Int m) {e1 e2 : Fin m → K} (h : ∀ i, e1 i = e2 i) :
    evalCast p e1 = evalCast p e2 := by
  have haux : ∀ terms : List (Term Int m), termsEvalCast e1 terms = termsEvalCast e2 terms := by
    intro terms
    induction terms with
    | nil => rfl
    | cons a rest ih =>
        change (a.coefficient : K) * a.monomial.eval e1 + termsEvalCast e1 rest =
          (a.coefficient : K) * a.monomial.eval e2 + termsEvalCast e2 rest
        rw [Monomial.eval_congr a.monomial e1 e2 h, ih]
  exact haux p.terms

end Purelib.Polynomial.Symmetric.Basic
