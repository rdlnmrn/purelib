module

public import Purelib.LinearAlgebra.LinearProgramming.Pivot
import Purelib.LinearAlgebra.LinearProgramming.StandardForm
import Purelib.Data.Fin.Minimum
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Lexicographic order, symbolic right-hand sides, and unique minimum-ratio pivot selection. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin

variable {s : Nat}

/-- Coordinatewise equality of finite coefficient families. -/
@[expose] def lexEq (a b : Fin s → Rational) : Prop := ∀ i, a i = b i

/-- At the first differing coordinate the left family has smaller value. -/
@[expose] def lexLt (a b : Fin s → Rational) : Prop :=
  ∃ i, a i < b i ∧ ∀ j : Fin s, j.val < i.val → a j = b j

/-- The leading nonzero coefficient is positive. -/
@[expose] def lexPos (v : Fin s → Rational) : Prop := lexLt (fun _ => 0) v

namespace LexOrder

variable {a b c : Fin s → Rational}

set_option genInjectivity false in
/-- A comparison retains the first strict inequality or equality at every finite coordinate. -/
inductive Comparison (a b : Fin s → Rational) where
  /-- The first differing coordinate is smaller on the left. -/
  | less (lt : lexLt a b)
  /-- All coordinates agree. -/
  | equal (eq : lexEq a b)
  /-- The first differing coordinate is larger on the left. -/
  | greater (gt : lexLt b a)

/-- Scan all finite positions for the least unequal coordinate and compare its two rational values. -/
def compare (a b : Fin s → Rational) : Comparison a b :=
  match Minimum.first (fun i => a i ≠ b i) with
  | .absent excluded => .equal (fun j => by
      by_cases eq : a j = b j
      · exact eq
      · exact (excluded j eq).elim)
  | .found i ne least =>
    have before (j : Fin s) (lt : j.val < i.val) : a j = b j := by
      by_cases eq : a j = b j
      · exact eq
      · exact (Nat.not_le_of_lt lt (least j eq)).elim
    if lt : a i < b i then .less ⟨i, lt, before⟩
    else .greater ⟨i, lt_of_le_of_ne (le_of_not_gt lt) ne.symm, fun j h => (before j h).symm⟩

/-- Two strict comparisons compose at the earlier of their two leading differences. -/
theorem trans (ab : lexLt a b) (bc : lexLt b c) : lexLt a c := by
  obtain ⟨i, lt, left⟩ := ab
  obtain ⟨j, gt, right⟩ := bc
  rcases Nat.lt_trichotomy i.val j.val with less | equal | greater
  · exact ⟨i, lt.trans_eq (right i less), fun k h => (left k h).trans (right k (Nat.lt_trans h less))⟩
  · have eq := Fin.ext equal
    subst j
    exact ⟨i, lt.trans gt, fun k h => (left k h).trans (right k h)⟩
  · exact ⟨j, (left j greater).trans_lt gt, fun k h => (left k (Nat.lt_trans h greater)).trans (right k h)⟩

/-- A strict first difference is incompatible with equality in every coordinate. -/
theorem distinct (lt : lexLt a b) (eq : lexEq a b) : False := by
  obtain ⟨i, hi, _⟩ := lt
  exact hi.ne (eq i)

/-- Strict lexicographic comparison never relates a family to itself. -/
theorem irrefl (a : Fin s → Rational) : ¬lexLt a a := fun h => distinct h (fun _ => rfl)

instance (a b : Fin s → Rational) : Decidable (lexLt a b) :=
  match compare a b with
  | .less h => .isTrue h
  | .equal h => .isFalse (fun lt => distinct lt h)
  | .greater h => .isFalse (fun lt => irrefl a (trans lt h))

instance (a b : Fin s → Rational) : Decidable (lexEq a b) :=
  match compare a b with
  | .less h => .isFalse (fun eq => distinct h eq)
  | .equal h => .isTrue h
  | .greater h => .isFalse (fun eq => distinct h (fun i => (eq i).symm))

instance (a : Fin s → Rational) : Decidable (lexPos a) :=
  inferInstanceAs (Decidable (lexLt (fun _ => 0) a))

/-- Transport strict comparison along pointwise coordinate equalities. -/
theorem congr {a' b' : Fin s → Rational} (left : lexEq a a') (right : lexEq b b')
    (h : lexLt a b) : lexLt a' b' := by
  obtain ⟨i, lt, before⟩ := h
  exact ⟨i, (left i).symm.trans_lt (lt.trans_eq (right i)),
    fun j hj => (left j).symm.trans ((before j hj).trans (right j))⟩

/-- Positive rational scaling preserves strict lexicographic order. -/
theorem scale {d : Rational} (positive : 0 < d) (h : lexLt a b) :
    lexLt (fun i => d * a i) (fun i => d * b i) := by
  obtain ⟨i, lt, before⟩ := h
  exact ⟨i, Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive lt,
    fun j hj => congrArg (fun v => d * v) (before j hj)⟩

/-- A positive multiple of a lexicographically positive row stays positive. -/
theorem scale_pos {d : Rational} (positive : 0 < d) (h : lexPos a) : lexPos (fun i => d * a i) :=
  congr (fun _ => Purelib.Data.Rat.Fraction.Field.mul_zero_direct d) (fun _ => rfl) (scale positive h)

/-- Adding the same coordinate family preserves the first strict comparison. -/
theorem translate (v : Fin s → Rational) (h : lexLt a b) :
    lexLt (fun i => a i + v i) (fun i => b i + v i) := by
  obtain ⟨i, lt, before⟩ := h
  exact ⟨i, Order.Arithmetic.add_lt_add_right_direct lt (v i),
    fun j hj => congrArg (fun t => t + v j) (before j hj)⟩

/-- Subtracting the smaller family from the larger one yields a lexicographically positive family. -/
theorem sub_pos (h : lexLt a b) : lexPos (fun i => b i - a i) :=
  congr (fun i => show a i + -a i = 0 by ring1) (fun i => show b i + -a i = b i - a i by ring1)
    (translate (fun i => -a i) h)

/-- The sum of two lexicographically positive families is positive. -/
theorem add_pos (ha : lexPos a) (hb : lexPos b) : lexPos (fun i => a i + b i) :=
  trans hb (congr (fun i => Purelib.Data.Rat.Fraction.zero_add (b i)) (fun _ => rfl) (translate b ha))

/-- The constant coefficient of a lexicographically positive perturbation is nonnegative. -/
theorem first_nonnegative {v : Fin (s + 1) → Rational} (positive : lexPos v) : 0 ≤ v 0 := by
  obtain ⟨i, lt, before⟩ := positive
  by_cases atZero : i.val = 0
  · exact (show i = 0 from Fin.ext atZero) ▸ lt.le
  · exact (before 0 (Nat.pos_of_ne_zero atZero)).le

end LexOrder

/-- The first coefficient is the unperturbed value and the remaining coefficients multiply successive powers. -/
abbrev LexRHS (m : Nat) := Fin m → Fin (m + 1) → Rational

namespace LexRHS

open LexOrder

variable {m : Nat}

/-- Start the perturbation at the supplied values followed by the identity matrix. -/
@[expose] def initial (b : Fin m → Rational) : LexRHS m :=
  fun i => Fin.cases (b i) (fun k => if k = i then 1 else 0)

/-- Every nonnegative initial right-hand side gives a strictly positive symbolic row. -/
theorem initial_pos (b : Fin m → Rational) (nonnegative : ∀ i, 0 ≤ b i) (i : Fin m) : lexPos (initial b i) := by
  by_cases pos : 0 < b i
  · exact ⟨0, pos, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · have zero := le_antisymm (le_of_not_gt pos) (nonnegative i)
    refine ⟨i.succ, ?_, ?_⟩
    · change 0 < if i = i then (1 : Rational) else 0
      rw [ite_eq_left rfl]; decide +kernel
    · intro j
      refine Fin.cases (fun _ => zero.symm) (fun k before => ?_) j
      change 0 = if k = i then (1 : Rational) else 0
      exact (ite_eq_right (fun eq => Nat.lt_irrefl _ (eq ▸ before))).symm

/-- Apply the matrix of nonconstant coefficients to a column vector. -/
@[expose] def action (U : LexRHS m) (v : Fin m → Rational) (i : Fin m) : Rational :=
  dot (fun k => U i k.succ) v

set_option genInjectivity false in
/-- An explicit two-sided inverse for the action of the nonconstant coefficients. -/
structure Inverse (U : LexRHS m) where
  /-- Recover an input column from its image. -/
  recover : (Fin m → Rational) → Fin m → Rational
  /-- Recovery respects equality of corresponding entries. -/
  congr : ∀ {x y}, (∀ i, x i = y i) → ∀ i, recover x i = recover y i
  /-- Recovery after applying the suffix yields the original input. -/
  left : ∀ x i, recover (action U x) i = x i
  /-- Applying the suffix after recovery yields the original target. -/
  right : ∀ x i, action U (recover x) i = x i

/-- The identity suffix starts with the identity recovery map. -/
def initialInverse (b : Fin m → Rational) : Inverse (initial b) :=
  { recover := id, congr := fun h => h
    left := fun x i => dot_unit_left i x, right := fun x i => dot_unit_left i x }

/-- Perform the same elementary pivot on every perturbation coefficient, including the constant term. -/
@[expose] def pivot (U : LexRHS m) (c : Fin m → Rational) (l : Fin m) : LexRHS m :=
  fun i k => Pivot.apply c l (fun t => U t k) i

private theorem action_pivot (U : LexRHS m) (c : Fin m → Rational) (l : Fin m) (x : Fin m → Rational) (i : Fin m) :
    action (pivot U c l) x i = Pivot.apply c l (action U x) i :=
  Pivot.linearCombination (fun k j => U k j.succ) c l i x

/-- Compose recovery with the inverse elementary pivot while retaining both exact inverse laws. -/
def Inverse.pivot {U : LexRHS m} (inv : Inverse U) (c : Fin m → Rational) (l : Fin m) (nz : c l ≠ 0) :
    Inverse (LexRHS.pivot U c l) :=
  { recover := fun x => inv.recover (Pivot.undo c l x)
    congr := fun h => inv.congr (Pivot.undo_congr c l h)
    left := fun x i => (inv.congr (fun k =>
      (Pivot.undo_congr c l (action_pivot U c l x) k).trans (Pivot.undo_apply c l nz (action U x) k)) i).trans
        (inv.left x i)
    right := fun x i => (action_pivot U c l _ i).trans
      ((Pivot.apply_congr c l (inv.right (Pivot.undo c l x)) i).trans (Pivot.apply_undo c l nz x i)) }

/-- Scaled rows at distinct positions cannot coincide when the suffix is invertible and the first scalar is nonzero. -/
theorem Inverse.ratios_distinct {U : LexRHS m} (inv : Inverse U) {i j : Fin m} (different : i ≠ j)
    {a b : Rational} (nz : a ≠ 0)
    (equal : lexEq (fun k => a * U i k) (fun k => b * U j k)) : False := by
  let unit := fun k : Fin m => if k = i then (1 : Rational) else 0
  let x := inv.recover unit
  have equality : a * action U x i = b * action U x j := by
    calc
      _ = sumFin (fun k => (a * U i k.succ) * x k) :=
        (sumFin_mul_left _ _).symm.trans (sumFin_congr fun k => (Purelib.Data.Rat.Fraction.mul_assoc _ _ _).symm)
      _ = sumFin (fun k => (b * U j k.succ) * x k) :=
        sumFin_congr fun k => congrArg (fun v => v * x k) (equal k.succ)
      _ = _ := (sumFin_congr fun k => Purelib.Data.Rat.Fraction.mul_assoc _ _ _).trans (sumFin_mul_left _ _)
  have hi : action U x i = 1 := (inv.right unit i).trans (ite_eq_left rfl)
  have hj : action U x j = 0 := (inv.right unit j).trans (ite_eq_right (Ne.symm different))
  rw [hi, hj, mul_one, Purelib.Data.Rat.Fraction.Field.mul_zero_direct] at equality
  exact nz equality

variable (U : LexRHS m) (c : Fin m → Rational)

/-- Normalize the full symbolic right-hand side by its entering coefficient. -/
@[expose] def ratio (i : Fin m) (k : Fin (m + 1)) : Rational := (c i)⁻¹ * U i k

set_option genInjectivity false in
/-- An eligible row whose ratio is strictly smaller than every other eligible row's ratio. -/
structure LeavingRow where
  /-- The selected row of the actual tableau. -/
  index : Fin m
  /-- Its entering coefficient is positive. -/
  positive : 0 < c index
  /-- Every other eligible row has strictly larger symbolic ratio. -/
  strict : ∀ j, j ≠ index → 0 < c j → lexLt (ratio U c index) (ratio U c j)

private def before (i j : Fin m) : Prop := lexLt (ratio U c i) (ratio U c j) ∨ lexEq (ratio U c i) (ratio U c j)

private instance : DecidableRel (before U c) :=
  fun _ _ => inferInstanceAs (Decidable (lexLt _ _ ∨ lexEq _ _))

private theorem total (i j : Fin m) : before U c i j ∨ before U c j i := by
  cases LexOrder.compare (ratio U c i) (ratio U c j) with
  | less h => exact .inl (.inl h)
  | equal h => exact .inl (.inr h)
  | greater h => exact .inr (.inl h)

private theorem transitive (i j k : Fin m) (h : before U c i j) (g : before U c j k) : before U c i k := by
  rcases h with lt | eq
  · rcases g with lt' | eq'
    · exact .inl (LexOrder.trans lt lt')
    · exact .inl (LexOrder.congr (fun _ => rfl) eq' lt)
  · rcases g with lt' | eq'
    · exact .inl (LexOrder.congr (fun t => (eq t).symm) (fun _ => rfl) lt')
    · exact .inr (fun t => (eq t).trans (eq' t))

/-- Compute the strictly least eligible ratio from an invertible perturbation suffix. -/
def leavingRow (inv : Inverse U) (available : ∃ i, 0 < c i) : LeavingRow U c :=
  match Minimum.choose (fun i => 0 < c i) (before U c) (total U c) (transitive U c) with
  | .absent excluded => False.elim (available.elim (fun i pos => excluded i pos))
  | .found i positive least => ⟨i, positive, fun j ne hj =>
      (least j hj).elim id (fun equal => (inv.ratios_distinct (Ne.symm ne)
        (Order.Field.inv_pos_direct positive).ne' equal).elim)⟩

variable {U c}

/-- The minimum-ratio row is unique. -/
theorem LeavingRow.unique (a b : LeavingRow U c) : a.index = b.index := by
  by_cases same : a.index = b.index
  · exact same
  · exact (LexOrder.irrefl _ (LexOrder.trans (a.strict _ (Ne.symm same) b.positive)
      (b.strict _ same a.positive))).elim

private theorem ratio_div (i : Fin m) (k : Fin (m + 1)) : ratio U c i k = U i k / c i :=
  (Fraction.mul_comm _ _).trans (Field.div_eq_mul_inv_direct _ _).symm

private theorem unscale (j : Fin m) (pos : 0 < c j) (k : Fin (m + 1)) : c j * ratio U c j k = U j k := by
  change c j * ((c j)⁻¹ * U j k) = _
  rw [← Fraction.mul_assoc, Fraction.Field.mul_inv_cancel _ pos.ne', Fraction.one_mul]

/-- Pivoting the unique least ratio preserves strict lexicographic positivity of every row. -/
theorem LeavingRow.pivot_pos (l : LeavingRow U c) (positive : ∀ i, lexPos (U i))
    (i : Fin m) : lexPos (pivot U c l.index i) := by
  have scaled : lexPos (ratio U c l.index) := LexOrder.scale_pos (Order.Field.inv_pos_direct l.positive) (positive _)
  by_cases atLeave : i = l.index
  · subst i
    apply LexOrder.congr (fun _ => rfl) _ scaled
    intro k
    exact (ratio_div _ k).trans (ite_eq_left rfl).symm
  · have equation (k : Fin (m + 1)) : pivot U c l.index i k = U i k - c i * ratio U c l.index k := by
      change (if i = l.index then _ else _ - _ * (_ / _)) = _
      rw [ite_eq_right atLeave, ratio_div]
    apply LexOrder.congr (fun _ => rfl) (fun k => (equation k).symm)
    rcases lt_trichotomy (c i) 0 with neg | zero | pos
    · have coeff := Order.Arithmetic.neg_lt_neg_direct neg
      rw [show -(0 : Rational) = 0 by decide +kernel] at coeff
      apply LexOrder.congr (fun _ => rfl) _ (LexOrder.add_pos (positive i) (LexOrder.scale_pos coeff scaled))
      intro k
      change U i k + -(c i) * ratio U c l.index k = _
      ring1
    · apply LexOrder.congr (fun _ => rfl) _ (positive i)
      intro k
      change U i k = U i k - c i * ratio U c l.index k
      rw [zero, Fraction.Field.zero_mul_direct, Purelib.Algebra.Ring.Normalization.sub_zero]
    · have strict := LexOrder.scale pos (l.strict i atLeave pos)
      exact LexOrder.sub_pos (LexOrder.congr (fun _ => rfl) (unscale i pos) strict)

/-- Strict positivity of the other eligible rows after a positive pivot forces the pivot row to be the strict
ratio minimum. This recognizes the inverse edge of an already feasible symbolic exchange. -/
def leaving_of_positive_pivot (U : LexRHS m) (c : Fin m → Rational) (l : Fin m) (positive : 0 < c l)
    (after : ∀ j, j ≠ l → 0 < c j → lexPos (pivot U c l j)) : LeavingRow U c :=
  ⟨l, positive, fun j different pos => by
    have equation (k : Fin (m + 1)) :
        pivot U c l j k = U j k - c j * ratio U c l k := by
      change (if j = l then _ else _ - _ * (_ / _)) = _
      rw [ite_eq_right different, ratio_div]
    have step := LexOrder.translate (fun k => c j * ratio U c l k) (after j different pos)
    have strict : lexLt (fun k => c j * ratio U c l k) (U j) := by
      apply LexOrder.congr (fun k => Fraction.zero_add _) _ step
      intro k
      change pivot U c l j k + c j * ratio U c l k = U j k
      rw [equation]; ring1
    apply LexOrder.congr _ (fun _ => rfl) (LexOrder.scale (Order.Field.inv_pos_direct pos) strict)
    intro k
    change (c j)⁻¹ * (c j * ratio U c l k) = ratio U c l k
    rw [← Fraction.mul_assoc, Field.inv_mul_cancel _ pos.ne', Fraction.one_mul]⟩

/-- The row recognized by positivity is the supplied pivot row. -/
theorem leaving_of_positive_pivot_index (U : LexRHS m) (c : Fin m → Rational) (l : Fin m) (positive : 0 < c l)
    (after : ∀ j, j ≠ l → 0 < c j → lexPos (pivot U c l j)) :
    (leaving_of_positive_pivot U c l positive after).index = l := (rfl)

/-- For a strictly positive symbolic right-hand side, a positive pivot preserves strict positivity everywhere
precisely when its row attains the strict lexicographic minimum ratio. -/
theorem pivot_pos_iff (U : LexRHS m) (c : Fin m → Rational) (l : Fin m)
    (positive : ∀ i, lexPos (U i)) (pos : 0 < c l) :
    (∀ j, lexPos (pivot U c l j)) ↔ (∀ j, j ≠ l → 0 < c j → lexLt (ratio U c l) (ratio U c j)) :=
  ⟨fun after => (leaving_of_positive_pivot U c l pos (fun j _ _ => after j)).strict,
    fun strict => (⟨l, pos, strict⟩ : LeavingRow U c).pivot_pos positive⟩

end LexRHS

end Purelib.LinearAlgebra.LinearProgramming

end
