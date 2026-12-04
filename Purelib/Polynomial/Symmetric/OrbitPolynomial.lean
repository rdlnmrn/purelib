module

public import Purelib.Algebra.Ring.Int
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Multivariate.Monomial
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Symmetric.Basic
public import Purelib.Polynomial.Symmetric.Reduction
public import Purelib.Polynomial.Symmetric.Vieta
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exact integer orbit polynomials and symmetric orbit sums

Given an ascending integer polynomial `Q(X)` of degree `m` with leading
coefficient `a₀` and any transposition-closed finite list `O` of structural
integer weight vectors `IntVec m` (size `L = O.length`):
- `orbitSymPoly O` constructs the coefficients of `∏_{w ∈ O} (X - ∑ w_r X_r)`
  as symmetric multivariate polynomials in `Sparse Int m`;
- `orbitIntPoly Q m O` evaluates those symmetric coefficients via `Vieta` to
  produce the exact integer polynomial `R_O(X) = a₀^L ∏_{w ∈ O} (X - ∑ w_r α_r) ∈ ℤ[X]`;
- `exists_orbit_approx_vieta` bridges approximate roots `α` of `Q` to
  approximate Vieta relations for `R_O` at the orbit points `γ_w = ∑ w_r α_r`;
- `sumEvalPoly L F` builds the symmetric polynomial `∑_{j : Fin L} F(Y_j)`;
- `subsetVecs m` (`{0, 1}^m`) and `boxVecs d m` (`{-d, ..., d}^m`) supply
  ready-made `OrbitClosed` families (and `filter` preserves `OrbitClosed`).
-/

namespace Purelib.Polynomial.Symmetric.OrbitPolynomial

open Purelib.Algebra.Ring
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.List.Membership (mem_cons)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Transcendence.HermiteDivisibility (coeff)
open Purelib.Polynomial.Ascending.Integer.Basic (eval)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.Reduction
open Purelib.Polynomial.Symmetric.Vieta

/-! ## Structural integer weight vectors `IntVec m` (quotient- and funext-free) -/

public section

set_option genInjectivity false in
/-- Structural finite integer weight vector of length `m`. -/
inductive IntVec : Nat → Type where
  /-- Empty integer weight vector in zero coordinates. -/
  | nil : IntVec 0
  /-- Prepend a head integer weight onto an `m`-coordinate tail vector. -/
  | cons {m : Nat} (head : Int) (tail : IntVec m) : IntVec (m + 1)
  deriving @[expose] DecidableEq

constructive_injectivity IntVec

/-- Read coordinate `i : Fin m` of an `IntVec m`. -/
@[expose] def IntVec.get : {m : Nat} → IntVec m → Fin m → Int
  | 0, .nil, i => Fin.elim0 i
  | _ + 1, .cons a tail, i => Fin.cases a (fun j => tail.get j) i

/-- Construct an `IntVec m` from a function `Fin m → Int`. -/
@[expose] def IntVec.ofFn : {m : Nat} → (Fin m → Int) → IntVec m
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (IntVec.ofFn (fun j => f j.succ))

/-- Swap coordinates `i` and `j` of an `IntVec m`. -/
@[expose] def IntVec.swap {m : Nat} (i j : Fin m) (v : IntVec m) : IntVec m :=
  IntVec.ofFn (fun r => v.get (swapFin i j r))

/-- The all-zero weight vector of length `m`. -/
@[expose] def IntVec.zero : (m : Nat) → IntVec m
  | 0 => .nil
  | m + 1 => .cons 0 (IntVec.zero m)

/-- Constructive inductive permutation relation on finite lists. -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  /-- The empty list is a permutation of itself. -/
  | nil : ListPerm [] []
  /-- Prepending the same element preserves list permutation. -/
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  /-- Swapping two adjacent head elements yields a permutation. -/
  | swap (x y : α) (l : List α) : ListPerm (x :: y :: l) (y :: x :: l)
  /-- Transitivity of finite list permutation. -/
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

/-- A list of weight vectors `IntVec m` is orbit-closed when every coordinate
transposition permutes it. -/
@[expose] def OrbitClosed {m : Nat} (O : List (IntVec m)) : Prop :=
  ∀ i j : Fin m, ListPerm (O.map (IntVec.swap i j)) O

end

public theorem intVec_get_ofFn : ∀ {m : Nat} (f : Fin m → Int) (i : Fin m),
    (IntVec.ofFn f).get i = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => Fin.cases rfl (fun j => intVec_get_ofFn (fun k => f k.succ) j) i

public theorem intVec_ext_get : ∀ {m : Nat} {a b : IntVec m},
    (∀ i : Fin m, a.get i = b.get i) → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons x tx, .cons y ty, h => by
      have h0 : x = y := h 0
      have ht : tx = ty := intVec_ext_get (fun j => h j.succ)
      rw [h0, ht]

public theorem intVec_get_swap {m : Nat} (i j : Fin m) (v : IntVec m) (r : Fin m) :
    (v.swap i j).get r = v.get (swapFin i j r) :=
  intVec_get_ofFn _ r

public theorem intVec_swap_involutive {m : Nat} (i j : Fin m) (v : IntVec m) :
    (v.swap i j).swap i j = v := by
  apply intVec_ext_get
  intro r
  rw [intVec_get_swap, intVec_get_swap, swapFin_involutive]

public theorem intVec_swap_self {m : Nat} (i : Fin m) (v : IntVec m) :
    v.swap i i = v := by
  apply intVec_ext_get
  intro r
  rw [intVec_get_swap]
  cases decEq r i with
  | isTrue h => subst h; rw [swapFin_left]
  | isFalse h => rw [swapFin_other h h]

public theorem intVec_swap_comm {m : Nat} (i j : Fin m) (v : IntVec m) :
    v.swap i j = v.swap j i := by
  apply intVec_ext_get
  intro r
  rw [intVec_get_swap, intVec_get_swap]
  cases decEq r i with
  | isTrue h => subst h; rw [swapFin_left, swapFin_right]
  | isFalse hri =>
      cases decEq r j with
      | isTrue h => subst h; rw [swapFin_right, swapFin_left]
      | isFalse hrj => rw [swapFin_other hri hrj, swapFin_other hrj hri]

public theorem intVec_get_zero : ∀ (m : Nat) (i : Fin m), (IntVec.zero m).get i = 0
  | 0, i => Fin.elim0 i
  | m + 1, i => Fin.cases rfl (fun j => intVec_get_zero m j) i

public theorem listPerm_refl {α : Type} : ∀ l : List α, ListPerm l l
  | [] => .nil
  | x :: rest => .cons x (listPerm_refl rest)

public theorem listPerm_symm {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : ListPerm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

public theorem listPerm_append_left {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) (r : List α) :
    ListPerm (l₁ ++ r) (l₂ ++ r) := by
  induction h with
  | nil => exact listPerm_refl r
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap x y (l ++ r)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

public theorem listPerm_append_right {α : Type} (l : List α) {r₁ r₂ : List α} (h : ListPerm r₁ r₂) :
    ListPerm (l ++ r₁) (l ++ r₂) := by
  induction l with
  | nil => exact h
  | cons x rest ih => exact .cons x ih

public theorem listPerm_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (hl : ListPerm l₁ l₂) (hr : ListPerm r₁ r₂) : ListPerm (l₁ ++ r₁) (l₂ ++ r₂) :=
  .trans (listPerm_append_left hl r₁) (listPerm_append_right l₂ hr)

public theorem listPerm_append_comm {α : Type} : ∀ (l₁ l₂ : List α), ListPerm (l₁ ++ l₂) (l₂ ++ l₁)
  | [], l₂ => by
      have h : l₂ ++ [] = l₂ := by
        induction l₂ with
        | nil => rfl
        | cons x xs ih => exact congrArg (x :: ·) ih
      rw [h]
      exact listPerm_refl l₂
  | x :: rest, l₂ => by
      have h1 : ListPerm (x :: (rest ++ l₂)) (x :: (l₂ ++ rest)) :=
        .cons x (listPerm_append_comm rest l₂)
      have hmove : ∀ (a : α) (u v : List α), ListPerm (a :: (u ++ v)) (u ++ (a :: v)) := by
        intro a u
        induction u with
        | nil => intro v; exact listPerm_refl (a :: v)
        | cons b us ih =>
            intro v
            exact .trans (.swap a b (us ++ v)) (.cons b (ih v))
      exact .trans h1 (hmove x l₂ rest)

public theorem listPerm_map {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : ListPerm l₁ l₂) :
    ListPerm (l₁.map f) (l₂.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y l => exact .swap (f x) (f y) (l.map f)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

public theorem listPerm_filter {α : Type} (p : α → Bool) {l₁ l₂ : List α} (h : ListPerm l₁ l₂) :
    ListPerm (l₁.filter p) (l₂.filter p) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
      unfold List.filter
      cases p x with
      | false => exact ih
      | true => exact .cons x ih
  | swap x y l =>
      have hfilt : ∀ a rest, List.filter p (a :: rest) =
          match p a with | true => a :: List.filter p rest | false => List.filter p rest :=
        fun _ _ => rfl
      rw [hfilt x (y :: l), hfilt y (x :: l)]
      cases hpx : p x <;> cases hpy : p y
      · dsimp only
        rw [hfilt y l, hfilt x l, hpx, hpy]
        exact listPerm_refl _
      · dsimp only
        rw [hfilt y l, hfilt x l, hpx, hpy]
        exact listPerm_refl _
      · dsimp only
        rw [hfilt y l, hfilt x l, hpx, hpy]
        exact listPerm_refl _
      · dsimp only
        rw [hfilt y l, hfilt x l, hpx, hpy]
        exact .swap x y (l.filter p)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

public theorem orbitClosed_filter {m : Nat} {O : List (IntVec m)} (hO : OrbitClosed O)
    (p : IntVec m → Bool) (hp : ∀ i j w, p (w.swap i j) = p w) :
    OrbitClosed (O.filter p) := by
  intro i j
  have hcomm : ∀ (l : List (IntVec m)),
      (l.filter p).map (IntVec.swap i j) = (l.map (IntVec.swap i j)).filter p := by
    intro l
    induction l with
    | nil => rfl
    | cons w rest ih =>
        change (List.filter p (w :: rest)).map (IntVec.swap i j) =
          List.filter p (w.swap i j :: rest.map (IntVec.swap i j))
        unfold List.filter
        rw [hp i j w]
        cases p w with
        | false => exact ih
        | true => exact congrArg (w.swap i j :: ·) ih
  rw [hcomm O]
  exact listPerm_filter p (hO i j)

/-! ## Linear forms and ascending polynomials over `Sparse Int m` -/

public section

/-- Build the linear form `∑_{r : Fin m} w(r) · X_r ∈ Sparse Int m`. -/
@[expose] def linearFormAux {m : Nat} : ∀ {k : Nat}, k ≤ m → (Fin k → Int) → Sparse Int m
  | 0, _, _ => Sparse.zero
  | k + 1, hk, w =>
      let idx : Fin m := ⟨m - (k + 1), by omega0⟩
      Sparse.add (Sparse.mul (Sparse.constant (w 0)) (Sparse.atom idx))
        (linearFormAux (Nat.le_trans (Nat.le_succ k) hk) (fun j => w j.succ))

/-- The linear form `∑_{r : Fin m} w.get r · X_r ∈ Sparse Int m`. -/
@[expose] def linearForm {m : Nat} (w : IntVec m) : Sparse Int m :=
  linearFormAux (Nat.le_refl m) w.get

/-- Read the `k`-th coefficient of an ascending polynomial over `Sparse Int m`. -/
@[expose] def spCoeff {m : Nat} : List (Sparse Int m) → Nat → Sparse Int m
  | [], _ => Sparse.zero
  | c :: _, 0 => c
  | _ :: rest, k + 1 => spCoeff rest k

/-- Add two ascending polynomials over `Sparse Int m`. -/
@[expose] def spAdd {m : Nat} : List (Sparse Int m) → List (Sparse Int m) → List (Sparse Int m)
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Sparse.add a b :: spAdd as bs

/-- Multiply an ascending polynomial over `Sparse Int m` by a scalar `c : Sparse Int m`. -/
@[expose] def spScale {m : Nat} (c : Sparse Int m) : List (Sparse Int m) → List (Sparse Int m)
  | [] => []
  | a :: rest => Sparse.mul c a :: spScale c rest

/-- Multiply an ascending polynomial over `Sparse Int m` by `(X - L)`. -/
@[expose] def spMulLinear {m : Nat} (L : Sparse Int m) (poly : List (Sparse Int m)) :
    List (Sparse Int m) :=
  spAdd (Sparse.zero :: poly) (spScale (Sparse.neg L) poly)

/-- Construct the ascending polynomial `∏_{w ∈ O} (X - ∑ w_r X_r)` with coefficients in `Sparse Int m`. -/
@[expose] def orbitSymPoly {m : Nat} : List (IntVec m) → List (Sparse Int m)
  | [] => [Sparse.constant 1]
  | w :: rest => spMulLinear (linearForm w) (orbitSymPoly rest)

/-- Evaluate an ascending polynomial over `Sparse Int m` at variable assignment `β` and scalar `x`. -/
@[expose] def spEval {K : Type} [CommRing K] {m : Nat} (poly : List (Sparse Int m))
    (β : Fin m → K) (x : K) : K :=
  match poly with
  | [] => 0
  | c :: rest => evalCast c β + x * spEval rest β x

/-- Build the exact ascending integer orbit polynomial
`R_O(X) = a₀^{|O|} ∏_{w ∈ O} (X - ∑_r w_r α_r) ∈ ℤ[X]`. -/
@[expose] def orbitIntPoly (Q : List Int) (m : Nat) (O : List (IntVec m)) : List Int :=
  (orbitSymPoly O).map (fun c => vietaSymInt Q m O.length c)

/-- Read the `j`-th element from a list `l` at index `j : Fin l.length`. -/
@[expose] def listGetFin {α : Type} : (l : List α) → Fin l.length → α
  | [], i => Fin.elim0 i
  | a :: rest, i => Fin.cases a (fun j => listGetFin rest j) i

end

/-! ## Properties of `linearForm` -/

private theorem evalCast_linearFormAux {K : Type} [CommRing K] {m : Nat} :
    ∀ {k : Nat} (hk : k ≤ m) (w : Fin k → Int) (β : Fin m → K),
      evalCast (linearFormAux hk w) β =
        finSum (fun i : Fin k => (w i : K) * β ⟨m - k + i.val, by omega0⟩)
  | 0, _, _, _ => rfl
  | k + 1, hk, w, β => by
      change evalCast (Sparse.add (Sparse.mul (Sparse.constant (w 0)) (Sparse.atom ⟨m - (k + 1), by omega0⟩))
          (linearFormAux (Nat.le_trans (Nat.le_succ k) hk) (fun j => w j.succ))) β =
        (w 0 : K) * β ⟨m - (k + 1) + 0, by omega0⟩ +
          finSum (fun j : Fin k => (w j.succ : K) * β ⟨m - (k + 1) + (j.val + 1), by omega0⟩)
      rw [evalCast_add, evalCast_mul, evalCast_constant, evalCast_atom, evalCast_linearFormAux]
      congr 1
      have hcongr : ∀ {n : Nat} {f g : Fin n → K}, (∀ j, f j = g j) → finSum f = finSum g := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ n ihn =>
            intro f g hfg
            change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
            rw [hfg 0, ihn (fun j => hfg j.succ)]
      apply hcongr
      intro j
      exact congrArg (fun idx => (w j.succ : K) * β idx) (Fin.ext (by dsimp only; omega0))

public theorem evalCast_linearForm {K : Type} [CommRing K] {m : Nat} (w : IntVec m) (β : Fin m → K) :
    evalCast (linearForm w) β = finSum (fun r : Fin m => (w.get r : K) * β r) := by
  unfold linearForm
  rw [evalCast_linearFormAux]
  have hcongr : ∀ {n : Nat} {f g : Fin n → K}, (∀ j, f j = g j) → finSum f = finSum g := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ihn =>
        intro f g hfg
        change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
        rw [hfg 0, ihn (fun j => hfg j.succ)]
  apply hcongr
  intro r
  exact congrArg (fun idx => (w.get r : K) * β idx) (Fin.ext (by dsimp only; omega0))

private theorem linearFormAux_weightedSum {m : Nat} :
    ∀ {k : Nat} (hk : k ≤ m) (w : Fin k → Int) (wt : Monomial m → Int),
      (linearFormAux hk w).weightedSum wt =
        finSum (fun i : Fin k => w i * wt (Monomial.atom m ⟨m - k + i.val, by omega0⟩))
  | 0, _, _, _ => rfl
  | k + 1, hk, w, wt => by
      change (Sparse.add (Sparse.mul (Sparse.constant (w 0)) (Sparse.atom ⟨m - (k + 1), by omega0⟩))
          (linearFormAux (Nat.le_trans (Nat.le_succ k) hk) (fun j => w j.succ))).weightedSum wt =
        w 0 * wt (Monomial.atom m ⟨m - (k + 1) + 0, by omega0⟩) +
          finSum (fun j : Fin k => w j.succ * wt (Monomial.atom m ⟨m - (k + 1) + (j.val + 1), by omega0⟩))
      rw [Sparse.weightedSum_add, Sparse.weightedSum_mul, Sparse.weightedSum_constant, linearFormAux_weightedSum]
      have hatom : (Sparse.atom (⟨m - (k + 1), by omega0⟩ : Fin m) : Sparse Int m).weightedSum
            (fun mon => wt (Monomial.add (Monomial.zero m) mon)) =
          wt (Monomial.atom m ⟨m - (k + 1) + 0, by omega0⟩) := by
        change (1 : Int) * wt (Monomial.add (Monomial.zero m) (Monomial.atom m ⟨m - (k + 1), by omega0⟩)) + 0 = _
        rw [Monomial.zero_add]
        have hidx : (⟨m - (k + 1), by omega0⟩ : Fin m) = ⟨m - (k + 1) + 0, by omega0⟩ :=
          Fin.ext (Nat.add_zero _).symm
        rw [hidx]
        ring0
      rw [hatom]
      congr 1
      have hcongr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ j, f j = g j) → finSum f = finSum g := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ n ihn =>
            intro f g hfg
            change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
            rw [hfg 0, ihn (fun j => hfg j.succ)]
      apply hcongr
      intro j
      have hidx : (⟨m - k + j.val, by omega0⟩ : Fin m) = ⟨m - (k + 1) + (j.val + 1), by omega0⟩ :=
        Fin.ext (by dsimp only; omega0)
      rw [hidx]

private theorem finSum_swapFin {K : Type} [CommRing K] {m : Nat} (i j : Fin m) (f : Fin m → K) :
    finSum (fun r : Fin m => f (swapFin i j r)) = finSum f := by
  have hpoint : ∀ (n : Nat) (g : Fin n → K) (a : Fin n),
      finSum g = g a + finSum (fun r : Fin n => if r = a then 0 else g r) := by
    intro n
    induction n with
    | zero => intro _ a; exact Fin.elim0 a
    | succ n ihn =>
        intro g a
        refine Fin.cases ?_ ?_ a
        · change g 0 + finSum (fun r : Fin n => g r.succ) =
            g 0 + ((if (0 : Fin (n + 1)) = 0 then (0 : K) else g 0) +
              finSum (fun r : Fin n => if r.succ = 0 then (0 : K) else g r.succ))
          rw [ite_eq_left rfl]
          have htail : finSum (fun r : Fin n => if r.succ = (0 : Fin (n + 1)) then (0 : K) else g r.succ) =
              finSum (fun r : Fin n => g r.succ) := by
            have hcongr : ∀ {k : Nat} {u v : Fin k → K}, (∀ r, u r = v r) → finSum u = finSum v := by
              intro k; induction k with
              | zero => intro _ _ _; rfl
              | succ k ihk => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihk (fun r => huv r.succ)]
            apply hcongr
            intro r
            have hne : r.succ ≠ (0 : Fin (n + 1)) := fun h => by
              have hv := congrArg Fin.val h; change r.val + 1 = 0 at hv; omega0
            rw [ite_eq_right hne]
          rw [htail]
          ring0
        · intro a'
          change g 0 + finSum (fun r : Fin n => g r.succ) =
            g a'.succ + ((if (0 : Fin (n + 1)) = a'.succ then (0 : K) else g 0) +
              finSum (fun r : Fin n => if r.succ = a'.succ then (0 : K) else g r.succ))
          have hne0 : (0 : Fin (n + 1)) ≠ a'.succ := fun h => by
            have hv := congrArg Fin.val h; change 0 = a'.val + 1 at hv; omega0
          rw [ite_eq_right hne0, ihn (fun r => g r.succ) a']
          have htail : finSum (fun r : Fin n => if r.succ = a'.succ then (0 : K) else g r.succ) =
              finSum (fun r : Fin n => if r = a' then (0 : K) else g r.succ) := by
            have hcongr : ∀ {k : Nat} {u v : Fin k → K}, (∀ r, u r = v r) → finSum u = finSum v := by
              intro k; induction k with
              | zero => intro _ _ _; rfl
              | succ k ihk => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihk (fun r => huv r.succ)]
            apply hcongr
            intro r
            cases decEq r a' with
            | isTrue h => subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            | isFalse h =>
                have hne : r.succ ≠ a'.succ := fun hs => h (Fin.ext (Nat.succ.inj (congrArg Fin.val hs)))
                rw [ite_eq_right hne, ite_eq_right h]
          rw [htail]
          ring0
  have hcongr : ∀ {k : Nat} {u v : Fin k → K}, (∀ r, u r = v r) → finSum u = finSum v := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ihk => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihk (fun r => huv r.succ)]
  cases decEq i j with
  | isTrue hij =>
      subst hij
      apply hcongr
      intro r
      cases decEq r i with
      | isTrue h => subst h; rw [swapFin_left]
      | isFalse h => rw [swapFin_other h h]
  | isFalse hij =>
      rw [hpoint m (fun r => f (swapFin i j r)) i,
        hpoint m (fun r => if r = i then 0 else f (swapFin i j r)) j,
        hpoint m f j,
        hpoint m (fun r => if r = j then 0 else f r) i]
      have hji : j ≠ i := fun h => hij h.symm
      rw [swapFin_left, ite_eq_right hji, swapFin_right, ite_eq_right hij]
      have hrest :
          finSum (fun r : Fin m => if r = j then (0 : K) else if r = i then 0 else f (swapFin i j r)) =
          finSum (fun r : Fin m => if r = i then (0 : K) else if r = j then 0 else f r) := by
        apply hcongr
        intro r
        cases decEq r i with
        | isTrue hri =>
            subst hri
            rw [ite_eq_right hij, ite_eq_left rfl, ite_eq_left rfl]
        | isFalse hri =>
            cases decEq r j with
            | isTrue hrj =>
                subst hrj
                rw [ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl]
            | isFalse hrj =>
                rw [ite_eq_right hrj, ite_eq_right hri, swapFin_other hri hrj,
                  ite_eq_right hri, ite_eq_right hrj]
      rw [hrest]

public theorem rename_linearForm {m : Nat} (w : IntVec m) (i j : Fin m) :
    (linearForm w).rename (swapFin i j) = linearForm (w.swap i j) := by
  apply Sparse.ext_weightedSum
  intro wt
  rw [weightedSum_rename]
  unfold linearForm
  rw [linearFormAux_weightedSum, linearFormAux_weightedSum]
  have hcongr : ∀ {k : Nat} {u v : Fin k → Int}, (∀ r, u r = v r) → finSum u = finSum v := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ihk => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihk (fun r => huv r.succ)]
  have hL : finSum (fun r : Fin m =>
        w.get r * wt (Monomial.rename (Monomial.atom m ⟨m - m + r.val, by omega0⟩) (swapFin i j))) =
      finSum (fun r : Fin m => w.get r * wt (Monomial.atom m (swapFin i j r))) := by
    apply hcongr
    intro r
    have hidx : (⟨m - m + r.val, by omega0⟩ : Fin m) = r := Fin.ext (by dsimp only; omega0)
    rw [hidx]
    have hatom : Monomial.rename (Monomial.atom m r) (swapFin i j) = Monomial.atom m (swapFin i j r) := by
      apply monomial_ext_get
      intro k
      rw [monGet_rename_swapFin, monGet_atom, monGet_atom]
      cases decEq k (swapFin i j r) with
      | isTrue h =>
          have h' : swapFin i j k = r := by rw [h, swapFin_involutive]
          rw [ite_eq_left h', ite_eq_left h]
      | isFalse h =>
          have h' : swapFin i j k ≠ r := fun he => h (by rw [← he, swapFin_involutive])
          rw [ite_eq_right h', ite_eq_right h]
    rw [hatom]
  have hR : finSum (fun r : Fin m => (w.swap i j).get r * wt (Monomial.atom m ⟨m - m + r.val, by omega0⟩)) =
      finSum (fun r : Fin m => w.get (swapFin i j r) * wt (Monomial.atom m r)) := by
    apply hcongr
    intro r
    have hidx : (⟨m - m + r.val, by omega0⟩ : Fin m) = r := Fin.ext (by dsimp only; omega0)
    rw [hidx, intVec_get_swap]
  rw [hL, hR, ← finSum_swapFin i j (fun r => w.get (swapFin i j r) * wt (Monomial.atom m r))]
  apply hcongr
  intro r
  rw [swapFin_involutive]

private theorem linearFormAux_deg_le_one {m : Nat} :
    ∀ {k : Nat} (hk : k ≤ m) (w : Fin k → Int) (t : Term Int m),
      t ∈ (linearFormAux hk w).terms → totalDegree t.monomial ≤ 1
  | 0, _, _, _, h => by cases h
  | k + 1, hk, w, t, ht => by
      have hterm1 : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1)
          (Sparse.mul (Sparse.constant (w 0)) (Sparse.atom (⟨m - (k + 1), by omega0⟩ : Fin m))).terms := by
        apply Sparse.mul_monomialsSatisfy
        have hconst : Terms.MonomialsSatisfy (fun mon => totalDegree mon = 0)
            (Sparse.constant (w 0) : Sparse Int m).terms := by
          apply Sparse.ofTerms_monomialsSatisfy
          exact ⟨totalDegree_zero m, True.intro⟩
        have hatom : Terms.MonomialsSatisfy (fun mon => totalDegree mon = 1)
            (Sparse.atom (⟨m - (k + 1), by omega0⟩ : Fin m) : Sparse Int m).terms := by
          apply Sparse.ofTerms_monomialsSatisfy
          exact ⟨totalDegree_atom m _, True.intro⟩
        have hmono : ∀ (l : List (Term Int m)) (P Q : Monomial m → Prop),
            (∀ mon, P mon → Q mon) → Terms.MonomialsSatisfy P l → Terms.MonomialsSatisfy Q l := by
          intro l P Q hPQ
          induction l with
          | nil => intro _; exact True.intro
          | cons a rest ih => intro h; exact ⟨hPQ a.monomial h.1, ih h.2⟩
        apply hmono _ _ _ _ hconst
        intro a ha
        apply hmono _ _ _ _ hatom
        intro b hb
        rw [totalDegree_add, ha, hb]
      have hterm2 : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1)
          (linearFormAux (Nat.le_trans (Nat.le_succ k) hk) (fun j => w j.succ)).terms := by
        have hiff : ∀ l : List (Term Int m), (∀ u ∈ l, totalDegree u.monomial ≤ 1) →
            Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1) l := by
          intro l
          induction l with
          | nil => intro _; exact True.intro
          | cons a rest ih =>
              intro hl
              exact ⟨hl a (List.mem_cons_self ..), ih (fun u hu => hl u (List.mem_cons_of_mem a hu))⟩
        exact hiff _ (linearFormAux_deg_le_one (Nat.le_trans (Nat.le_succ k) hk) (fun j => w j.succ))
      have hboth := Sparse.add_monomialsSatisfy (fun mon => totalDegree mon ≤ 1) _ _ hterm1 hterm2
      have hmem : ∀ l : List (Term Int m), Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1) l →
          ∀ u ∈ l, totalDegree u.monomial ≤ 1 := by
        intro l
        induction l with
        | nil => intro _ _ hu; cases hu
        | cons a rest ih =>
            intro hl u hu
            cases mem_cons.mp hu with
            | inl h => rw [h]; exact hl.1
            | inr hr => exact ih hl.2 u hr
      exact hmem _ hboth t ht

public theorem linearForm_deg_le_one {m : Nat} (w : IntVec m) :
    ∀ t ∈ (linearForm w).terms, totalDegree t.monomial ≤ 1 :=
  linearFormAux_deg_le_one (Nat.le_refl m) w.get

/-! ## Algebraic properties of `spCoeff`, `spMulLinear`, and `orbitSymPoly` -/

private theorem spCoeff_add {m : Nat} : ∀ (p q : List (Sparse Int m)) (k : Nat),
    spCoeff (spAdd p q) k = Sparse.add (spCoeff p k) (spCoeff q k)
  | [], q, k => by
      apply Sparse.ext_weightedSum
      intro w
      change (spCoeff q k).weightedSum w = (Sparse.add Sparse.zero (spCoeff q k)).weightedSum w
      rw [Sparse.weightedSum_add]
      change _ = 0 + _
      ring0
  | a :: as, [], k => by
      apply Sparse.ext_weightedSum
      intro w
      change (spCoeff (a :: as) k).weightedSum w = (Sparse.add (spCoeff (a :: as) k) Sparse.zero).weightedSum w
      rw [Sparse.weightedSum_add]
      change _ = _ + 0
      ring0
  | _ :: _, _ :: _, 0 => rfl
  | _ :: as, _ :: bs, k + 1 => spCoeff_add as bs k

private theorem spCoeff_scale {m : Nat} (c : Sparse Int m) :
    ∀ (p : List (Sparse Int m)) (k : Nat),
      spCoeff (spScale c p) k = Sparse.mul c (spCoeff p k)
  | [], _ => by
      apply Sparse.ext_weightedSum
      intro w
      change (0 : Int) = (Sparse.mul c Sparse.zero).weightedSum w
      rw [Sparse.weightedSum_mul]
      have h0 : ∀ terms : List (Term Int m), Terms.weightedSum (fun _ => (0 : Int)) terms = 0 := by
        intro terms
        induction terms with
        | nil => rfl
        | cons t rest ih => change t.coefficient * 0 + Terms.weightedSum _ rest = 0; rw [ih]; ring0
      exact (h0 c.terms).symm
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => spCoeff_scale c rest k

private theorem spCoeff_mulLinear_zero {m : Nat} (L : Sparse Int m) (p : List (Sparse Int m)) :
    spCoeff (spMulLinear L p) 0 = Sparse.mul (Sparse.neg L) (spCoeff p 0) := by
  unfold spMulLinear
  rw [spCoeff_add, spCoeff_scale]
  apply Sparse.ext_weightedSum
  intro w
  rw [Sparse.weightedSum_add]
  change (0 : Int) + _ = _
  ring0

private theorem spCoeff_mulLinear_succ {m : Nat} (L : Sparse Int m) (p : List (Sparse Int m)) (k : Nat) :
    spCoeff (spMulLinear L p) (k + 1) = Sparse.add (spCoeff p k) (Sparse.mul (Sparse.neg L) (spCoeff p (k + 1))) := by
  unfold spMulLinear
  rw [spCoeff_add, spCoeff_scale]
  rfl

private theorem spAdd_length_max {m : Nat} : ∀ (p q : List (Sparse Int m)),
    (spAdd p q).length = if p.length ≤ q.length then q.length else p.length
  | [], q => by
      change q.length = if 0 ≤ q.length then q.length else 0
      rw [ite_eq_left (Nat.zero_le _)]
  | a :: as, [] => by
      change as.length + 1 = if as.length + 1 ≤ 0 then 0 else as.length + 1
      have h : ¬ (as.length + 1 ≤ 0) := by omega0
      rw [ite_eq_right h]
  | a :: as, b :: bs => by
      change (spAdd as bs).length + 1 =
        if as.length + 1 ≤ bs.length + 1 then bs.length + 1 else as.length + 1
      rw [spAdd_length_max as bs]
      cases Nat.decLe as.length bs.length with
      | isTrue h =>
          rw [ite_eq_left h, ite_eq_left (Nat.succ_le_succ h)]
      | isFalse h =>
          have h' : ¬ (as.length + 1 ≤ bs.length + 1) := fun hs => h (Nat.le_of_succ_le_succ hs)
          rw [ite_eq_right h, ite_eq_right h']

private theorem spScale_length {m : Nat} (c : Sparse Int m) :
    ∀ p : List (Sparse Int m), (spScale c p).length = p.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (spScale_length c rest)

public theorem length_orbitSymPoly {m : Nat} : ∀ O : List (IntVec m),
    (orbitSymPoly O).length = O.length + 1
  | [] => rfl
  | w :: rest => by
      change (spAdd (Sparse.zero :: orbitSymPoly rest)
          (spScale (Sparse.neg (linearForm w)) (orbitSymPoly rest))).length =
        rest.length + 1 + 1
      rw [spAdd_length_max, spScale_length]
      change (if (orbitSymPoly rest).length + 1 ≤ (orbitSymPoly rest).length
          then (orbitSymPoly rest).length else (orbitSymPoly rest).length + 1) = rest.length + 2
      rw [length_orbitSymPoly rest]
      have h : ¬ (rest.length + 2 ≤ rest.length + 1) := by omega0
      rw [ite_eq_right h]

private theorem spCoeff_of_length_le {m : Nat} : ∀ (p : List (Sparse Int m)) (k : Nat),
    p.length ≤ k → spCoeff p k = Sparse.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (by change _ + 1 ≤ 0 at h; omega0)
  | _ :: rest, k + 1, h => spCoeff_of_length_le rest k (Nat.le_of_succ_le_succ h)

public theorem lead_orbitSymPoly {m : Nat} : ∀ O : List (IntVec m),
    spCoeff (orbitSymPoly O) O.length = Sparse.constant 1
  | [] => rfl
  | w :: rest => by
      change spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) (rest.length + 1) = Sparse.constant 1
      rw [spCoeff_mulLinear_succ, lead_orbitSymPoly rest,
        spCoeff_of_length_le (orbitSymPoly rest) (rest.length + 1) (by rw [length_orbitSymPoly])]
      apply Sparse.ext_weightedSum
      intro wt
      rw [Sparse.weightedSum_add, Sparse.weightedSum_mul]
      have h0 : ∀ terms : List (Term Int m), Terms.weightedSum (fun _ => (0 : Int)) terms = 0 := by
        intro terms
        induction terms with
        | nil => rfl
        | cons t rest ih => change t.coefficient * 0 + Terms.weightedSum _ rest = 0; rw [ih]; ring0
      change _ + Terms.weightedSum (fun _ => (0 : Int)) _ = _
      rw [h0]
      ring0

private theorem spMulLinear_comm {m : Nat} (L₁ L₂ : Sparse Int m) (p : List (Sparse Int m)) (k : Nat) :
    spCoeff (spMulLinear L₁ (spMulLinear L₂ p)) k = spCoeff (spMulLinear L₂ (spMulLinear L₁ p)) k := by
  cases k with
  | zero =>
      rw [spCoeff_mulLinear_zero, spCoeff_mulLinear_zero, spCoeff_mulLinear_zero, spCoeff_mulLinear_zero]
      change (Sparse.neg L₁) * ((Sparse.neg L₂) * spCoeff p 0) = (Sparse.neg L₂) * ((Sparse.neg L₁) * spCoeff p 0)
      ring0
  | succ k =>
      cases k with
      | zero =>
          rw [spCoeff_mulLinear_succ, spCoeff_mulLinear_zero, spCoeff_mulLinear_succ,
            spCoeff_mulLinear_succ, spCoeff_mulLinear_zero, spCoeff_mulLinear_succ]
          change Sparse.neg L₂ * spCoeff p 0 + Sparse.neg L₁ * (spCoeff p 0 + Sparse.neg L₂ * spCoeff p 1) =
            Sparse.neg L₁ * spCoeff p 0 + Sparse.neg L₂ * (spCoeff p 0 + Sparse.neg L₁ * spCoeff p 1)
          ring0
      | succ k =>
          rw [spCoeff_mulLinear_succ, spCoeff_mulLinear_succ, spCoeff_mulLinear_succ,
            spCoeff_mulLinear_succ, spCoeff_mulLinear_succ, spCoeff_mulLinear_succ]
          change (spCoeff p k + Sparse.neg L₂ * spCoeff p (k + 1)) +
              Sparse.neg L₁ * (spCoeff p (k + 1) + Sparse.neg L₂ * spCoeff p (k + 2)) =
            (spCoeff p k + Sparse.neg L₁ * spCoeff p (k + 1)) +
              Sparse.neg L₂ * (spCoeff p (k + 1) + Sparse.neg L₁ * spCoeff p (k + 2))
          ring0

private theorem spMulLinear_congr {m : Nat} (L : Sparse Int m) {p q : List (Sparse Int m)}
    (hpq : ∀ k, spCoeff p k = spCoeff q k) (k : Nat) :
    spCoeff (spMulLinear L p) k = spCoeff (spMulLinear L q) k := by
  cases k with
  | zero => rw [spCoeff_mulLinear_zero, spCoeff_mulLinear_zero, hpq 0]
  | succ k => rw [spCoeff_mulLinear_succ, spCoeff_mulLinear_succ, hpq k, hpq (k + 1)]

private theorem orbitSymPoly_perm {m : Nat} {O₁ O₂ : List (IntVec m)} (h : ListPerm O₁ O₂) :
    ∀ k : Nat, spCoeff (orbitSymPoly O₁) k = spCoeff (orbitSymPoly O₂) k := by
  induction h with
  | nil => intro _; rfl
  | cons w _ ih => intro k; exact spMulLinear_congr (linearForm w) ih k
  | swap w₁ w₂ rest => intro k; exact spMulLinear_comm (linearForm w₁) (linearForm w₂) (orbitSymPoly rest) k
  | trans _ _ ih1 ih2 => intro k; exact (ih1 k).trans (ih2 k)

private theorem rename_orbitSymPoly {m : Nat} (i j : Fin m) :
    ∀ (O : List (IntVec m)) (k : Nat),
      (spCoeff (orbitSymPoly O) k).rename (swapFin i j) =
        spCoeff (orbitSymPoly (O.map (IntVec.swap i j))) k
  | [], 0 => rename_constant 1 (swapFin i j)
  | [], k + 1 => isSymmetric_zero m i j
  | w :: rest, 0 => by
      change (spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) 0).rename (swapFin i j) =
        spCoeff (spMulLinear (linearForm (w.swap i j))
          (orbitSymPoly (rest.map (IntVec.swap i j)))) 0
      rw [spCoeff_mulLinear_zero, spCoeff_mulLinear_zero, rename_mul, rename_neg,
        rename_linearForm, rename_orbitSymPoly i j rest 0]
  | w :: rest, k + 1 => by
      change (spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) (k + 1)).rename (swapFin i j) =
        spCoeff (spMulLinear (linearForm (w.swap i j))
          (orbitSymPoly (rest.map (IntVec.swap i j)))) (k + 1)
      rw [spCoeff_mulLinear_succ, spCoeff_mulLinear_succ, rename_add, rename_mul, rename_neg,
        rename_linearForm, rename_orbitSymPoly i j rest k, rename_orbitSymPoly i j rest (k + 1)]

/-- Every coefficient of `orbitSymPoly O` is symmetric whenever `O` is transposition-closed. -/
public theorem isSymmetric_orbitSymPoly {m : Nat} {O : List (IntVec m)} (hO : OrbitClosed O) (k : Nat) :
    IsSymmetric (spCoeff (orbitSymPoly O) k) := by
  intro i j
  rw [rename_orbitSymPoly i j O k]
  exact orbitSymPoly_perm (hO i j) k

private theorem terms_deg_le_orbitSymPoly {m : Nat} :
    ∀ (O : List (IntVec m)) (k : Nat) (t : Term Int m),
      t ∈ (spCoeff (orbitSymPoly O) k).terms → totalDegree t.monomial ≤ O.length
  | [], 0, t, ht => by
      have hspec : (Sparse.constant (1 : Int) : Sparse Int m).terms = [⟨Monomial.zero m, 1⟩] := rfl
      change t ∈ (Sparse.constant (1 : Int) : Sparse Int m).terms at ht
      rw [hspec] at ht
      cases mem_cons.mp ht with
      | inl h => rw [h, totalDegree_zero]; exact Nat.le_refl 0
      | inr h => cases h
  | [], _ + 1, _, ht => by cases ht
  | w :: rest, k, t, ht => by
      have hneg : ∀ u ∈ (Sparse.neg (linearForm w)).terms, totalDegree u.monomial ≤ 1 := by
        intro u hu
        unfold Sparse.neg at hu
        have hsat : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1)
            (Sparse.ofTerms ((linearForm w).terms.map fun a => ⟨a.monomial, -a.coefficient⟩)).terms := by
          apply Sparse.ofTerms_monomialsSatisfy
          have hmap : ∀ l : List (Term Int m), (∀ a ∈ l, totalDegree a.monomial ≤ 1) →
              Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1)
                (l.map fun a : Term Int m => (⟨a.monomial, -a.coefficient⟩ : Term Int m)) := by
            intro l
            induction l with
            | nil => intro _; exact True.intro
            | cons a as ih =>
                intro hl
                exact ⟨hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
          exact hmap (linearForm w).terms (linearForm_deg_le_one w)
        have hmem : ∀ l : List (Term Int m), Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ 1) l →
            ∀ v ∈ l, totalDegree v.monomial ≤ 1 := by
          intro l; induction l with
          | nil => intro _ _ hv; cases hv
          | cons a as ih =>
              intro hl v hv
              cases mem_cons.mp hv with
              | inl h => rw [h]; exact hl.1
              | inr hr => exact ih hl.2 v hr
        exact hmem _ hsat u hu
      have hmulDeg : ∀ j : Nat, ∀ u ∈ (Sparse.mul (Sparse.neg (linearForm w)) (spCoeff (orbitSymPoly rest) j)).terms,
          totalDegree u.monomial ≤ rest.length + 1 := by
        intro j u hu
        have hsat : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1)
            (Sparse.mul (Sparse.neg (linearForm w)) (spCoeff (orbitSymPoly rest) j)).terms := by
          apply Sparse.mul_monomialsSatisfy
          have hiff : ∀ l : List (Term Int m), ∀ P : Monomial m → Prop,
              (∀ a ∈ l, P a.monomial) → Terms.MonomialsSatisfy P l := by
            intro l P; induction l with
            | nil => intro _; exact True.intro
            | cons a as ih =>
                intro hl
                exact ⟨hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
          apply hiff
          intro a ha
          apply hiff
          intro b hb
          rw [totalDegree_add]
          have h1 := hneg a ha
          have h2 := terms_deg_le_orbitSymPoly rest j b hb
          omega0
        have hmem : ∀ l : List (Term Int m), Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1) l →
            ∀ v ∈ l, totalDegree v.monomial ≤ rest.length + 1 := by
          intro l; induction l with
          | nil => intro _ _ hv; cases hv
          | cons a as ih =>
              intro hl v hv
              cases mem_cons.mp hv with
              | inl h => rw [h]; exact hl.1
              | inr hr => exact ih hl.2 v hr
        exact hmem _ hsat u hu
      cases k with
      | zero =>
          change t ∈ (spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) 0).terms at ht
          rw [spCoeff_mulLinear_zero] at ht
          exact hmulDeg 0 t ht
      | succ k =>
          change t ∈ (spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) (k + 1)).terms at ht
          rw [spCoeff_mulLinear_succ] at ht
          have hsat : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1)
              (Sparse.add (spCoeff (orbitSymPoly rest) k)
                (Sparse.mul (Sparse.neg (linearForm w)) (spCoeff (orbitSymPoly rest) (k + 1)))).terms := by
            apply Sparse.add_monomialsSatisfy
            · have hiff : ∀ l : List (Term Int m), (∀ a ∈ l, totalDegree a.monomial ≤ rest.length + 1) →
                  Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1) l := by
                intro l; induction l with
                | nil => intro _; exact True.intro
                | cons a as ih =>
                    intro hl
                    exact ⟨hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
              exact hiff _ (fun a ha => Nat.le_trans (terms_deg_le_orbitSymPoly rest k a ha) (Nat.le_succ _))
            · have hiff : ∀ l : List (Term Int m), (∀ a ∈ l, totalDegree a.monomial ≤ rest.length + 1) →
                  Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1) l := by
                intro l; induction l with
                | nil => intro _; exact True.intro
                | cons a as ih =>
                    intro hl
                    exact ⟨hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
              exact hiff _ (hmulDeg (k + 1))
          have hmem : ∀ l : List (Term Int m), Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1) l →
              ∀ v ∈ l, totalDegree v.monomial ≤ rest.length + 1 := by
            intro l; induction l with
            | nil => intro _ _ hv; cases hv
            | cons a as ih =>
                intro hl v hv
                cases mem_cons.mp hv with
                | inl h => rw [h]; exact hl.1
                | inr hr => exact ih hl.2 v hr
          exact hmem _ hsat t ht

public theorem maxTotalDegree_orbitSymPoly_le {m : Nat} (O : List (IntVec m)) (k : Nat) :
    maxTotalDegree (spCoeff (orbitSymPoly O) k) ≤ O.length := by
  unfold maxTotalDegree
  have haux : ∀ (terms : List (Term Int m)) (init : Nat),
      init ≤ O.length → (∀ t ∈ terms, totalDegree t.monomial ≤ O.length) →
      terms.foldl (fun acc t =>
        if acc ≤ totalDegree t.monomial then totalDegree t.monomial else acc) init ≤ O.length := by
    intro terms
    induction terms with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
        intro init hi hmem
        apply ih
        · dsimp only
          cases Nat.decLe init (totalDegree a.monomial) with
          | isTrue h => rw [ite_eq_left h]; exact hmem a (List.mem_cons_self ..)
          | isFalse h => rw [ite_eq_right h]; exact hi
        · exact fun t ht => hmem t (List.mem_cons_of_mem a ht)
  exact haux _ 0 (Nat.zero_le _) (terms_deg_le_orbitSymPoly O k)

/-! ## Evaluation of `orbitSymPoly` and `orbitIntPoly` -/

private theorem spEval_add {K : Type} [CommRing K] {m : Nat} (β : Fin m → K) (x : K) :
    ∀ p q : List (Sparse Int m), spEval (spAdd p q) β x = spEval p β x + spEval q β x
  | [], q => by change spEval q β x = 0 + spEval q β x; ring0
  | a :: as, [] => by change spEval (a :: as) β x = spEval (a :: as) β x + 0; ring0
  | a :: as, b :: bs => by
      change evalCast (Sparse.add a b) β + x * spEval (spAdd as bs) β x =
        (evalCast a β + x * spEval as β x) + (evalCast b β + x * spEval bs β x)
      rw [evalCast_add, spEval_add β x as bs]
      ring0

private theorem spEval_scale {K : Type} [CommRing K] {m : Nat} (c : Sparse Int m) (β : Fin m → K) (x : K) :
    ∀ p : List (Sparse Int m), spEval (spScale c p) β x = evalCast c β * spEval p β x
  | [] => by change (0 : K) = evalCast c β * 0; ring0
  | a :: rest => by
      change evalCast (Sparse.mul c a) β + x * spEval (spScale c rest) β x =
        evalCast c β * (evalCast a β + x * spEval rest β x)
      rw [evalCast_mul, spEval_scale c β x rest]
      ring0

public theorem spEval_orbitSymPoly {K : Type} [CommRing K] {m : Nat} (β : Fin m → K) (x : K) :
    ∀ O : List (IntVec m),
      spEval (orbitSymPoly O) β x =
        finProd (fun i : Fin O.length => x - finSum (fun r : Fin m => ((listGetFin O i).get r : K) * β r))
  | [] => by
      change evalCast (Sparse.constant 1) β + x * 0 = 1
      rw [evalCast_constant]
      have h1 : ((1 : Int) : K) = 1 :=
        (AddGroupWithOne.intCast_ofNat 1).trans ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
      rw [h1]
      ring0
  | w :: rest => by
      change spEval (spAdd (Sparse.zero :: orbitSymPoly rest)
          (spScale (Sparse.neg (linearForm w)) (orbitSymPoly rest))) β x =
        (x - finSum (fun r : Fin m => (w.get r : K) * β r)) *
          finProd (fun j : Fin rest.length => x - finSum (fun r : Fin m => ((listGetFin rest j).get r : K) * β r))
      rw [spEval_add, spEval_scale]
      change (evalCast Sparse.zero β + x * spEval (orbitSymPoly rest) β x) +
          evalCast (Sparse.neg (linearForm w)) β * spEval (orbitSymPoly rest) β x = _
      rw [evalCast_zero, evalCast_neg, evalCast_linearForm, spEval_orbitSymPoly β x rest]
      ring0

private theorem coeff_map_list {α : Type} (f : α → Int) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), coeff (l.map f) k = f (listGetFin l ⟨k, hk⟩)
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => rfl
  | _ :: rest, k + 1, hk => coeff_map_list f rest k (Nat.lt_of_succ_lt_succ hk)

private theorem length_map_exact {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_map_exact f rest)

public theorem length_orbitIntPoly (Q : List Int) (m : Nat) (O : List (IntVec m)) :
    (orbitIntPoly Q m O).length = O.length + 1 := by
  unfold orbitIntPoly
  rw [length_map_exact, length_orbitSymPoly]

private theorem listGetFin_eq_spCoeff {m : Nat} :
    ∀ (l : List (Sparse Int m)) (k : Nat) (hk : k < l.length),
      listGetFin l ⟨k, hk⟩ = spCoeff l k
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => rfl
  | _ :: rest, k + 1, hk => listGetFin_eq_spCoeff rest k (Nat.lt_of_succ_lt_succ hk)

public theorem coeff_orbitIntPoly (Q : List Int) (m : Nat) (O : List (IntVec m)) (k : Nat)
    (hk : k ≤ O.length) :
    coeff (orbitIntPoly Q m O) k = vietaSymInt Q m O.length (spCoeff (orbitSymPoly O) k) := by
  unfold orbitIntPoly
  have hlt : k < (orbitSymPoly O).length := by rw [length_orbitSymPoly]; omega0
  rw [coeff_map_list _ (orbitSymPoly O) k hlt, listGetFin_eq_spCoeff]

private theorem diffMonomial_zero : ∀ {m : Nat}, diffMonomial (Monomial.zero m) = Monomial.zero m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => congrArg (Monomial.cons 0) (diffMonomial_zero (m := m + 1))

private theorem vietaSymInt_constant (Q : List Int) (m D : Nat) (c : Int) :
    vietaSymInt Q m D (Sparse.constant c : Sparse Int m) = c * Int.pow (coeff Q m) D := by
  have hmax0 : maxTotalDegree (Sparse.constant c : Sparse Int m) = 0 := by
    unfold maxTotalDegree
    cases decEq c 0 with
    | isTrue h0 =>
        have hnil : (Sparse.constant c : Sparse Int m).terms = [] := by
          unfold Sparse.constant Sparse.ofTerms
          change Terms.insert ⟨Monomial.zero m, c⟩ [] = []
          unfold Terms.insert
          rw [ite_eq_left h0]
        rw [hnil]; rfl
    | isFalse hne =>
        have hsing : (Sparse.constant c : Sparse Int m).terms = [⟨Monomial.zero m, c⟩] := by
          unfold Sparse.constant Sparse.ofTerms
          change Terms.insert ⟨Monomial.zero m, c⟩ [] = _
          unfold Terms.insert
          rw [ite_eq_right hne]
        rw [hsing]
        change (if 0 ≤ totalDegree (Monomial.zero m) then totalDegree (Monomial.zero m) else 0) = 0
        rw [totalDegree_zero]; rfl
  have honePow : ∀ n : Nat, (1 : Nat) ^ n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn => change (1 : Nat) ^ n * 1 = 1; rw [ihn]
  have hG : symmetricToElem (Sparse.constant c : Sparse Int m) = Sparse.constant c := by
    unfold symmetricToElem
    rw [hmax0]
    change reduceFuel ((1 : Nat) ^ m) (Sparse.constant c : Sparse Int m) Sparse.zero = Sparse.constant c
    rw [honePow m]
    cases decEq c 0 with
    | isTrue h0 =>
        have hnil : (Sparse.constant c : Sparse Int m).terms = [] := by
          unfold Sparse.constant Sparse.ofTerms
          change Terms.insert ⟨Monomial.zero m, c⟩ [] = []
          unfold Terms.insert
          rw [ite_eq_left h0]
        change (match leadingTerm? (Sparse.constant c : Sparse Int m).terms with
          | none => Sparse.zero
          | some t =>
              reduceFuel 0 _ (Sparse.add Sparse.zero
                (Sparse.ofTerms [⟨diffMonomial t.monomial, t.coefficient⟩]))) = Sparse.constant c
        rw [hnil]
        apply Sparse.ext_weightedSum
        intro wt
        change (0 : Int) = (Sparse.constant c : Sparse Int m).weightedSum wt
        rw [Sparse.weightedSum_constant, h0]
        ring0
    | isFalse hne =>
        have hsing : (Sparse.constant c : Sparse Int m).terms = [⟨Monomial.zero m, c⟩] := by
          unfold Sparse.constant Sparse.ofTerms
          change Terms.insert ⟨Monomial.zero m, c⟩ [] = _
          unfold Terms.insert
          rw [ite_eq_right hne]
        change (match leadingTerm? (Sparse.constant c : Sparse Int m).terms with
          | none => Sparse.zero
          | some t =>
              reduceFuel 0 _ (Sparse.add Sparse.zero
                (Sparse.ofTerms [⟨diffMonomial t.monomial, t.coefficient⟩]))) = Sparse.constant c
        rw [hsing]
        change Sparse.add Sparse.zero (Sparse.ofTerms [⟨diffMonomial (Monomial.zero m), c⟩]) = Sparse.constant c
        rw [diffMonomial_zero]
        apply Sparse.ext_weightedSum
        intro wt
        rw [Sparse.weightedSum_add]
        change (0 : Int) + (Sparse.constant c : Sparse Int m).weightedSum wt = _
        ring0
  unfold vietaSymInt vietaElemInt
  rw [hG]
  cases decEq c 0 with
  | isTrue h0 =>
      have hnil : (Sparse.constant c : Sparse Int m).terms = [] := by
        unfold Sparse.constant Sparse.ofTerms
        change Terms.insert ⟨Monomial.zero m, c⟩ [] = []
        unfold Terms.insert
        rw [ite_eq_left h0]
      rw [hnil, h0]
      change (0 : Int) = 0 * Int.pow (coeff Q m) D
      ring0
  | isFalse hne =>
      have hsing : (Sparse.constant c : Sparse Int m).terms = [⟨Monomial.zero m, c⟩] := by
        unfold Sparse.constant Sparse.ofTerms
        change Terms.insert ⟨Monomial.zero m, c⟩ [] = _
        unfold Terms.insert
        rw [ite_eq_right hne]
      rw [hsing]
      change c * Int.pow (coeff Q m) (D - totalDegree (Monomial.zero m)) * (Monomial.zero m).eval _ + 0 = _
      rw [totalDegree_zero, Nat.sub_zero, Monomial.eval_zero]
      ring0

/-- The leading coefficient of `orbitIntPoly Q m O` equals `(coeff Q m) ^ O.length`. -/
public theorem lead_orbitIntPoly (Q : List Int) (m : Nat) (O : List (IntVec m)) :
    coeff (orbitIntPoly Q m O) O.length = Int.pow (coeff Q m) O.length := by
  rw [coeff_orbitIntPoly Q m O O.length (Nat.le_refl _), lead_orbitSymPoly, vietaSymInt_constant]
  ring0

/-- If `IntVec.zero m ∈ O`, then `coeff (orbitIntPoly Q m O) 0 = 0` (so `X` divides `R_O(X)`). -/
public theorem coeff_zero_orbitIntPoly_of_mem_zero (Q : List Int) (m : Nat) (O : List (IntVec m))
    (hmem : IntVec.zero m ∈ O) :
    coeff (orbitIntPoly Q m O) 0 = 0 := by
  rw [coeff_orbitIntPoly Q m O 0 (Nat.zero_le _)]
  have hzeroLin : linearForm (IntVec.zero m) = Sparse.zero := by
    apply Sparse.ext_weightedSum
    intro wt
    unfold linearForm
    rw [linearFormAux_weightedSum]
    have h0 : ∀ {n : Nat} (f : Fin n → Int), (∀ i, f i = 0) → finSum f = 0 := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
          intro f hf
          change f 0 + finSum (fun j => f j.succ) = 0
          rw [hf 0, ihn (fun j => f j.succ) (fun j => hf j.succ)]
          ring0
    exact h0 _ (fun i => by rw [intVec_get_zero]; ring0)
  have hc0 : spCoeff (orbitSymPoly O) 0 = Sparse.zero := by
    induction O with
    | nil => cases hmem
    | cons w rest ih =>
        change spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) 0 = Sparse.zero
        rw [spCoeff_mulLinear_zero]
        cases mem_cons.mp hmem with
        | inl heq =>
            rw [← heq, hzeroLin]
            apply Sparse.ext_weightedSum
            intro wt
            rw [Sparse.weightedSum_mul]
            change (Sparse.neg Sparse.zero).weightedSum _ = 0
            rw [Sparse.weightedSum_neg]
            rfl
        | inr hr =>
            rw [ih hr]
            apply Sparse.ext_weightedSum
            intro wt
            rw [Sparse.weightedSum_mul]
            have h0 : ∀ terms : List (Term Int m), Terms.weightedSum (fun _ => (0 : Int)) terms = 0 := by
              intro terms; induction terms with
              | nil => rfl
              | cons t ts iht => change t.coefficient * 0 + _ = 0; rw [iht]; ring0
            exact h0 _
  rw [hc0]
  have hz : (Sparse.zero : Sparse Int m) = Sparse.constant 0 := by
    apply Sparse.ext_weightedSum
    intro wt
    rw [Sparse.weightedSum_constant]
    change (0 : Int) = 0 * _
    ring0
  rw [hz, vietaSymInt_constant]
  ring0

/-- Exact relation between `orbitSymPoly` coefficients and elementary symmetric polynomials
of the orbit points `γ_i = ∑_r w_i(r) β_r`. -/
public theorem elemSym_orbit_eq_spCoeff {K : Type} [CommRing K] {m : Nat}
    (O : List (IntVec m)) (β : Fin m → K) (k : Fin O.length) :
    signedTerm (k.val + 1)
        (evalCast (elemSym O.length (k.val + 1))
          (fun i : Fin O.length => finSum (fun r : Fin m => ((listGetFin O i).get r : K) * β r))) =
      evalCast (spCoeff (orbitSymPoly O) (O.length - (k.val + 1))) β := by
  have hgen : ∀ (O' : List (IntVec m)) (j : Nat), j ≤ O'.length →
      signedTerm j (evalCast (elemSym O'.length j)
          (fun i : Fin O'.length => finSum (fun r : Fin m => ((listGetFin O' i).get r : K) * β r))) =
        evalCast (spCoeff (orbitSymPoly O') (O'.length - j)) β := by
    intro O'
    induction O' with
    | nil =>
        intro j hj
        have hj0 : j = 0 := by change j ≤ 0 at hj; omega0
        subst hj0
        change signedTerm 0 (evalCast (elemSym 0 0) _) = evalCast (Sparse.constant 1) β
        unfold signedTerm
        rw [ite_eq_left rfl]
        change evalCast (Sparse.constant 1) _ = evalCast (Sparse.constant 1) β
        rw [evalCast_constant, evalCast_constant]
    | cons w rest ih =>
        intro j hj
        let γ' : Fin rest.length → K := fun i => finSum (fun r : Fin m => ((listGetFin rest i).get r : K) * β r)
        let γ0 : K := finSum (fun r : Fin m => (w.get r : K) * β r)
        cases j with
        | zero =>
            change signedTerm 0 (evalCast (elemSym (rest.length + 1) 0) _) =
              evalCast (spCoeff (orbitSymPoly (w :: rest)) (w :: rest).length) β
            unfold signedTerm
            rw [ite_eq_left rfl, lead_orbitSymPoly]
            change evalCast (Sparse.constant 1) _ = evalCast (Sparse.constant 1) β
            rw [evalCast_constant, evalCast_constant]
        | succ j =>
            have hrec : evalCast (elemSym (rest.length + 1) (j + 1))
                (fun i : Fin (rest.length + 1) =>
                  finSum (fun r : Fin m => ((listGetFin (w :: rest) i).get r : K) * β r)) =
                evalCast (elemSym rest.length (j + 1)) γ' + γ0 * evalCast (elemSym rest.length j) γ' := by
              change evalCast (Sparse.add (liftTail (elemSym rest.length (j + 1)))
                  (Sparse.mul (Sparse.atom 0) (liftTail (elemSym rest.length j)))) _ = _
              rw [evalCast_add, evalCast_liftTail, evalCast_mul, evalCast_atom, evalCast_liftTail]
              rfl
            have hstEq : signedTerm (j + 1)
                (evalCast (elemSym (w :: rest).length (j + 1))
                  (fun i : Fin (w :: rest).length =>
                    finSum (fun r : Fin m => ((listGetFin (w :: rest) i).get r : K) * β r))) =
                signedTerm (j + 1) (evalCast (elemSym rest.length (j + 1)) γ' +
                  γ0 * evalCast (elemSym rest.length j) γ') :=
              congrArg (signedTerm (j + 1)) hrec
            rw [hstEq]
            have hsignAdd : ∀ a b : K, signedTerm (j + 1) (a + γ0 * b) =
                signedTerm (j + 1) a + (-γ0) * signedTerm j b := by
              intro a b
              unfold signedTerm
              cases Nat.decEq (j % 2) 0 with
              | isTrue h0 =>
                  have h1 : ¬ ((j + 1) % 2 = 0) := by omega0
                  rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h0]
                  ring0
              | isFalse h0 =>
                  have h1 : (j + 1) % 2 = 0 := by omega0
                  rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h0]
                  ring0
            rw [hsignAdd]
            have hsub1 : (w :: rest).length - (j + 1) = rest.length - j := Nat.succ_sub_succ rest.length j
            rw [hsub1]
            cases Nat.decEq (rest.length - j) 0 with
            | isTrue h0 =>
                have hjEq : j = rest.length := by change j + 1 ≤ rest.length + 1 at hj; omega0
                subst hjEq
                rw [h0]
                have hgt : elemSym rest.length (rest.length + 1) = Sparse.zero := by
                  apply Sparse.ext
                  intro mon
                  rw [coefficient_elemSym]
                  change (if isZeroOne mon && decide (totalDegree mon = rest.length + 1) then (1 : Int) else 0) = 0
                  cases hzo : isZeroOne mon with
                  | false => rfl
                  | true =>
                      have hle : totalDegree mon ≤ rest.length := by
                        have haux : ∀ {n : Nat} (u : Monomial n), isZeroOne u = true → totalDegree u ≤ n := by
                          intro n u; induction u with
                          | nil => intro _; exact Nat.le_refl 0
                          | cons a tail ihu =>
                              intro h1
                              have ha : a ≤ 1 := (isZeroOne_iff (.cons a tail)).mp h1 0
                              have ht := (isZeroOne_iff tail).mpr
                                (fun r => (isZeroOne_iff (.cons a tail)).mp h1 r.succ)
                              have iht := ihu ht
                              change a + totalDegree tail ≤ _ + 1
                              omega0
                        exact haux mon hzo
                      have hne : totalDegree mon ≠ rest.length + 1 := by omega0
                      rw [decide_eq_false hne]
                      rfl
                rw [hgt, evalCast_zero]
                have hst0 : signedTerm (rest.length + 1) (0 : K) = 0 := by
                  unfold signedTerm
                  cases Nat.decEq ((rest.length + 1) % 2) 0 with
                  | isTrue h => rw [ite_eq_left h]
                  | isFalse h => rw [ite_eq_right h]; ring0
                rw [hst0, ih rest.length (Nat.le_refl _), Nat.sub_self]
                change 0 + (-γ0) * evalCast (spCoeff (orbitSymPoly rest) 0) β =
                  evalCast (spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) 0) β
                rw [spCoeff_mulLinear_zero, evalCast_mul, evalCast_neg, evalCast_linearForm]
                change 0 + (-γ0) * evalCast (spCoeff (orbitSymPoly rest) 0) β =
                  (-γ0) * evalCast (spCoeff (orbitSymPoly rest) 0) β
                ring0
            | isFalse hnz =>
                have hjLt : j + 1 ≤ rest.length := by omega0
                have hpos : rest.length - j = (rest.length - (j + 1)) + 1 := by omega0
                rw [ih (j + 1) hjLt, ih j (Nat.le_trans (Nat.le_succ j) hjLt), hpos]
                change evalCast (spCoeff (orbitSymPoly rest) (rest.length - (j + 1))) β +
                    (-γ0) * evalCast (spCoeff (orbitSymPoly rest) ((rest.length - (j + 1)) + 1)) β =
                  evalCast (spCoeff (spMulLinear (linearForm w) (orbitSymPoly rest)) ((rest.length - (j + 1)) + 1)) β
                rw [spCoeff_mulLinear_succ, evalCast_add, evalCast_mul, evalCast_neg, evalCast_linearForm]
  exact hgen O (k.val + 1) k.isLt

attribute [local irreducible] vietaSymInt orbitIntPoly in
/-- **Orbit approximate Vieta bridge:** if `O` is orbit-closed and `α : Fin m → Canonical`
satisfies approximate Vieta for `Q`, then the orbit points `γ_i = ∑_r w_i(r) α_r` satisfy
approximate Vieta for `R_O = orbitIntPoly Q m O`. -/
public theorem exists_orbit_approx_vieta (Q : List Int) (m : Nat) (O : List (IntVec m))
    (hO : OrbitClosed O) {δ : Rational} (hδ : 0 < δ) :
    ∃ ε : Rational, 0 < ε ∧ ∀ α : Fin m → Canonical,
      (∀ k : Fin m,
        normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
          (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
      ∀ j : Fin O.length,
        normSq ((coeff (orbitIntPoly Q m O) O.length : Canonical) *
            evalCast (elemSym O.length (j.val + 1))
              (fun i : Fin O.length => finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) -
            (vietaSign (orbitIntPoly Q m O) O.length j : Canonical)) ≤ δ ^ 2 := by
  have hall : ∀ (n : Nat) (hn : n ≤ O.length),
      ∃ ε : Rational, 0 < ε ∧ ∀ α : Fin m → Canonical,
        (∀ k : Fin m,
          normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
            (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
        ∀ j : Fin O.length, j.val < n →
          normSq ((coeff (orbitIntPoly Q m O) O.length : Canonical) *
              evalCast (elemSym O.length (j.val + 1))
                (fun i : Fin O.length => finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) -
              (vietaSign (orbitIntPoly Q m O) O.length j : Canonical)) ≤ δ ^ 2 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨1, by decide +kernel, fun _ _ j hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ n ihn =>
        intro hn
        obtain ⟨εPrev, hεPrevPos, hPrev⟩ := ihn (Nat.le_trans (Nat.le_succ n) hn)
        let jn : Fin O.length := ⟨n, hn⟩
        let S := spCoeff (orbitSymPoly O) (O.length - (n + 1))
        obtain ⟨εn, hεnPos, hεn⟩ := exists_approx_vieta_close Q m O.length S
          (isSymmetric_orbitSymPoly hO _) (maxTotalDegree_orbitSymPoly_le O _) hδ
        have hmin : ∃ ε : Rational, 0 < ε ∧ ε ≤ εPrev ∧ ε ≤ εn := by
          cases Basic.le_total εPrev εn with
          | inl h => exact ⟨εPrev, hεPrevPos, Basic.le_refl εPrev, h⟩
          | inr h => exact ⟨εn, hεnPos, h, Basic.le_refl εn⟩
        obtain ⟨ε, hεPos, hε1, hε2⟩ := hmin
        refine ⟨ε, hεPos, fun α hα j hj => ?_⟩
        cases Nat.decLt j.val n with
        | isTrue hlt =>
            exact hPrev α (fun k => (hα k).trans (Arithmetic.pow_le_pow_direct hεPos.le hε1 2)) j hlt
        | isFalse hnlt =>
            have hjEq : j = jn := Fin.ext (by dsimp only [jn]; omega0)
            subst hjEq
            have hclose := hεn α (fun k => (hα k).trans (Arithmetic.pow_le_pow_direct hεPos.le hε2 2))
            have hleadCast :
                (coeff (orbitIntPoly Q m O) O.length : Canonical) =
                  (coeff Q m : Canonical) ^ O.length := by
              rw [lead_orbitIntPoly]
              have hpow : ∀ (a : Int) (r : Nat), ((Int.pow a r : Int) : Canonical) = (a : Canonical) ^ r := by
                intro a r
                induction r with
                | zero =>
                    have h0 : Int.pow a 0 = 1 := by cases a <;> rfl
                    rw [h0, pow_zero]
                    exact (AddGroupWithOne.intCast_ofNat 1).trans
                      ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
                | succ r ihr =>
                    have hsucc : Int.pow a (r + 1) = Int.pow a r * a := by
                      cases a with
                      | ofNat _ => rfl
                      | negSucc t =>
                          have hnegOf : ∀ u : Nat, Int.negOfNat u = -((u : Int)) := fun u => by cases u <;> rfl
                          have hneg : Int.negSucc t = -(((t + 1 : Nat) : Int)) := rfl
                          change (if (r + 1) % 2 = 0 then Int.ofNat ((t + 1) ^ (r + 1))
                              else Int.negOfNat ((t + 1) ^ (r + 1))) =
                            (if r % 2 = 0 then Int.ofNat ((t + 1) ^ r)
                              else Int.negOfNat ((t + 1) ^ r)) * Int.negSucc t
                          have hp : (((t + 1) ^ (r + 1) : Nat) : Int) =
                              (((t + 1) ^ r : Nat) : Int) * ((t + 1 : Nat) : Int) := rfl
                          cases Nat.decEq (r % 2) 0 with
                          | isTrue h0 =>
                              have h1 : ¬ ((r + 1) % 2 = 0) := by omega0
                              rw [ite_eq_right h1, ite_eq_left h0, hnegOf, hneg]
                              change -((((t + 1) ^ (r + 1) : Nat) : Int)) =
                                (((t + 1) ^ r : Nat) : Int) * -((t + 1 : Nat) : Int)
                              rw [hp]; ring0
                          | isFalse h0 =>
                              have h1 : (r + 1) % 2 = 0 := by omega0
                              rw [ite_eq_left h1, ite_eq_right h0, hnegOf, hneg]
                              change (((t + 1) ^ (r + 1) : Nat) : Int) =
                                -((((t + 1) ^ r : Nat) : Int)) * -((t + 1 : Nat) : Int)
                              rw [hp]; ring0
                    rw [hsucc, IntCast.intCast_mul, ihr, pow_succ]
              exact hpow (coeff Q m) O.length
            have hrel := elemSym_orbit_eq_spCoeff O α jn
            have hcoeffR := coeff_orbitIntPoly Q m O (O.length - (n + 1)) (Nat.sub_le _ _)
            rw [hleadCast]
            have hvieta : vietaSign (orbitIntPoly Q m O) O.length jn =
                if (n + 1) % 2 = 0 then vietaSymInt Q m O.length S
                else -(vietaSymInt Q m O.length S) := by
              unfold vietaSign
              change (if (n + 1) % 2 = 0 then coeff (orbitIntPoly Q m O) (O.length - (n + 1))
                else -(coeff (orbitIntPoly Q m O) (O.length - (n + 1)))) = _
              rw [hcoeffR]
            rw [hvieta]
            generalize hVS : vietaSymInt Q m O.length S = vS at hclose ⊢
            unfold signedTerm at hrel
            cases Nat.decEq ((n + 1) % 2) 0 with
            | isTrue he =>
                change (if (n + 1) % 2 = 0 then _ else _) = _ at hrel
                rw [ite_eq_left he] at hrel
                rw [ite_eq_left he, hrel]
                exact hclose
            | isFalse ho =>
                change (if (n + 1) % 2 = 0 then _ else _) = _ at hrel
                rw [ite_eq_right ho] at hrel
                rw [ite_eq_right ho]
                have hnegVal : ((-vS : Int) : Canonical) = -(vS : Canonical) := by
                  change ((Int.neg vS : Int) : Canonical) = _
                  exact IntCast.neg vS
                rw [hnegVal]
                have hpos : evalCast (elemSym O.length (n + 1))
                      (fun i : Fin O.length =>
                        finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) =
                    -(evalCast S α) := by
                  have h := congrArg (fun z : Canonical => -z) hrel
                  calc evalCast (elemSym O.length (n + 1)) _
                      = -(-(evalCast (elemSym O.length (n + 1)) _)) := by ring0
                    _ = -(evalCast S α) := h
                rw [hpos]
                have hnegDiff : (coeff Q m : Canonical) ^ O.length * -(evalCast S α) - -(vS : Canonical) =
                    -((coeff Q m : Canonical) ^ O.length * evalCast S α - (vS : Canonical)) := by
                  generalize (coeff Q m : Canonical) ^ O.length = lead
                  ring0
                rw [hnegDiff, Norm.Basic.normSq_neg]
                exact hclose
  obtain ⟨ε, hεPos, hε⟩ := hall O.length (Nat.le_refl _)
  exact ⟨ε, hεPos, fun α hα j => hε α hα j j.isLt⟩

/-! ## Symmetric polynomial `sumEvalPoly L F = ∑_{j : Fin L} F(Y_j)` -/

public section

/-- Univariate ascending integer polynomial `F` evaluated at variable `r` in `Sparse Int L`. -/
@[expose] def evalAtAtom {L : Nat} (r : Fin L) : List Int → Sparse Int L
  | [] => Sparse.zero
  | c :: rest => Sparse.add (Sparse.constant c) (Sparse.mul (Sparse.atom r) (evalAtAtom r rest))

/-- Helper summing `evalAtAtom` over the tail variables `L - k, ..., L - 1`. -/
@[expose] def sumEvalPolyAux (L : Nat) (F : List Int) : ∀ {k : Nat}, k ≤ L → Sparse Int L
  | 0, _ => Sparse.zero
  | k + 1, hk =>
      Sparse.add (evalAtAtom ⟨L - (k + 1), by omega0⟩ F)
        (sumEvalPolyAux L F (Nat.le_trans (Nat.le_succ k) hk))

/-- Symmetric polynomial `∑_{j : Fin L} F(Y_j) ∈ Sparse Int L` for any `F : List Int`. -/
@[expose] def sumEvalPoly (L : Nat) (F : List Int) : Sparse Int L :=
  sumEvalPolyAux L F (Nat.le_refl L)

end

private theorem evalCast_evalAtAtom {K : Type} [CommRing K] {L : Nat} (r : Fin L) (γ : Fin L → K) :
    ∀ F : List Int, evalCast (evalAtAtom r F) γ = eval F (γ r)
  | [] => rfl
  | c :: rest => by
      change evalCast (Sparse.add (Sparse.constant c) (Sparse.mul (Sparse.atom r) (evalAtAtom r rest))) γ =
        (c : K) + γ r * eval rest (γ r)
      rw [evalCast_add, evalCast_constant, evalCast_mul, evalCast_atom, evalCast_evalAtAtom r γ rest]

private theorem evalCast_sumEvalPolyAux {K : Type} [CommRing K] (L : Nat) (F : List Int) (γ : Fin L → K) :
    ∀ {k : Nat} (hk : k ≤ L),
      evalCast (sumEvalPolyAux L F hk) γ =
        finSum (fun i : Fin k => eval F (γ ⟨L - k + i.val, by omega0⟩))
  | 0, _ => rfl
  | k + 1, hk => by
      change evalCast (Sparse.add (evalAtAtom ⟨L - (k + 1), by omega0⟩ F)
          (sumEvalPolyAux L F (Nat.le_trans (Nat.le_succ k) hk))) γ =
        eval F (γ ⟨L - (k + 1) + 0, by omega0⟩) +
          finSum (fun j : Fin k => eval F (γ ⟨L - (k + 1) + (j.val + 1), by omega0⟩))
      rw [evalCast_add, evalCast_evalAtAtom, evalCast_sumEvalPolyAux L F γ]
      congr 1
      have hcongr : ∀ {n : Nat} {u v : Fin n → K}, (∀ j, u j = v j) → finSum u = finSum v := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ n ihn => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihn (fun j => huv j.succ)]
      apply hcongr
      intro j
      exact congrArg (fun idx => eval F (γ idx)) (Fin.ext (by dsimp only; omega0))

public theorem evalCast_sumEvalPoly {K : Type} [CommRing K] (L : Nat) (F : List Int) (γ : Fin L → K) :
    evalCast (sumEvalPoly L F) γ = finSum (fun i : Fin L => eval F (γ i)) := by
  unfold sumEvalPoly
  rw [evalCast_sumEvalPolyAux]
  have hcongr : ∀ {n : Nat} {u v : Fin n → K}, (∀ j, u j = v j) → finSum u = finSum v := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ihn => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihn (fun j => huv j.succ)]
  apply hcongr
  intro i
  exact congrArg (fun idx => eval F (γ idx)) (Fin.ext (by dsimp only; omega0))

private theorem rename_evalAtAtom {L : Nat} (i j r : Fin L) :
    ∀ F : List Int, (evalAtAtom r F).rename (swapFin i j) = evalAtAtom (swapFin i j r) F
  | [] => isSymmetric_zero L i j
  | c :: rest => by
      change (Sparse.add (Sparse.constant c) (Sparse.mul (Sparse.atom r) (evalAtAtom r rest))).rename (swapFin i j) =
        Sparse.add (Sparse.constant c) (Sparse.mul (Sparse.atom (swapFin i j r)) (evalAtAtom (swapFin i j r) rest))
      rw [rename_add, rename_constant, rename_mul, rename_evalAtAtom i j r rest]
      congr 1
      congr 1
      apply Sparse.ext_weightedSum
      intro wt
      rw [weightedSum_rename]
      change (1 : Int) * wt (Monomial.rename (Monomial.atom L r) (swapFin i j)) + 0 =
        (1 : Int) * wt (Monomial.atom L (swapFin i j r)) + 0
      have hatom : Monomial.rename (Monomial.atom L r) (swapFin i j) = Monomial.atom L (swapFin i j r) := by
        apply monomial_ext_get
        intro k
        rw [monGet_rename_swapFin, monGet_atom, monGet_atom]
        cases decEq k (swapFin i j r) with
        | isTrue h =>
            have h' : swapFin i j k = r := by rw [h, swapFin_involutive]
            rw [ite_eq_left h', ite_eq_left h]
        | isFalse h =>
            have h' : swapFin i j k ≠ r := fun he => h (by rw [← he, swapFin_involutive])
            rw [ite_eq_right h', ite_eq_right h]
      rw [hatom]

private theorem weightedSum_sumEvalPolyAux (L : Nat) (F : List Int) (wt : Monomial L → Int) :
    ∀ {k : Nat} (hk : k ≤ L),
      (sumEvalPolyAux L F hk).weightedSum wt =
        finSum (fun i : Fin k => (evalAtAtom ⟨L - k + i.val, by omega0⟩ F).weightedSum wt)
  | 0, _ => rfl
  | k + 1, hk => by
      change (Sparse.add (evalAtAtom ⟨L - (k + 1), by omega0⟩ F)
          (sumEvalPolyAux L F (Nat.le_trans (Nat.le_succ k) hk))).weightedSum wt =
        (evalAtAtom ⟨L - (k + 1) + 0, by omega0⟩ F).weightedSum wt +
          finSum (fun j : Fin k => (evalAtAtom ⟨L - (k + 1) + (j.val + 1), by omega0⟩ F).weightedSum wt)
      rw [Sparse.weightedSum_add, weightedSum_sumEvalPolyAux L F wt]
      congr 1
      have hcongr : ∀ {n : Nat} {u v : Fin n → Int}, (∀ j, u j = v j) → finSum u = finSum v := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ n ihn => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihn (fun j => huv j.succ)]
      apply hcongr
      intro j
      exact congrArg (fun idx => (evalAtAtom idx F).weightedSum wt) (Fin.ext (by dsimp only; omega0))

public theorem isSymmetric_sumEvalPoly (L : Nat) (F : List Int) : IsSymmetric (sumEvalPoly L F) := by
  intro i j
  apply Sparse.ext_weightedSum
  intro wt
  rw [weightedSum_rename]
  unfold sumEvalPoly
  rw [weightedSum_sumEvalPolyAux, weightedSum_sumEvalPolyAux]
  have hcongr : ∀ {n : Nat} {u v : Fin n → Int}, (∀ r, u r = v r) → finSum u = finSum v := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ihn => intro u v huv; change u 0 + _ = v 0 + _; rw [huv 0, ihn (fun r => huv r.succ)]
  have hL : finSum (fun r : Fin L => (evalAtAtom ⟨L - L + r.val, by omega0⟩ F).weightedSum
        (fun mon => wt (Monomial.rename mon (swapFin i j)))) =
      finSum (fun r : Fin L => (evalAtAtom (swapFin i j r) F).weightedSum wt) := by
    apply hcongr
    intro r
    have hidx : (⟨L - L + r.val, by omega0⟩ : Fin L) = r := Fin.ext (by dsimp only; omega0)
    rw [hidx, ← weightedSum_rename, rename_evalAtAtom]
  have hR : finSum (fun r : Fin L => (evalAtAtom ⟨L - L + r.val, by omega0⟩ F).weightedSum wt) =
      finSum (fun r : Fin L => (evalAtAtom r F).weightedSum wt) := by
    apply hcongr
    intro r
    exact congrArg (fun idx => (evalAtAtom idx F).weightedSum wt) (Fin.ext (by dsimp only; omega0))
  rw [hL, hR]
  exact finSum_swapFin i j (fun r => (evalAtAtom r F).weightedSum wt)

private theorem evalAtAtom_deg_le {L : Nat} (r : Fin L) :
    ∀ (F : List Int) (t : Term Int L), t ∈ (evalAtAtom r F).terms → totalDegree t.monomial ≤ F.length
  | [], _, ht => by cases ht
  | c :: rest, t, ht => by
      have hconst : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1)
          (Sparse.constant c : Sparse Int L).terms := by
        apply Sparse.ofTerms_monomialsSatisfy
        exact ⟨by dsimp only; rw [totalDegree_zero]; exact Nat.zero_le _, True.intro⟩
      have hmul : Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1)
          (Sparse.mul (Sparse.atom r) (evalAtAtom r rest)).terms := by
        apply Sparse.mul_monomialsSatisfy
        have hatom : Terms.MonomialsSatisfy (fun mon => totalDegree mon = 1) (Sparse.atom r : Sparse Int L).terms := by
          apply Sparse.ofTerms_monomialsSatisfy
          exact ⟨totalDegree_atom L r, True.intro⟩
        have hiff : ∀ l : List (Term Int L), ∀ P : Monomial L → Prop,
            (∀ a ∈ l, P a.monomial) → Terms.MonomialsSatisfy P l := by
          intro l P; induction l with
          | nil => intro _; exact True.intro
          | cons a as ih =>
              intro hl
              exact ⟨hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
        have hmono : ∀ l : List (Term Int L), ∀ P Q : Monomial L → Prop,
            (∀ mon, P mon → Q mon) → Terms.MonomialsSatisfy P l → Terms.MonomialsSatisfy Q l := by
          intro l P Q hPQ; induction l with
          | nil => intro _; exact True.intro
          | cons a as ih => intro h; exact ⟨hPQ a.monomial h.1, ih h.2⟩
        apply hmono _ _ _ _ hatom
        intro a ha
        apply hiff
        intro b hb
        rw [totalDegree_add, ha]
        have h2 := evalAtAtom_deg_le r rest b hb
        omega0
      have hboth := Sparse.add_monomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1) _ _ hconst hmul
      have hmem : ∀ l : List (Term Int L), Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ rest.length + 1) l →
          ∀ u ∈ l, totalDegree u.monomial ≤ rest.length + 1 := by
        intro l; induction l with
        | nil => intro _ _ hu; cases hu
        | cons a as ih =>
            intro hl u hu
            cases mem_cons.mp hu with
            | inl h => rw [h]; exact hl.1
            | inr hr => exact ih hl.2 u hr
      exact hmem _ hboth t ht

public theorem maxTotalDegree_sumEvalPoly_le (L : Nat) (F : List Int) :
    maxTotalDegree (sumEvalPoly L F) ≤ F.length := by
  have haux : ∀ {k : Nat} (hk : k ≤ L) (t : Term Int L),
      t ∈ (sumEvalPolyAux L F hk).terms → totalDegree t.monomial ≤ F.length := by
    intro k
    induction k with
    | zero => intro _ _ ht; cases ht
    | succ k ih =>
        intro hk t ht
        have hiff : ∀ l : List (Term Int L), (∀ a ∈ l, totalDegree a.monomial ≤ F.length) →
            Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ F.length) l := by
          intro l; induction l with
          | nil => intro _; exact True.intro
          | cons a as ihl =>
              intro hl
              exact ⟨hl a (List.mem_cons_self ..), ihl (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
        have hboth := Sparse.add_monomialsSatisfy (fun mon => totalDegree mon ≤ F.length)
          (evalAtAtom ⟨L - (k + 1), by omega0⟩ F)
          (sumEvalPolyAux L F (Nat.le_trans (Nat.le_succ k) hk))
          (hiff _ (evalAtAtom_deg_le ⟨L - (k + 1), by omega0⟩ F))
          (hiff _ (ih (Nat.le_trans (Nat.le_succ k) hk)))
        have hmem : ∀ l : List (Term Int L), Terms.MonomialsSatisfy (fun mon => totalDegree mon ≤ F.length) l →
            ∀ u ∈ l, totalDegree u.monomial ≤ F.length := by
          intro l; induction l with
          | nil => intro _ _ hu; cases hu
          | cons a as ihl =>
              intro hl u hu
              cases mem_cons.mp hu with
              | inl h => rw [h]; exact hl.1
              | inr hr => exact ihl hl.2 u hr
        exact hmem _ hboth t ht
  unfold maxTotalDegree sumEvalPoly
  have hfold : ∀ (terms : List (Term Int L)) (init : Nat),
      init ≤ F.length → (∀ t ∈ terms, totalDegree t.monomial ≤ F.length) →
      terms.foldl (fun acc t =>
        if acc ≤ totalDegree t.monomial then totalDegree t.monomial else acc) init ≤ F.length := by
    intro terms; induction terms with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
        intro init hi hmem
        apply ih
        · dsimp only
          cases Nat.decLe init (totalDegree a.monomial) with
          | isTrue h => rw [ite_eq_left h]; exact hmem a (List.mem_cons_self ..)
          | isFalse h => rw [ite_eq_right h]; exact hi
        · exact fun t ht => hmem t (List.mem_cons_of_mem a ht)
  exact hfold _ 0 (Nat.zero_le _) (haux (Nat.le_refl L))

/-! ## Concrete `OrbitClosed` Cartesian-power families (`{0, 1}^m` and `{-d, ..., d}^m`) -/

public section

/-- All `k^m` structural vectors `IntVec m` with entries drawn from `alpha : List Int`. -/
@[expose] def cartesianPower (alpha : List Int) : (m : Nat) → List (IntVec m)
  | 0 => [.nil]
  | m + 1 =>
      (alpha.map fun a => (cartesianPower alpha m).map fun v => IntVec.cons a v).flatten

/-- All `2^m` zero-one subset indicator vectors `{0, 1}^m`. -/
@[expose] def subsetVecs (m : Nat) : List (IntVec m) :=
  cartesianPower [0, 1] m

/-- Integer range `[-d, -d + 1, ..., d]` of length `2 * d + 1`. -/
@[expose] def symRange (d : Nat) : List Int :=
  (List.range (2 * d + 1)).map fun k : Nat => (k : Int) - (d : Int)

/-- All `(2 d + 1)^m` weight vectors in `{-d, ..., d}^m`. -/
@[expose] def boxVecs (d m : Nat) : List (IntVec m) :=
  cartesianPower (symRange d) m

end

private theorem flatten_map_eq {α β : Type} (f : α → β) :
    ∀ ls : List (List α), ls.flatten.map f = (ls.map fun l => l.map f).flatten
  | [] => rfl
  | l :: rest => by
      change (l ++ rest.flatten).map f = l.map f ++ (rest.map fun u => u.map f).flatten
      have hmapApp : ∀ (u v : List α), (u ++ v).map f = u.map f ++ v.map f := by
        intro u v; induction u with
        | nil => rfl
        | cons x xs ih => exact congrArg (f x :: ·) ih
      rw [hmapApp, flatten_map_eq f rest]

private theorem map_map_eq {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | x :: rest => congrArg (g (f x) :: ·) (map_map_eq f g rest)

private theorem map_congr_eq {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    ∀ l : List α, l.map f = l.map g
  | [] => rfl
  | x :: rest => congrArg₂ List.cons (h x) (map_congr_eq h rest)

private theorem listPerm_flatten_congr {α : Type} :
    ∀ {ls₁ ls₂ : List (List α)},
      ls₁.length = ls₂.length →
      (∀ (i : Nat) (h1 : i < ls₁.length) (h2 : i < ls₂.length),
        ListPerm (listGetFin ls₁ ⟨i, h1⟩) (listGetFin ls₂ ⟨i, h2⟩)) →
      ListPerm ls₁.flatten ls₂.flatten
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ => False.elim (by cases h)
  | [], _ :: _, h, _ => False.elim (by cases h)
  | a :: as, b :: bs, hlen, hperm =>
      listPerm_append (hperm 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (listPerm_flatten_congr (Nat.succ.inj hlen) (fun i h1 h2 =>
          hperm (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

private theorem listPerm_flatten_swap_grid {α β γ : Type} (f : α → β → γ) :
    ∀ (as : List α) (bs : List β),
      ListPerm ((as.map fun a => bs.map fun b => f a b).flatten)
        ((bs.map fun b => as.map fun a => f a b).flatten)
  | [], bs => by
      have hnil : ∀ l : List β, (l.map fun _ => ([] : List γ)).flatten = [] := by
        intro l; induction l with | nil => rfl | cons _ rest ih => exact ih
      change ListPerm [] (bs.map fun _ => ([] : List γ)).flatten
      rw [hnil]
      exact .nil
  | a :: rest, bs => by
      change ListPerm ((bs.map fun b => f a b) ++ (rest.map fun a' => bs.map fun b => f a' b).flatten)
        ((bs.map fun b => f a b :: rest.map fun a' => f a' b).flatten)
      have ih := listPerm_flatten_swap_grid f rest bs
      have h1 : ListPerm ((bs.map fun b => f a b) ++ (rest.map fun a' => bs.map fun b => f a' b).flatten)
          ((bs.map fun b => f a b) ++ (bs.map fun b => rest.map fun a' => f a' b).flatten) :=
        listPerm_append_right _ ih
      have hzip : ∀ (l : List β) (g : β → γ) (h : β → List γ),
          ListPerm (l.map g ++ (l.map h).flatten) ((l.map fun b => g b :: h b).flatten) := by
        intro l g h
        induction l with
        | nil => exact .nil
        | cons b bs ihb =>
            change ListPerm (g b :: (bs.map g ++ (h b ++ (bs.map h).flatten)))
              (g b :: (h b ++ (bs.map fun b' => g b' :: h b').flatten))
            have hassoc : bs.map g ++ (h b ++ (bs.map h).flatten) = (bs.map g ++ h b) ++ (bs.map h).flatten := by
              have ha : ∀ u v w : List γ, u ++ (v ++ w) = (u ++ v) ++ w := by
                intro u v w; induction u with | nil => rfl | cons x xs ihu => exact congrArg (x :: ·) ihu
              exact ha _ _ _
            have hassoc2 : (h b ++ bs.map g) ++ (bs.map h).flatten = h b ++ (bs.map g ++ (bs.map h).flatten) := by
              have ha : ∀ u v w : List γ, (u ++ v) ++ w = u ++ (v ++ w) := by
                intro u v w; induction u with | nil => rfl | cons x xs ihu => exact congrArg (x :: ·) ihu
              exact ha _ _ _
            rw [hassoc]
            apply ListPerm.cons (g b)
            apply ListPerm.trans (listPerm_append_left (listPerm_append_comm (bs.map g) (h b)) _)
            rw [hassoc2]
            exact listPerm_append_right (h b) ihb
      exact .trans h1 (hzip bs (fun b => f a b) (fun b => rest.map fun a' => f a' b))

/-- Every Cartesian power `cartesianPower alpha m` is transposition-closed (`OrbitClosed`). -/
public theorem orbitClosed_cartesianPower (alpha : List Int) :
    ∀ m : Nat, OrbitClosed (cartesianPower alpha m)
  | 0 => fun i => Fin.elim0 i
  | 1 => fun i j => by
      have hij : i = j := Fin.ext (by omega0)
      subst hij
      have hid : (cartesianPower alpha 1).map (IntVec.swap i i) = cartesianPower alpha 1 := by
        have h : ∀ l : List (IntVec 1), l.map (IntVec.swap i i) = l := by
          intro l; induction l with
          | nil => rfl
          | cons v rest ih => exact congrArg₂ List.cons (intVec_swap_self i v) ih
        exact h _
      rw [hid]
      exact listPerm_refl _
  | m + 2 => by
      have ih := orbitClosed_cartesianPower alpha (m + 1)
      -- First prove adjacent transposition `(0, 1)` permutes `cartesianPower alpha (m + 2)`!
      have hadj01 : ListPerm
          ((cartesianPower alpha (m + 2)).map
            (IntVec.swap (0 : Fin (m + 2)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩))
          (cartesianPower alpha (m + 2)) := by
        let i0 : Fin (m + 2) := 0
        let i1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
        change ListPerm
          (((alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).flatten).map
            (IntVec.swap i0 i1))
          ((alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).flatten)
        -- Unroll `cartesianPower alpha (m + 1)` into `alpha × cartesianPower alpha m`!
        have hunroll : ∀ f : Int → Int → IntVec m → IntVec (m + 2),
            (alpha.map fun a =>
                ((alpha.map fun b => (cartesianPower alpha m).map fun w => IntVec.cons b w).flatten).map
                  fun v => match v with | .cons b tail => f a b tail).flatten =
              ((alpha.map fun a => alpha.map fun b =>
                (cartesianPower alpha m).map fun w => f a b w).flatten).flatten := by
          intro f
          have h1 : ∀ a : Int,
              ((alpha.map fun b => (cartesianPower alpha m).map fun w => IntVec.cons b w).flatten).map
                  (fun v : IntVec (m + 1) => match v with | .cons b tail => f a b tail) =
                (alpha.map fun b => (cartesianPower alpha m).map fun w => f a b w).flatten := by
            intro a
            rw [flatten_map_eq, map_map_eq]
            congr 1
            apply map_congr_eq
            intro b
            rw [map_map_eq]
            rfl
          have hflat2 : ∀ ls : List (List (List (IntVec (m + 2)))),
              (ls.map List.flatten).flatten = ls.flatten.flatten := by
            intro ls
            induction ls with
            | nil => rfl
            | cons l rest ihl =>
                change l.flatten ++ (rest.map List.flatten).flatten = (l ++ rest.flatten).flatten
                have hfa : ∀ u v : List (List (IntVec (m + 2))), (u ++ v).flatten = u.flatten ++ v.flatten := by
                  intro u v; induction u with
                  | nil => rfl
                  | cons x xs ihu =>
                      change x ++ (xs ++ v).flatten = (x ++ xs.flatten) ++ v.flatten
                      rw [ihu]
                      have ha : ∀ p q r : List (IntVec (m + 2)), p ++ (q ++ r) = (p ++ q) ++ r := by
                        intro p q r; induction p with | nil => rfl | cons z zs ihp => exact congrArg (z :: ·) ihp
                      exact ha _ _ _
                rw [hfa, ihl]
          have heq : (alpha.map fun a =>
                ((alpha.map fun b => (cartesianPower alpha m).map fun w => IntVec.cons b w).flatten).map
                  fun v => match v with | .cons b tail => f a b tail) =
              ((alpha.map fun a => alpha.map fun b =>
                (cartesianPower alpha m).map fun w => f a b w).map List.flatten) := by
            rw [map_map_eq]
            apply map_congr_eq
            intro a
            exact h1 a
          rw [← hflat2]
          exact congrArg List.flatten heq
        have hswapCons : ∀ (a b : Int) (w : IntVec m),
            (IntVec.cons a (IntVec.cons b w)).swap i0 i1 = IntVec.cons b (IntVec.cons a w) := by
          intro a b w
          apply intVec_ext_get
          intro r
          rw [intVec_get_swap]
          refine Fin.cases ?_ ?_ r
          · rw [swapFin_left]; rfl
          · intro r1
            refine Fin.cases ?_ ?_ r1
            · change (IntVec.cons a (IntVec.cons b w)).get (swapFin i0 i1 i1) = a
              rw [swapFin_right]; rfl
            · intro r2
              have hne0 : r2.succ.succ ≠ i0 := fun h => by
                have hv := congrArg Fin.val h; change r2.val + 2 = 0 at hv; omega0
              have hne1 : r2.succ.succ ≠ i1 := fun h => by
                have hv := congrArg Fin.val h; change r2.val + 2 = 1 at hv; omega0
              rw [swapFin_other hne0 hne1]
              rfl
        have hLHS : ((alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).flatten).map
              (IntVec.swap i0 i1) =
            ((alpha.map fun a => alpha.map fun b => (cartesianPower alpha m).map fun w =>
              IntVec.cons b (IntVec.cons a w)).flatten).flatten := by
          rw [flatten_map_eq, map_map_eq]
          have hinner : (alpha.map fun a =>
                ((cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).map (IntVec.swap i0 i1)) =
              (alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v =>
                match v with | .cons b tail => IntVec.cons b (IntVec.cons a tail)) := by
            apply map_congr_eq
            intro a
            rw [map_map_eq]
            apply map_congr_eq
            intro v
            cases v with
            | cons b tail => exact hswapCons a b tail
          rw [hinner]
          exact hunroll (fun a b w => IntVec.cons b (IntVec.cons a w))
        have hRHS : (alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).flatten =
            ((alpha.map fun a => alpha.map fun b => (cartesianPower alpha m).map fun w =>
              IntVec.cons a (IntVec.cons b w)).flatten).flatten := by
          have hinner : (alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v) =
              (alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v =>
                match v with | .cons b tail => IntVec.cons a (IntVec.cons b tail)) := by
            apply map_congr_eq
            intro a
            apply map_congr_eq
            intro v
            cases v with | cons b tail => rfl
          rw [hinner]
          exact hunroll (fun a b w => IntVec.cons a (IntVec.cons b w))
        rw [hLHS, hRHS]
        have hflatPerm : ∀ {ls₁ ls₂ : List (List (IntVec (m + 2)))},
            ListPerm ls₁ ls₂ → ListPerm ls₁.flatten ls₂.flatten := by
          intro ls₁ ls₂ hp
          induction hp with
          | nil => exact .nil
          | cons x _ ihp => exact listPerm_append_right x ihp
          | swap x y l =>
              change ListPerm (x ++ (y ++ l.flatten)) (y ++ (x ++ l.flatten))
              have ha : ∀ p q r : List (IntVec (m + 2)), p ++ (q ++ r) = (p ++ q) ++ r := by
                intro p q r; induction p with | nil => rfl | cons z zs ihp => exact congrArg (z :: ·) ihp
              rw [ha x y l.flatten, ha y x l.flatten]
              exact listPerm_append_left (listPerm_append_comm x y) l.flatten
          | trans _ _ ih1 ih2 => exact .trans ih1 ih2
        exact hflatPerm (listPerm_flatten_swap_grid (fun a b => (cartesianPower alpha m).map fun w =>
          IntVec.cons b (IntVec.cons a w)) alpha alpha)
      -- Second, any tail transposition `(i'.succ, j'.succ)` permutes each fiber by IH!
      have htail : ∀ (i' j' : Fin (m + 1)),
          ListPerm ((cartesianPower alpha (m + 2)).map (IntVec.swap i'.succ j'.succ))
            (cartesianPower alpha (m + 2)) := by
        intro i' j'
        change ListPerm
          (((alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).flatten).map
            (IntVec.swap i'.succ j'.succ))
          ((alpha.map fun a => (cartesianPower alpha (m + 1)).map fun v => IntVec.cons a v).flatten)
        rw [flatten_map_eq, map_map_eq]
        apply listPerm_flatten_congr
        · rw [length_map_exact, length_map_exact]
        · intro k h1 h2
          have hk : k < alpha.length := by rw [length_map_exact] at h1; exact h1
          have hget : ∀ {α β : Type} (f : α → β) (l : List α) (idx : Nat) (hl : idx < l.length)
              (hm : idx < (l.map f).length), listGetFin (l.map f) ⟨idx, hm⟩ = f (listGetFin l ⟨idx, hl⟩) := by
            intro _ _ f l
            induction l with
            | nil => intro _ hl _; exact False.elim (Nat.not_lt_zero _ hl)
            | cons x rest ihl =>
                intro idx hl hm
                cases idx with
                | zero => rfl
                | succ idx => exact ihl idx (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hm)
          rw [hget _ alpha k hk h1, hget _ alpha k hk h2, map_map_eq]
          let a := listGetFin alpha ⟨k, hk⟩
          have hcomm : ∀ v : IntVec (m + 1),
              (IntVec.cons a v).swap i'.succ j'.succ = IntVec.cons a (v.swap i' j') := by
            intro v
            apply intVec_ext_get
            intro r
            rw [intVec_get_swap]
            refine Fin.cases ?_ ?_ r
            · have hne1 : (0 : Fin (m + 2)) ≠ i'.succ := fun h => by
                have hv := congrArg Fin.val h; change 0 = i'.val + 1 at hv; omega0
              have hne2 : (0 : Fin (m + 2)) ≠ j'.succ := fun h => by
                have hv := congrArg Fin.val h; change 0 = j'.val + 1 at hv; omega0
              rw [swapFin_other hne1 hne2]; rfl
            · intro r'
              change (IntVec.cons a v).get (swapFin i'.succ j'.succ r'.succ) = (v.swap i' j').get r'
              rw [intVec_get_swap]
              cases decEq r' i' with
              | isTrue hr => subst hr; rw [swapFin_left, swapFin_left]; rfl
              | isFalse hri =>
                  cases decEq r' j' with
                  | isTrue hr => subst hr; rw [swapFin_right, swapFin_right]; rfl
                  | isFalse hrj =>
                      have hne1 : r'.succ ≠ i'.succ := fun hs => hri (Fin.ext (Nat.succ.inj (congrArg Fin.val hs)))
                      have hne2 : r'.succ ≠ j'.succ := fun hs => hrj (Fin.ext (Nat.succ.inj (congrArg Fin.val hs)))
                      rw [swapFin_other hne1 hne2, swapFin_other hri hrj]; rfl
          have hrew : ((cartesianPower alpha (m + 1)).map fun v => (IntVec.cons a v).swap i'.succ j'.succ) =
              (((cartesianPower alpha (m + 1)).map (IntVec.swap i' j')).map fun v => IntVec.cons a v) := by
            rw [map_map_eq]
            exact map_congr_eq hcomm _
          rw [hrew]
          exact listPerm_map (fun v => IntVec.cons a v) (ih i' j')
      -- Combine: every transposition `(i, j)` is `(i', j')` in tail, `(0, 0)`,
      -- or `(0, k) = (1, k) ∘ (0, 1) ∘ (1, k)`.
      intro i j
      have h0k : ∀ k' : Fin (m + 1),
          ListPerm ((cartesianPower alpha (m + 2)).map (IntVec.swap (0 : Fin (m + 2)) k'.succ))
            (cartesianPower alpha (m + 2)) := by
        intro k'
        let i0 : Fin (m + 2) := 0
        let i1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
        let i1' : Fin (m + 1) := 0
        cases decEq k' i1' with
        | isTrue h =>
            have hk1 : k'.succ = i1 := Fin.ext (by rw [h]; rfl)
            rw [hk1]
            exact hadj01
        | isFalse hne =>
            have hconj : ∀ v : IntVec (m + 2),
                v.swap i0 k'.succ = ((v.swap i1'.succ k'.succ).swap i0 i1).swap i1'.succ k'.succ := by
              intro v
              apply intVec_ext_get
              intro r
              rw [intVec_get_swap, intVec_get_swap, intVec_get_swap, intVec_get_swap]
              have hi1Eq : i1'.succ = i1 := rfl
              rw [hi1Eq]
              have hne1k : i1 ≠ k'.succ := fun hs => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val hs))).symm
              have hne0k : i0 ≠ k'.succ := fun hs => by
                have hv := congrArg Fin.val hs; change 0 = k'.val + 1 at hv; omega0
              have hne01 : i0 ≠ i1 := fun hs => by
                have hv := congrArg Fin.val hs; change 0 = 1 at hv; omega0
              cases decEq r i0 with
              | isTrue hr0 =>
                  subst hr0
                  rw [swapFin_left, swapFin_other hne01 hne0k, swapFin_left, swapFin_left]
              | isFalse hr0 =>
                  cases decEq r i1 with
                  | isTrue hr1 =>
                      subst hr1
                      rw [swapFin_other (fun h => hne01 h.symm) hne1k, swapFin_left,
                        swapFin_other (fun h => hne0k h.symm) (fun h => hne1k h.symm), swapFin_right]
                  | isFalse hr1 =>
                      cases decEq r k'.succ with
                      | isTrue hrk =>
                          subst hrk
                          rw [swapFin_right, swapFin_right, swapFin_right, swapFin_other hne01 hne0k]
                      | isFalse hrk =>
                          rw [swapFin_other hr0 hrk, swapFin_other hr1 hrk, swapFin_other hr0 hr1,
                            swapFin_other hr1 hrk]
            have hmap : (cartesianPower alpha (m + 2)).map (IntVec.swap i0 k'.succ) =
                (((cartesianPower alpha (m + 2)).map (IntVec.swap i1'.succ k'.succ)).map
                  (IntVec.swap i0 i1)).map (IntVec.swap i1'.succ k'.succ) := by
              rw [map_map_eq, map_map_eq]
              exact map_congr_eq hconj _
            rw [hmap]
            have hp1 := listPerm_map (IntVec.swap i1'.succ k'.succ) (listPerm_map (IntVec.swap i0 i1) (htail i1' k'))
            have hp2 := listPerm_map (IntVec.swap i1'.succ k'.succ) hadj01
            exact .trans hp1 (.trans hp2 (htail i1' k'))
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · have hid : (cartesianPower alpha (m + 2)).map (IntVec.swap (0 : Fin (m + 2)) 0) =
              cartesianPower alpha (m + 2) := by
            have h : ∀ l : List (IntVec (m + 2)), l.map (IntVec.swap 0 0) = l := by
              intro l; induction l with
              | nil => rfl
              | cons v rest ih => exact congrArg₂ List.cons (intVec_swap_self 0 v) ih
            exact h _
          rw [hid]
          exact listPerm_refl _
        · intro j'; exact h0k j'
      · intro i'
        refine Fin.cases ?_ ?_ j
        · have hcomm : (cartesianPower alpha (m + 2)).map (IntVec.swap i'.succ (0 : Fin (m + 2))) =
              (cartesianPower alpha (m + 2)).map (IntVec.swap 0 i'.succ) :=
            map_congr_eq (fun v => intVec_swap_comm i'.succ 0 v) _
          rw [hcomm]
          exact h0k i'
        · intro j'; exact htail i' j'

public theorem orbitClosed_subsetVecs (m : Nat) : OrbitClosed (subsetVecs m) :=
  orbitClosed_cartesianPower [0, 1] m

public theorem orbitClosed_boxVecs (d m : Nat) : OrbitClosed (boxVecs d m) :=
  orbitClosed_cartesianPower (symRange d) m

public theorem zero_mem_subsetVecs : ∀ m : Nat, IntVec.zero m ∈ subsetVecs m
  | 0 => List.mem_cons_self ..
  | m + 1 => by
      change IntVec.cons 0 (IntVec.zero m) ∈
        ((subsetVecs m).map fun v => IntVec.cons 0 v) ++
          (((subsetVecs m).map fun v => IntVec.cons 1 v) ++ [])
      have hmemMap : ∀ {α β : Type} (f : α → β) {x : α} {l : List α}, x ∈ l → f x ∈ l.map f := by
        intro _ _ f x l hx
        induction l with
        | nil => cases hx
        | cons a rest ih =>
            cases mem_cons.mp hx with
            | inl h => rw [h]; exact List.mem_cons_self ..
            | inr hr => exact List.mem_cons_of_mem (f a) (ih hr)
      have hmemApp : ∀ {α : Type} {x : α} {l₁ l₂ : List α}, x ∈ l₁ → x ∈ l₁ ++ l₂ := by
        intro _ x l₁ l₂ hx
        induction l₁ with
        | nil => cases hx
        | cons a rest ih =>
            cases mem_cons.mp hx with
            | inl h => rw [h]; exact List.mem_cons_self ..
            | inr hr => exact List.mem_cons_of_mem a (ih hr)
      exact hmemApp (hmemMap (fun v => IntVec.cons 0 v) (zero_mem_subsetVecs m))

end Purelib.Polynomial.Symmetric.OrbitPolynomial
