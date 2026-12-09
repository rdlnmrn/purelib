module

public import Purelib.GameTheory.SimplexVector
import Purelib.LinearAlgebra.LinearProgramming.StandardForm
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Expected payoffs, best-response support, symmetry, and positive affine invariance for bimatrix games. -/

public section

namespace Purelib.GameTheory

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

variable {m n : Nat}

/-- A pure row action's expected payoff against a column strategy. -/
@[expose] def rowPayoff (A : Fin m → Fin n → Rational) (q : SimplexVector n) (i : Fin m) : Rational :=
  q.mean (A i)

/-- A pure column action's expected payoff against a row strategy. -/
@[expose] def colPayoff (A : Fin m → Fin n → Rational) (p : SimplexVector m) (j : Fin n) : Rational :=
  p.mean (fun i => A i j)

/-- The expected matrix entry under the two independently mixed strategies. -/
@[expose] def bilinearPayoff (A : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) : Rational :=
  p.mean (rowPayoff A q)

/-- The same joint expectation is obtained by averaging the pure columns. -/
theorem bilinear_columns (A : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) :
    bilinearPayoff A p q = q.mean (colPayoff A p) := by
  calc
    _ = dot p.weight (fun i => dot (A i) q.weight) := dot_comm _ _
    _ = _ := (dot_transpose A p.weight q.weight).symm.trans (sumFin_congr fun j =>
      congrArg (fun v => v * q.weight j) (dot_comm _ _))

/-- Negating every payoff entry negates the expected payoff. -/
theorem bilinear_neg (A : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) :
    bilinearPayoff (fun i j => -A i j) p q = -bilinearPayoff A p q :=
  (p.mean_congr fun i => q.mean_neg (A i)).trans (p.mean_neg (rowPayoff A q))

/-- Scaling every payoff entry scales the expected payoff by the same factor. -/
theorem bilinear_scale (A : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) (c : Rational) :
    bilinearPayoff (fun i j => c * A i j) p q = c * bilinearPayoff A p q :=
  (p.mean_congr fun i => q.mean_scale c (A i)).trans (p.mean_scale c (rowPayoff A q))

/-- Adding two payoff matrices adds their expected payoffs. -/
theorem bilinear_add (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) :
    bilinearPayoff (fun i j => A i j + B i j) p q = bilinearPayoff A p q + bilinearPayoff B p q :=
  (p.mean_congr fun i => q.mean_add (A i) (B i)).trans (p.mean_add (rowPayoff A q) (rowPayoff B q))

/-- Entrywise comparison of payoff matrices is preserved by expected payoffs. -/
theorem bilinear_mono {A B : Fin m → Fin n → Rational} (h : ∀ i j, A i j ≤ B i j)
    (p : SimplexVector m) (q : SimplexVector n) : bilinearPayoff A p q ≤ bilinearPayoff B p q :=
  dot_le (fun i => dot_le (h i) q.nonneg) p.nonneg

/-- Adding a constant to each matrix entry adds it to the expected payoff. -/
theorem bilinear_shift (A : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) (c : Rational) :
    bilinearPayoff (fun i j => A i j + c) p q = bilinearPayoff A p q + c :=
  (p.mean_congr fun i => q.mean_shift (A i) c).trans (p.mean_shift (rowPayoff A q) c)

/-- Both players weakly prefer their displayed mix to every unilateral pure deviation. -/
structure NashEquilibrium (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) : Prop where
  /-- No pure row earns more with the column strategy fixed. -/
  row : ∀ i, rowPayoff A q i ≤ bilinearPayoff A p q
  /-- No pure column earns more with the row strategy fixed. -/
  column : ∀ j, colPayoff B p j ≤ bilinearPayoff B p q

/-- A strategy pair is a Nash equilibrium exactly when neither player can gain by any mixed deviation. -/
theorem nashEquilibrium_iff_mixed (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) :
    NashEquilibrium A B p q ↔
      (∀ r, bilinearPayoff A r q ≤ bilinearPayoff A p q) ∧
      (∀ s, bilinearPayoff B p s ≤ bilinearPayoff B p q) := by
  constructor
  · intro h
    exact ⟨fun r => r.mean_le h.row, fun s => (bilinear_columns B p s).trans_le (s.mean_le h.column)⟩
  · intro ⟨rows, cols⟩
    exact ⟨fun i => (SimplexVector.mean_pure i (rowPayoff A q)).symm.trans_le (rows (.pure i)),
      fun j => ((bilinear_columns B p (.pure j)).trans (SimplexVector.mean_pure j _)).symm.trans_le (cols (.pure j))⟩

/-- Interchanging the two players transposes both payoff matrices and swaps their strategies. -/
theorem nashEquilibrium_swap (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) :
    NashEquilibrium A B p q ↔ NashEquilibrium (fun j i => B i j) (fun j i => A i j) q p := by
  have swapA : bilinearPayoff (fun j i => A i j) q p = bilinearPayoff A p q :=
    (bilinear_columns (fun j i => A i j) q p).trans rfl
  have swapB : bilinearPayoff (fun j i => B i j) q p = bilinearPayoff B p q :=
    (bilinear_columns (fun j i => B i j) q p).trans rfl
  constructor
  · intro h
    exact ⟨fun j => (h.column j).trans_eq swapB.symm, fun i => (h.row i).trans_eq swapA.symm⟩
  · intro h
    exact ⟨fun i => (h.column i).trans_eq swapA, fun j => (h.row j).trans_eq swapB⟩

private theorem support_attains {k : Nat} (p : SimplexVector k) (v : Fin k → Rational)
    (bound : ∀ i, v i ≤ p.mean v) (i : Fin k) (pos : 0 < p.weight i) : v i = p.mean v := by
  apply le_antisymm (bound i)
  apply le_of_not_gt
  intro strict
  have gapPos : 0 < p.mean v - v i := by
    have h := Order.Arithmetic.add_lt_add_right_direct strict (-v i)
    rw [show v i + -v i = 0 by ring1, show p.mean v + -v i = p.mean v - v i by ring1] at h
    exact h
  have nn (t : Fin k) : 0 ≤ p.mean v - v t := Order.Arithmetic.sub_nonneg_direct (bound t)
  have totalZero : p.mean (fun t => p.mean v - v t) = 0 := by
    calc
      _ = p.mean (fun t => p.mean v + -v t) := p.mean_congr fun t => by ring1
      _ = p.mean (fun _ => p.mean v) + p.mean (fun t => -v t) := p.mean_add _ _
      _ = p.mean v + -p.mean v := by rw [p.mean_const, p.mean_neg]
      _ = 0 := by ring1
  exact (p.mean_pos_of nn i gapPos pos).ne' totalZero

/-- Every pure row action played with positive probability in a Nash equilibrium attains the equilibrium payoff. -/
theorem nashEquilibrium_row_support {A B : Fin m → Fin n → Rational} {p : SimplexVector m} {q : SimplexVector n}
    (eq : NashEquilibrium A B p q) (i : Fin m) (pos : 0 < p.weight i) :
    rowPayoff A q i = bilinearPayoff A p q :=
  support_attains p (rowPayoff A q) eq.row i pos

/-- Every pure column action played with positive probability in a Nash equilibrium attains the equilibrium payoff. -/
theorem nashEquilibrium_col_support {A B : Fin m → Fin n → Rational} {p : SimplexVector m} {q : SimplexVector n}
    (eq : NashEquilibrium A B p q) (j : Fin n) (pos : 0 < q.weight j) :
    colPayoff B p j = bilinearPayoff B p q :=
  (support_attains q (colPayoff B p)
    (fun k => (eq.column k).trans_eq (bilinear_columns B p q)) j pos).trans (bilinear_columns B p q).symm

set_option genInjectivity false in
/-- An exact pair of mixed strategies carrying the two Nash best-response inequalities. -/
structure NashSolution (A B : Fin m → Fin n → Rational) where
  /-- The row player's mixed strategy. -/ row : SimplexVector m
  /-- The column player's mixed strategy. -/ column : SimplexVector n
  /-- Neither player can profit by a unilateral pure deviation. -/ equilibrium : NashEquilibrium A B row column

/-- Positive scaling of each player's payoffs together with any opponent-dependent shift preserves Nash equilibria. -/
theorem nashEquilibrium_affine (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n)
    {α β : Rational} (hα : 0 < α) (hβ : 0 < β) (a : Fin n → Rational) (b : Fin m → Rational) :
    NashEquilibrium (fun i j => α * A i j + a j) (fun i j => β * B i j + b i) p q ↔
      NashEquilibrium A B p q := by
  have rows (i : Fin m) : rowPayoff (fun k j => α * A k j + a j) q i = α * rowPayoff A q i + q.mean a :=
    (q.mean_add _ _).trans (congrArg (· + q.mean a) (q.mean_scale α (A i)))
  have cols (j : Fin n) : colPayoff (fun i k => β * B i k + b i) p j = β * colPayoff B p j + p.mean b :=
    (p.mean_add _ _).trans (congrArg (· + p.mean b) (p.mean_scale β (fun i => B i j)))
  have rowJoint : bilinearPayoff (fun i j => α * A i j + a j) p q = α * bilinearPayoff A p q + q.mean a :=
    (p.mean_congr rows).trans ((p.mean_shift _ _).trans (congrArg (· + q.mean a) (p.mean_scale α _)))
  have colJoint : bilinearPayoff (fun i j => β * B i j + b i) p q = β * bilinearPayoff B p q + p.mean b :=
    (bilinear_columns _ p q).trans ((q.mean_congr cols).trans ((q.mean_shift _ _).trans
      (congrArg (· + p.mean b) ((q.mean_scale β _).trans
        (congrArg (β * ·) (bilinear_columns B p q).symm)))))
  have cancel (c : Rational) (hc : 0 < c) {u v : Rational} (h : c * u ≤ c * v) : u ≤ v := by
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct h (Order.Field.inv_pos_direct hc).le
    rw [← Purelib.Data.Rat.Fraction.mul_assoc, ← Purelib.Data.Rat.Fraction.mul_assoc,
      Field.inv_mul_cancel c hc.ne', one_mul, one_mul] at scaled
    exact scaled
  constructor
  · intro h
    constructor
    · intro i
      have bound := h.row i
      rw [rows, rowJoint] at bound
      exact cancel α hα (Order.Arithmetic.le_of_add_le_add_right_direct bound)
    · intro j
      have bound := h.column j
      rw [cols, colJoint] at bound
      exact cancel β hβ (Order.Arithmetic.le_of_add_le_add_right_direct bound)
  · intro h
    constructor
    · intro i
      rw [rows, rowJoint]
      exact Order.Arithmetic.add_le_add_right_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (h.row i) hα.le) _
    · intro j
      rw [cols, colJoint]
      exact Order.Arithmetic.add_le_add_right_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (h.column j) hβ.le) _

/-- Entrywise equal payoff matrices have the exact same Nash equilibria. -/
theorem nashEquilibrium_congr {A A' B B' : Fin m → Fin n → Rational}
    (hA : ∀ i j, A i j = A' i j) (hB : ∀ i j, B i j = B' i j)
    {p : SimplexVector m} {q : SimplexVector n} :
    NashEquilibrium A B p q ↔ NashEquilibrium A' B' p q := by
  have rA (i : Fin m) : rowPayoff A q i = rowPayoff A' q i := q.mean_congr (hA i)
  have cB (j : Fin n) : colPayoff B p j = colPayoff B' p j := p.mean_congr (fun i => hB i j)
  have jA : bilinearPayoff A p q = bilinearPayoff A' p q := p.mean_congr rA
  have jB : bilinearPayoff B p q = bilinearPayoff B' p q :=
    (bilinear_columns B p q).trans ((q.mean_congr cB).trans (bilinear_columns B' p q).symm)
  exact ⟨fun h => ⟨fun i => (rA i).symm.trans_le ((h.row i).trans_eq jA),
      fun j => (cB j).symm.trans_le ((h.column j).trans_eq jB)⟩,
    fun h => ⟨fun i => (rA i).trans_le ((h.row i).trans_eq jA.symm),
      fun j => (cB j).trans_le ((h.column j).trans_eq jB.symm)⟩⟩

/-- Each player's payoffs may be shifted by any function of the opponent's action without changing equilibria. -/
theorem nashEquilibrium_opponentShift (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n)
    (a : Fin n → Rational) (b : Fin m → Rational) :
    NashEquilibrium (fun i j => A i j + a j) (fun i j => B i j + b i) p q ↔
      NashEquilibrium A B p q :=
  (nashEquilibrium_congr (fun i j => congrArg (· + a j) (_root_.one_mul (A i j)).symm)
    (fun i j => congrArg (· + b i) (_root_.one_mul (B i j)).symm)).trans
    (nashEquilibrium_affine A B p q (α := 1) (β := 1) (by decide +kernel) (by decide +kernel) a b)

/-- Shifting either player's entire payoff matrix by a constant preserves the equilibrium conditions. -/
theorem nashEquilibrium_shift (A B : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n)
    (a b : Rational) : NashEquilibrium (fun i j => A i j + a) (fun i j => B i j + b) p q ↔
      NashEquilibrium A B p q :=
  nashEquilibrium_opponentShift A B p q (fun _ => a) (fun _ => b)

end Purelib.GameTheory

end
