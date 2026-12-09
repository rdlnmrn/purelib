module

public import Purelib.GameTheory.Bimatrix.LabelPivot
public import Purelib.LinearAlgebra.LinearProgramming.FeasibleBases
public import Purelib.LinearAlgebra.LinearProgramming.PhaseTwo
public import Purelib.LinearAlgebra.LinearProgramming.RowBasis
import Purelib.LinearAlgebra.LinearProgramming.BlockPairing
import Purelib.LinearAlgebra.LinearProgramming.Direction
import Purelib.Data.Fin.Minimum
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Ring.Normalization

/-! Bounded positive-payoff best-response polytopes, their reversible lexicographic pivots, and vertex readback. -/

public section

namespace Purelib.GameTheory.Bimatrix

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

attribute [local instance 1100] instBEqOfDecidableEq instLawfulBEq

variable {m n r s : Nat}

set_option genInjectivity false in
/-- Nonnegative column coefficients of a unit-right-hand-side polytope, with slack labels and bounded directions. -/
structure Polytope (r s : Nat) where
  /-- The constraint coefficients with all original and slack labels in their common order. -/
  matrix : Fin r → Fin s → Rational
  /-- The slack label specific to each constraint. -/
  slack : Fin r → Fin s
  /-- Each slack column is the appropriate unit column. -/
  unit : ∀ i j, matrix i (slack j) = if i = j then 1 else 0
  /-- All coefficients in the initial equations are nonnegative. -/
  nonnegative : ∀ i j, 0 ≤ matrix i j
  /-- Every original or slack label occurs positively in at least one constraint. -/
  hits : ∀ j, ∃ i, 0 < matrix i j

namespace Polytope

/-- The column player's polytope has the shared label order consisting of row slacks followed by column actions. -/
def column (A : Fin m → Fin n → Rational) (positive : ∀ i j, 0 < A i j) (hm : 0 < m) : Polytope m (m + n) :=
  let mat := fun i => Data.Fin.addCases (fun k => if i = k then (1 : Rational) else 0) (A i)
  { matrix := mat, slack := Fin.castAdd n
    unit := fun i j => Data.Fin.addCases_left (fun k => if i = k then 1 else 0) (A i) j
    nonnegative := fun i j => by
      rcases Data.Fin.addCases_split j with ⟨k, eq⟩ | ⟨k, eq⟩ <;> subst j
      · change 0 ≤ Data.Fin.addCases _ _ (Fin.castAdd n k)
        rw [Data.Fin.addCases_left]; split <;> decide +kernel
      · exact (positive i k).le.trans_eq (Data.Fin.addCases_right _ (A i) k).symm
    hits := fun j => by
      rcases Data.Fin.addCases_split j with ⟨k, eq⟩ | ⟨k, eq⟩ <;> subst j
      · refine ⟨k, ?_⟩
        change 0 < Data.Fin.addCases _ _ (Fin.castAdd n k)
        rw [Data.Fin.addCases_left, ite_eq_left rfl]; decide +kernel
      · exact ⟨⟨0, hm⟩, (positive _ _).trans_eq (Data.Fin.addCases_right _ _ k).symm⟩ }

/-- The row player's polytope has the same common labels, with row actions followed by column slacks. -/
def row (B : Fin m → Fin n → Rational) (positive : ∀ i j, 0 < B i j) (hn : 0 < n) : Polytope n (m + n) :=
  let mat := fun j => Data.Fin.addCases (fun i => B i j) (fun k => if j = k then (1 : Rational) else 0)
  { matrix := mat, slack := Fin.natAdd m
    unit := fun j k => Data.Fin.addCases_right (fun i => B i j) (fun t => if j = t then 1 else 0) k
    nonnegative := fun j t => by
      rcases Data.Fin.addCases_split t with ⟨i, eq⟩ | ⟨k, eq⟩ <;> subst t
      · exact (positive i j).le.trans_eq (Data.Fin.addCases_left (fun k => B k j) _ i).symm
      · change 0 ≤ Data.Fin.addCases _ _ (Fin.natAdd m k)
        rw [Data.Fin.addCases_right]; split <;> decide +kernel
    hits := fun t => by
      rcases Data.Fin.addCases_split t with ⟨i, eq⟩ | ⟨k, eq⟩ <;> subst t
      · exact ⟨⟨0, hn⟩, (positive i ⟨0, hn⟩).trans_eq (Data.Fin.addCases_left (fun k => B k ⟨0, hn⟩) _ i).symm⟩
      · refine ⟨k, ?_⟩
        change 0 < Data.Fin.addCases _ _ (Fin.natAdd m k)
        rw [Data.Fin.addCases_right, ite_eq_left rfl]; decide +kernel }

private theorem dot_slack {k : Nat} (i : Fin k) (v : Fin k → Rational) :
    dot (fun j => if i = j then 1 else 0) v = v i := by
  apply Eq.trans _ (dot_unit_left i v)
  apply sumFin_congr
  intro j
  change (if i = j then 1 else 0) * v j = (if j = i then 1 else 0) * v j
  by_cases same : i = j
  · subst j; rfl
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]

/-- The row polytope reads each column's payoff plus its slack from the original two coordinate blocks. -/
theorem row_equation (B : Fin m → Fin n → Rational) (positive : ∀ i j, 0 < B i j) (hn : 0 < n)
    (x : Fin (m + n) → Rational) (j : Fin n) :
    dot ((row B positive hn).matrix j) x =
      dot (fun i => B i j) (fun i => x (Fin.castAdd n i)) + x (Fin.natAdd m j) := by
  change dot (Data.Fin.addCases _ _) x = _
  rw [dot_blocks_left, dot_slack]

/-- The column polytope reads each row's payoff plus its slack from the original two coordinate blocks. -/
theorem column_equation (A : Fin m → Fin n → Rational) (positive : ∀ i j, 0 < A i j) (hm : 0 < m)
    (y : Fin (m + n) → Rational) (i : Fin m) :
    dot ((column A positive hm).matrix i) y =
      dot (A i) (fun j => y (Fin.natAdd m j)) + y (Fin.castAdd n i) := by
  change dot (Data.Fin.addCases _ _) y = _
  rw [dot_blocks_left, dot_slack, Purelib.Data.Rat.Fraction.add_comm]

/-- The row polytope's original slack labels form the second coordinate block. -/
theorem row_slack (B : Fin m → Fin n → Rational) (positive : ∀ i j, 0 < B i j) (hn : 0 < n) (j : Fin n) :
    (row B positive hn).slack j = Fin.natAdd m j := (rfl)

/-- The column polytope's original slack labels form the first coordinate block. -/
theorem column_slack (A : Fin m → Fin n → Rational) (positive : ∀ i j, 0 < A i j) (hm : 0 < m) (i : Fin m) :
    (column A positive hm).slack i = Fin.castAdd n i := (rfl)

variable (P : Polytope r s)

/-- The underlying unit-right-hand-side constraint system with zero objective. -/
@[expose] def program : Program r s := ⟨P.matrix, fun _ => 1, fun _ => 0⟩

/-- The initial feasible dictionary puts every slack in the basis. -/
@[expose] def origin : Dictionary P.program r :=
  (RowBasis.identity P.program P.slack P.unit (fun _ => (by decide +kernel : (0 : Rational) ≤ 1))).dictionary

/-- A nonnegative null direction must vanish in every coordinate because every column has a positive coefficient. -/
theorem bounded {d : Fin s → Rational} (nn : ∀ j, 0 ≤ d j) (kernel : ∀ i, dot (P.matrix i) d = 0)
    (j : Fin s) : d j = 0 := by
  apply le_antisymm _ (nn j)
  apply le_of_not_gt
  intro pos
  obtain ⟨i, entry⟩ := P.hits j
  have bound := Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum (fun k => P.matrix i k * d k)
    (fun k => Order.Arithmetic.mul_nonneg_direct (P.nonnegative i k) (nn k)) j
  exact (Order.Arithmetic.mul_pos_direct entry pos).not_ge (bound.trans_eq (kernel i))

/-- Every nonbasic entering label is limited by an actual positive row in every representing feasible dictionary. -/
theorem available (D : Dictionary P.program r) (e : Fin s) (outside : e ∉ (D.tableau.basisSet D.canonical).val) :
    ∃ i, 0 < D.tableau.matrix i e := by
  cases Data.Fin.Minimum.first (fun i => 0 < D.tableau.matrix i e) with
  | found i hi _ => exact ⟨i, hi⟩
  | absent excluded =>
    have zero := P.bounded (D.tableau.direction_nonnegative e (fun i => le_of_not_gt (excluded i)))
      (D.represents.direction_kernel D.canonical e) e
    change (if e = e then 1 else 0) - D.tableau.scatter (fun k => D.tableau.matrix k e) e = 0 at zero
    rw [ite_eq_left rfl, D.tableau.scatter_nonbasic D.canonical _ outside,
      Purelib.Algebra.Ring.Normalization.sub_zero] at zero
    exact ((by decide +kernel : (1 : Rational) ≠ 0) zero).elim

section Pivots

variable (S : FeasibleBases P.program)

private abbrev keys (i : Fin S.keys.length) := (S.entry i).key.val

private abbrev state (a : Port (keys P S)) := (S.entry a.index).dictionary

private def leaving (a : Port (keys P S)) := by
  let D := state P S a
  exact LexRHS.leavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i a.label)
    D.inverse (P.available D.base a.label (fun h => a.outside (by
      change a.label ∈ (S.entry a.index).key.val
      rw [← (S.entry a.index).dictionary_key]
      exact h)))

private abbrev next (a : Port (keys P S)) := (state P S a).pivot a.label (leaving P S a)

private abbrev outLabel (a : Port (keys P S)) := (state P S a).base.tableau.basis (leaving P S a).index

private theorem present (a : Port (keys P S)) : outLabel P S a ∈ keys P S a.index := by
  rw [keys, ← (S.entry a.index).dictionary_key]
  exact ((state P S a).base.tableau.mem_basisSet (state P S a).base.canonical _).mpr ⟨_, rfl⟩

private theorem members (a : Port (keys P S)) (j : Fin s) :
    j ∈ (next P S a).base.key.val ↔ j = a.label ∨ (j ∈ keys P S a.index ∧ j ≠ outLabel P S a) := by
  rw [keys, ← (S.entry a.index).dictionary_key]
  exact (state P S a).base.key_exchange (next P S a).base a.label (leaving P S a).index
    ((state P S a).pivot_basis a.label (leaving P S a)) j

private def flip (a : Port (keys P S)) : Port (keys P S) :=
  let N := next P S a
  { index := S.locate N, label := outLabel P S a
    outside := fun h => by
      have mem : outLabel P S a ∈ N.base.key.val := S.locate_key N ▸ h
      rcases (members P S a _).mp mem with same | ⟨_, diff⟩
      · exact a.outside (same ▸ present P S a)
      · exact diff rfl }

private theorem flipped (a : Port (keys P S)) (j : Fin s) : j ∈ keys P S (flip P S a).index ↔
    j = a.label ∨ (j ∈ keys P S a.index ∧ j ≠ (flip P S a).label) := by
  change j ∈ (S.entry (S.locate (next P S a))).key.val ↔ _
  rw [S.locate_key]
  exact members P S a j

private theorem undo_label (a : Port (keys P S)) : (flip P S (flip P S a)).label = a.label := by
  let D := state P S a
  let l := leaving P S a
  let N := next P S a
  let entry := S.entry (S.locate N)
  have same := entry.leaving_label N (S.locate_key N).symm (outLabel P S a)
    (D.reverseRow a.label l) (leaving P S (flip P S a))
  have incoming : N.base.tableau.basis (D.reverseRow a.label l).index = a.label := by
    rw [D.reverse_index]
    exact (D.pivot_basis a.label l l.index).trans (ite_eq_left rfl)
  exact (entry.label _).trans (same.symm.trans incoming)

private theorem undo (a : Port (keys P S)) : flip P S (flip P S a) = a := by
  apply Port.eq_of_coords _ (undo_label P S a)
  apply S.index_injective
  apply Purelib.LinearAlgebra.LinearProgramming.Basis.eq_of_members
  intro j
  change j ∈ keys P S (flip P S (flip P S a)).index ↔ j ∈ keys P S a.index
  have first := flipped P S a j
  have second := flipped P S (flip P S a) j
  have returned := undo_label P S a
  constructor
  · intro mem
    rcases second.mp mem with out | ⟨atNext, diff⟩
    · exact out ▸ present P S a
    · rcases first.mp atNext with entering | ⟨old, _⟩
      · exact (diff (entering.trans returned.symm)).elim
      · exact old
  · intro old
    apply second.mpr
    by_cases out : j = (flip P S a).label
    · exact .inl out
    · exact .inr ⟨first.mpr (.inr ⟨old, out⟩), fun eq => a.outside (eq.trans returned ▸ old)⟩

/-- Exchange any nonbasic label by its unique lexicographic pivot and locate the result among the retained bases. -/
def pivots : LabelPivot S.keys.length s :=
  { keys := keys P S, flip := flip P S, reverse := undo P S, leaves := present P S, members := flipped P S }

/-- The labels of the exchange graph are the actual cached basis labels. -/
theorem pivots_keys (i : Fin S.keys.length) : (P.pivots S).keys i = (S.entry i).key.val := (rfl)

/-- The slack origin has unit ordinary values and an identity perturbation suffix. -/
def initial : PerturbedDictionary P.program :=
  { base := P.origin, inverse := LexRHS.initialInverse (fun _ => 1)
    positive := LexRHS.initial_pos (fun _ => 1) (fun _ => by decide +kernel) }

/-- The initial finite index uses the same enumeration as every pivot destination. -/
def originIndex : Fin S.keys.length := S.locate P.initial

/-- The initial basis contains exactly the original slack columns. -/
theorem origin_labels (j : Fin s) : j ∈ (S.entry (P.originIndex S)).key.val ↔ ∃ i, P.slack i = j := by
  change j ∈ (S.entry (S.locate P.initial)).key.val ↔ _
  rw [S.locate_key]
  exact P.origin.tableau.mem_basisSet P.origin.canonical j

/-- Read the unperturbed basic point of a selected symbolic basis. -/
@[expose] def point (i : Fin S.keys.length) : Fin s → Rational := (S.entry i).dictionary.base.tableau.basicSolution

/-- The ordinary coordinates satisfy all original equations and nonnegativity inequalities. -/
theorem point_feasible (i : Fin S.keys.length) : P.program.Feasible (P.point S i) :=
  let D := (S.entry i).dictionary.base
  D.tableau.basicSolution_feasible D.represents D.canonical D.feasible

/-- A nonbasic variable at the selected vertex has zero ordinary value. -/
theorem nonbasic_zero (i : Fin S.keys.length) {j : Fin s} (outside : j ∉ (S.entry i).key.val) :
    P.point S i j = 0 :=
  let D := (S.entry i).dictionary.base
  D.tableau.scatter_nonbasic D.canonical D.tableau.rhs (fun h => outside ((S.entry i).dictionary_key ▸ h))

/-- A nonzero ordinary coordinate must occur among the selected basic columns. -/
theorem basic_of_nonzero (i : Fin S.keys.length) {j : Fin s} (nz : P.point S i j ≠ 0) :
    j ∈ (S.entry i).key.val := by
  let _ := Data.List.Membership.decidableMem j (S.entry i).key.val
  by_cases yes : j ∈ (S.entry i).key.val
  · exact yes
  · exact (nz (P.nonbasic_zero S i yes)).elim

/-- Having every original slack in a basis of the same size identifies the initial vertex. -/
theorem eq_origin_of_slacks (i : Fin S.keys.length) (slacks : ∀ k, P.slack k ∈ (S.entry i).key.val) :
    i = P.originIndex S := by
  let b := (S.entry i).key
  let a := (S.entry (P.originIndex S)).key
  have subset (j : Fin s) (h : j ∈ a.val) : j ∈ b.val := by
    obtain ⟨k, eq⟩ := (P.origin_labels S j).mp h
    exact eq ▸ slacks k
  apply S.index_injective
  apply Basis.eq_of_members
  intro j
  exact ⟨Data.List.Nodup.mem_of_nodup_contained_length_eq inferInstance a.distinct b.distinct
    subset (a.property.2.trans b.property.2.symm), subset j⟩

/-- A present basic label contributes one to its multiplicity in this polytope. -/
theorem count_present (i : Fin S.keys.length) {j : Fin s} (mem : j ∈ (S.entry i).key.val) :
    (P.pivots S).count i j = 1 :=
  ite_eq_left (by rw [P.pivots_keys]; exact mem)

/-- A nonbasic label contributes zero to its multiplicity in this polytope. -/
theorem count_absent (i : Fin S.keys.length) {j : Fin s} (out : j ∉ (S.entry i).key.val) :
    (P.pivots S).count i j = 0 :=
  ite_eq_right (by rw [P.pivots_keys]; exact out)

/-- The multiplicities of all basic labels distinguish finite vertex positions. -/
theorem eq_of_counts {i k : Fin S.keys.length}
    (same : ∀ j, (P.pivots S).count i j = (P.pivots S).count k j) : i = k := by
  apply S.index_injective
  apply Basis.eq_of_members
  intro j
  have included (a b : Fin S.keys.length) (eq : (P.pivots S).count a j = (P.pivots S).count b j)
      (mem : j ∈ (S.entry a).key.val) : j ∈ (S.entry b).key.val := by
    by_cases yes : j ∈ (S.entry b).key.val
    · exact yes
    · have bad := (P.count_present S a mem).symm.trans (eq.trans (P.count_absent S b yes))
      exact nomatch bad
  exact ⟨included i k (same j), included k i (same j).symm⟩

end Pivots

end Polytope

end Purelib.GameTheory.Bimatrix

end
