module

public import Purelib.LinearAlgebra.LinearProgramming.PhaseTwo
import Purelib.LinearAlgebra.LinearProgramming.Auxiliary
import Purelib.LinearAlgebra.LinearProgramming.BlockPairing
import Purelib.LinearAlgebra.LinearProgramming.Simplex
import Purelib.Algebra.Ring.Normalization
import Purelib.Data.Fin.Minimum
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.Ring

/-! Artificial-basis cleanup, redundant-row elimination, and total two-phase rational simplex. -/

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin
open Purelib.Data.List

variable {m n : Nat}

namespace Program

set_option genInjectivity false in
private structure AuxiliaryZero (p : Program m n) where
  dictionary : Dictionary p.auxiliary m
  zero : dictionary.tableau.objective = 0

namespace AuxiliaryZero

variable {p : Program m n} (Z : p.AuxiliaryZero)

private def Clean (i : Fin m) : Prop :=
  (∃ j : Fin n, Z.dictionary.tableau.basis i = Fin.castAdd m j) ∨
    ∀ j : Fin n, Z.dictionary.tableau.matrix i (Fin.castAdd m j) = 0

private def exchange (l : Fin m) (e : Fin n) (nz : Z.dictionary.tableau.matrix l (Fin.castAdd m e) ≠ 0)
    (zero : Z.dictionary.tableau.rhs l = 0) : p.AuxiliaryZero :=
  let D := Z.dictionary
  let T := D.tableau
  let col := fun i => T.matrix i (Fin.castAdd m e)
  { dictionary :=
      { tableau := T.pivot l (Fin.castAdd m e) nz
        canonical := D.canonical.pivot _ _ nz, represents := D.represents.pivot _ _ nz
        feasible := fun i => by
          change 0 ≤ if i = l then T.rhs l / col l else T.rhs i - col i * (T.rhs l / col l)
          change T.rhs l = 0 at zero
          rw [zero, Field.zero_div_direct, Purelib.Data.Rat.Fraction.Field.mul_zero_direct,
            Purelib.Algebra.Ring.Normalization.sub_zero]
          by_cases same : i = l
          · rw [ite_eq_left same]
          · rw [ite_eq_right same]; exact D.feasible i }
    zero := by
      change T.objective + _ * T.rhs l = 0
      change T.rhs l = 0 at zero
      rw [zero, Purelib.Data.Rat.Fraction.Field.mul_zero_direct, add_zero]
      exact Z.zero }

private theorem exchange_clean (l : Fin m) (e : Fin n) (nz : Z.dictionary.tableau.matrix l (Fin.castAdd m e) ≠ 0)
    (zero : Z.dictionary.tableau.rhs l = 0) : (Z.exchange l e nz zero).Clean l :=
  .inl ⟨e, ite_eq_left rfl⟩

private theorem exchange_preserves {l : Fin m} {e : Fin n} (nz : Z.dictionary.tableau.matrix l (Fin.castAdd m e) ≠ 0)
    (zero : Z.dictionary.tableau.rhs l = 0) {i : Fin m} (clean : Z.Clean i) : (Z.exchange l e nz zero).Clean i := by
  by_cases same : i = l
  · subst i; exact Z.exchange_clean l e nz zero
  · rcases clean with ⟨j, basic⟩ | redundant
    · exact .inl ⟨j, (ite_eq_right same).trans basic⟩
    · apply Or.inr
      intro j
      change Pivot.apply (fun k => Z.dictionary.tableau.matrix k (Fin.castAdd m e)) l
        (fun k => Z.dictionary.tableau.matrix k (Fin.castAdd m j)) i = 0
      unfold Pivot.apply
      rw [ite_eq_right same]
      dsimp only
      rw [redundant e, Purelib.Data.Rat.Fraction.Field.zero_mul_direct,
        Purelib.Algebra.Ring.Normalization.sub_zero]
      exact redundant j

set_option genInjectivity false in
private structure RowStep (Z : p.AuxiliaryZero) (l : Fin m) where
  next : p.AuxiliaryZero
  cleaned : next.Clean l
  preserves : ∀ i, Z.Clean i → next.Clean i

private def cleanRow (l : Fin m) : RowStep Z l :=
  let T := Z.dictionary.tableau
  if original : (T.basis l).val < n then
    ⟨Z, .inl ⟨⟨(T.basis l).val, original⟩, Fin.ext rfl⟩, fun _ h => h⟩
  else
    match Minimum.first (fun j : Fin n => T.matrix l (Fin.castAdd m j) ≠ 0) with
    | .absent excluded => ⟨Z, .inr (fun j => by
        by_cases zero : T.matrix l (Fin.castAdd m j) = 0
        · exact zero
        · exact (excluded j zero).elim), fun _ h => h⟩
    | .found e nz _ =>
      have zero : T.rhs l = 0 := by
        rcases Data.Fin.addCases_split (T.basis l) with ⟨j, hj⟩ | ⟨k, hk⟩
        · exact (original (hj ▸ j.isLt)).elim
        · exact p.zero_artificial_rhs Z.dictionary Z.zero l hk
      ⟨Z.exchange l e nz zero, Z.exchange_clean l e nz zero, fun _ => Z.exchange_preserves nz zero⟩

private def cleanRows (Z : p.AuxiliaryZero) : {W : p.AuxiliaryZero // ∀ i, W.Clean i} :=
  sweep (List.ofFn (fun i : Fin m => i)) Z (fun i absent =>
    (absent (OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩)).elim)
where
  sweep (remaining : List (Fin m)) (W : p.AuxiliaryZero) (covered : ∀ i, i ∉ remaining → W.Clean i) :
      {result : p.AuxiliaryZero // ∀ i, result.Clean i} :=
    match remaining with
    | [] => ⟨W, fun i => covered i (fun mem => nomatch mem)⟩
    | l :: rest =>
      let s := W.cleanRow l
      sweep rest s.next (fun i omitted => by
        by_cases same : i = l
        · exact same.symm ▸ s.cleaned
        · exact s.preserves _ (covered i (fun mem =>
            (Membership.mem_cons.mp mem).elim same omitted)))

set_option genInjectivity false in
private structure OriginalRows (Z : p.AuxiliaryZero) where
  indices : List (Fin m)
  distinct : indices.Nodup
  selected : ∀ i, i ∈ indices ↔ (Z.dictionary.tableau.basis i).val < n

private def originalRows (Z : p.AuxiliaryZero) : OriginalRows Z :=
  let rows := List.ofFn (fun i : Fin m => i)
  let test (i : Fin m) := decide ((Z.dictionary.tableau.basis i).val < n)
  { indices := rows.filter test
    distinct := Filter.pairwise_filter test (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h))
    selected := fun i => ⟨fun h => of_decide_eq_true (Filter.mem_filter.mp h).2, fun h =>
      Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true h⟩⟩ }

namespace OriginalRows

variable {Z : p.AuxiliaryZero} (R : OriginalRows Z)

private abbrev row (s : Fin R.indices.length) : Fin m := R.indices[s.val]'s.isLt

private def label (s : Fin R.indices.length) : Fin n :=
  ⟨(Z.dictionary.tableau.basis (R.row s)).val, (R.selected _).mp (List.getElem_mem s.isLt)⟩

private theorem labelling (s : Fin R.indices.length) :
    Z.dictionary.tableau.basis (R.row s) = Fin.castAdd m (R.label s) := Fin.ext rfl

private theorem row_injective : Function.Injective R.row :=
  fun a b h => Fin.ext (Nodup.getElem_index_injective R.distinct a.isLt b.isLt h)

private theorem restrict_row (i : Fin m) (x : Fin n → Rational) :
    dot (Z.dictionary.tableau.matrix i) (Data.Fin.addCases x (fun _ => 0)) =
      dot (fun j => Z.dictionary.tableau.matrix i (Fin.castAdd m j)) x := by
  rw [dot_blocks_right, dot_zero_of_right _ (fun _ => rfl), add_zero]

private theorem equations (clean : ∀ i, Z.Clean i) (x : Fin n → Rational) :
    (∀ i, dot (p.matrix i) x = p.rhs i) ↔ ∀ s, dot (fun j => Z.dictionary.tableau.matrix (R.row s)
      (Fin.castAdd m j)) x = Z.dictionary.tableau.rhs (R.row s) := by
  have augmented := (p.auxiliary_equations x).trans (Z.dictionary.represents.equations _)
  constructor
  · intro original s
    exact (restrict_row _ x).symm.trans (augmented.mp original (R.row s))
  · intro retained
    apply augmented.mpr
    intro i
    rw [restrict_row]
    by_cases keep : (Z.dictionary.tableau.basis i).val < n
    · obtain ⟨k, hk, eq⟩ := Membership.getElem_of_mem ((R.selected i).mpr keep)
      change R.row ⟨k, hk⟩ = i at eq
      exact eq ▸ retained ⟨k, hk⟩
    · have noOriginal (j : Fin n) (eq : Z.dictionary.tableau.basis i = Fin.castAdd m j) : False :=
        keep (eq ▸ j.isLt)
      have coeff := (clean i).resolve_left (fun ⟨j, hj⟩ => noOriginal j hj)
      obtain ⟨k, hk⟩ := (Data.Fin.addCases_split (Z.dictionary.tableau.basis i)).resolve_left
        (fun ⟨j, hj⟩ => noOriginal j hj)
      have zero := p.zero_artificial_rhs Z.dictionary Z.zero i hk
      apply Eq.trans _ zero.symm
      exact (sumFin_congr fun j => (congrArg (fun v => v * x j) (coeff j)).trans
        (Purelib.Data.Rat.Fraction.Field.zero_mul_direct _)).trans sumFin_zero

private def rowBasis (clean : ∀ i, Z.Clean i) : RowBasis p R.indices.length :=
  let T := Z.dictionary.tableau
  { basis := R.label, matrix := fun s j => T.matrix (R.row s) (Fin.castAdd m j)
    rhs := fun s => T.rhs (R.row s), weights := fun s i => T.rowMultiplier (R.row s) i * p.rowSign i
    nonnegative := fun s => Z.dictionary.feasible (R.row s)
    unit := fun s t => by
      rw [← R.labelling t, Z.dictionary.canonical.column]
      by_cases same : s = t
      · subst t; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => same (R.row_injective h)), ite_eq_right same]
    represents := {
      equations := R.equations clean
      read_matrix := fun s j => (Z.dictionary.represents.matrix (R.row s) (Fin.castAdd m j)).trans
        (sumFin_congr fun i => by
          change T.rowMultiplier (R.row s) i * Data.Fin.addCases _ _ (Fin.castAdd m j) =
            (T.rowMultiplier (R.row s) i * p.rowSign i) * p.matrix i j
          rw [Data.Fin.addCases_left]
          ring1)
      read_rhs := fun s => (Z.dictionary.represents.rhs (R.row s)).trans
        (sumFin_congr fun i => (Purelib.Data.Rat.Fraction.mul_assoc _ _ _).symm) } }

end OriginalRows

end AuxiliaryZero

end Program

/-- Solve any standard-form rational linear program.
A positive auxiliary minimum gives a Farkas certificate. A zero minimum supplies a feasible basis
after pivoting out artificial columns and removing redundant rows, and Bland's rule solves the original objective. -/
public def solveLP (p : Program m n) : p.LPResult :=
  let optimum := p.auxiliaryOptimum
  let D := optimum.val
  if positive : 0 < D.tableau.objective then
    .infeasible (p.farkasOfPositive D optimum.property positive)
  else
    have nonnegative := p.auxiliary_cost_nonneg
      (D.tableau.basicSolution_feasible D.represents D.canonical D.feasible).1
    have zero : D.tableau.objective = 0 :=
      le_antisymm (le_of_not_gt positive)
        (nonnegative.trans_eq (D.tableau.basicSolution_value D.represents D.canonical))
    let cleaned := (⟨D, zero⟩ : p.AuxiliaryZero).cleanRows
    let rows := cleaned.val.originalRows
    (solveBland (rows.rowBasis cleaned.property).dictionary).toLPResult

end Purelib.LinearAlgebra.LinearProgramming
