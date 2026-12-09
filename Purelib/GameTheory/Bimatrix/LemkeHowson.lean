module

public import Purelib.GameTheory.Basic
import Purelib.GameTheory.PayoffShift
import Purelib.GameTheory.Bimatrix.ComplementaryGraph
import Purelib.GameTheory.Bimatrix.Polytope
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega

/-! Exact rational two-player Nash equilibria by lexicographic Lemke–Howson pivoting. -/

namespace Purelib.GameTheory.Bimatrix

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

variable {m n : Nat}

private theorem bestResponse_of_bound (A : Fin m → Fin n → Rational) (x : Fin m → Rational) (y : Fin n → Rational)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ j, 0 ≤ y j) (px : 0 < sumFin x) (py : 0 < sumFin y)
    (bound : ∀ i, dot (A i) y ≤ 1) (tight : ∀ i, x i ≠ 0 → dot (A i) y = 1) (i : Fin m) :
    let p := SimplexVector.normalize x nx px
    let q := SimplexVector.normalize y ny py
    q.mean (A i) ≤ p.mean (fun k => q.mean (A k)) := by
  let p := SimplexVector.normalize x nx px
  let q := SimplexVector.normalize y ny py
  let upper := (sumFin y)⁻¹
  have attained : p.mean (fun k => q.mean (A k)) = upper := by
    apply Eq.trans _ (p.mean_const upper)
    apply sumFin_congr
    intro k
    by_cases zero : x k = 0
    · change q.mean (A k) * (x k * (sumFin x)⁻¹) = upper * (x k * (sumFin x)⁻¹)
      rw [zero, Purelib.Data.Rat.Fraction.Field.zero_mul_direct,
        Purelib.Data.Rat.Fraction.Field.mul_zero_direct, Purelib.Data.Rat.Fraction.Field.mul_zero_direct]
    · exact congrArg (fun w => w * p.weight k) ((SimplexVector.mean_normalize y ny py (A k)).trans
        ((congrArg (· * upper) (tight k zero)).trans (Purelib.Data.Rat.Fraction.one_mul _)))
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (bound i) (Order.Field.inv_pos_direct py).le
  rw [Purelib.Data.Rat.Fraction.one_mul] at scaled
  exact (SimplexVector.mean_normalize y ny py (A i)).trans_le (scaled.trans_eq attained.symm)

private theorem total_positive {r s d : Nat} (P : Polytope r s) (S : FeasibleBases P.program)
    (i : Fin S.keys.length) (other : i ≠ P.originIndex S) (x : Fin d → Rational) (nn : ∀ k, 0 ≤ x k)
    (unit : (∀ k, x k = 0) → ∀ k, P.point S i (P.slack k) = 1) : 0 < sumFin x := by
  apply lt_of_not_ge
  intro bound
  have zero (k : Fin d) : x k = 0 :=
    le_antisymm ((Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum x nn k).trans bound) (nn k)
  apply other (P.eq_origin_of_slacks S i _)
  intro k
  exact P.basic_of_nonzero S i (fun bad => (by decide +kernel : (1 : Rational) ≠ 0) ((unit zero k).symm.trans bad))

set_option genInjectivity false in
private structure PositiveGame (m n : Nat) where
  A : Fin m → Fin n → Rational
  B : Fin m → Fin n → Rational
  rows : 0 < m
  cols : 0 < n
  posA : ∀ i j, 0 < A i j
  posB : ∀ i j, 0 < B i j

namespace PositiveGame

variable (G : PositiveGame m n)

private abbrev rowPolytope := Polytope.row G.B G.posB G.cols

private abbrev columnPolytope := Polytope.column G.A G.posA G.rows

variable (S : FeasibleBases G.rowPolytope.program) (T : FeasibleBases G.columnPolytope.program)

private def originPair : Fin S.keys.length × Fin T.keys.length :=
  (G.rowPolytope.originIndex S, G.columnPolytope.originIndex T)

private theorem disjoint (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro eq
  have h : i.val = m + j.val := congrArg Fin.val eq
  omega0

private theorem origin_complementary :
    LabelState.Complementary (G.rowPolytope.pivots S) (G.columnPolytope.pivots T) (G.originPair S T) := by
  intro label
  rcases Data.Fin.addCases_split label with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have yes := (G.columnPolytope.origin_labels T _).mpr ⟨i, Polytope.column_slack _ _ _ i⟩
    have no : Fin.castAdd n i ∉ (S.entry (G.rowPolytope.originIndex S)).key.val := by
      intro h
      obtain ⟨j, eq⟩ := (G.rowPolytope.origin_labels S _).mp h
      exact disjoint i j (eq.symm.trans (Polytope.row_slack _ _ _ j))
    exact congrArg₂ Nat.add (G.rowPolytope.count_absent S _ no) (G.columnPolytope.count_present T _ yes)
  · have yes := (G.rowPolytope.origin_labels S _).mpr ⟨j, Polytope.row_slack _ _ _ j⟩
    have no : Fin.natAdd m j ∉ (T.entry (G.columnPolytope.originIndex T)).key.val := by
      intro h
      obtain ⟨i, eq⟩ := (G.columnPolytope.origin_labels T _).mp h
      exact disjoint i j ((Polytope.column_slack _ _ _ i).symm.trans eq)
    exact congrArg₂ Nat.add (G.rowPolytope.count_present S _ yes) (G.columnPolytope.count_absent T _ no)

private theorem distinct_from_origin (z : Fin S.keys.length × Fin T.keys.length) (other : z ≠ G.originPair S T)
    (complete : LabelState.Complementary (G.rowPolytope.pivots S) (G.columnPolytope.pivots T) z) :
    z.1 ≠ G.rowPolytope.originIndex S ∧ z.2 ≠ G.columnPolytope.originIndex T := by
  have original := G.origin_complementary S T
  constructor
  · intro same
    apply other
    apply Prod.ext same
    apply G.columnPolytope.eq_of_counts
    intro j
    have first := complete j
    have second := original j
    change (G.rowPolytope.pivots S).count (G.rowPolytope.originIndex S) j +
      (G.columnPolytope.pivots T).count (G.columnPolytope.originIndex T) j = 1 at second
    rw [same] at first
    exact Nat.add_left_cancel (first.trans second.symm)
  · intro same
    apply other
    apply Prod.ext _ same
    apply G.rowPolytope.eq_of_counts
    intro j
    have first := complete j
    have second := original j
    change (G.rowPolytope.pivots S).count (G.rowPolytope.originIndex S) j +
      (G.columnPolytope.pivots T).count (G.columnPolytope.originIndex T) j = 1 at second
    rw [same] at first
    exact Nat.add_right_cancel (first.trans second.symm)

private def readEquilibrium (z : Fin S.keys.length × Fin T.keys.length) (other : z ≠ G.originPair S T)
    (complete : LabelState.Complementary (G.rowPolytope.pivots S) (G.columnPolytope.pivots T) z) :
    NashSolution G.A G.B := by
  let X := G.rowPolytope.point S z.1
  let Y := G.columnPolytope.point T z.2
  let x := fun i => X (Fin.castAdd n i)
  let y := fun j => Y (Fin.natAdd m j)
  let s := fun j => X (Fin.natAdd m j)
  let r := fun i => Y (Fin.castAdd n i)
  let feasibleX := G.rowPolytope.point_feasible S z.1
  let feasibleY := G.columnPolytope.point_feasible T z.2
  have rowEq (i : Fin m) : dot (G.A i) y + r i = 1 :=
    (Polytope.column_equation G.A G.posA G.rows Y i).symm.trans (feasibleY.2 i)
  have colEq (j : Fin n) : dot (fun i => G.B i j) x + s j = 1 :=
    (Polytope.row_equation G.B G.posB G.cols X j).symm.trans (feasibleX.2 j)
  have rowBound (i : Fin m) : dot (G.A i) y ≤ 1 := by
    have h := Order.Arithmetic.add_le_add_direct (le_refl (dot (G.A i) y)) (feasibleY.1 (Fin.castAdd n i))
    rw [add_zero] at h
    exact h.trans_eq (rowEq i)
  have colBound (j : Fin n) : dot (fun i => G.B i j) x ≤ 1 := by
    have h := Order.Arithmetic.add_le_add_direct (le_refl (dot (fun i => G.B i j) x)) (feasibleX.1 (Fin.natAdd m j))
    rw [add_zero] at h
    exact h.trans_eq (colEq j)
  have nnx (i : Fin m) : 0 ≤ x i := feasibleX.1 _
  have nny (j : Fin n) : 0 ≤ y j := feasibleY.1 _
  have diff := G.distinct_from_origin S T z other complete
  have px : 0 < sumFin x := by
    apply total_positive G.rowPolytope S z.1 diff.1 x nnx
    intro zero j
    have eq := colEq j
    rw [dot_zero_of_right _ zero, zero_add] at eq
    rw [Polytope.row_slack]
    exact eq
  have py : 0 < sumFin y := by
    apply total_positive G.columnPolytope T z.2 diff.2 y nny
    intro zero i
    have eq := rowEq i
    rw [dot_zero_of_right _ zero, zero_add] at eq
    rw [Polytope.column_slack]
    exact eq
  have exclusive (j : Fin (m + n)) (a : j ∈ (S.entry z.1).key.val) (b : j ∈ (T.entry z.2).key.val) : False := by
    have both := complete j
    rw [G.rowPolytope.count_present S _ a, G.columnPolytope.count_present T _ b] at both
    exact nomatch both
  let p := SimplexVector.normalize x nnx px
  let q := SimplexVector.normalize y nny py
  refine ⟨p, q, ⟨?_, ?_⟩⟩
  · apply bestResponse_of_bound G.A x y nnx nny px py rowBound
    intro i nz
    have rzero : r i = 0 :=
      G.columnPolytope.nonbasic_zero T _ (exclusive _ (G.rowPolytope.basic_of_nonzero S _ nz))
    have eq := rowEq i
    rw [rzero, add_zero] at eq
    exact eq
  · intro j
    rw [bilinear_columns]
    apply bestResponse_of_bound (fun j i => G.B i j) y x nny nnx py px colBound _ j
    intro k nz
    have szero : s k = 0 :=
      G.rowPolytope.nonbasic_zero S _ (fun h => exclusive _ h (G.columnPolytope.basic_of_nonzero T _ nz))
    have eq := colEq k
    rw [szero, add_zero] at eq
    exact eq

end PositiveGame

/-- Drop the specified label at the slack origin, follow complementary pivots and normalize the other endpoint. -/
public def lemkeHowson_at (k : Fin (m + n)) (hm : 0 < m) (hn : 0 < n) (A B : Fin m → Fin n → Rational) :
    NashSolution A B :=
  let a := PayoffMinimum.find A hm hn
  let b := PayoffMinimum.find B hm hn
  let G : PositiveGame m n := ⟨a.shifted, b.shifted, hm, hn,
    fun i j => (by decide +kernel : (0 : Rational) < 1).trans_le (a.one_le i j),
    fun i j => (by decide +kernel : (0 : Rational) < 1).trans_le (b.one_le i j)⟩
  let S := FeasibleBases.ofProgram G.rowPolytope.program
  let T := FeasibleBases.ofProgram G.columnPolytope.program
  let pair := LabelState.otherPair (G.rowPolytope.pivots S) (G.columnPolytope.pivots T)
    (G.originPair S T) (G.origin_complementary S T) k
  let result := G.readEquilibrium S T pair.val pair.property.1 pair.property.2
  ⟨result.row, result.column, (nashEquilibrium_shift A B _ _ a.offset b.offset).mp result.equilibrium⟩

/-- Compute an exact Nash equilibrium by dropping the first row-action label. -/
public def lemkeHowson (hm : 0 < m) (hn : 0 < n) (A B : Fin m → Fin n → Rational) : NashSolution A B :=
  lemkeHowson_at (Fin.castAdd n ⟨0, hm⟩) hm hn A B

/-- The returned rational mixed strategies are mutual best responses in the original, unshifted game. -/
public theorem lemkeHowson_nash (hm : 0 < m) (hn : 0 < n) (A B : Fin m → Fin n → Rational) :
    NashEquilibrium A B (lemkeHowson hm hn A B).row (lemkeHowson hm hn A B).column :=
  (lemkeHowson hm hn A B).equilibrium

end Purelib.GameTheory.Bimatrix
