module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Determinant
public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.Data.List.Map
import Purelib.Algebra.Binomial.Parity
import Purelib.Algebra.Ring.Int
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Matrix inertia jumps across isolated algebraic determinant roots. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Data.Rat.Interval.Proper (Cell)
open Purelib.LinearAlgebra.Matrix.Hermitian (SignCounts)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2)

set_option genInjectivity false in
/-- A determinant cut and the computed matrix negative inertias at its regular endpoints. -/
structure MatrixEvent {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece) where
  /-- The isolating cut of the signed determinant polynomial. -/
  detEvent : Scalar.AlgebraicEvent (detPoly piece)
  /-- Number of negative directions before the cut. -/
  lowerNeg : Nat
  /-- The cached lower count reads the original matrix. -/
  lowerNeg_eq : lowerNeg = (piece.prepareAt h detEvent.cell.interval.lower).diagonalization.signCounts.negative
  /-- Number of negative directions after the cut. -/
  upperNeg : Nat
  /-- The cached upper count reads the original matrix. -/
  upperNeg_eq : upperNeg = (piece.prepareAt h detEvent.cell.interval.upper).diagonalization.signCounts.negative

constructive_injectivity MatrixEvent

namespace MatrixEvent

variable {n : Nat} {piece : RawPiece n} {h : CoefficientHermitian piece}

/-- Read both inertias from the original matrices at the endpoints of a determinant cut. -/
@[expose] def prepare (piece : RawPiece n) (h : CoefficientHermitian piece)
    (cut : Scalar.AlgebraicEvent (detPoly piece)) : MatrixEvent piece h := ⟨cut, _, rfl, _, rfl⟩

variable (e : MatrixEvent piece h)

/-- Signed loss of negative directions in increasing parameter order. -/
@[expose] def jump : Int := (e.lowerNeg : Int) - (e.upperNeg : Int)

/-- Exact determinant multiplicity of the isolated parameter. -/
abbrev detOrder : Nat := e.detEvent.order

/-- The determinant order at an isolated matrix crossing is positive and bounded by the determinant degree. -/
theorem detOrder_bounds : 0 < e.detOrder ∧ e.detOrder ≤ (detPoly piece).natDegree :=
  e.detEvent.order_bounds

private theorem parity_square (k : Nat) : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
  rw [← pow_add, Purelib.Algebra.Binomial.Parity.neg_pow_even, one_pow]

/-- The determinant order and the change of negative inertia have equal parity. -/
theorem jump_parity : (-1 : Int) ^ e.detOrder = (-1 : Int) ^ e.lowerNeg * (-1 : Int) ^ e.upperNeg := by
  have signs := e.detEvent.lowerSign_eq
  rw [sign_detPoly_eq piece h _ e.detEvent.lowerClear, sign_detPoly_eq piece h _ e.detEvent.upperClear,
    ← e.lowerNeg_eq, ← e.upperNeg_eq] at signs
  rw [signs, mul_comm ((-1 : Int) ^ e.upperNeg), mul_assoc, parity_square, mul_one]

private theorem neg_one_pow_mod_two (k : Nat) : (-1 : Int) ^ k = 1 - 2 * (↑(k % 2) : Int) := by
  by_cases even : k % 2 = 0
  · have split : k = k / 2 + k / 2 := by omega0
    calc
      _ = (-1 : Int) ^ (k / 2 + k / 2) := congrArg _ split
      _ = _ := by rw [Purelib.Algebra.Binomial.Parity.neg_pow_even, one_pow, even]; decide
  · have odd : k % 2 = 1 := by omega0
    have split : k = k / 2 + k / 2 + 1 := by omega0
    calc
      _ = (-1 : Int) ^ (k / 2 + k / 2 + 1) := congrArg _ split
      _ = _ := by rw [Purelib.Algebra.Binomial.Parity.neg_pow_odd, one_pow, odd]; decide

/-- The signed matrix jump has the same residue modulo two as the determinant order. -/
theorem jump_mod_two : e.jump % 2 = (e.detOrder : Int) % 2 := by
  have parity := e.jump_parity
  rw [← pow_add, neg_one_pow_mod_two, neg_one_pow_mod_two] at parity
  unfold jump
  omega0

/-- An odd determinant order forces a change in the negative inertia. -/
theorem jump_ne_zero_of_odd_detOrder (odd : e.detOrder % 2 = 1) : e.jump ≠ 0 := by
  have parity := e.jump_mod_two
  omega0

/-- Recompute the two matrix inertias on a nested isolating determinant cut. -/
def refine (c : Cell) (fits : c.interval.Refines e.detEvent.cell.interval)
    (two : cellCount2 (detPoly piece) c = 2) : MatrixEvent piece h :=
  prepare piece h (e.detEvent.refine c fits two)

/-- A nested determinant singleton has the same negative inertia on each respective side
of the crossing, including when either new endpoint coincides with the old one. -/
theorem counts_on_subcell (other : Scalar.AlgebraicEvent (detPoly piece))
    (fits : other.cell.interval.Refines e.detEvent.cell.interval) :
    e.lowerNeg = (piece.prepareAt h other.cell.interval.lower).diagonalization.signCounts.negative ∧
    e.upperNeg = (piece.prepareAt h other.cell.interval.upper).diagonalization.signCounts.negative := by
  obtain ⟨root⟩ := other.inhabited
  obtain ⟨_, _, _, left, right⟩ := Purelib.RootIsolation.Sturm.Count.singleton_subcell e.detEvent.singleton
    (.inl e.detEvent.lowerClear) fits root
  refine ⟨e.lowerNeg_eq.trans ?_, e.upperNeg_eq.trans ?_⟩
  · exact congrArg SignCounts.negative
      (inertia_eq_of_sturm_count_zero piece h fits.1 (.inl e.detEvent.lowerClear) left)
  · exact (congrArg SignCounts.negative
      (inertia_eq_of_sturm_count_zero piece h fits.2 (.inr e.detEvent.upperClear) right)).symm

/-- Narrowing a singleton preserves its determinant order and its signed matrix jump. -/
theorem refine_readback (c : Cell) (fits : c.interval.Refines e.detEvent.cell.interval)
    (two : cellCount2 (detPoly piece) c = 2) :
    (e.refine c fits two).detOrder = e.detOrder ∧ (e.refine c fits two).jump = e.jump := by
  have same := e.counts_on_subcell (e.detEvent.refine c fits two) fits
  exact ⟨(e.detEvent.refine_readback c fits two).1, congrArg₂ (fun a b : Nat => (a : Int) - b) same.1.symm same.2.symm⟩

set_option genInjectivity false in
/-- One bisection either exhibits the exact rational singular matrix or halves the original cut. -/
inductive BisectStep (e : MatrixEvent piece h) where
  /-- The displayed interior rational parameter has singular evaluated matrix. -/
  | exact (point : Purelib.Data.Rat.Fraction.Rational)
      (inside : e.detEvent.cell.interval.lower < point ∧ point < e.detEvent.cell.interval.upper)
      (singular : Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant n (piece.eval point) = 0)
  /-- The nested half-width cut preserves both the determinant order and the matrix jump. -/
  | narrowed (event : MatrixEvent piece h)
      (fits : event.detEvent.cell.interval.Refines e.detEvent.cell.interval)
      (halfWidth : event.detEvent.cell.interval.width = e.detEvent.cell.interval.width / 2)
      (sameOrder : event.detOrder = e.detOrder) (sameJump : event.jump = e.jump)

constructive_injectivity BisectStep

/-- Bisect an isolated matrix event using its original signed determinant. -/
def bisect : BisectStep e := by
  cases e.detEvent.bisect with
  | exact point inside zero => exact .exact point inside ((detPoly_zero_iff piece h point).mp zero)
  | narrowed cut fits width order _ =>
    have same := e.counts_on_subcell cut fits
    exact .narrowed (prepare piece h cut) fits width order
      (congrArg₂ (fun a b : Nat => (a : Int) - b) same.1.symm same.2.symm)

end MatrixEvent

set_option genInjectivity false in
/-- All isolated matrix events in one regular-endpoint cell, with their determinant inventory
and the sum of their signed matrix jumps. -/
structure MatrixInventory {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (cell : Cell) where
  /-- Complete ordered inventory of the signed determinant. -/
  detInventory : Scalar.AlgebraicInventory (detPoly piece) cell
  /-- The matrix readings on exactly those original cuts. -/
  events : List (MatrixEvent piece h)
  /-- Forgetting the matrix readings recovers the ordered determinant list. -/
  events_det : events.map MatrixEvent.detEvent = detInventory.events
  /-- Summing the signed jumps gives the drop in endpoint negative inertia. -/
  total : (events.map MatrixEvent.jump).sum =
    ((piece.prepareAt h cell.interval.lower).diagonalization.signCounts.negative : Int) -
    (piece.prepareAt h cell.interval.upper).diagonalization.signCounts.negative

constructive_injectivity MatrixInventory

/-- The doubled Sturm count is twice the length of the actual matrix event list. -/
theorem MatrixInventory.count {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {c : Cell} (a : MatrixInventory p h c) :
    cellCount2 (detPoly p) c = (a.events.length : Int) + a.events.length := by
  have len := congrArg List.length a.events_det
  rw [Purelib.Data.List.Map.length_map] at len
  rw [len, a.detInventory.count]

/-- The matrix event inventory is empty precisely when the determinant Sturm count is zero. -/
theorem MatrixInventory.events_empty_iff {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {c : Cell} (a : MatrixInventory p h c) :
    a.events = [] ↔ cellCount2 (detPoly p) c = 0 := by
  have empty_iff : a.events = [] ↔ a.detInventory.events = [] := by
    rw [← a.events_det]
    cases a.events with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  exact empty_iff.trans a.detInventory.events_empty_iff

/-- Isolate the real determinant roots once and compute the negative inertia on both sides of every event. -/
def matrixInventory {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (cell : Cell) (lo : (detPoly piece).eval cell.interval.lower ≠ 0)
    (hi : (detPoly piece).eval cell.interval.upper ≠ 0) : MatrixInventory piece h cell := by
  let det := Scalar.algebraicInventory (detPoly piece) cell lo hi
  refine ⟨det, det.events.map (MatrixEvent.prepare piece h), ?_, ?_⟩
  · rw [Purelib.Data.List.Map.map_map]
    exact Purelib.Data.List.Map.map_id det.events
  · rw [Purelib.Data.List.Map.map_map]
    exact det.sum_drops lo hi (fun t => ((piece.prepareAt h t).diagonalization.signCounts.negative : Int))
      (fun le left _ zero => congrArg Int.ofNat (congrArg SignCounts.negative
        (inertia_eq_of_sturm_count_zero piece h le (.inl left) zero)))

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
