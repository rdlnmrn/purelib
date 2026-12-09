module

public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
public import Purelib.Polynomial.Dense.LogarithmicResidue
public import Purelib.Polynomial.Dense.Map.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Residue
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.Galois.RealRadical
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Exact multiplicity of the algebraic root of a singleton rational Sturm cut. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Pair.Reduction (reducedDenominator reducedNumerator)
open Derivative (derivative)
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The first threshold below the residue, scanned down from the finite degree bound. -/
private def scan (above : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if above k then k + 1 else scan above k

private theorem scan_eq (above : Nat → Bool) {m : Nat} (reads : ∀ k, above k = true ↔ k < m) :
    ∀ n, m ≤ n → scan above n = m
  | 0, bound => (Nat.eq_zero_of_le_zero bound).symm
  | k + 1, bound => by
    by_cases larger : k < m
    · rw [scan, (reads k).mpr larger]; exact Nat.le_antisymm larger bound
    · have off : above k = false := by
        cases eq : above k with
        | false => rfl
        | true => exact (larger ((reads k).mp eq)).elim
      rw [scan, off]
      exact scan_eq above reads k (Nat.le_of_not_gt larger)

/-- At a pole of residue m this polynomial has the sign of 2m − (2k+1). -/
private def threshold (top slope : CoordinatePolynomial) (k : Nat) : CoordinatePolynomial :=
  (top + top - DensePolynomial.scale ((k + k + 1 : Nat) : Rational) slope) * slope

/-- Recover the multiplicity using only rational signed-remainder queries on the original cut. -/
def multiplicity (p : CoordinatePolynomial) (cut : Interval.Bounds) : Nat :=
  let d := derivative p
  let top := reducedNumerator d p
  let slope := derivative (reducedDenominator d p)
  scan (fun k => decide (signQuery2 p (threshold top slope k) cut = 2)) p.natDegree

/-- At every realization of a singleton cut the computed natural is positive and gives
the exponent of an actual linear factor with a cofactor nonvanishing at that very point. -/
theorem multiplicity_spec {p : CoordinatePolynomial} (cell : Interval.Bounds)
    (full : sturmRootCount2 p cell.lower cell.upper = 2) (clear : p.eval cell.lower ≠ 0 ∨ p.eval cell.upper ≠ 0)
    (root : RationalOrderedRoot p cell.lower cell.upper) :
    let m := multiplicity p cell
    0 < m ∧ m ≤ p.natDegree ∧ HasRootOrder (Map.map root.embedding.ringMap.toFun p) root.point m := by
  let φ := root.embedding.ringMap
  let d := derivative p
  let top := reducedNumerator d p
  let slope := derivative (reducedDenominator d p)
  let v := evalPolyRing φ slope root.point
  have nz := clear.elim DensePolynomial.isZero_false_of_eval_ne DensePolynomial.isZero_false_of_eval_ne
  obtain ⟨m, pos, bound, factored, _, regular, value⟩ :=
    reducedDerivative_residue_at root.order.charZero φ nz root.is_root
  have square := root.order.pos_sq regular
  let above := fun k => decide (signQuery2 p (threshold top slope k) cell = 2)
  have reads (k : Nat) : above k = true ↔ k < m := by
    let odd := k + k + 1
    let even := m + m
    let weight := threshold top slope k
    have model : evalPolyRing φ weight root.point =
        φ.toFun ((even : Rational) - (odd : Rational)) * (v * v) := by
      unfold weight threshold
      rw [evalPolyRing_mul charZero_rational, evalPolyRing_sub charZero_rational,
        evalPolyRing_add charZero_rational, evalPolyRing_scale charZero_rational, value, φ.map_sub,
        φ.map_natCast, φ.map_natCast, show (even : AlgElem root.field.toFinAlgebra) = _ from
          Purelib.Algebra.NatCast.add m m]
      change (_ * v + _ * v - _ * v) * v = (_ + _ - _) * (v * v)
      ring1
    have read := (RootSign.singleton_read (queried := weight) cell full clear).2 root
    by_cases lt : k < m
    · have paid := root.scalar_pos (Fraction.Order.Arithmetic.sub_pos_direct
          (Fraction.Cast.Order.natCast_lt_direct (show odd < even by dsimp [odd, even]; omega0)))
      have h : root.order.Pos (evalPolyRing φ weight root.point) := by
        rw [model]; exact root.order.pos_mul paid square
      exact ⟨fun _ => lt, fun _ => decide_eq_true (read.1 h)⟩
    · have paid := root.scalar_pos (Fraction.Order.Arithmetic.sub_pos_direct
          (Fraction.Cast.Order.natCast_lt_direct (show even < odd by dsimp [odd, even]; omega0)))
      have h : root.order.Pos (-(evalPolyRing φ weight root.point)) := by
        rw [model, show -(φ.toFun ((even : Rational) - odd) * (v * v)) =
          φ.toFun ((odd : Rational) - even) * (v * v) by rw [φ.map_sub, φ.map_sub]; ring1]
        exact root.order.pos_mul paid square
      refine ⟨fun on => ?_, fun higher => (lt higher).elim⟩
      have bad : (-2 : Int) = 2 := (read.2 h).symm.trans (of_decide_eq_true on)
      cases bad
  have result : multiplicity p cell = m := scan_eq above reads _ bound
  exact result.symm ▸ ⟨pos, bound, factored⟩

/-- On any singleton cut with at least one regular endpoint, the computed multiplicity is positive
and bounded by the polynomial degree without needing an explicit root witness. -/
theorem multiplicity_pos_and_le {p : CoordinatePolynomial} (cell : Interval.Bounds)
    (full : sturmRootCount2 p cell.lower cell.upper = 2) (clear : p.eval cell.lower ≠ 0 ∨ p.eval cell.upper ≠ 0) :
    0 < multiplicity p cell ∧ multiplicity p cell ≤ p.natDegree := by
  obtain ⟨⟨root, _, _, _⟩, _⟩ := RootSign.singleton_read (queried := DensePolynomial.constant 1) cell full clear
  obtain ⟨pos, bound, _⟩ := multiplicity_spec cell full clear root
  exact ⟨pos, bound⟩

end Purelib.RootIsolation.Sturm.Count

end
