module

public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Projective
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # Finite chains of rational squared-chordal observations -/

namespace Purelib.Geometry.Projective.Chordal

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_mul_left sumFin_successive_differences)
open Purelib.Data.Rat.Fraction renaming Rational → Scalar
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Sphere.Stereographic (projectivePosition projectivePosition_quadrance)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

private theorem coordinate_chain {n : Nat} (v : _root_.Fin (n + 1) → Scalar) :
    (v (Fin.last n) - v 0) ^ 2 ≤
      (n : Scalar) * sumFin (fun i : _root_.Fin n => (v i.succ - v i.castSucc) ^ 2) := by
  let step (i : _root_.Fin n) := v i.succ - v i.castSucc
  have paid := Rational.Squares.weighted_sum_sq_le (fun _ : _root_.Fin n => (1 : Scalar)) step
    (fun _ => zero_le_one)
  have center := sumFin_congr (fun i : _root_.Fin n => one_mul (step i))
  have energy := sumFin_congr (fun i : _root_.Fin n => one_mul (step i ^ 2))
  rw [center, energy, Fin.Rational.sum_constant, mul_one] at paid
  rw [← sumFin_successive_differences v]
  exact paid

private theorem spatial_chain {n : Nat} (v : _root_.Fin (n + 1) → Vector3 Scalar) :
    ((v (Fin.last n)).sub (v 0)).quadrance ≤
      (n : Scalar) * sumFin (fun i : _root_.Fin n => ((v i.succ).sub (v i.castSucc)).quadrance) := by
  let delta (f : Vector3 Scalar → Scalar) (i : _root_.Fin n) := (f (v i.succ) - f (v i.castSucc)) ^ 2
  have coords (a b : Vector3 Scalar) : (a.sub b).quadrance =
      (a.t - b.t) ^ 2 + (a.r - b.r) ^ 2 + (a.s - b.s) ^ 2 := by
    unfold Vector3.sub Vector3.quadrance Vector3.dot
    ring1
  have total := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (coordinate_chain (fun i => (v i).t)) (coordinate_chain (fun i => (v i).r)))
    (coordinate_chain (fun i => (v i).s))
  rw [coords, sumFin_congr (fun i : _root_.Fin n => coords (v i.succ) (v i.castSucc))]
  change _ ≤ (n : Scalar) * sumFin (fun i => (delta Vector3.t i + delta Vector3.r i) + delta Vector3.s i)
  rw [sumFin_add, sumFin_add, mul_add, mul_add]
  exact total

/-- The endpoint chordal quadrance of an ordered chain is at most its edge count times its summed edge budgets.

All vertices are the supplied homogeneous representatives, including points at infinity. The finite
sphere-coordinate sums telescope through those same vertices and cover the empty chain.
-/
public theorem chain_bound {n : Nat} (points : _root_.Fin (n + 1) → Line.GaussianLine)
    (valid : ∀ i, Line.Gaussian.Proj.HasNonzeroCoordinate (points i)) (budgets : _root_.Fin n → Scalar)
    (paid : ∀ i, Basic.chordalSq (points i.succ) (points i.castSucc) ≤ budgets i) :
    Basic.chordalSq (points (Fin.last n)) (points 0) ≤ (n : Scalar) * sumFin budgets := by
  have spatial := spatial_chain (fun i => projectivePosition (points i))
  rw [projectivePosition_quadrance (valid _) (valid _),
    sumFin_congr (fun i : _root_.Fin n => projectivePosition_quadrance (valid i.succ) (valid i.castSucc)),
    sumFin_mul_left] at spatial
  have edgeLe := Arithmetic.mul_le_mul_of_nonneg_left_direct (Rational.Order.IndexedBudget.sumFin_le paid)
    (Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_direct (m := 0) (n := n) (Nat.zero_le _))
  apply (Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Scalar)) _ (by decide +kernel)).trans edgeLe
  calc
    _ = 4 * Basic.chordalSq (points (Fin.last n)) (points 0) := by ring1
    _ ≤ _ := spatial
    _ = _ := by ring1

end Purelib.Geometry.Projective.Chordal
