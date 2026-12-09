module

public import Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
public import Purelib.Approximation.Gaussian.Geometric.Refinement
public import Purelib.Approximation.Gaussian.Sequence.Iteration
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Persistent channels of occupied projection entries from certified Roberts iterates -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration.CertifiedIterate

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Rat.Geometric.QuarterRadius
open Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Approximation.Gaussian.Sequence (Iteration)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {n : Nat}

/-- The projection at the original finite iterate supplies each sample. -/
@[expose] def projectionEntry (it : CertifiedIterate n) (i j : Fin n) (k : Nat) :
    Data.Gaussian.Basic.Canonical :=
  (it.iterateFrom k).proj i j

/-- The initial squared defect pays for every later defect with quarter-power decay. -/
theorem iterate_errorBound_le (it : CertifiedIterate n) (k : Nat) :
    (it.iterateFrom k).errorBound ≤ quarterRadius it.errorBound k := by
  induction k with
  | zero =>
    rw [quarterRadius_eq_mul_pow, pow_zero, mul_one]
    exact le_refl _
  | succ k ih =>
    rw [iterateFrom_succ, quarterRadius_eq_mul_pow, pow_succ, ← mul_assoc,
      ← quarterRadius_eq_mul_pow]
    exact (it.iterateFrom k).step_errorBound_le.trans
      (mul_le_mul_of_nonneg_right_direct ih (by decide +kernel))

/-- Successive original entry samples move within a geometric budget from the initial defect. -/
theorem projectionEntry_adjacent (it : CertifiedIterate n) (i j : Fin n) (k : Nat) :
    normSq (it.projectionEntry i j (k + 1) - it.projectionEntry i j k) ≤
      quarterRadius ((1 / 16) * it.errorBound) k := by
  unfold projectionEntry
  rw [iterateFrom_succ]
  have next := (it.iterateFrom k).projection_step_entry i j
  have decay := (it.iterateFrom k).step_errorBound_le.trans
    (mul_le_mul_of_nonneg_right_direct (it.iterate_errorBound_le k) (by decide +kernel))
  apply (next.trans (mul_le_mul_of_nonneg_left_direct decay (by decide +kernel))).trans_eq
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  have h16 : (1 / 4 : Rational) * (1 / 4) = 1 / 16 := by decide
  calc
    (1 / 4 : Rational) * (it.errorBound * (1 / 4) ^ k * (1 / 4)) =
        ((1 / 4 : Rational) * (1 / 4)) * it.errorBound * (1 / 4) ^ k := by ring1
    _ = (1 / 16 : Rational) * it.errorBound * (1 / 4) ^ k := by rw [h16]

/-- Geometrically coherent entry samples, with the center bound derived from the first projection. -/
def projectionSource (it : CertifiedIterate n) (i j : Fin n) : GeometricApproximation := by
  let sample := it.projectionEntry i j
  let scale := (1 / 16 : Rational) * it.errorBound
  have hn : 0 ≤ scale := mul_nonneg_direct (by decide +kernel) it.errorBound_nonneg
  refine GeometricApproximation.ofAdjacent sample scale hn (it.projectionEntry_adjacent i j)
    (2 * (normSq (sample 0) + 4 * scale)) (mul_nonneg_direct (by decide +kernel)
      (Purelib.Data.Rat.Fraction.Order.add_nonnegative (normSq_nonneg _) (mul_nonneg_direct (by decide +kernel) hn))) ?_
  intro k
  have bound := GeometricApproximation.later_close_of_adjacent sample scale hn
    (it.projectionEntry_adjacent i j) (Nat.zero_le k)
  rw [quarterRadius_eq_mul_pow, pow_zero, mul_one] at bound
  exact Data.Gaussian.Norm.Bounds.value_normSq_le_of_offset bound

/-- The retained geometric process samples the original projected matrix at the specified stage. -/
theorem projectionSource_sample (it : CertifiedIterate n) (i j : Fin n) (k : Nat) :
    (it.projectionSource i j).sample k = (it.iterateFrom k).proj i j := by
  unfold projectionSource
  exact GeometricApproximation.ofAdjacent_sample ..

/-- The physical sign iterate supplies the projected entry and resumes every matrix refinement. -/
@[expose] def projectionIteration (it : CertifiedIterate n) (i j : Fin n) :
    Iteration (it.projectionSource i j).toApproximation (CertifiedIterate n) where
  stage depth := it.iterateFrom depth
  advance state extra := state.iterateFrom extra
  advance_stage := it.iterateFrom_add
  observe state := state.proj i j
  observe_stage depth := (it.projectionSource_sample i j depth).symm

end Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration.CertifiedIterate
