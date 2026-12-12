module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Program.Gaussian.Rational.Order
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Approximation.Gaussian.Equivalence.Zero
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring
import Purelib.Approximation.Matrix.Operational.Named

/-!
# The admitted original circle-kernel program

The exact original rational tables supply one finite integration program,
its genuine whole-unit coefficient admission and a shared retained source
for independent parameter changes and logarithm-program comparisons.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Source

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Ascending
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-- The original kernel has denominator in [1,2] and squared numerator at most four on the unit interval. -/
theorem rationalBounds : RefinementProgram.RationalBounds kernel 1 2 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  have denominator : scalarEval time kernel.denominator = 1 + time ^ 2 := by
    change 1 + time * (0 + time * (1 + time * 0)) = _
    ring1
  have numerator : scalarEval time kernel.numerator = 2 := by
    change 2 + time * 0 = 2
    ring1
  rewrite [denominator, numerator]
  refine ⟨?_, ?_, by decide⟩
  · apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct time).trans_eq (by ring1)
  · have bounded := Arithmetic.pow_le_pow_direct lower upper 2
    rewrite [one_pow] at bounded
    exact (Arithmetic.add_le_add_direct (Basic.le_refl 1) bounded).trans_eq (by decide)

/-- Construct the finite source program once from the same original rational kernel and whole-cell bounds. -/
def program : RefinementProgram := RefinementProgram.ofRational kernel 1 2 4 rationalBounds

/-- The retained original kernel program admits its actual coefficient throughout the whole unit interval. -/
theorem admitted : program.Admits (fun time => kernel.eval (Gaussian.Cast.Path.ofCoordinate time)) :=
  RefinementProgram.ofRational_admits kernel 1 2 4 rationalBounds

/-- Every finite primitive sample of the original retained circle-kernel program has real coordinate at least one.

The actual reciprocal numerator is one and its residual is nonnegative on
the whole unit interval. Every nonempty finite prefix retains its constant
term. Original finite polynomial FTC therefore gives this lower bound on
the same program models, without executing a source producer or assigning
an integral from geometric winding.
-/
theorem sample_re_lower (stage : Nat) : (1 : Rational) ≤ ((program.model stage).integralSample).re := by
  let numerator := Rational.Basic.scale (2 : Rational)⁻¹ kernel.numerator
  let residual := Rational.Reciprocal.residual kernel.denominator (2 : Rational)⁻¹
  let block := Contraction.block 1 2
  have numeratorReading (time : Rational) : scalarEval time numerator = 1 := by
    dsimp only [numerator]
    rewrite [Rational.Evaluation.scalarEval_scale]
    have raw : scalarEval time kernel.numerator = 2 := by change 2 + time * 0 = (2 : Rational); ring1
    rewrite [raw]
    decide
  have residualNonnegative (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ scalarEval time residual := by
    have original := (rationalBounds.2.2 time lower upper).2.1
    have divided := Arithmetic.mul_le_mul_of_nonneg_right_direct original
      (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
    rewrite [show (2 : Rational) * (2 : Rational)⁻¹ = 1 by decide] at divided
    dsimp only [residual]
    rewrite [Rational.Reciprocal.residual_eval kernel.denominator 2 (2 : Rational)⁻¹ time rfl,
      Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.sub_nonneg_direct divided
  have blockOne := Contraction.one_le_block 1 2 (by decide) (by decide)
  have natural : 1 ≤ block :=
    (Fraction.Cast.Order.natCast_le_iff_direct (left := 1) (right := block)).mp blockOne
  have count : 0 < block * (stage + 1) :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) natural) (Nat.succ_pos stage)
  have model := RefinementProgram.ofRational_model kernel 1 2 4 rationalBounds stage
  change program.model stage = _ at model
  rewrite [model, PathModel.singleton_integralSample]
  apply RefinementProgram.le_rationalCell_sample
  intro time lower upper
  have original := Rational.Reciprocal.scaledNumerator_le_quotientPrefix numerator residual time
    ((show (0 : Rational) ≤ 1 by decide).trans_eq (numeratorReading time).symm)
    (residualNonnegative time lower upper) (block * (stage + 1)) count _ rfl
  rewrite [numeratorReading] at original
  exact original

/-- The original circle-kernel source is operationally nonzero on the supplied actual output and geometric caches.

One finite request below the squared rational lower floor contradicts the
proved real-coordinate sample bound. Choosing and readback retain the given
observations; neither an output factory nor a scanner is executed here.
-/
theorem output_not_isZero_ofOutput (output : CoherentNamed) (output_eq : output = program.output)
    (source : GeometricApproximation) (source_eq : source = program.geometric) : ¬ Equivalence.Zero.IsZero output := by
  intro ⟨zero⟩
  have reading := Comparison.output_equivalent_geometric_ofOutput program output output_eq
  rewrite [← source_eq] at reading
  have geometricZero : Equivalence.NamedEquivalent (geometricNamed source).name
      (CoherentNamed.Coherence.exact 0).name := reading.symm.trans zero
  have direct := (Equivalence.Equivalent.toNamed_sampling source.toApproximation).symm.trans geometricZero
  let comparison := direct.compare 0 0 1 (by decide)
  have lower := sample_re_lower comparison.leftIndex
  have sampled := congrArg (fun retained : GeometricApproximation => retained.sample comparison.leftIndex) source_eq
  change source.sample comparison.leftIndex = (program.model comparison.leftIndex).integralSample at sampled
  have distance := Gaussian.Norm.Bounds.sq_le_normSq_sub_of_real_forward (gap := (1 : Rational))
    (by decide) (left := source.sample comparison.leftIndex) (right := 0) (by
      change (1 : Rational) ≤ (source.sample comparison.leftIndex).re - 0
      exact lower.trans_eq ((congrArg Gaussian.Basic.re sampled).symm.trans (by ring1)))
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  change Gaussian.Norm.Basic.normSq (source.sample comparison.leftIndex - 0) < (1 : Rational) at close
  have floor : (1 : Rational) ^ 2 = 1 := by decide
  rewrite [floor] at distance
  exact (not_lt_of_ge distance) close

end Purelib.RationalFunctions.Curve.Canonical.Circle.Source
