module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Sequence.Constant
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Data.Rat.Geometric.QuarterRadius

/-! Quantitative bounds on the original samples of a geometric program with an exact value. -/

public section

namespace Purelib.Approximation.Gaussian.Geometric

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order.Arithmetic

/-- Bound the original sample of a geometric program whose value agrees with a given exact constant.

The chosen comparison is paid at or after the original observation
stage. Its later original sample and the retained geometric quarter tail
bound the unchanged observation against the given exact value.
-/
theorem GeometricApproximation.geometric_exact_bound (source : GeometricApproximation) (point : Canonical)
    (same : Equivalence.NamedEquivalent source.toApproximation.toNamed
      (Name.Coherent.CoherentNamed.Coherence.exact point).name) (index : Nat) :
    normSq (source.sample index - point) ≤ quarterRadius (2 * (source.errorScale + 1)) index := by
  let constant := Sequence.Constant.constantApproximation point
  let equivalent : Equivalence.Equivalent source.toApproximation constant :=
    Equivalence.Equivalent.trans (Equivalence.Equivalent.toNamed_sampling source.toApproximation).symm
      (Equivalence.Equivalent.trans (same.trans (Sequence.Name.Exact.exact_toConstantNamed point))
        (Equivalence.Equivalent.toNamed_sampling constant))
  let tolerance := quarterRadius 1 index
  have positive : 0 < tolerance :=
    quarterRadius_pos (by decide) index
  let comparison := equivalent.compare index 0 tolerance positive
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  change normSq (source.sample comparison.leftIndex - point) < tolerance at close
  have movement := source.later_close comparison.left_ge
  have distance := Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_le_via
    (source.sample index) (source.sample comparison.leftIndex) point
  have bound : normSq (source.sample index - point) ≤
      2 * (quarterRadius source.errorScale index + tolerance) := by
    apply distance.trans
    apply mul_le_mul_of_nonneg_left_direct _ (by decide)
    apply add_le_add_direct _ close.le
    rw [Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_symm]
    exact movement
  exact bound.trans_eq (Purelib.Approximation.Rational.Geometric.Scale.quarterRadius_sum_scale
    source.errorScale 1 index).symm

/-- An operationally zero geometric program has a coefficient-computed bound on every original sample. -/
theorem GeometricApproximation.geometric_zero_bound (source : GeometricApproximation)
    (zero : Equivalence.NamedEquivalent source.toApproximation.toNamed
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name) (index : Nat) :
    normSq (source.sample index) ≤ quarterRadius (2 * (source.errorScale + 1)) index := by
  simpa only [Purelib.Data.Gaussian.Basic.sub_zero] using source.geometric_exact_bound 0 zero index

end Purelib.Approximation.Gaussian.Geometric
