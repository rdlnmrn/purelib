module
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Approximation.Rational.Budget.Weighted

import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

public section

/-! A geometric fragment capacity gives a conservative local tolerance before sampling. -/
namespace Purelib.Integration.Budget.Path.Capacity

open Purelib.Data.Rat

open Purelib.Data.Rat.Fraction.Compatibility

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Normalization in
/-- Increasing the retained count capacity decreases the fragment-local tolerance for nonnegative original bound and
target.

The exact denominator comparison retains the squared-count and fourth-power terms and their original coefficients. -/
theorem fragmentLocalTolerance_count_antitone {count capacity : Nat} {bound target : InverseRootPolynomial.Coordinate}
    (countLe : count ≤ capacity) (boundNN : 0 ≤ bound) (targetNN : 0 ≤ target) :
    PairedFragmentBlocks.fragmentLocalTolerance capacity bound target ≤ PairedFragmentBlocks.fragmentLocalTolerance
      count bound target := by
  exact Purelib.Approximation.Rational.Budget.Weighted.allowance_antitone targetNN
    (PairedFragmentBlocks.fragmentCoefficient_nonnegative count boundNN)
    (Purelib.Approximation.Rational.Budget.Aggregate.powerPairWeight_mono 2 4 countLe (by decide) (by decide) boundNN)

end Purelib.Integration.Budget.Path.Capacity
