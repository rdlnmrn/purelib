module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Retained diamond sources and genuine circle-quarter programs

The original parameter-one Source retains all four curve, preparation and
program caches. The actual circle-to-diamond quotient parameter gives a
finite comparison with an independently admitted original circle-kernel
program. The comparison follows whole-cell admissions and the genuine
quotient-rule tangent, displacement and remainder bounds.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Genuine admission compares the same original unit-diamond side samples with an independent circle-kernel program.

The retained Source, side program and target program remain the actual
operands. The original rational parameter transports the source coefficient;
its whole-cell bounds derive the finite discrepancy without a desired
period, sample or winding equality premise.
-/
theorem source_sample_le (source : Source 1) (side : Quadrant) (target : RefinementProgram)
    (admitted : target.Admits (fun time => Circle.kernel.eval (Cast.Path.ofCoordinate time))) (stage : Nat) :
    Norm.Basic.normSq (((source.programs side).model stage).integralSample -
      (target.model stage).integralSample) ≤
        quarterRadius (4 * (16 * (source.programs side).errorScale + target.errorScale)) stage := by
  apply RefinementProgram.Admits.reparameterization_sample_le
    (source.unit_admitted side) admitted value tangent initial terminal
    (fun _ lower upper => inside lower upper) 16 16 16 (by decide) (by decide)
    (fun _ lower upper => tangent_bound lower upper)
    (fun _ _ firstLower firstUpper secondLower secondUpper =>
      displacement_bound firstLower firstUpper secondLower secondUpper)
    (fun _ _ firstLower firstUpper secondLower secondUpper =>
      remainder_bound firstLower firstUpper secondLower secondUpper)
    (fun time lower upper => ?_) stage
  have nonzero := ((by decide : (0 : Rational) < 1).trans_le (denominator_bounds lower upper).1).ne'
  rewrite [Circle.kernel_eval]
  apply Basic.ext
  · change 2 / (1 + time ^ 2) =
      (1 / ((1 - value time) ^ 2 + value time ^ 2)) * tangent time - 0 * 0
    exact (kernel time nonzero).symm.trans (by ring1)
  · change 0 = (1 / ((1 - value time) ^ 2 + value time ^ 2)) * 0 + 0 * tangent time
    ring1

/-- Compare actual retained unit-diamond and circle-kernel output observations from their genuine sample bound.

Both supplied observations retain the original source and target programs.
The finite comparison pays independent starting-index requests using the
actual program allowances and the proved rational parameter bound.
-/
def source_output_equivalent (source : Source 1) (side : Quadrant) (target : RefinementProgram)
    (admitted : target.Admits (fun time => Circle.kernel.eval (Cast.Path.ofCoordinate time)))
    (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = (source.programs side).output)
    (targetOriginal : targetOutput = target.output) :
    NamedEquivalent sourceOutput.name targetOutput.name :=
  Comparison.outputs_equivalent_of_samples_close (source.programs side) target sourceOutput targetOutput
    sourceOriginal targetOriginal (4 * (16 * (source.programs side).errorScale + target.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide) (source.programs side).errorScale_nonneg)
        target.errorScale_nonneg))
    (source_sample_le source side target admitted)

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
