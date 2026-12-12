module

public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Integration.Surface.PreparedSurfaceCoercivity
import Purelib.Integration.Energy.Polygon

/-! Finite affine surface energy bounds for sampled hyperelliptic periods. -/

public section

namespace Purelib.Curves.Hyperelliptic.Periods.PreparedSurfaceCoercivity

open Purelib.Integration.Surface.PreparedSurfaceCoercivity (AffineSurfaceSample Coordinate energyRefinementIndex)
open Purelib.LinearAlgebra
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction

variable {vertexCount faceCount genus : Nat}

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
/-- The paid affine surface estimate bounds the raw energy form at the actual synchronized A/B sample.

The coefficient vector, sample index and boundary discrepancy are retained explicitly before period normalization. -/
theorem affineEnergy_sub_budgets_le_raw
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (sample : AffineSurfaceSample vertexCount faceCount)
    (data : Periods.PeriodMatrix.PeriodData curve)
    (coefficients : Gaussian.Energy.GaussianVector genus)
    (sampleIndex : Nat) (boundaryBudget : Coordinate)
    (nonnegative : 0 <= boundaryBudget)
    (close : Gaussian.Norm.Basic.normSq
        (sample.boundaryArea - Energy.Polygon.energyBoundaryArea
          (Gaussian.Energy.periodCombination coefficients
            (Periods.PeriodMatrix.sampledMatrix data.aMatrix sampleIndex))
          (Gaussian.Energy.periodCombination coefficients
            (Periods.PeriodMatrix.sampledMatrix data.bMatrix sampleIndex))) <=
      (4 * boundaryBudget) ^ 2) :
    sample.affineEnergy - sample.errorBudget - boundaryBudget <=
      Gaussian.Energy.unnormalizedEnergyForm coefficients
        (Periods.PeriodMatrix.sampledMatrix data.aMatrix sampleIndex)
        (Periods.PeriodMatrix.sampledMatrix data.bMatrix sampleIndex) :=
  sample.affineEnergy_sub_budgets_le_periodPairing _ _ boundaryBudget nonnegative close

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves in
open Purelib.Integration in
open Purelib.Approximation in
open Purelib.Data in
/-- The certified finite refinement gives a strict margin for the actual raw sampled A/B energy form.

Both sampled matrices use the same retained stage and coefficient vector, and the boundary comparison identifies their
actual commutator area. -/
theorem half_lower_lt_unnormalizedEnergyForm_of_refined
    {vertexCount faceCount genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (sample : AffineSurfaceSample vertexCount faceCount)
    (data : Periods.PeriodMatrix.PeriodData curve)
    (coefficients : Gaussian.Energy.GaussianVector genus)
    {scale lower boundaryBudget : Coordinate}
    (scaleNonnegative : 0 <= scale) (lowerPositive : 0 < lower)
    (boundaryNonnegative : 0 <= boundaryBudget)
    (current index : Nat)
    (refined : energyRefinementIndex scale lower current <= index)
    (surfaceLower : lower <= sample.affineEnergy)
    (errorDecay : sample.errorBudget + boundaryBudget <=
      quarterRadius scale index)
    (close : Gaussian.Norm.Basic.normSq
        (sample.boundaryArea - Energy.Polygon.energyBoundaryArea
          (Gaussian.Energy.periodCombination coefficients
            (Periods.PeriodMatrix.sampledMatrix data.aMatrix index))
          (Gaussian.Energy.periodCombination coefficients
            (Periods.PeriodMatrix.sampledMatrix data.bMatrix index))) <=
      (4 * boundaryBudget) ^ 2) :
    lower / 2 < Gaussian.Energy.unnormalizedEnergyForm coefficients
      (Periods.PeriodMatrix.sampledMatrix data.aMatrix index)
      (Periods.PeriodMatrix.sampledMatrix data.bMatrix index) :=
  sample.half_lower_lt_periodPairing_of_refined
    (Gaussian.Energy.periodCombination coefficients
      (Periods.PeriodMatrix.sampledMatrix data.aMatrix index))
    (Gaussian.Energy.periodCombination coefficients
      (Periods.PeriodMatrix.sampledMatrix data.bMatrix index))
    scaleNonnegative lowerPositive boundaryNonnegative current index refined
    surfaceLower errorDecay close

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
/-- A displayed paid allowance gives the strict raw energy margin at the actual synchronized A/B sample. -/
theorem half_lower_lt_unnormalizedEnergyForm_of_allowance
    {vertexCount faceCount genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (sample : AffineSurfaceSample vertexCount faceCount)
    (data : Periods.PeriodMatrix.PeriodData curve)
    (coefficients : Gaussian.Energy.GaussianVector genus)
    {lower boundaryBudget : Coordinate}
    (boundaryNonnegative : 0 <= boundaryBudget)
    (surfaceLower : lower <= sample.affineEnergy)
    (allowance : sample.errorBudget + boundaryBudget < lower / 2)
    (close : Gaussian.Norm.Basic.normSq
        (sample.boundaryArea - Energy.Polygon.energyBoundaryArea
          (Gaussian.Energy.periodCombination coefficients
            (Periods.PeriodMatrix.sampledMatrix data.aMatrix index))
          (Gaussian.Energy.periodCombination coefficients
            (Periods.PeriodMatrix.sampledMatrix data.bMatrix index))) <=
      (4 * boundaryBudget) ^ 2) :
    lower / 2 < Gaussian.Energy.unnormalizedEnergyForm coefficients
      (Periods.PeriodMatrix.sampledMatrix data.aMatrix index)
      (Periods.PeriodMatrix.sampledMatrix data.bMatrix index) :=
  sample.half_lower_lt_periodPairing_of_allowance
    (Gaussian.Energy.periodCombination coefficients
      (Periods.PeriodMatrix.sampledMatrix data.aMatrix index))
    (Gaussian.Energy.periodCombination coefficients
      (Periods.PeriodMatrix.sampledMatrix data.bMatrix index))
    boundaryNonnegative surfaceLower allowance close

end Purelib.Curves.Hyperelliptic.Periods.PreparedSurfaceCoercivity
