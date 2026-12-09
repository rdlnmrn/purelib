module

public import Purelib.Approximation.Gaussian.Name.Coherent.Homography
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Branch
public import Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Inverse.Scale
import Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction
import Purelib.Geometry.Projective.Homography.Cayley.Basic
import Purelib.Data.Gaussian.Norm.Basic

/-! Sampling the scaled inverse Cayley chart recovers the very source witness read by the forward chart. -/

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction.Reconstruction

open Purelib
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Inverse
open Purelib.Geometry.Projective.Homography

/-- The scaled inverse applied to the actual reduced name reconstructs the input under its own sampling schedule. -/
public def scaledChart_reconstructsInput (input : Named) (chart : Chart input)
    (certificate : Branch.BranchCertificate input chart)
    (coherent : Process.Coherence.Basic.Coherent input.process) :
    NamedEquivalent (Scale.scaledDynamicLocalExpLogChartApproximation
      (reduced input chart.factor chart.denominatorApart) chart.reducedDisk (1 / chart.factor)).toNamed input := by
  let original : CoherentNamed := ⟨input, coherent⟩
  let floor := denominatorFloor input chart.factor chart.denominatorApart
  apply original.homography_reconstruction floor
  intro i
  let state := original.homographySourceState floor i
  let x := input.process.witness state.source
  have lower := floor.lower (state.persists x.property)
  have domain : chart.factor * x.val + 1 ≠ 0 := by
    intro zero
    change floor.lowerSq ≤ Data.Gaussian.Norm.Basic.normSq (chart.factor * x.val + 1) at lower
    rw [zero, Data.Gaussian.Norm.Basic.normSq_zero] at lower
    exact floor.positive.not_ge lower
  exact Cayley.Basic.reducedMatrix_reconstruct x.val certificate.factor_ne_zero domain

end Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction.Reconstruction
