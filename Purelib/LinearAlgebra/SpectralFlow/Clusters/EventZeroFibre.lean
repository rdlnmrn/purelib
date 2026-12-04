module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroScan
public import Purelib.Approximation.Gaussian.Geometric.Preparation
import Purelib.Polynomial.Approximation.CoherentEvaluation
public import Purelib.Polynomial.Approximation.CoherentEvaluation.Division

/-! Finite separation of the first unresolved characteristic coefficient. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)

/-- The first uncertified coefficient, evaluated through its retained exact remainder.

The channel remains the original coefficient at the original determinant root. The source
evaluates the cached remainder; the root's annihilator equation proves their agreement. -/
@[expose] def EventZeroScan.residualReading {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    EventZeroScan root coefficients → Option Reading
  | _, .nil => none
  | _, .zero _ _ _ _ _ _ tail => tail.residualReading
  | coefficient :: _, .unresolved division computed _ => some
      ⟨Horner.polynomialEval coefficient root.value,
        Purelib.Polynomial.Approximation.Evaluation.evaluate division.remainder root.geometric,
        (remainder_agrees division computed root.value root.geometric root.geometric_agrees
          root.polynomial_zero).trans
          (evaluate_agrees division.remainder root.value root.geometric root.geometric_agrees)⟩

/-- Inspect the residual at one retained geometric state, or preserve exhaustion of the original list.

The returned observation retains the actual source ball and either an apartness preparation
for the same coefficient channel or a failed finite separation test. -/
def EventZeroScan.inspectResidual {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients) :
    match scan.residualReading with
    | none => PUnit
    | some reading =>
      (state : Geometric.Preparation.State reading.source) →
        Geometric.Preparation.Observation reading.source reading.channel reading.agreement state := by
  cases result : scan.residualReading with
  | none => exact PUnit.unit
  | some reading =>
    intro state
    exact Geometric.Preparation.inspectAt reading.source reading.channel reading.agreement state

end Purelib.LinearAlgebra.SpectralFlow.Clusters
