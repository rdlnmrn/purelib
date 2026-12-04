module

import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
meta import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
meta import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparison

/-! Fixed finite comparisons of real-axis sample projections. -/

namespace TestPurelib.Approximation.Gaussian.RealProjection

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- The displayed exact real Gaussian value one. -/
private def first : CoherentNamed := CoherentNamed.Coherence.exact (⟨1, 0⟩ : Canonical)

/-- The displayed exact real Gaussian value two. -/
private def second : CoherentNamed := CoherentNamed.Coherence.exact (⟨2, 0⟩ : Canonical)

/-- The exact first channel is operationally real. -/
private def firstReal : NamedEquivalent first.name first.conj.name := by
  have same : Canonical.conj (⟨1, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide
  have conjugated := CoherentNamed.conj_exact (⟨1, 0⟩ : Canonical)
  rw [same] at conjugated
  exact conjugated.symm

/-- The exact second channel is operationally real. -/
private def secondReal : NamedEquivalent second.name second.conj.name := by
  have same : Canonical.conj (⟨2, 0⟩ : Canonical) = ⟨2, 0⟩ := by decide
  have conjugated := CoherentNamed.conj_exact (⟨2, 0⟩ : Canonical)
  rw [same] at conjugated
  exact conjugated.symm

/-- Pay one fixed comparison and inspect the same original and projected samples. -/
private def check (channel : CoherentNamed) (real : NamedEquivalent channel.name channel.conj.name) : IO Unit := do
  let projected := RealProjection.source channel
  unless (projected.sample 0).im = 0 ∧ (projected.sample 2).im = 0 do
    throw (IO.userError "projected samples left the real axis")
  let compared := (RealProjection.equivalent channel real).compare 0 0 (1 / 4 : Fraction.Rational) (by decide)
  let originalSample := (Name.Sampling.approximation channel.name).sample compared.leftIndex
  let projectedSample := (Name.Sampling.approximation projected.toApproximation.toNamed).sample compared.rightIndex
  unless Norm.Basic.normSq (originalSample - projectedSample) < (1 / 4 : Fraction.Rational) do
    throw (IO.userError "the finite projection comparison missed its requested precision")

/- The exact rational channel pays the comparison with its projected samples. -/
#eval check first firstReal

/- The difference retains both arithmetic inputs and pays the same finite projection comparison. -/
#eval check (Difference.difference first second) (Provenance.Algebraic.differenceReal firstReal secondReal)

end TestPurelib.Approximation.Gaussian.RealProjection
