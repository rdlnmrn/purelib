module
public import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Integration.Program.Gaussian.Basic
public import Purelib.Integration.Program.Gaussian.Name

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Vector.Basic
import Purelib.Integration.Program.Gaussian.Basic

public import Purelib.Approximation.Budget.WeightedPeriods

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_equivalent_geometricSum
)

open Purelib.Approximation.Gaussian

@[expose] public section

/-!
# Operational names of synchronized integer period combinations

The efficient weighted stream is identified with actual CCL multiplication
by exact integer constants and finite addition of component period names.
Its samples are the original programs' samples, not samples taken again
through an intermediate stateful arithmetic name.
-/

namespace Purelib.Integration.Periods.WeightedPeriodNames

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)
open Purelib.Approximation.Budget.WeightedPeriods (Coefficients GeometricApproximation Gaussian Coordinate)

open Purelib.Integration in
open Purelib.Data in
/-- Read a geometric approximation directly from a retained refinement program's model samples.

Reuse its error scale, later-sample comparison and center bound at the exact original model indices. -/
def programApproximation (program : RefinementProgram) : GeometricApproximation where
  sample := fun stage => (program.model stage).integralSample
  errorScale := program.errorScale
  errorScale_nonneg := program.errorScale_nonneg
  later_close := fun order => by
    have scalar := program.later_close order
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using scalar
  centerBound := program.centerBound
  centerBound_nonneg := program.centerBound_nonneg
  sample_bounded := fun index => by
    have scalar := program.sample_bounded index
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using scalar

open Purelib.Integration in
open Purelib.Approximation in
/-- The retained program output name is operationally its direct geometric approximation name. -/
def programApproximation_output (program : RefinementProgram) :
    NamedEquivalent program.output.name (geometricNamed (programApproximation program)).name :=
  NamedEquivalent.refl _

open Purelib.Approximation in
/-- Actual multiplication by an exact Gaussian constant agrees operationally with scaled geometric samples.

Multiplication congruence and the pointwise product readback identify the same retained source approximation. -/
public def scaledName (coefficient : Gaussian) (source : GeometricApproximation) :
    NamedEquivalent (CoherentNamed.mul
      (CoherentNamed.Coherence.exact coefficient) (geometricNamed source)).name
      (geometricNamed (Geometric.GeometricApproximation.mul
        (Geometric.GeometricApproximation.exact coefficient) source)).name := by
  apply NamedEquivalent.trans
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects _ _ _ _
      (Geometric.Coherent.Comparison.geometricExact_equivalent_exact coefficient).symm
        (NamedEquivalent.refl _))
  exact Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    (Geometric.GeometricApproximation.exact coefficient).toApproximation
    source.toApproximation
    (Geometric.GeometricApproximation.mul
      (Geometric.GeometricApproximation.exact coefficient) source).toApproximation
    (fun _ => rfl)

namespace Coefficients

variable {count : Nat} {weights : Data.Vector Int count}

open Purelib.Approximation in
/-- Form the finite arithmetic combination of supplied names using the cached integer coefficients. -/
def named (coefficients : Coefficients weights) (values : Fin count → CoherentNamed) :
  CoherentNamed :=
  sumNamed fun index => CoherentNamed.mul (CoherentNamed.Coherence.exact
    (coefficients.values index)) (values index)

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
open Purelib.Approximation in
open Purelib.Data in
/-- The cached weighted sample stream agrees operationally with the actual arithmetic combination.

Each supplied name is equivalent to its retained geometric source. The proof preserves the cached coefficient bank and
exact component samples in the finite sum. -/
def named_equivalent (coefficients : Coefficients weights) (values : Fin count → CoherentNamed)
    (sources : Data.Vector GeometricApproximation count)
    (equivalent : ∀ index, NamedEquivalent (values index).name (geometricNamed (sources
      index)).name) :
    NamedEquivalent (named coefficients values).name
      (geometricNamed (coefficients.approximation sources)).name := by
  let summands := fun index => Geometric.GeometricApproximation.mul
    (Geometric.GeometricApproximation.exact (coefficients.values index)) (sources index)
  have arithmetic := sumNamed_equivalent_geometricSum
    (fun index => CoherentNamed.mul (CoherentNamed.Coherence.exact
      (coefficients.values index)) (values index)) summands
    (fun index => (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects _ _ _ _
      (NamedEquivalent.refl _) (equivalent index)).trans (scaledName _ _))
  apply arithmetic.trans
  exact Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Geometric.GeometricApproximation.sum summands).toApproximation
      (coefficients.approximation sources).toApproximation (by
        intro stage
        rw [Geometric.GeometricApproximation.toApproximation_sample,
          Geometric.GeometricApproximation.sum_sample]
        exact sumFin_congr fun _ => rfl))

end Coefficients

end Purelib.Integration.Periods.WeightedPeriodNames
