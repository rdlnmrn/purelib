module

import Purelib.Data.Fin.Bijection.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Fin.Bijection.Iteration

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Power.Unit.Circuit.Chain
import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-!
# Actual saved first-root outputs of the original unit loop

The exact-unit vertex transport reads the same original geometric outputs.
Their supplied cached certificates retain the unit equations and their
original complete isolation supplies every positive separation gap.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared

open Purelib
open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.RootIsolation.Power.Unit.Circuit

variable {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}

-- Retained output laws do not reduce the concrete circuit-start coordinates.
attribute [local irreducible] Chain.unitCircuitChain Vertex.unitCircuitVertex Point.unitCircuitPoint
  Subdivision.unitCircuitStepCount

/-- Read the actual retained geometric output of the same original first root at its exact-unit vertex. -/
@[expose] def output (actual : Prepared degree degreeTwo) (index : Fin degree.value) : GeometricApproximation :=
  (actual.programs.products.firstAtOne.canonical.get index).output.val

/-- Exact-unit transport preserves the same original saved first-output value. -/
theorem output_eq_first (actual : Prepared degree degreeTwo) (index : Fin degree.value) :
    actual.output index = (actual.programs.products.first.canonical.get index).output.val :=
  actual.programs.products.firstAtOne_output index

/-- The saved exact-unit output's coherent name is the same actual original loop reading. -/
theorem output_name (actual : Prepared degree degreeTwo) (index : Fin degree.value) :
    (CoherentNamed.ofApproximation (actual.output index).toApproximation).name = (actual.reading index).name :=
  congrArg (fun output : GeometricApproximation => (CoherentNamed.ofApproximation output.toApproximation).name)
    (actual.output_eq_first index)

/-- The same saved loop action multiplies its actual cached first outputs by its actual retained phase value. -/
def output_forward (actual : Prepared degree degreeTwo) (index : Fin degree.value) :
    NamedEquivalent
      (CoherentNamed.ofApproximation (actual.output (actual.phase.permutation.forward index)).toApproximation).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation (actual.output index).toApproximation)
        actual.programs.values.value.val).name :=
  ((NamedEquivalent.refl _).transport rfl
    (actual.output_name (actual.phase.permutation.forward index))).trans
      ((actual.reading_forward index).trans
        (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
          (actual.reading index) (CoherentNamed.ofApproximation (actual.output index).toApproximation)
          actual.programs.values.value.val actual.programs.values.value.val
          ((NamedEquivalent.refl _).transport rfl (actual.output_name index).symm) (NamedEquivalent.refl _)))

/-- Materialize the original unit equations once over the same saved first-root outputs and shared original ambient. -/
def prepareOutputEquations (actual : Prepared degree degreeTwo) :
    Vector.DependentVector (fun index : Fin degree.value => Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation (actual.output index).toApproximation) degree.value 1) :=
  actual.frames.firstAtOne.canonical.prepareOutputEquations actual.frames.firstAtOne.roots
    (fun index => (actual.programs.products.firstAtOne.canonical.get index).output)

/-- Distinct actual first outputs cannot agree across their original unit isolation's positive box gap. -/
theorem output_distinct (actual : Prepared degree degreeTwo) (first last : Fin degree.value)
    (different : first ≠ last) :
    NamedEquivalent (CoherentNamed.ofApproximation (actual.output first).toApproximation).name
      (CoherentNamed.ofApproximation (actual.output last).toApproximation).name → False :=
  actual.frames.firstAtOne.canonical.outputs_distinct actual.frames.firstAtOne.roots first last different
    (actual.programs.products.firstAtOne.canonical.get first).output
    (actual.programs.products.firstAtOne.canonical.get last).output

/-- Every original saved forward iterate multiplies the same starting reading by the retained phase power.

The induction composes the actual saved edge action at every step. It
retains the original start reading and actual phase value, without another
phase preparation or a comparison of producer functions.
-/
def reading_iterate (actual : Prepared degree degreeTwo) (steps : Nat) (index : Fin degree.value) :
    NamedEquivalent (actual.reading (Fin.Bijection.iterateForward actual.phase.permutation steps index)).name
      (CoherentNamed.mul (actual.reading index)
        (Name.Coherent.Power.namedPower actual.programs.values.value.val steps)).name := by
  induction steps with
  | zero => exact (Arithmetic.Mul.coherentMul_one_right (actual.reading index)).symm
  | succ steps previous =>
      let previousIndex := Fin.Bijection.iterateForward actual.phase.permutation steps index
      let phase := actual.programs.values.value.val
      let power := Name.Coherent.Power.namedPower phase steps
      exact (actual.reading_forward previousIndex).trans
        ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
          (actual.reading previousIndex) (CoherentNamed.mul (actual.reading index) power) phase phase
          previous (NamedEquivalent.refl _)).trans
            (Name.Coherent.Arithmetic.Product.Laws.coherentMul_assoc (actual.reading index) power phase))

/-- A unit power of the same retained circuit phase is a multiple of its original complete sheet count.

The saved action compares the actual output after that many steps with
its same starting program. Original complete-isolation separation identifies
the retained owner, and the original single-cycle law divides its return time.
This law concerns the actual saved loop, not an arbitrary nonidentity phase.
-/
theorem power_period_dvd (actual : Prepared degree degreeTwo) (steps : Nat)
    (unit : NamedEquivalent (Name.Coherent.Power.namedPower actual.programs.values.value.val steps).name
      (CoherentNamed.Coherence.exact 1).name) : degree.value ∣ steps := by
  let base : Fin degree.value := ⟨0, degree.positive⟩
  let target := Fin.Bijection.iterateForward actual.phase.permutation steps base
  have readings : NamedEquivalent (actual.reading target).name (actual.reading base).name :=
    (actual.reading_iterate steps base).trans
      ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (actual.reading base) (actual.reading base)
        (Name.Coherent.Power.namedPower actual.programs.values.value.val steps) (CoherentNamed.Coherence.exact 1)
        (NamedEquivalent.refl _) unit).trans (Arithmetic.Mul.coherentMul_one_right (actual.reading base)))
  have returned : target = base := by
    if same : target = base then exact same else
      exact (actual.output_distinct target base same
        (readings.transport (actual.output_name target).symm (actual.output_name base).symm)).elim
  have cycle : Fin.Bijection.IsSingleCycle actual.phase.permutation :=
    (Monodromy.permutation_isSingleCycle degree degreeTwo).of_same
      (Fin.Bijection.same_symm actual.phase.permutation_agrees)
  exact cycle.length_dvd_of_return steps base returned

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared
