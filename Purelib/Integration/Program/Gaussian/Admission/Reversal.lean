module

public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Tactic.Ring
import Purelib.Approximation.Matrix.Operational.Named

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Admission of genuinely reversed original source programs

Whole-cell coefficients follow the original complementary parameter.
Finite polynomial FTC derives cancellation of two independently retained
programs admitting opposite traversals, without constructing an output
balance or an analytic integral as input.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

variable {source target : RefinementProgram} {coefficient opposite : Rational → Canonical}

/-- Actual local parameter reversal admits the negative original coefficient at the complementary unit parameter. -/
theorem reverseParameter (admitted : source.Admits coefficient) :
    source.reverseParameter.Admits (fun parameter => -coefficient (1 - parameter)) := by
  intro stage
  obtain ⟨cell, original, paid⟩ := admitted stage
  refine ⟨cell.reverseParameter, ?_, ?_⟩
  · change (source.model stage).cells.reverse.map CellModel.reverseParameter = _
    rewrite [original]
    rfl
  · intro parameter lower upper
    have complementLower := Arithmetic.sub_nonneg_direct upper
    have complementUpper : 1 - parameter ≤ 1 :=
      (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
    have bound := paid (1 - parameter) complementLower complementUpper
    have coordinate : (⟨1 - parameter, 0⟩ : Canonical) = 1 - (⟨parameter, 0⟩ : Canonical) := by
      apply Basic.ext
      · rfl
      · change (0 : Rational) = 0 - 0
        decide
    rewrite [coordinate, Norm.Basic.normSq_eq_canonical] at bound
    rewrite [Norm.Basic.normSq_eq_canonical]
    exact cell.reverseParameter_weighted_error ⟨parameter, 0⟩ (coefficient (1 - parameter)) bound

/-- Whole-cell opposite traversal coefficients bound the sum of two actual original finite source samples. -/
theorem reverse_sum_sample_le (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      opposite parameter = -coefficient (1 - parameter)) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample + (target.model stage).integralSample) ≤
      quarterRadius
        (4 * (source.errorScale + target.errorScale)) stage := by
  have bound := sourceAdmitted.reverseParameter.difference_sample_le (targetAdmitted.congr reversed) stage
  rewrite [RefinementProgram.reverseParameter_integralSample] at bound
  have scalar : -(source.model stage).integralSample - (target.model stage).integralSample =
      -((source.model stage).integralSample + (target.model stage).integralSample) := by ring1
  rewrite [scalar, Norm.Basic.normSq_neg] at bound
  exact bound

/-- Complete original reversed-source comparisons through the same finite sample cancellation branch. -/
private def reverseCompared
    (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      opposite parameter = -coefficient (1 - parameter))
    (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric)
    (sourceNames : Equivalence.NamedEquivalent sourceOutput.name (geometricNamed sourceGeometric).name)
    (targetNames : Equivalence.NamedEquivalent targetOutput.name (geometricNamed targetGeometric).name) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceOutput targetOutput).name
      (CoherentNamed.Coherence.exact 0).name := by
  have names := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    sourceOutput targetOutput sourceGeometric targetGeometric
    sourceNames targetNames
  have finite := Comparison.geometricNamed_equivalent_of_samples_close
    (sourceGeometric.add targetGeometric) (Geometric.GeometricApproximation.exact 0)
    (4 * (source.errorScale + target.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct source.errorScale_nonneg target.errorScale_nonneg)) (by
      intro stage
      rewrite [sourceGeometricOriginal, targetGeometricOriginal]
      change Norm.Basic.normSq (((source.model stage).integralSample +
        (target.model stage).integralSample) - 0) ≤ _
      rewrite [Basic.sub_zero]
      exact sourceAdmitted.reverse_sum_sample_le targetAdmitted reversed stage)
  exact names.trans (finite.trans Geometric.Coherent.Comparison.geometricZero_equivalent_exact)

/-- Opposite traversals cancel the same supplied output heads through their retained geometric controllers.

The genuine original controller equations preserve provenance. The finite
reversal proof consumes the same source admissions and both completed
geometric observations; no output, observation or head controller is rebuilt.
-/
def reverse_output_zero_ofHeadComparisons
    (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      opposite parameter = -coefficient (1 - parameter))
    (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (sourceOriginal : sourceOutput = source.output) (targetOriginal : targetOutput = target.output)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric)
    (sourceNames : Equivalence.NamedEquivalent sourceOutput.name (geometricNamed sourceGeometric).name)
    (targetNames : Equivalence.NamedEquivalent targetOutput.name (geometricNamed targetGeometric).name)
    (_sourceNamesOriginal : sourceNames = Comparison.output_equivalent_geometric_ofObservations
      source sourceOutput sourceGeometric sourceOriginal sourceGeometricOriginal)
    (_targetNamesOriginal : targetNames = Comparison.output_equivalent_geometric_ofObservations
      target targetOutput targetGeometric targetOriginal targetGeometricOriginal) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceOutput targetOutput).name
      (CoherentNamed.Coherence.exact 0).name :=
  reverseCompared sourceAdmitted targetAdmitted reversed sourceOutput targetOutput
    sourceGeometric targetGeometric sourceGeometricOriginal targetGeometricOriginal sourceNames targetNames

/-- Genuine opposite traversals cancel the two supplied original output and geometric observations.

Both programs, completed heads and geometric streams remain the actual
inputs. Their original equations connect the finite reversal estimate to
the same retained samples. No output or geometric factory is rerun.
-/
def reverse_output_zero_ofObservations
    (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      opposite parameter = -coefficient (1 - parameter))
    (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (source_eq : sourceOutput = source.output) (target_eq : targetOutput = target.output)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceOutput targetOutput).name
      (CoherentNamed.Coherence.exact 0).name :=
  reverseCompared sourceAdmitted targetAdmitted reversed sourceOutput targetOutput
    sourceGeometric targetGeometric sourceGeometricOriginal targetGeometricOriginal
    (Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
      source_eq sourceGeometricOriginal)
    (Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
      target_eq targetGeometricOriginal)

/-- Genuine whole-cell opposite traversals make both independently retained original program outputs cancel.

The original programs, movement scales, models and allowances remain the
only executable inputs. Actual reversed polynomial cells are used in the
erased finite FTC proof; no replacement reversed producer is installed.
-/
def reverse_output_zero (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      opposite parameter = -coefficient (1 - parameter)) :
    Equivalence.NamedEquivalent (CoherentNamed.add source.output target.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  reverseCompared sourceAdmitted targetAdmitted reversed source.output target.output
    source.geometric target.geometric rfl rfl
    (Comparison.output_equivalent_geometric source) (Comparison.output_equivalent_geometric target)

/-- Genuine whole-cell opposite traversals make both independently retained original program outputs cancel.

The original programs and both supplied actual output observations remain
executable inputs. Output factories are not rerun. The original geometric
views feed the same finite comparison branch; no reversed producer is installed.
-/
def reverse_output_zero_ofOutputs (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      opposite parameter = -coefficient (1 - parameter))
    (sourceOutput targetOutput : CoherentNamed)
    (source_eq : sourceOutput = source.output) (target_eq : targetOutput = target.output) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceOutput targetOutput).name
      (CoherentNamed.Coherence.exact 0).name :=
  reverseCompared sourceAdmitted targetAdmitted reversed sourceOutput targetOutput
    source.geometric target.geometric rfl rfl
    (Comparison.output_equivalent_geometric_ofOutput source sourceOutput source_eq)
    (Comparison.output_equivalent_geometric_ofOutput target targetOutput target_eq)

/-- Genuine alternate coefficient readings preserve the exact same retained reverse-FTC controller.

Both readings admit the same original programs and use the same supplied
output observations. Coefficients and their reversed whole-cell laws occur
only in finite correctness proofs; the actual choosing, payment and numeric
observations remain the original computational data.
-/
theorem reverse_output_zero_ofOutputs_eq
    (sourceAdmitted : source.Admits coefficient) (targetAdmitted : target.Admits opposite)
    (reversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 → opposite parameter = -coefficient (1 - parameter))
    {nextCoefficient nextOpposite : Rational → Canonical}
    (nextSource : source.Admits nextCoefficient) (nextTarget : target.Admits nextOpposite)
    (nextReversed : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      nextOpposite parameter = -nextCoefficient (1 - parameter))
    (sourceOutput targetOutput : CoherentNamed)
    (source_eq : sourceOutput = source.output) (target_eq : targetOutput = target.output) :
    sourceAdmitted.reverse_output_zero_ofOutputs targetAdmitted reversed sourceOutput targetOutput source_eq target_eq =
      nextSource.reverse_output_zero_ofOutputs nextTarget nextReversed
        sourceOutput targetOutput source_eq target_eq := by
  exact Eq.trans (Eq.refl _) (Eq.refl _)

variable {correction reversedSource : RefinementProgram}
variable {targetCoefficient correctionCoefficient : Rational → Canonical}

/-- Genuine admitted reverse traversal leaves the independently admitted physical source correction.

All four original programs, their actual supplied output observations and
readbacks remain inputs. Finite polynomial FTC derives source addition and
opposite-target cancellation from whole-cell coefficient laws. The result
assumes neither an output balance nor a signed-copy program identity.
-/
def reverse_sewn_output_equivalent (sourceAdmitted : source.Admits coefficient)
    (targetAdmitted : target.Admits targetCoefficient)
    (correctionAdmitted : correction.Admits correctionCoefficient)
    (reverseAdmitted : reversedSource.Admits opposite)
    (coefficients : ∀ time, 0 ≤ time → time ≤ 1 →
      coefficient time = targetCoefficient time + correctionCoefficient time)
    (reversed : ∀ time, 0 ≤ time → time ≤ 1 → opposite time = -targetCoefficient (1 - time))
    (sourceOutput targetOutput correctionOutput reverseOutput : CoherentNamed)
    (source_eq : sourceOutput = source.output) (target_eq : targetOutput = target.output)
    (correction_eq : correctionOutput = correction.output) (reverse_eq : reverseOutput = reversedSource.output) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceOutput reverseOutput).name correctionOutput.name := by
  have addition := sourceAdmitted.add_output_equivalent_ofOutputs targetAdmitted correctionAdmitted coefficients
    sourceOutput targetOutput correctionOutput source_eq target_eq correction_eq
  have cancelled := targetAdmitted.reverse_output_zero_ofOutputs reverseAdmitted reversed
    targetOutput reverseOutput target_eq reverse_eq
  exact (Congruence.coherentAdd_respects sourceOutput (CoherentNamed.add targetOutput correctionOutput)
      reverseOutput reverseOutput addition (Equivalence.NamedEquivalent.refl reverseOutput.name)).trans
    ((Congruence.coherentAdd_respects (CoherentNamed.add targetOutput correctionOutput)
      (CoherentNamed.add correctionOutput targetOutput) reverseOutput reverseOutput
        (Arithmetic.Add.coherentAdd_comm targetOutput correctionOutput)
          (Equivalence.NamedEquivalent.refl reverseOutput.name)).trans
      ((Arithmetic.Add.coherentAdd_assoc correctionOutput targetOutput reverseOutput).trans
        ((Congruence.coherentAdd_respects correctionOutput correctionOutput
          (CoherentNamed.add targetOutput reverseOutput) (CoherentNamed.Coherence.exact 0)
          (Equivalence.NamedEquivalent.refl correctionOutput.name) cancelled).trans
            (Arithmetic.Add.coherentAdd_zero_right correctionOutput))))

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits
