module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontal

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Angular.Source.Horizontal.Reversal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The increasing top coefficient reads the same original horizontal rational restriction at its true parameter. -/
@[expose] public def coefficient (time : Rational) : Canonical := (Horizontal.raw.get 1).eval ⟨time, 0⟩

/-- Retain the old descending programme as the parent of the one genuinely missing forward programme reversal. -/
@[expose] public def program : RefinementProgram := (Horizontal.sources.get 1).program.reverseParameter

/-- The new programme's complete defining equation keeps the old actual reversed-top source owner. -/
private theorem program_original : program = (Horizontal.sources.get 1).program.reverseParameter := by rfl

/-- Only the absent forward top head, geometric stream and controller are completed. -/
@[expose] public def observation : program.Observation := RefinementProgram.Observation.prepare program

/-- The complete new observation retains its exact same-programme factory equation. -/
private theorem observation_original : observation = RefinementProgram.Observation.prepare program := by rfl

/-- Actual affine substitution reverses the same old descending raw-top coefficient including its derivative sign. -/
public theorem coefficient_reverse (time : Rational) : coefficient time =
    -((⟨(Horizontal.intervals.get 1).finish - (Horizontal.intervals.get 1).start, 0⟩ : Canonical) *
      (Horizontal.raw.get 1).eval
        ⟨(Horizontal.intervals.get 1).start +
          ((Horizontal.intervals.get 1).finish - (Horizontal.intervals.get 1).start) * (1 - time), 0⟩) := by
  change (Horizontal.raw.get 1).eval ⟨time, 0⟩ =
    -((⟨(0 : Rational) - 1, 0⟩ : Canonical) *
      (Horizontal.raw.get 1).eval ⟨(1 : Rational) + (0 - 1) * (1 - time), 0⟩)
  rewrite [show (1 : Rational) + (0 - 1) * (1 - time) = time by ring1]
  apply Basic.ext <;> dsimp only [Basic.neg_re, Basic.neg_im, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The genuine new forward programme admits that actual raw-top coefficient through retained finite cell reversal. -/
public theorem admitted : program.Admits coefficient :=
  (Horizontal.signed_admitted 1).reverseParameter.congr
    (fun time _ _ => (coefficient_reverse time).symm)

/-- Old-top and new forward samples obey their genuine finite reverse-FTC cancellation bound. -/
private theorem sample_le (stage : Nat) :
    Norm.Basic.normSq ((((Horizontal.sources.get 1).program.model stage).integralSample) +
      (program.model stage).integralSample) ≤
      quarterRadius
        (4 * ((Horizontal.sources.get 1).program.errorScale + program.errorScale)) stage :=
  (Horizontal.signed_admitted 1).reverse_sum_sample_le admitted
    (fun time _ _ => coefficient_reverse time) stage

/-- Genuine reverse substitution cancels the actual old and new outputs through both saved controllers. -/
@[expose] public def cancellation : NamedEquivalent
    (CoherentNamed.add (Horizontal.observations.get 1).output observation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  (Horizontal.signed_admitted 1).reverse_output_zero_ofHeadComparisons admitted
    (fun time _ _ => coefficient_reverse time)
    (Horizontal.observations.get 1).output observation.output
    (Horizontal.observations.get 1).geometric observation.geometric
    (Horizontal.observations.get 1).output_original observation.output_original
    (Horizontal.observations.get 1).geometric_original observation.geometric_original
    (Horizontal.observations.get 1).comparison observation.comparison
    (Horizontal.observations.get 1).comparison_original observation.comparison_original

/-- The actual forward top output is compared to the negative of the same retained reversed-top output. -/
private def compared : NamedEquivalent observation.output.name
    (CoherentNamed.neg (Horizontal.observations.get 1).output).name :=
  equivalent_neg_of_add_zero (Horizontal.observations.get 1).output observation.output cancellation

/-- The signed output relation retains the actual finite cancellation factor and both distinct source owners. -/
private theorem compared_original : compared =
    equivalent_neg_of_add_zero (Horizontal.observations.get 1).output observation.output cancellation := by rfl

end Coframe.North.Angular.Source.Horizontal.Reversal

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
