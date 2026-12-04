module
public import Purelib.Approximation.Gaussian.Arithmetic.Sampling
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Integration.CCL.Program
public import Purelib.Integration.Program.Gaussian.Approximation
public import Purelib.Integration.Program.Gaussian.Arithmetic
public import Purelib.Integration.Program.Gaussian.Name
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.CertifiedProgram
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Name.Basic

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

section
@[expose] public section

/-!
# Operational linearity of finite period programs

This module records orientation reversal and path concatenation at the actual
finite `PeriodProgram` layer.  It also exposes the already constructive
cellular-boundary and exact-primitive cancellation theorems through one small
interface used by family transport.

The stronger `CertifiedPeriodProgram` contains local algebraic observations.
Reversing those observations requires a new parameter-reversal certificate;
it is intentionally not inferred merely from reversal of the geometric path.
-/

namespace Purelib.Integration.Program.Comparison.Add

open Purelib.Approximation.Gaussian in
open Purelib.Integration in
open Purelib.Integration.Program in
/-- Adding the original coherent program outputs is equivalent to the retained sum program's output.

The supplied sum models keep the exact original stage-sample addition and allowance bounds used to build the comparison
certificate. -/
def addProgram_output_equivalent (left right :
  RefinementProgram)
    (models : Gaussian.Basic.RefinementProgram.SumModels
      left right) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add
        left.output right.output).name
      (RefinementProgram.add
        left right models).output.name := by
  simpa only [CoherentNamed.add,
    RefinementProgram.output,
    CertifiedProgram.Program.output,
    RefinementProgram.approximation,
    CoherentNamed.ofApproximation] using
    Arithmetic.Sampling.addToNamed_equivalent_pointwise
      left.approximation right.approximation
      (RefinementProgram.add
        left right models).approximation
      (fun index =>
        RefinementProgram.add_integralSample
        left right models index)
end Purelib.Integration.Program.Comparison.Add

end

public section

namespace Purelib.Integration.Program.Comparison.Add

open Purelib.Approximation.Gaussian

/-- Genuine sum-model samples compare three supplied original programme heads without rebuilding them.

Both input programmes, the same supplied sum programme and their actual
sum-model witness remain operands. Their factory equations certify the
retained heads, whose original processes and states provide choosing and
readback. The original stage-sample addition derives the comparison; no
source-output equality or old head controller is an input.
-/
def addProgram_output_equivalent_ofHeads (left right : RefinementProgram)
    (models : RefinementProgram.SumModels left right)
    (program : RefinementProgram) (programOriginal : program = RefinementProgram.add left right models)
    (leftHead rightHead sumHead : CoherentNamed)
    (leftOriginal : leftHead = left.output) (rightOriginal : rightHead = right.output)
    (sumOriginal : sumHead = program.output) :
    Equivalence.NamedEquivalent (CoherentNamed.add leftHead rightHead).name sumHead.name := by
  let before := left.approximation
  let after := right.approximation
  let actual := program.approximation
  apply Arithmetic.Sampling.addToNamed_equivalent_ofHeads before after actual leftHead rightHead sumHead
    (congrArg CoherentNamed.name leftOriginal) (congrArg CoherentNamed.name rightOriginal)
    (congrArg CoherentNamed.name sumOriginal)
  intro index
  change (program.model index).integralSample =
    (left.model index).integralSample + (right.model index).integralSample
  rewrite [programOriginal]
  exact RefinementProgram.add_integralSample left right models index

/-- Every proof witness retains the exact supplied programmes, heads, approximation views and comparison factory.

Only the proof fields vary. The operation itself derives its true sample
equation from the original sum models; this readback makes the complete
controller composition available without exposing its implementation.
-/
theorem addProgram_output_equivalent_ofHeads_original (left right : RefinementProgram)
    (models : RefinementProgram.SumModels left right)
    (program : RefinementProgram) (programOriginal : program = RefinementProgram.add left right models)
    (leftHead rightHead sumHead : CoherentNamed)
    (leftOriginal : leftHead = left.output) (rightOriginal : rightHead = right.output)
    (sumOriginal : sumHead = program.output) :
    let before := left.approximation
    let after := right.approximation
    let actual := program.approximation
    ∀ (first : leftHead.name = before.toNamed) (last : rightHead.name = after.toNamed)
      (target : sumHead.name = actual.toNamed)
      (samples : ∀ index, actual.sample index = before.sample index + after.sample index),
    addProgram_output_equivalent_ofHeads left right models program programOriginal leftHead rightHead sumHead
      leftOriginal rightOriginal sumOriginal =
        Arithmetic.Sampling.addToNamed_equivalent_ofHeads before after actual leftHead rightHead sumHead
          first last target samples := by
  intro before after actual first last target samples
  rfl

end Purelib.Integration.Program.Comparison.Add
