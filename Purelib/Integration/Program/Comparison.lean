module
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.CCL.Program
import Purelib.Integration.Polynomial.Gaussian.Path.SampleCarrier
import Purelib.Integration.Program.Gaussian.Approximation
public import Purelib.Integration.Program.Gaussian.Arithmetic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Name
public import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Tactic.Ring
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Integration.Program.Gaussian.Basic

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

public section

namespace Purelib.Integration.Program.Comparison

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Approximation.Gaussian.Sequence.Name
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Adopt the supplied original output and geometric observations of the same retained program.

Both original caches remain runtime arguments. Their erased provenance
identifies the actual source models and same-index samples; the comparison
constructs neither the output nor a replacement geometric observation.
-/
@[expose] def output_equivalent_geometric_ofObservations (program : RefinementProgram) (output : CoherentNamed)
    (geometric : Geometric.GeometricApproximation) (output_eq : output = program.output)
    (geometric_eq : geometric = program.geometric) :
    Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name := by
  have original : output.name = program.approximation.toNamed := by
    cases output_eq
    rfl
  let adopted := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
    (Equivalence.NamedEquivalent.refl output.name) original
  have samples := Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      program.approximation geometric.toApproximation (by
        intro index
        rewrite [geometric_eq, Geometric.GeometricApproximation.toApproximation_sample]
        rfl))
  exact adopted.trans samples

/-- Scale an original output using its supplied geometric observation of the same retained program.

The output and same-stage geometric view are actual input caches. Their
provenance identifies the original samples without rebuilding either view.
-/
def scale_output_equivalent_geometric_ofObservations (factor : Canonical) (program : RefinementProgram)
    (output : CoherentNamed) (geometric : Geometric.GeometricApproximation)
    (outputOriginal : output = program.output) (geometricOriginal : geometric = program.geometric) :
    Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor output).name
      (PeriodMatrix.geometricNamed ((Geometric.GeometricApproximation.exact factor).mul geometric)).name :=
  PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) output (Geometric.GeometricApproximation.exact factor) geometric
    (Geometric.Coherent.Comparison.geometricExact_equivalent_exact factor).symm
    (output_equivalent_geometric_ofObservations program output geometric outputOriginal geometricOriginal)

/-- Exact source scaling compares the four supplied original output and geometric observations.

The scaled program has its actual original constructor equation. Its
same-stage samples follow from integrand scaling; the operational comparison
retains both programs and all four observation caches without a new request,
model, output or geometric-view construction.
-/
def scaleProgram_output_equivalent_ofObservations (factor : Canonical) (program scaled : RefinementProgram)
    (scaledOriginal : scaled = program.scale factor) (output scaledOutput : CoherentNamed)
    (geometric scaledGeometric : Geometric.GeometricApproximation)
    (outputOriginal : output = program.output) (scaledOutputOriginal : scaledOutput = scaled.output)
    (geometricOriginal : geometric = program.geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric) :
    Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor output).name scaledOutput.name := by
  have samples : Equivalence.NamedEquivalent
      (PeriodMatrix.geometricNamed ((Geometric.GeometricApproximation.exact factor).mul geometric)).name
      (PeriodMatrix.geometricNamed scaledGeometric).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro index
    change factor * geometric.sample index = scaledGeometric.sample index
    rewrite [geometricOriginal, scaledGeometricOriginal, RefinementProgram.geometric_sample,
      RefinementProgram.geometric_sample, scaledOriginal, RefinementProgram.scale_integralSample]
    rfl
  exact (scale_output_equivalent_geometric_ofObservations factor program output geometric
    outputOriginal geometricOriginal).trans
      (samples.trans (output_equivalent_geometric_ofObservations scaled scaledOutput scaledGeometric
        scaledOutputOriginal scaledGeometricOriginal).symm)

end Purelib.Integration.Program.Comparison

end

section
@[expose] public section

/-!
# Finite boundary cancellation for the first Riemann bilinear relation

Cutting the finite surface model produces finitely many oriented edge pairs.
Each reverse edge carries its own persistent integral name and an operational
orientation-reversal certificate.  The boundary sum below cancels these pairs
constructively.  A finite Stokes certificate identifies the antisymmetric
period numerator with that boundary, yielding symmetry without a completed
surface, an infinite chain, or a global integration object.
-/

namespace Purelib.Integration.Program.Comparison

open Purelib.Approximation.Gaussian.Sequence.Name

/-- The exact Gaussian refinement-program carrier used by these output comparisons. -/
abbrev RefinementProgram :=
  Gaussian.Basic.RefinementProgram
/-- The original indexed carrier of retained program reversal models. -/
abbrev ReversalModels :=
  RefinementProgram.ReversalModels

section
open Purelib.Approximation.Gaussian
open Purelib.Integration
open Purelib.Integration.Program
/-- The original coherent name is equivalent to the output of its exact-sample refinement-program carrier. -/
def ofCoherentNamed_output_equivalent (value :
  CoherentNamed) :
    Equivalence.NamedEquivalent value.name
      (RefinementProgram.ofCoherentNamed
        value).output.name := by
  let source := Name.Sampling.approximation value.name
  let program :=
    RefinementProgram.ofCoherentNamed value
  have rewrap : Equivalence.NamedEquivalent value.name source.toNamed := by
    exact Equivalence.Equivalent.symm
      (Equivalence.Equivalent.toNamed_sampling source)
  have samples : forall index,
      source.sample index = program.approximation.sample index := by
    intro index
    exact (RefinementProgram.ofCoherentNamed_integralSample
      value index).symm
  exact Equivalence.NamedEquivalent.trans rewrap (by
    simpa only [program,
      RefinementProgram.output,
    CertifiedProgram.Program.output,
    RefinementProgram.approximation,
      CoherentNamed.ofApproximation] using
      Equivalence.approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          source program.approximation samples))

/-- Multiplying the two original coherent outputs agrees with the output of their product refinement program. -/
def multiplyProgram_output_equivalent (left right :
  RefinementProgram) :
    Equivalence.NamedEquivalent
      (CoherentNamed.mul
        left.output right.output).name
      (RefinementProgram.multiply
        left right).output.name := by
  simpa only [CoherentNamed.mul,
    RefinementProgram.output,
    CertifiedProgram.Program.output,
    RefinementProgram.approximation,
    CoherentNamed.ofApproximation] using
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      left.approximation right.approximation
      (RefinementProgram.multiply
        left right).approximation
      (fun index =>
        RefinementProgram.multiply_integralSample
          left right index)

/-- Exact equality of all original stage samples gives equivalence of the two program outputs. -/
def refinementProgram_output_equivalent_of_samples_eq
    (left right : RefinementProgram)
    (samples : forall index,
      (left.model index).integralSample =
        (right.model index).integralSample) :
    Equivalence.NamedEquivalent left.output.name right.output.name := by
  simpa only [RefinementProgram.output,
    CertifiedProgram.Program.output,
    RefinementProgram.approximation,
    CoherentNamed.ofApproximation] using
    Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        left.approximation right.approximation samples)

open Purelib.Approximation.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel) in
/-- Supplying original models with the same certified samples preserves the original program output. -/
def withModels_output_equivalent (program : RefinementProgram) (models : Nat → PathModel)
    (samples : ∀ index, (models index).integralSample = (program.model index).integralSample)
    (allowances : ∀ index, (models index).aggregateAllowance ≤
      quarterRadius program.errorScale index) :
    Equivalence.NamedEquivalent program.output.name (program.withModels models samples allowances).output.name :=
  refinementProgram_output_equivalent_of_samples_eq _ _ (fun index => (samples index).symm)

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Program in
open Purelib.Riemann.Periods in
/-- Geometrically close same-stage samples control arbitrary later samples above a common original stage.

The bound retains both programs' separate error scales and the bridge scale with the original nested factors of two. -/
private theorem refinementProgram_samples_tail_close
    (left right : RefinementProgram)
    (bridgeScale : Fraction.Rational)
    (_bridgeScale_nonnegative : 0 <= bridgeScale)
    (samples : forall index,
      Norm.Basic.normSq
          ((left.model index).integralSample -
            (right.model index).integralSample) <=
        quarterRadius bridgeScale index)
    {common leftLater rightLater : Nat}
    (leftOrder : common <= leftLater) (rightOrder : common <= rightLater) :
    Norm.Basic.normSq
        ((left.model leftLater).integralSample -
          (right.model rightLater).integralSample) <=
      quarterRadius
        (2 * (left.errorScale + 2 * (bridgeScale + right.errorScale)))
          common := by
  let leftRadius := quarterRadius
    left.errorScale common
  let bridgeRadius := quarterRadius bridgeScale common
  let rightRadius := quarterRadius
    right.errorScale common
  have leftClose :
      Norm.Basic.normSq
          ((left.model leftLater).integralSample -
            (left.model common).integralSample) <= leftRadius :=
    (Norm.Basic.normSq_eq_canonical _).trans_le
      (left.later_close (earlier := common) (later := leftLater) leftOrder)
  have bridgeClose :
      Norm.Basic.normSq
          ((left.model common).integralSample -
            (right.model common).integralSample) <= bridgeRadius :=
    samples common
  have rightCloseForward :
      Norm.Basic.normSq
          ((right.model rightLater).integralSample -
            (right.model common).integralSample) <= rightRadius :=
    (Norm.Basic.normSq_eq_canonical _).trans_le
      (right.later_close (earlier := common) (later := rightLater) rightOrder)
  have rightClose :
      Norm.Basic.normSq
          ((right.model common).integralSample -
            (right.model rightLater).integralSample) <= rightRadius := by
    rw [Norm.Bounds.normSq_sub_symm]
    exact rightCloseForward
  calc
    Norm.Basic.normSq
        ((left.model leftLater).integralSample -
          (right.model rightLater).integralSample) <=
        2 * (leftRadius + 2 * (bridgeRadius + rightRadius)) :=
      Norm.Bounds.normSq_sub_le_weighted_sum
        (left.model leftLater).integralSample
        (left.model common).integralSample
        (right.model common).integralSample
        (right.model rightLater).integralSample
        leftRadius bridgeRadius rightRadius leftClose bridgeClose rightClose
    _ = quarterRadius
          (2 * (left.errorScale + 2 * (bridgeScale + right.errorScale)))
            common := by
      exact quarterRadius_weighted_sum left.errorScale bridgeScale
        right.errorScale common

open Purelib.Data in
open Purelib.Approximation.Gaussian in
open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration in
open Purelib.Integration.Program in
/-- A nonnegative geometric bridge bound gives a finite comparison of the two original program outputs.

The comparison searches above both requested starting stages and retains the common index and later-sample guarantees;
the construction remains opaque. -/
opaque refinementProgram_output_equivalent_of_samples_close
    (left right : RefinementProgram)
    (bridgeScale : Fraction.Rational)
    (bridgeScale_nonnegative : 0 <= bridgeScale)
    (samples : forall index,
      Norm.Basic.normSq
          ((left.model index).integralSample -
            (right.model index).integralSample) <=
        quarterRadius bridgeScale index) :
    Equivalence.NamedEquivalent left.output.name right.output.name := by
  let totalScale : Fraction.Rational :=
    2 * (left.errorScale + 2 * (bridgeScale + right.errorScale))
  have totalScale_nonnegative : 0 <= totalScale := by
    exact Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg left.errorScale_nonneg
        (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
          (add_nonneg bridgeScale_nonnegative right.errorScale_nonneg)))
  have equivalent : Equivalence.Equivalent
      left.approximation right.approximation := by
    refine { compare := ?_ }
    intro leftStart rightStart target positive
    let common := Geometric.Search.firstQuarterBelow totalScale
      (max leftStart rightStart) target
    have common_ge_left : leftStart <= common :=
      (Nat.Order.le_max_left leftStart rightStart).trans
        (Geometric.Search.firstQuarterBelow_ge totalScale
          (max leftStart rightStart) target)
    have common_ge_right : rightStart <= common :=
      (Nat.Order.le_max_right leftStart rightStart).trans
        (Geometric.Search.firstQuarterBelow_ge totalScale
          (max leftStart rightStart) target)
    have totalSmall : quarterRadius totalScale common <
        target :=
      Geometric.Search.firstQuarterBelow_accurate totalScale
        totalScale_nonnegative (max leftStart rightStart) target positive
    exact
      { leftIndex := common
        rightIndex := common
        left_ge := common_ge_left
        right_ge := common_ge_right
        close := by
          intro leftLater rightLater leftOrder rightOrder
          change Norm.Basic.normSq
              ((left.model leftLater).integralSample -
                (right.model rightLater).integralSample) < target
          exact (refinementProgram_samples_tail_close left right bridgeScale
            bridgeScale_nonnegative samples leftOrder rightOrder).trans_lt
              totalSmall }
  simpa only [RefinementProgram.output,
    CertifiedProgram.Program.output,
    RefinementProgram.approximation,
    CoherentNamed.ofApproximation] using
    Equivalence.approximationEquivalent_toNamed equivalent

open Purelib.Approximation.Gaussian in
open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Integration.Program in
/-- Represent the original geometric approximation by exact single-cell sample carriers.

The construction preserves the original error scale, later-close witnesses and center bound while every model allowance
is zero. -/
def geometricRefinementProgram
    (source : Geometric.GeometricApproximation) :
    RefinementProgram where
  model := fun index =>
    RefinementProgram.exactSamplePath
      (source.sample index)
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  modelAllowance_le := by
    intro index
    rw [RefinementProgram.exactSamplePath_aggregateAllowance]
    exact quarterRadius_nonneg
      source.errorScale_nonneg index
  later_close := by
    intro earlier later order
    rw [← Norm.Basic.normSq_eq_canonical,
      RefinementProgram.exactSamplePath_integralSample,
      RefinementProgram.exactSamplePath_integralSample]
    exact source.later_close (earlier := earlier) (later := later) order
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded := by
    intro index
    rw [← Norm.Basic.normSq_eq_canonical,
      RefinementProgram.exactSamplePath_integralSample]
    exact source.sample_bounded index

open Purelib.Approximation.Gaussian in
open Purelib.Integration.Program in
/-- Each exact carrier reads the original geometric approximation's sample at that stage. -/
@[simp] theorem geometricRefinementProgram_integralSample
    (source : Geometric.GeometricApproximation)
    (index : Nat) :
    ((geometricRefinementProgram source).model index).integralSample =
      source.sample index :=
  RefinementProgram.exactSamplePath_integralSample
    _

open Purelib.Approximation.Gaussian in
open Purelib.Integration in
open Purelib.Integration.Program in
open Purelib.Riemann.Periods in
/-- The original geometric name is equivalent to the output of its exact-sample refinement program. -/
def geometricNamed_equivalent_geometricRefinementProgram
    (source : Geometric.GeometricApproximation) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed source).name
      (geometricRefinementProgram source).output.name := by
  simpa only [PeriodMatrix.geometricNamed,
    CoherentNamed.ofApproximation,
    RefinementProgram.output,
    CertifiedProgram.Program.output,
    RefinementProgram.approximation] using
    Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        source.toApproximation
        (geometricRefinementProgram source).approximation
        (by
          intro index
          rw [Geometric.GeometricApproximation.toApproximation_sample]
          exact (geometricRefinementProgram_integralSample source index).symm))

open Purelib.Approximation.Gaussian in
open Purelib.Integration in
open Purelib.Integration.Program in
open Purelib.Riemann.Periods in
/-- The original program output realizes its same-index geometric sample view. -/
def output_equivalent_geometric (program : RefinementProgram) :
    Equivalence.NamedEquivalent program.output.name (PeriodMatrix.geometricNamed program.geometric).name :=
  program.certifiedView.program.output_equivalent_geometric

open Purelib.Approximation.Gaussian in
open Purelib.Integration in
open Purelib.Integration.Program in
open Purelib.Riemann.Periods in
/-- Compare a supplied original output observation with its retained program's genuine geometric samples.

The original geometric observation is computed once, then adopted with the
supplied original output through their common source-program provenance.
-/
def output_equivalent_geometric_ofOutput (program : RefinementProgram) (output : CoherentNamed)
    (output_eq : output = program.output) :
    Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed program.geometric).name :=
  output_equivalent_geometric_ofObservations program output program.geometric output_eq rfl

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian.Basic (Canonical) in
open Purelib.Riemann.Periods in
/-- Exact scaling of an original program output realizes its original same-index scaled samples. -/
def scale_output_equivalent_geometric (factor : Canonical) (program : RefinementProgram) :
    Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor program.output).name
      (PeriodMatrix.geometricNamed ((Geometric.GeometricApproximation.exact factor).mul program.geometric)).name :=
  scale_output_equivalent_geometric_ofObservations factor program program.output program.geometric rfl rfl

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian.Basic (Canonical) in
open Purelib.Riemann.Periods in
/-- Exact scaling of the original output agrees with the same retained scaled source models and observations. -/
def scaleProgram_output_equivalent (factor : Canonical) (program : RefinementProgram) :
    Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor program.output).name
      (program.scale factor).output.name :=
  let scaled := program.scale factor
  scaleProgram_output_equivalent_ofObservations factor program scaled rfl program.output scaled.output
    program.geometric scaled.geometric rfl rfl rfl rfl

open Purelib.Approximation.Gaussian in
/-- Negating the original output agrees with scaling its actual retained source models by minus one.

This is signed integrand linearity. The original curve parameters and
ordered cell endpoints are retained; no geometric reversal is inferred. -/
def negativeProgram_output_equivalent (program : RefinementProgram) :
    Equivalence.NamedEquivalent (CoherentNamed.neg program.output).name (program.scale (-1)).output.name := by
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (program.geometric.neg.toApproximation) (program.scale (-1)).approximation (by
      intro index
      change -(program.model index).integralSample = ((program.scale (-1)).model index).integralSample
      rw [RefinementProgram.scale_integralSample]
      ring1)
  have names := Equivalence.approximationEquivalent_toNamed samples
  exact (Geometric.Coherent.Comparison.coherentNeg_equivalent_geometricNeg program.output program.geometric
    (output_equivalent_geometric program)).trans names

open Purelib.Approximation.Gaussian in
open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Riemann.Periods in
/-- Source-derived geometric sample bounds compare the original synchronized geometric names.

The comparison uses the existing exact-sample carriers and their original
movement scales. Its finite requests retain independent starting indices
and all later-sample guarantees. -/
def geometricNamed_equivalent_of_samples_close (left right : Geometric.GeometricApproximation)
    (scale : Fraction.Rational) (nonnegative : 0 ≤ scale)
    (samples : ∀ index, Norm.Basic.normSq (left.sample index - right.sample index) ≤
      quarterRadius scale index) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed left).name
      (PeriodMatrix.geometricNamed right).name :=
  Equivalence.NamedEquivalent.trans (geometricNamed_equivalent_geometricRefinementProgram left)
    (Equivalence.NamedEquivalent.trans
      (refinementProgram_output_equivalent_of_samples_close
        (geometricRefinementProgram left) (geometricRefinementProgram right) scale nonnegative (by
          intro index
          rw [geometricRefinementProgram_integralSample, geometricRefinementProgram_integralSample]
          exact samples index))
      (geometricNamed_equivalent_geometricRefinementProgram right).symm)

end Purelib.Integration.Program.Comparison

end

public section

namespace Purelib.Integration.Program.Comparison

open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational
open Purelib.Riemann.Periods

/-- Finite same-stage sample bounds compare both supplied original program outputs.

The observations retain their original controllers, states and coherence.
Their literal output equations are erased; the comparisons adopt those
observations and derive finite independent requests through the genuine
geometric samples, without calling either original output factory.
-/
def outputs_equivalent_of_samples_close (left right : RefinementProgram)
    (leftOutput rightOutput : CoherentNamed)
    (leftOriginal : leftOutput = left.output) (rightOriginal : rightOutput = right.output)
    (scale : Purelib.Data.Rat.Fraction.Rational) (nonnegative : 0 ≤ scale)
    (samples : ∀ stage, Norm.Basic.normSq
      ((left.model stage).integralSample - (right.model stage).integralSample) ≤
        quarterRadius scale stage) :
    Equivalence.NamedEquivalent leftOutput.name rightOutput.name :=
  (output_equivalent_geometric_ofOutput left leftOutput leftOriginal).trans
    ((geometricNamed_equivalent_of_samples_close left.geometric right.geometric scale nonnegative samples).trans
      (output_equivalent_geometric_ofOutput right rightOutput rightOriginal).symm)

/-- Negative original stage samples identify the two supplied program outputs without constructing a reversal.

Both actual programs remain inputs. Their retained geometric views prove
the operational negation from the scalar sample law; no transformed model,
program or endpoint is rebuilt to produce the comparison.
-/
def refinementProgram_output_negative_of_samples (forward reversed : RefinementProgram)
    (samples : ∀ stage, (reversed.model stage).integralSample = -(forward.model stage).integralSample) :
    Equivalence.NamedEquivalent reversed.output.name (CoherentNamed.neg forward.output).name := by
  have names : Equivalence.NamedEquivalent reversed.output.name
      (PeriodMatrix.geometricNamed forward.geometric.neg).name := by
    apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change (reversed.model stage).integralSample = -(forward.model stage).integralSample
    exact samples stage
  exact names.trans
    (Geometric.Coherent.Comparison.coherentNeg_equivalent_geometricNeg forward.output forward.geometric
      (output_equivalent_geometric forward)).symm

/-- Actual zero samples identify the supplied geometric stream with terminating coherent zero.

The original stream and every original sample remain unchanged. Finite
same-stage comparison pays its zero residual without a replacement source
program, output equality assumption or completed integral.
-/
def geometricNamed_equivalent_zero (source : GeometricApproximation) (samples : ∀ depth, source.sample depth = 0) :
    Equivalence.NamedEquivalent (CoherentNamed.ofApproximation source.toApproximation).name
      (CoherentNamed.Coherence.exact 0).name :=
  (geometricNamed_equivalent_of_samples_close source (GeometricApproximation.exact 0)
    0 (by decide) (fun depth => by
      rewrite [samples depth, GeometricApproximation.exact_sample, Basic.sub_self, Norm.Basic.normSq_zero]
      exact quarterRadius_nonneg (by decide) depth)).trans
        (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0)

end Purelib.Integration.Program.Comparison

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

set_option genInjectivity false in
/-- A completed original programme observation retains its actual head, geometric stream and comparison.

This structure stores the three already computed values with their original
programme and factory equations. It introduces no replacement programme,
output name or comparison owner.
-/
structure Observation (program : RefinementProgram) where
  /-- The same retained original programme output head. -/
  output : CoherentNamed
  /-- The retained head has its exact original programme provenance. -/
  output_original : output = program.output
  /-- The same retained original programme geometric stream. -/
  geometric : GeometricApproximation
  /-- The retained geometric stream has its exact original programme provenance. -/
  geometric_original : geometric = program.geometric
  /-- The actual completed controller rather than running its comparison factory again. -/
  comparison : NamedEquivalent output.name geometric.toApproximation.toNamed
  /-- The retained controller has the genuine original saved-observation construction equation. -/
  comparison_original : comparison = Comparison.output_equivalent_geometric_ofObservations
    program output geometric output_original geometric_original

namespace Observation

variable {program : RefinementProgram}

/-- Adopt the same three completed values and their genuine original programme/factory equations. -/
@[expose] def ofCaches (program : RefinementProgram) (output : CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = program.output) (geometricOriginal : geometric = program.geometric)
    (comparison : NamedEquivalent output.name geometric.toApproximation.toNamed)
    (comparisonOriginal : comparison = Comparison.output_equivalent_geometric_ofObservations
      program output geometric outputOriginal geometricOriginal) : Observation program :=
  ⟨output, outputOriginal, geometric, geometricOriginal, comparison, comparisonOriginal⟩

/-- Cache adoption agrees with the complete original structure for every supplied input.

The head, geometric stream and controller remain the exact supplied
values. The equation preserves their dependent programme and constructor
certificates without reducing the public adoption body in a client.
-/
theorem ofCaches_original (program : RefinementProgram) (head : CoherentNamed) (view : GeometricApproximation)
    (headOriginal : head = program.output) (viewOriginal : view = program.geometric)
    (compared : NamedEquivalent head.name view.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      program head view headOriginal viewOriginal) :
    ofCaches program head view headOriginal viewOriginal compared comparedOriginal =
      (⟨head, headOriginal, view, viewOriginal, compared, comparedOriginal⟩ : Observation program) := by
  exact Eq.trans rfl rfl

/-- Complete a missing original head, geometric stream and their controller once through cache adoption. -/
@[expose] def prepare (program : RefinementProgram) : Observation program :=
  let output := program.output
  let geometric := program.geometric
  let comparison := Comparison.output_equivalent_geometric_ofObservations program output geometric rfl rfl
  ofCaches program output geometric rfl rfl comparison rfl

/-- Cache adoption preserves the supplied output head exactly. -/
theorem ofCaches_output (program : RefinementProgram) (head : CoherentNamed) (view : GeometricApproximation)
    (headOriginal : head = program.output) (viewOriginal : view = program.geometric)
    (compared : NamedEquivalent head.name view.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      program head view headOriginal viewOriginal) :
    output (ofCaches program head view headOriginal viewOriginal compared comparedOriginal) = head := by
  exact Eq.trans rfl rfl

/-- Cache adoption preserves the supplied geometric stream exactly. -/
theorem ofCaches_geometric (program : RefinementProgram) (head : CoherentNamed) (view : GeometricApproximation)
    (headOriginal : head = program.output) (viewOriginal : view = program.geometric)
    (compared : NamedEquivalent head.name view.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      program head view headOriginal viewOriginal) :
    geometric (ofCaches program head view headOriginal viewOriginal compared comparedOriginal) = view := by
  exact Eq.trans rfl rfl

/-- Cache adoption preserves the same complete controller value. -/
theorem ofCaches_comparison (program : RefinementProgram) (head : CoherentNamed) (view : GeometricApproximation)
    (headOriginal : head = program.output) (viewOriginal : view = program.geometric)
    (compared : NamedEquivalent head.name view.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      program head view headOriginal viewOriginal) :
    HEq (comparison (ofCaches program head view headOriginal viewOriginal compared comparedOriginal)) compared :=
  HEq.rfl

/-- The whole prepared value agrees with the original ordered construction on all inputs.

Each executable value is bound once before it enters the exact structure.
This complete-value equation supports delegation without replacing
the supplied observations or merely checking equal output readbacks.
-/
theorem prepare_original (program : RefinementProgram) : prepare program =
    (let head := program.output
     let view := program.geometric
     let compared := Comparison.output_equivalent_geometric_ofObservations program head view rfl rfl
     ⟨head, rfl, view, rfl, compared, rfl⟩ : Observation program) := by
  exact Eq.trans rfl rfl

end Observation

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

end

public section

namespace Purelib.Integration.Program.Comparison

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Periods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric

/-- A genuine finite sample discrepancy compares two retained output observations at independent starts.

The same supplied output-to-geometric controllers remain operands. The
sample scale and both geometric drift scales select a finite common stage;
the actual fixed discrepancy is paid separately and is not promoted to an
output equivalence. No output, view or controller factory is replayed.
-/
def outputs_comparison_of_sample_bound (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceMeaning : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (targetMeaning : Equivalence.NamedEquivalent targetOutput.name
      (PeriodMatrix.geometricNamed targetGeometric).name)
    (scale : Rational) (nonnegative : 0 ≤ scale) (error : Rational)
    (samples : ∀ stage, Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤
      quarterRadius scale stage + error)
    (epsilon : Rational) (positive : 0 < epsilon) (physicalPaid : error ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
      (Name.Sampling.approximation targetOutput.name) leftStart rightStart epsilon := by
  let portion := epsilon / 512
  have divisorPositive : (0 : Rational) < 512 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)
  have portionPositive : 0 < portion := Field.div_pos_direct positive divisorPositive
  let samplingScale := scale + sourceGeometric.errorScale + targetGeometric.errorScale
  have sourceBound : scale ≤ samplingScale :=
    (show scale = scale + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl scale)
          sourceGeometric.errorScale_nonneg) targetGeometric.errorScale_nonneg)
  have firstBound : sourceGeometric.errorScale ≤ samplingScale :=
    (show sourceGeometric.errorScale = 0 + sourceGeometric.errorScale + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct nonnegative (Basic.le_refl sourceGeometric.errorScale))
          targetGeometric.errorScale_nonneg)
  have lastBound : targetGeometric.errorScale ≤ samplingScale :=
    (show targetGeometric.errorScale = 0 + 0 + targetGeometric.errorScale by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct nonnegative sourceGeometric.errorScale_nonneg)
          (Basic.le_refl targetGeometric.errorScale))
  let stage := Search.firstQuarterBelow samplingScale sourceStart portion
  have sampled := Search.firstQuarterBelow_accurate samplingScale (nonnegative.trans sourceBound)
    sourceStart portion portionPositive
  have sourcePaid := (quarterRadius_scale_mono sourceBound stage).trans sampled.le
  have firstPaid := (quarterRadius_scale_mono firstBound stage).trans sampled.le
  have lastPaid := (quarterRadius_scale_mono lastBound stage).trans sampled.le
  have fixed : Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤ 2 * portion :=
    (samples stage).trans ((Arithmetic.add_le_add_direct sourcePaid physicalPaid).trans_eq (by ring1))
  let before := Equivalence.Equivalent.trans sourceMeaning
    (Equivalence.Equivalent.toNamed_sampling sourceGeometric.toApproximation)
  let after := (Equivalence.Equivalent.trans targetMeaning
    (Equivalence.Equivalent.toNamed_sampling targetGeometric.toApproximation)).symm
  let left := before.compare leftStart stage portion portionPositive
  let right := after.compare stage rightStart portion portionPositive
  refine ⟨left.leftIndex, right.rightIndex, left.left_ge, right.right_ge, ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have firstClose := left.close leftOrder (Nat.le_refl _)
  have lastClose := right.close (Nat.le_refl _) rightOrder
  have firstDrift := (sourceGeometric.later_close left.right_ge).trans firstPaid
  have lastDrift := (Norm.Bounds.normSq_sub_symm _ _).trans_le
    ((targetGeometric.later_close right.left_ge).trans lastPaid)
  have middle := Norm.Bounds.normSq_sub_le_weighted_sum
    (sourceGeometric.sample left.rightIndex) (sourceGeometric.sample stage) (targetGeometric.sample stage)
    (targetGeometric.sample right.leftIndex) portion (2 * portion) portion firstDrift fixed lastDrift
  have outer := Norm.Bounds.normSq_sub_le_weighted_sum
    ((Name.Sampling.approximation sourceOutput.name).sample leftLater)
    (sourceGeometric.sample left.rightIndex) (targetGeometric.sample right.leftIndex)
    ((Name.Sampling.approximation targetOutput.name).sample rightLater)
    portion (2 * (portion + 2 * (2 * portion + portion))) portion firstClose.le middle lastClose.le
  have margin := Arithmetic.mul_lt_mul_of_pos_right_direct
    (Fraction.Cast.Order.natCast_lt_direct (m := 62) (n := 512) (by decide)) portionPositive
  exact outer.trans_lt ((show 2 * (portion + 2 * (2 * (portion + 2 * (2 * portion + portion)) + portion)) =
      62 * portion by ring1).trans_lt (margin.trans_eq (by
        calc
          _ = (epsilon / 512) * 512 := by ring1
          _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ divisorPositive.ne')))

end Purelib.Integration.Program.Comparison

end

public section

namespace Purelib.Integration.Program.Comparison

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Riemann.Periods

/-- The actual multiplication and same-stage sampling comparisons for a supplied scaled programme.

Both factors retain the original output and geometric stream. Returning
these two existing controllers lets either direction preserve its exact
composition order without rebuilding either supplied observation.
-/
private def scaleProgram_factors (factor : Canonical) (program scaled : RefinementProgram)
    (scaledOriginal : scaled = program.scale factor) (output : CoherentNamed)
    (geometric scaledGeometric : Geometric.GeometricApproximation)
    (geometricOriginal : geometric = program.geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric)
    (before : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name) :
    Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor output).name
        (PeriodMatrix.geometricNamed ((Geometric.GeometricApproximation.exact factor).mul geometric)).name ×
      Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed ((Geometric.GeometricApproximation.exact factor).mul geometric)).name
        (PeriodMatrix.geometricNamed scaledGeometric).name := by
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) output (Geometric.GeometricApproximation.exact factor) geometric
    (Geometric.Coherent.Comparison.geometricExact_equivalent_exact factor).symm before
  have samples : Equivalence.NamedEquivalent
      (PeriodMatrix.geometricNamed ((Geometric.GeometricApproximation.exact factor).mul geometric)).name
      (PeriodMatrix.geometricNamed scaledGeometric).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro stage
    change factor * geometric.sample stage = scaledGeometric.sample stage
    rewrite [geometricOriginal, scaledGeometricOriginal, RefinementProgram.geometric_sample,
      RefinementProgram.geometric_sample, scaledOriginal, RefinementProgram.scale_integralSample]
    rfl
  exact ⟨multiplication, samples⟩

/-- Scaling a retained programme compares its supplied heads using both saved geometric controllers.

The actual scaled-programme equation determines the same-stage samples.
Both original output-to-geometric controllers remain operands; no output,
geometric view, programme or completed observation is constructed again.
-/
def scaleProgram_output_equivalent_ofComparisons (factor : Canonical) (program scaled : RefinementProgram)
    (scaledOriginal : scaled = program.scale factor) (output scaledOutput : CoherentNamed)
    (geometric scaledGeometric : Geometric.GeometricApproximation)
    (geometricOriginal : geometric = program.geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric)
    (before : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name)
    (after : Equivalence.NamedEquivalent scaledOutput.name (PeriodMatrix.geometricNamed scaledGeometric).name) :
    Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor output).name scaledOutput.name :=
  let factors := scaleProgram_factors factor program scaled scaledOriginal output geometric scaledGeometric
    geometricOriginal scaledGeometricOriginal before
  factors.1.trans (factors.2.trans after.symm)

/-- A scaled programme's retained head continues through the original reverse factors in their given order.

The supplied final controller remains the innermost operand. In particular,
its requests are reached through the scaled head, inverse sample factor
and inverse multiplication factor in that exact association; reversing a
completed forward comparison would produce a different request schedule.
-/
def scaledProgram_output_equivalent_ofComparisons (factor : Canonical) (program scaled : RefinementProgram)
    (scaledOriginal : scaled = program.scale factor) (output scaledOutput : CoherentNamed)
    (geometric scaledGeometric : Geometric.GeometricApproximation)
    (geometricOriginal : geometric = program.geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric)
    (before : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name)
    (after : Equivalence.NamedEquivalent scaledOutput.name (PeriodMatrix.geometricNamed scaledGeometric).name)
    (target : CoherentNamed)
    (tail : Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor output).name target.name) :
    Equivalence.NamedEquivalent scaledOutput.name target.name :=
  let factors := scaleProgram_factors factor program scaled scaledOriginal output geometric scaledGeometric
    geometricOriginal scaledGeometricOriginal before
  after.trans (factors.2.symm.trans (factors.1.symm.trans tail))

/-- A same-programme cached-view controller is the original output-only controller after exact view transport.

The equality concerns the complete retained comparison value, including
its executable choosing and readback functions. Only the supplied view's
original programme equation is eliminated; no controller is rerun.
-/
theorem output_equivalent_geometric_ofObservations_eq_ofOutput
    (program : RefinementProgram) (output : CoherentNamed) (geometric : Geometric.GeometricApproximation)
    (outputOriginal : output = program.output) (geometricOriginal : geometric = program.geometric) :
    Eq.mp (congrArg (fun value => Equivalence.NamedEquivalent output.name
      (PeriodMatrix.geometricNamed value).name) geometricOriginal)
      (output_equivalent_geometric_ofObservations program output geometric outputOriginal geometricOriginal) =
      output_equivalent_geometric_ofOutput program output outputOriginal := by
  cases geometricOriginal
  rfl

end Purelib.Integration.Program.Comparison

end
