module
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Point.RationalMap.Composition
public import Purelib.Geometry.Surfaces.Atlas

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Indexed original chart-dependent source banks

Each occurrence keeps its own metric, rational chart and prepared unit curve,
both original determinant factors and scaled banks, and actual numeric
map/connection/frame families. Whole-cell physical admissions derive each
local signed comparison. Existing finite source assembly then reads the
supplied ordered program banks with their original multiplicities.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.List

variable {Index : Type}
variable {metrics : Index → Field} {maps : Index → RationalMap}
variable {expressions : ∀ index, RationalMap.Expressions (maps index)}
variable {curves : Index → RationalCurve}
variable (prepared : ∀ index, RationalCurve.Turning.Prepared (curves index) 0 1)
variable (mapAdmitted : ∀ index time, (expressions index).Admitted ((prepared index).chartPoint time))
variable (mapData : ∀ index time,
  RationalMap.Differential (expressions index) ((prepared index).chartPoint time) (mapAdmitted index time))
variable (pullbacks : ∀ index, Field.Pullback (metrics index) (expressions index))
variable {targetAdmitted : ∀ index time, (metrics index).Admitted (mapData index time).image}
variable {targetData : ∀ index time,
  Field.Differential (metrics index) (mapData index time).image (targetAdmitted index time)}
variable {targetPartials : ∀ index, Field.Expressions (metrics index)}
variable {targetExpressions : ∀ index, Expressions (metrics index) (targetPartials index)}
variable {targetRetained : ∀ index time, (targetData index time).expressions = targetPartials index}
variable {targetConnection : ∀ index time, Connection (targetData index time)}
variable (targetDifferential : ∀ index time,
  Differential (targetExpressions index) (targetData index time) (targetRetained index time)
    (targetConnection index time))
variable {sourceAdmitted : ∀ index time, (pullbacks index).source.Admitted ((prepared index).chartPoint time)}
variable {sourceData : ∀ index time,
  Field.Differential (pullbacks index).source ((prepared index).chartPoint time) (sourceAdmitted index time)}
variable {sourcePartials : ∀ index, Field.Expressions (pullbacks index).source}
variable {sourceExpressions : ∀ index, Expressions (pullbacks index).source (sourcePartials index)}
variable {sourceRetained : ∀ index time, (sourceData index time).expressions = sourcePartials index}
variable {sourceConnection : ∀ index time, Connection (sourceData index time)}
variable (sourceDifferential : ∀ index time,
  Differential (sourceExpressions index) (sourceData index time) (sourceRetained index time)
    (sourceConnection index time))
variable {targetCurvature : ∀ index, Curvature.Expressions (targetExpressions index)}
variable {sourceCurvature : ∀ index, Curvature.Expressions (sourceExpressions index)}
variable {parameters : Index → Rational} {targetDensity sourceDensity : Index → RationalFunction 2}
variable {targetFactors : ∀ index,
  Field.DeterminantFactor (metrics index) (parameters index) (targetDensity index)}
variable {sourceFactors : ∀ index,
  Field.DeterminantFactor (pullbacks index).source (parameters index) (sourceDensity index)}
variable (frames : ∀ index time,
  Gram.Frame (targetData index time).form ((targetFactors index).parameterMap (targetData index time))
    (⟨1, 0⟩ : Point Rational))
variable (targetScaled : ∀ index, Scaled (targetCurvature index) (targetFactors index).factorization)
variable (sourceScaled : ∀ index, Scaled (sourceCurvature index) (sourceFactors index).factorization)
variable (changes : ∀ index, FrameChange (targetScaled index) (pullbacks index))
variable (orientation : Index → Rational) (orientationSquare : ∀ index, orientation index * orientation index = 1)
variable (orientationPositive : ∀ index time, 0 < orientation index * (mapData index time).factor)
variable (curveDefined : ∀ index time, 0 ≤ time → time ≤ 1 → (curves index).denominatorAt time ≠ 0)

include targetDifferential sourceDifferential frames orientationSquare orientationPositive curveDefined

/-- Physical admissions at each retained chart occurrence sew the supplied ordered source word to its correction bank.

All geometric owners vary dependently with the occurrence index. Each local
comparison is constructed from the original chart law and genuine singleton
admissions, rather than supplied as an output-equality hypothesis. The two
bank equations adopt actual cached program lists and preserve their order
and multiplicities. Arbitrary reparameterization and region coverage remain
separate contracts.
-/
def output_sewn (indices : List Index) (source target correction opposite : Index → RefinementProgram)
    (opposite_eq : ∀ index, opposite index = (target index).scale (-1))
    (sourceAdmission : ∀ index, (source index).Admits (fun time =>
      ⟨RationalForm.value (sourceScaled index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (targetAdmission : ∀ index, (target index).Admits (fun time =>
      ⟨orientation index * RationalForm.value (targetScaled index).forms (mapData index time).image
        (Point.Vector.transform (mapData index time).jacobian ((prepared index).chartTangent time)), 0⟩))
    (correctionAdmission : ∀ index, (correction index).Admits (fun time =>
      ⟨orientation index * RationalForm.value (changes index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (originalWord corrections : List RefinementProgram)
    (word_eq : originalWord = RefinementProgram.Bank.word indices source opposite)
    (corrections_eq : corrections = indices.map correction) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum originalWord).name
      (RefinementProgram.outputSum corrections).name := by
  have localComparison (index : Index) : Equivalence.NamedEquivalent
      (CoherentNamed.add (source index).output (opposite index).output).name (correction index).output.name :=
    Source.prepared_sewn_output_equivalent (sourceFactor := sourceFactors index)
      (prepared index) (mapAdmitted index) (mapData index)
      (pullbacks index) (targetDifferential index) (sourceDifferential index) (frames index)
      (targetScaled index) (sourceScaled index) (changes index) (orientation index) (orientationSquare index)
      (orientationPositive index) (curveDefined index) (source index) (target index) (correction index)
      (opposite index) (opposite_eq index) (sourceAdmission index) (targetAdmission index) (correctionAdmission index)
  have assembled := RefinementProgram.outputSum_pairs (RefinementProgram.Bank.select source opposite)
    (fun pair => (correction pair.1.1).output) (RefinementProgram.Bank.pairs indices) (by
      intro pair member
      have shape : pair = ((pair.1.1, 0), (pair.1.1, 1)) := by
        obtain ⟨index, _, same⟩ := Map.mem_map.mp member
        cases same
        rfl
      rewrite [shape]
      exact localComparison pair.1.1)
  have correctionNames (values : List Index) :
      (RefinementProgram.Bank.pairs values).map (fun pair => (correction pair.1.1).output) =
        (values.map correction).map (fun program => program.output) := by
    induction values with
    | nil => rfl
    | cons head tail retained =>
      change (correction head).output ::
        (RefinementProgram.Bank.pairs tail).map (fun pair => (correction pair.1.1).output) =
          (correction head).output :: (tail.map correction).map (fun program => program.output)
      exact congrArg (List.cons (correction head).output) retained
  rewrite [correctionNames indices, ← RefinementProgram.outputSum_eq_sumList] at assembled
  rewrite [word_eq, corrections_eq]
  exact assembled

omit targetDifferential sourceDifferential frames orientationPositive in
/-- Genuine unit-domain frame changes derive an ordered three-source addition over both original physical curves.

Every numeric map, metric, connection and frame witness is indexed by the
actual unit-time domain proofs. The independent target curve and its
supplied differential agree with the original mapped position and tangent
there. No global rational-time domain, replacement curve or output balance
is assumed. Actual per-occurrence observations and all three whole folds
are adopted unchanged after finite polynomial FTC.
-/
def addition (targetCurves : Index → RationalCurve)
    (targetCurveDifferentials : ∀ index, (targetCurves index).Differential)
    (_sourceDefined : ∀ index time, 0 ≤ time → time ≤ 1 → (curves index).denominatorAt time ≠ 0)
    (unitMapAdmitted : ∀ index (time : Rational), 0 ≤ time → time ≤ 1 →
      (expressions index).Admitted ((prepared index).chartPoint time))
    (unitMapData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalMap.Differential (expressions index)
      ((prepared index).chartPoint time) (unitMapAdmitted index time lower upper))
    (unitTargetAdmitted : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (metrics index).Admitted (unitMapData index time lower upper).image)
    (unitTargetData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (metrics index)
      (unitMapData index time lower upper).image (unitTargetAdmitted index time lower upper))
    (unitTargetRetained : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitTargetData index time lower upper).expressions = targetPartials index)
    (unitTargetConnections : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitTargetData index time lower upper))
    (unitTargetDifferentials : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential (targetExpressions index) (unitTargetData index time lower upper)
        (unitTargetRetained index time lower upper) (unitTargetConnections index time lower upper))
    (unitSourceAdmitted : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      (pullbacks index).source.Admitted ((prepared index).chartPoint time))
    (unitSourceData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (pullbacks index).source
      ((prepared index).chartPoint time) (unitSourceAdmitted index time lower upper))
    (unitSourceRetained : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitSourceData index time lower upper).expressions = sourcePartials index)
    (unitSourceConnections : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitSourceData index time lower upper))
    (unitSourceDifferentials : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential (sourceExpressions index) (unitSourceData index time lower upper)
        (unitSourceRetained index time lower upper) (unitSourceConnections index time lower upper))
    (unitFrames : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Gram.Frame (unitTargetData index time lower upper).form
        ((targetFactors index).parameterMap (unitTargetData index time lower upper)) (⟨1, 0⟩ : Point Rational))
    (unitOrientation : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < orientation index * (unitMapData index time lower upper).factor)
    (_targetDefined : ∀ index time, 0 ≤ time → time ≤ 1 → (targetCurves index).denominatorAt time ≠ 0)
    (targetPoint : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitMapData index time lower upper).image =
      ⟨((targetCurves index).point time).re, ((targetCurves index).point time).im⟩)
    (targetTangent : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Point.Vector.transform (unitMapData index time lower upper).jacobian ((prepared index).chartTangent time) =
        ⟨((targetCurveDifferentials index).tangent time).re, ((targetCurveDifferentials index).tangent time).im⟩)
    (indices : List Index) (source target correction : Index → RefinementProgram)
    (sourceAdmission : ∀ index, (source index).Admits (fun time =>
      ⟨RationalForm.value (sourceScaled index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (targetAdmission : ∀ index, (target index).Admits (fun time =>
      ⟨orientation index * RationalForm.value (targetScaled index).forms
        ⟨((targetCurves index).point time).re, ((targetCurves index).point time).im⟩
        ⟨((targetCurveDifferentials index).tangent time).re, ((targetCurveDifferentials index).tangent time).im⟩, 0⟩))
    (correctionAdmission : ∀ index, (correction index).Admits (fun time =>
      ⟨orientation index * RationalForm.value (changes index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (sourceObservations targetObservations correctionObservations : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceObservations index = (source index).output)
    (targetOriginal : ∀ index, targetObservations index = (target index).output)
    (correctionOriginal : ∀ index, correctionObservations index = (correction index).output)
    (sourceOutput targetOutput correctionOutput : CoherentNamed)
    (sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum (indices.map source))
    (targetOutputOriginal : targetOutput = RefinementProgram.outputSum (indices.map target))
    (correctionOutputOriginal : correctionOutput = RefinementProgram.outputSum (indices.map correction)) :
    { retained : RefinementProgram.OutputSumAddition source target correction indices //
      retained.first = sourceOutput ∧ retained.second = targetOutput ∧ retained.third = correctionOutput } := by
  have localComparison (index : Index) : Equivalence.NamedEquivalent (sourceObservations index).name
      (CoherentNamed.add (targetObservations index) (correctionObservations index)).name := by
    apply (sourceAdmission index).add_output_equivalent_ofOutputs (targetAdmission index) (correctionAdmission index)
      _ (sourceObservations index) (targetObservations index) (correctionObservations index)
      (sourceOriginal index) (targetOriginal index) (correctionOriginal index)
    intro time lower upper
    have actual := forms_pullback_value (sourceFactor := sourceFactors index)
      (unitMapData index time lower upper) (pullbacks index)
      (unitTargetDifferentials index time lower upper) (unitSourceDifferentials index time lower upper)
      (unitFrames index time lower upper) (targetScaled index) (sourceScaled index) (changes index)
      (orientation index) (orientationSquare index) (unitOrientation index time lower upper)
      ((prepared index).chartTangent time)
    rewrite [targetPoint index time lower upper, targetTangent index time lower upper] at actual
    apply Purelib.Data.Gaussian.Basic.ext
    · change _ = _ + _
      rewrite [actual]
      ring1
    · change (0 : Rational) = 0 + 0
      decide
  let retained := RefinementProgram.outputSum_add_ofObservations source target correction
    sourceObservations targetObservations correctionObservations sourceOriginal targetOriginal correctionOriginal
    indices (fun index _ => localComparison index)
  exact ⟨retained.ofOutputs sourceOutput targetOutput correctionOutput
    sourceOutputOriginal targetOutputOriginal correctionOutputOriginal,
      RefinementProgram.OutputSumAddition.ofOutputs_outputs retained sourceOutput targetOutput correctionOutput
        sourceOutputOriginal targetOutputOriginal correctionOutputOriginal⟩

section

variable {targetFactorizations : ∀ index,
  Field.DeterminantFactor.Factorization (metrics index) (parameters index) (targetDensity index)}
variable {sourceFactorizations : ∀ index,
  Field.DeterminantFactor.Factorization (pullbacks index).source (parameters index) (sourceDensity index)}
variable (localTargetScaled : ∀ index, Scaled (targetCurvature index) (targetFactorizations index))
variable (localSourceScaled : ∀ index, Scaled (sourceCurvature index) (sourceFactorizations index))
variable (localChanges : ∀ index, FrameChange (localTargetScaled index) (pullbacks index))

omit targetDifferential sourceDifferential frames orientationPositive curveDefined in
/-- Actual positive unit-domain density readings derive the retained indexed frame-source addition.

Each occurrence keeps its original coefficient factorization, chart,
prepared curve and all metric/connection banks. Genuine density domains
and positivity at the source and actual image suffice without a globally
positive extension. The supplied parameter maps, frames, head observations
and all three whole folds remain the same retained objects. Physical
coverage, inverse charts and atlas cocycles are separate evidence.
-/
def addition_of_maps (_sourceDefined : ∀ index time, 0 ≤ time → time ≤ 1 → (curves index).denominatorAt time ≠ 0)
    (unitMapAdmitted : ∀ index (time : Rational), 0 ≤ time → time ≤ 1 →
      (expressions index).Admitted ((prepared index).chartPoint time))
    (unitMapData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalMap.Differential (expressions index)
      ((prepared index).chartPoint time) (unitMapAdmitted index time lower upper))
    (unitTargetAdmitted : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (metrics index).Admitted (unitMapData index time lower upper).image)
    (unitTargetData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (metrics index)
      (unitMapData index time lower upper).image (unitTargetAdmitted index time lower upper))
    (unitTargetRetained : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitTargetData index time lower upper).expressions = targetPartials index)
    (unitTargetConnections : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitTargetData index time lower upper))
    (unitTargetDifferentials : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential (targetExpressions index) (unitTargetData index time lower upper)
        (unitTargetRetained index time lower upper) (unitTargetConnections index time lower upper))
    (unitSourceAdmitted : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      (pullbacks index).source.Admitted ((prepared index).chartPoint time))
    (unitSourceData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (pullbacks index).source
      ((prepared index).chartPoint time) (unitSourceAdmitted index time lower upper))
    (unitSourceRetained : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitSourceData index time lower upper).expressions = sourcePartials index)
    (unitSourceConnections : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitSourceData index time lower upper))
    (unitSourceDifferentials : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential (sourceExpressions index) (unitSourceData index time lower upper)
        (unitSourceRetained index time lower upper) (unitSourceConnections index time lower upper))
    (unitParameterMaps : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Pair.ParameterMap Rational
        (unitTargetData index time lower upper).form.determinant (parameters index))
    (unitMapFactors : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitParameterMaps index time lower upper).factor =
        (targetDensity index).eval (Point.environment (unitMapData index time lower upper).image))
    (unitFrames : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Gram.Frame (unitTargetData index time lower upper).form
        (unitParameterMaps index time lower upper) (⟨1, 0⟩ : Point Rational))
    (unitTargetDefined : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (targetDensity index).Defined (Point.environment (unitMapData index time lower upper).image))
    (unitSourceDefined : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      (sourceDensity index).Defined (Point.environment ((prepared index).chartPoint time)))
    (unitTargetPositive : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < (targetDensity index).eval (Point.environment (unitMapData index time lower upper).image))
    (unitSourcePositive : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      0 < (sourceDensity index).eval (Point.environment ((prepared index).chartPoint time)))
    (unitOrientation : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < orientation index * (unitMapData index time lower upper).factor)
    (targetCoefficient : Index → Rational → Canonical)
    (targetCoefficientOriginal : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      targetCoefficient index time =
        ⟨orientation index * RationalForm.value (localTargetScaled index).forms
          (unitMapData index time lower upper).image
          (Point.Vector.transform (unitMapData index time lower upper).jacobian
            ((prepared index).chartTangent time)), 0⟩)
    (indices : List Index) (source target correction : Index → RefinementProgram)
    (sourceAdmission : ∀ index, (source index).Admits (fun time =>
      ⟨RationalForm.value (localSourceScaled index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (targetAdmission : ∀ index, (target index).Admits (targetCoefficient index))
    (correctionAdmission : ∀ index, (correction index).Admits (fun time =>
      ⟨orientation index * RationalForm.value (localChanges index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (sourceObservations targetObservations correctionObservations : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceObservations index = (source index).output)
    (targetOriginal : ∀ index, targetObservations index = (target index).output)
    (correctionOriginal : ∀ index, correctionObservations index = (correction index).output)
    (sourceOutput targetOutput correctionOutput : CoherentNamed)
    (sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum (indices.map source))
    (targetOutputOriginal : targetOutput = RefinementProgram.outputSum (indices.map target))
    (correctionOutputOriginal : correctionOutput = RefinementProgram.outputSum (indices.map correction)) :
    { retained : RefinementProgram.OutputSumAddition source target correction indices //
      retained.first = sourceOutput ∧ retained.second = targetOutput ∧ retained.third = correctionOutput } := by
  have localComparison (index : Index) : Equivalence.NamedEquivalent (sourceObservations index).name
      (CoherentNamed.add (targetObservations index) (correctionObservations index)).name :=
    Source.prepared_output_equivalent_of_maps (prepared index) (pullbacks index) (localTargetScaled index)
      (localSourceScaled index) (localChanges index) (orientation index) (orientationSquare index)
      (_sourceDefined index) (unitMapAdmitted index) (unitMapData index) (unitTargetAdmitted index)
      (unitTargetData index) (unitTargetRetained index) (unitTargetConnections index)
      (unitTargetDifferentials index) (unitSourceAdmitted index) (unitSourceData index) (unitSourceRetained
      index) (unitSourceConnections index) (unitSourceDifferentials index) (unitParameterMaps index)
      (unitMapFactors index) (unitFrames index) (unitTargetDefined index) (unitSourceDefined index)
      (unitTargetPositive index) (unitSourcePositive index) (unitOrientation index) (targetCoefficient
      index) (targetCoefficientOriginal index) (source index) (target index) (correction index)
      (sourceAdmission index) (targetAdmission index) (correctionAdmission index) (sourceObservations index)
      (targetObservations index) (correctionObservations index) (sourceOriginal index) (targetOriginal
      index) (correctionOriginal index)
  let retained := RefinementProgram.outputSum_add_ofObservations source target correction
    sourceObservations targetObservations correctionObservations sourceOriginal targetOriginal correctionOriginal
    indices (fun index _ => localComparison index)
  exact ⟨retained.ofOutputs sourceOutput targetOutput correctionOutput
    sourceOutputOriginal targetOutputOriginal correctionOutputOriginal,
      RefinementProgram.OutputSumAddition.ofOutputs_outputs retained sourceOutput targetOutput correctionOutput
        sourceOutputOriginal targetOutputOriginal correctionOutputOriginal⟩

omit targetDifferential sourceDifferential frames orientationPositive curveDefined in
/-- Extracting each bounded chart comparison retains the complete original finite bank at every input.

The equality preserves the original ordered callbacks, supplied heads,
all three whole folds and their actual output-adoption controller. No
replacement fold or observer is constructed by this extraction.
-/
theorem addition_of_maps_original
    (unitMapAdmitted : ∀ index (time : Rational), 0 ≤ time → time ≤ 1 →
      (expressions index).Admitted ((prepared index).chartPoint time))
    (unitMapData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalMap.Differential (expressions index)
      ((prepared index).chartPoint time) (unitMapAdmitted index time lower upper))
    (unitTargetAdmitted : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (metrics index).Admitted (unitMapData index time lower upper).image)
    (unitTargetData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (metrics index)
      (unitMapData index time lower upper).image (unitTargetAdmitted index time lower upper))
    (unitTargetRetained : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitTargetData index time lower upper).expressions = targetPartials index)
    (unitTargetConnections : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitTargetData index time lower upper))
    (unitTargetDifferentials : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential (targetExpressions index) (unitTargetData index time lower upper)
        (unitTargetRetained index time lower upper) (unitTargetConnections index time lower upper))
    (unitSourceAdmitted : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      (pullbacks index).source.Admitted ((prepared index).chartPoint time))
    (unitSourceData : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (pullbacks index).source
      ((prepared index).chartPoint time) (unitSourceAdmitted index time lower upper))
    (unitSourceRetained : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitSourceData index time lower upper).expressions = sourcePartials index)
    (unitSourceConnections : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitSourceData index time lower upper))
    (unitSourceDifferentials : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential (sourceExpressions index) (unitSourceData index time lower upper)
        (unitSourceRetained index time lower upper) (unitSourceConnections index time lower upper))
    (unitParameterMaps : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Pair.ParameterMap Rational
        (unitTargetData index time lower upper).form.determinant (parameters index))
    (unitMapFactors : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitParameterMaps index time lower upper).factor =
        (targetDensity index).eval (Point.environment (unitMapData index time lower upper).image))
    (unitFrames : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Gram.Frame (unitTargetData index time lower upper).form
        (unitParameterMaps index time lower upper) (⟨1, 0⟩ : Point Rational))
    (unitTargetDefined : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (targetDensity index).Defined (Point.environment (unitMapData index time lower upper).image))
    (unitSourceDefined : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      (sourceDensity index).Defined (Point.environment ((prepared index).chartPoint time)))
    (unitTargetPositive : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < (targetDensity index).eval (Point.environment (unitMapData index time lower upper).image))
    (unitSourcePositive : ∀ index (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      0 < (sourceDensity index).eval (Point.environment ((prepared index).chartPoint time)))
    (unitOrientation : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < orientation index * (unitMapData index time lower upper).factor)
    (targetCoefficient : Index → Rational → Canonical)
    (targetCoefficientOriginal : ∀ index (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      targetCoefficient index time =
        ⟨orientation index * RationalForm.value (localTargetScaled index).forms
          (unitMapData index time lower upper).image
          (Point.Vector.transform (unitMapData index time lower upper).jacobian
            ((prepared index).chartTangent time)), 0⟩)
    (indices : List Index) (source target correction : Index → RefinementProgram)
    (sourceAdmission : ∀ index, (source index).Admits (fun time =>
      ⟨RationalForm.value (localSourceScaled index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (targetAdmission : ∀ index, (target index).Admits (targetCoefficient index))
    (correctionAdmission : ∀ index, (correction index).Admits (fun time =>
      ⟨orientation index * RationalForm.value (localChanges index).forms
        ((prepared index).chartPoint time) ((prepared index).chartTangent time), 0⟩))
    (sourceObservations targetObservations correctionObservations : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceObservations index = (source index).output)
    (targetOriginal : ∀ index, targetObservations index = (target index).output)
    (correctionOriginal : ∀ index, correctionObservations index = (correction index).output)
    (sourceOutput targetOutput correctionOutput : CoherentNamed)
    (sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum (indices.map source))
    (targetOutputOriginal : targetOutput = RefinementProgram.outputSum (indices.map target))
    (correctionOutputOriginal : correctionOutput = RefinementProgram.outputSum (indices.map correction)) :
    @addition_of_maps Index metrics maps expressions curves prepared pullbacks targetPartials targetExpressions
      sourcePartials sourceExpressions targetCurvature sourceCurvature parameters targetDensity
      sourceDensity orientation orientationSquare targetFactorizations sourceFactorizations
      localTargetScaled localSourceScaled localChanges _sourceDefined unitMapAdmitted unitMapData
      unitTargetAdmitted unitTargetData unitTargetRetained unitTargetConnections unitTargetDifferentials
      unitSourceAdmitted unitSourceData unitSourceRetained unitSourceConnections unitSourceDifferentials
      unitParameterMaps unitMapFactors unitFrames unitTargetDefined unitSourceDefined unitTargetPositive
      unitSourcePositive unitOrientation targetCoefficient targetCoefficientOriginal indices source target
      correction sourceAdmission targetAdmission correctionAdmission sourceObservations targetObservations
      correctionObservations sourceOriginal targetOriginal correctionOriginal sourceOutput targetOutput
      correctionOutput sourceOutputOriginal targetOutputOriginal correctionOutputOriginal =
      (by
          have localComparison (index : Index) : Equivalence.NamedEquivalent (sourceObservations index).name
              (CoherentNamed.add (targetObservations index) (correctionObservations index)).name := by
            apply (sourceAdmission index).add_output_equivalent_ofOutputs (targetAdmission index) (correctionAdmission
              index)
              _ (sourceObservations index) (targetObservations index) (correctionObservations index)
              (sourceOriginal index) (targetOriginal index) (correctionOriginal index)
            intro time lower upper
            have actual := forms_pullback_value_of_maps
              (mapData := unitMapData index time lower upper) (pullback := pullbacks index)
              (targetDifferential := unitTargetDifferentials index time lower upper)
              (sourceDifferential := unitSourceDifferentials index time lower upper)
              (parameterMap := unitParameterMaps index time lower upper)
              (mapFactor := unitMapFactors index time lower upper) (frame := unitFrames index time lower upper)
              (targetScaled := localTargetScaled index) (sourceScaled := localSourceScaled index)
              (change := localChanges index)
              (targetDefined := unitTargetDefined index time lower upper)
              (sourceDefined := unitSourceDefined index time lower upper)
              (targetPositive := unitTargetPositive index time lower upper)
              (sourcePositive := unitSourcePositive index time lower upper)
              (orientation index) (orientationSquare index) (unitOrientation index time lower upper)
              ((prepared index).chartTangent time)
            rewrite [targetCoefficientOriginal index time lower upper]
            apply Purelib.Data.Gaussian.Basic.ext
            · change _ = _ + _
              rewrite [actual]
              exact Fraction.Field.left_distrib _ _ _
            · change (0 : Rational) = 0 + 0
              decide
          let retained := RefinementProgram.outputSum_add_ofObservations source target correction
            sourceObservations targetObservations correctionObservations sourceOriginal targetOriginal
              correctionOriginal
            indices (fun index _ => localComparison index)
          exact ⟨retained.ofOutputs sourceOutput targetOutput correctionOutput
            sourceOutputOriginal targetOutputOriginal correctionOutputOriginal,
              RefinementProgram.OutputSumAddition.ofOutputs_outputs retained sourceOutput targetOutput correctionOutput
                sourceOutputOriginal targetOutputOriginal correctionOutputOriginal⟩) := by
  exact congrArg
    (fun operation => (show
        { retained : RefinementProgram.OutputSumAddition source target correction indices //
              retained.first = sourceOutput ∧ retained.second = targetOutput ∧
                retained.third = correctionOutput } from by
          have localComparison (index : Index) : Equivalence.NamedEquivalent (sourceObservations index).name
              (CoherentNamed.add (targetObservations index) (correctionObservations index)).name :=
            operation (prepared index) (pullbacks index) (localTargetScaled index)
              (localSourceScaled index) (localChanges index) (orientation index) (orientationSquare index)
              (_sourceDefined index) (unitMapAdmitted index) (unitMapData index) (unitTargetAdmitted index)
              (unitTargetData index) (unitTargetRetained index) (unitTargetConnections index)
              (unitTargetDifferentials index) (unitSourceAdmitted index) (unitSourceData index) (unitSourceRetained
              index) (unitSourceConnections index) (unitSourceDifferentials index) (unitParameterMaps index)
              (unitMapFactors index) (unitFrames index) (unitTargetDefined index) (unitSourceDefined index)
              (unitTargetPositive index) (unitSourcePositive index) (unitOrientation index) (targetCoefficient
              index) (targetCoefficientOriginal index) (source index) (target index) (correction index)
              (sourceAdmission index) (targetAdmission index) (correctionAdmission index) (sourceObservations index)
              (targetObservations index) (correctionObservations index) (sourceOriginal index) (targetOriginal
              index) (correctionOriginal index)
          let retained := RefinementProgram.outputSum_add_ofObservations source target correction
            sourceObservations targetObservations correctionObservations sourceOriginal targetOriginal
              correctionOriginal
            indices (fun index _ => localComparison index)
          exact ⟨retained.ofOutputs sourceOutput targetOutput correctionOutput
            sourceOutputOriginal targetOutputOriginal correctionOutputOriginal,
              RefinementProgram.OutputSumAddition.ofOutputs_outputs retained sourceOutput targetOutput correctionOutput
                sourceOutputOriginal targetOutputOriginal correctionOutputOriginal⟩))
    Source.prepared_output_equivalent_of_maps_original

end

section AtlasCurves

universe u

open Purelib.Geometry.Surfaces
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data renaming Vector → VectorData
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

omit targetDifferential sourceDifferential frames orientationSquare orientationPositive curveDefined in
/-- Retained atlas and curve identities construct the original physical target operand of a frame-source bank.

The original chart certificate supplies actual target-domain and ambient
position evidence; retained composite exclusions recover the chart domain.
Formal cross identities supply the signed jet independently. The same
programme admits both its pulled-form and numeric-Jacobian contractions.
Every orientation keeps its separate pointwise factor; a signed programme
view, when needed, remains the caller's original retained scale cache.
-/
theorem target_of_atlas_curves
    {Ambient : Type u} {sourcePosition targetPosition : Point Rational → Ambient}
    {targetCoordinates : Ambient → Point Rational}
    {sourceDomain targetDomain : Point Rational → Prop} {targetRegion : Ambient → Prop}
    {source target : RationalCurve} {sourceStart sourceStop targetStart targetStop : Rational}
    (sourcePrepared : RationalCurve.Turning.Prepared source sourceStart sourceStop)
    (targetPrepared : RationalCurve.Turning.Prepared target targetStart targetStop)
    (chart parameter sourceMap targetMap imageMap parameterizedMap : RationalMap)
    (transition : Atlas.Transition sourcePosition targetCoordinates sourceDomain targetRegion chart)
    (targetChart : Atlas.Chart targetPosition targetCoordinates targetDomain targetRegion)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → sourceDomain (sourcePrepared.chartPoint time))
    (overlap : ∀ time, 0 ≤ time → time ≤ 1 → targetRegion (sourcePosition (sourcePrepared.chartPoint time)))
    (sourceOriginal : sourceMap = sourcePrepared.rationalMap 0)
    (targetOriginal : targetMap = targetPrepared.rationalMap 0)
    (imageSource : Composition.Source (Point.environment sourceMap))
    (parameterSource : Composition.Source (Point.environment parameter))
    (imageOriginal : ∀ component, Composition.Realization (Point.environment chart component)
      imageSource (Point.environment imageMap component))
    (parameterizedOriginal : ∀ component, Composition.Realization (Point.environment targetMap component)
      parameterSource (Point.environment parameterizedMap component))
    (sourcePartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations sourceMap sourcePartials)
    (targetPartials : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations targetMap targetPartials)
    (chartExpressions : RationalMap.Expressions chart)
    (parameterPartials : RationalMap.FirstDerivatives)
    (parameterEquations : RationalMap.FirstDerivatives.Equations parameter parameterPartials)
    (imagePartials : RationalMap.FirstDerivatives)
    (imageEquations : RationalMap.FirstDerivatives.Equations imageMap imagePartials)
    (parameterizedPartials : RationalMap.FirstDerivatives)
    (parameterizedEquations : RationalMap.FirstDerivatives.Equations parameterizedMap parameterizedPartials)
    (identities : ∀ component, (Point.environment imageMap component).Identity
      (Point.environment parameterizedMap component))
    (forms composed : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm chart forms composed)
    (mappedTime speed : Rational → Rational)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → source.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → target.denominatorAt (mappedTime time) ≠ 0)
    (imageDefined : ∀ time, 0 ≤ time → time ≤ 1 → imageMap.Defined (⟨time, 0⟩ : Point Rational))
    (parameterDefined : ∀ time, 0 ≤ time → time ≤ 1 → parameter.Defined (⟨time, 0⟩ : Point Rational))
    (parameterValue : ∀ time, 0 ≤ time → time ≤ 1 →
      (parameter.eval (⟨time, 0⟩ : Point Rational)).x = mappedTime time)
    (parameterJet : ∀ time, 0 ≤ time → time ≤ 1 → ((parameterPartials.get 0).get 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = speed time)
    (formsDefined : ∀ point, targetDomain point → ∀ component,
      (forms.get component).Defined (Point.environment point))
    (mapAdmitted : ∀ time, 0 ≤ time → time ≤ 1 → chartExpressions.Admitted (sourcePrepared.chartPoint time))
    (mapData : ∀ time lower upper, RationalMap.Differential chartExpressions
      (sourcePrepared.chartPoint time) (mapAdmitted time lower upper))
    (program : RefinementProgram)
    (admitted : program.Admits (fun time =>
      RationalForm.coefficient forms target targetPrepared.differential (mappedTime time) *
        (⟨speed time, 0⟩ : Canonical))) :
    (∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      targetDomain (targetPrepared.chartPoint (mappedTime time)) ∧
      targetPosition (targetPrepared.chartPoint (mappedTime time)) =
        sourcePosition (sourcePrepared.chartPoint time)) ∧
    program.Admits (fun time =>
      (⟨RationalForm.value (RationalMap.pullbackForm chartExpressions composed)
        (sourcePrepared.chartPoint time) (sourcePrepared.chartTangent time), 0⟩ : Canonical)) ∧
    program.Admits (fun time => (⟨RationalForm.value forms (chart.eval (sourcePrepared.chartPoint time))
      (Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (sourcePrepared.chartPoint time)) chartExpressions.jacobian)
        (sourcePrepared.chartTangent time)), 0⟩ : Canonical)) ∧
    (∀ (orientation time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalForm.coefficient forms target targetPrepared.differential (mappedTime time) *
        (⟨orientation * speed time, 0⟩ : Canonical) =
      (⟨orientation * RationalForm.value forms (mapData time lower upper).image
        (Point.Vector.transform (mapData time lower upper).jacobian (sourcePrepared.chartTangent time)), 0⟩ :
          Canonical)) := by
  have chartDefined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      chart.Defined (sourcePrepared.chartPoint time) := by
    let point : Point Rational := ⟨time, 0⟩
    have sourceMapDefined : sourceMap.Defined point := by
      rewrite [sourceOriginal]
      exact sourcePrepared.rationalMap_defined 0 point (sourceDefined time lower upper)
    have provenance := RationalMap.Composition.Realization.ofCaches chart sourceMap imageSource imageMap
      (imageOriginal 0) (imageOriginal 1)
    have actual := (provenance.defined_iff point sourceMapDefined).mp (imageDefined time lower upper)
    have reading := sourcePrepared.rationalMap_eval 0 point (sourceDefined time lower upper)
    change (sourcePrepared.rationalMap 0).eval point = sourcePrepared.chartPoint time at reading
    rewrite [sourceOriginal, reading] at actual
    exact actual
  have formDefined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    formsDefined _ (transition.target_mem targetChart _ (inside time lower upper) (overlap time lower upper))
  have geometry (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    sourcePrepared.point_tangent_of_map_identities targetPrepared chart parameter sourceMap targetMap
      imageMap parameterizedMap sourceOriginal targetOriginal imageSource parameterSource imageOriginal
      parameterizedOriginal sourcePartials sourceEquations targetPartials targetEquations chartExpressions
      parameterPartials parameterEquations imagePartials imageEquations parameterizedPartials parameterizedEquations
      identities time (mappedTime time) (speed time) (sourceDefined time lower upper)
      (targetDefined time lower upper) (chartDefined time lower upper) (parameterDefined time lower upper)
      (parameterValue time lower upper) (parameterJet time lower upper)
  have pulled := Source.admitted_of_map_identities sourcePrepared targetPrepared chart parameter sourceMap targetMap
    imageMap parameterizedMap sourceOriginal targetOriginal imageSource parameterSource imageOriginal
    parameterizedOriginal sourcePartials sourceEquations targetPartials targetEquations chartExpressions
    parameterPartials parameterEquations imagePartials imageEquations parameterizedPartials parameterizedEquations
    identities forms composed composedOriginal mappedTime speed sourceDefined targetDefined chartDefined
    parameterDefined parameterValue parameterJet formDefined program admitted
  refine ⟨?_, pulled, ?_, ?_⟩
  · intro time lower upper
    have member := transition.target_mem targetChart _ (inside time lower upper) (overlap time lower upper)
    have physical := transition.position targetChart _ (inside time lower upper) (overlap time lower upper)
    rewrite [(geometry time lower upper).1] at member physical
    exact ⟨member, physical⟩
  · apply pulled.congr
    intro time lower upper
    exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
      (RationalMap.pullbackForm_value chartExpressions composedOriginal
        (sourcePrepared.chartPoint time) (sourcePrepared.chartTangent time)
        (chartDefined time lower upper) (formDefined time lower upper))
  · intro orientation time lower upper
    have actual := (RationalMap.pullbackForm_curveCoefficient_scaled chartExpressions composedOriginal
      targetPrepared.differential (mappedTime time) (speed time)
      (sourcePrepared.chartPoint time) (sourcePrepared.chartTangent time)
      (chartDefined time lower upper) (formDefined time lower upper)
      (geometry time lower upper).1 (geometry time lower upper).2).symm
    have numeric := RationalMap.pullbackForm_value chartExpressions composedOriginal
      (sourcePrepared.chartPoint time) (sourcePrepared.chartTangent time)
      (chartDefined time lower upper) (formDefined time lower upper)
    rewrite [← (mapData time lower upper).image_eq, ← (mapData time lower upper).jacobian_eq] at numeric
    have unscaled := actual.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) numeric)
    have realProduct : (⟨speed time, 0⟩ : Canonical) * ⟨orientation, 0⟩ = ⟨orientation * speed time, 0⟩ := by
      apply Basic.ext
      · change speed time * orientation - 0 * 0 = orientation * speed time
        ring1
      · change speed time * 0 + 0 * orientation = 0
        ring1
    rewrite [← realProduct, ← Basic.mul_assoc, unscaled]
    apply Basic.ext
    · change _ * orientation - 0 * 0 = orientation * _
      ring1
    · change _ * 0 + 0 * orientation = 0
      ring1

end AtlasCurves

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

section

variable {Item : Type}
variable (source common correction : Item → RefinementProgram)
variable (sourceForms commonForms angularForms : Item → VectorData (RationalFunction 2) 2)
variable (sourceCurves commonCurves : Item → RationalCurve)
variable (sourceDifferentials : ∀ item, (sourceCurves item).Differential)
variable (commonDifferentials : ∀ item, (commonCurves item).Differential)
variable (_sourceDefined : ∀ item time, 0 ≤ time → time ≤ 1 → (sourceCurves item).denominatorAt time ≠ 0)
variable (_commonDefined : ∀ item time, 0 ≤ time → time ≤ 1 → (commonCurves item).denominatorAt time ≠ 0)
variable (sourceAdmission : ∀ item, (source item).Admits
  (RationalForm.coefficient (sourceForms item) (sourceCurves item) (sourceDifferentials item)))
variable (commonAdmission : ∀ item, (common item).Admits
  (RationalForm.coefficient (commonForms item) (commonCurves item) (commonDifferentials item)))
variable (angularAdmission : ∀ item, (correction item).Admits
  (RationalForm.coefficient (angularForms item) (sourceCurves item) (sourceDifferentials item)))
variable (localCoefficients : ∀ item time, 0 ≤ time → time ≤ 1 →
  RationalForm.coefficient (sourceForms item) (sourceCurves item) (sourceDifferentials item) time =
    RationalForm.coefficient (commonForms item) (commonCurves item) (commonDifferentials item) time +
      RationalForm.coefficient (angularForms item) (sourceCurves item) (sourceDifferentials item) time)
variable (sourceOutputs commonOutputs angularOutputs : Item → CoherentNamed)
variable (source_eq : ∀ item, sourceOutputs item = (source item).output)
variable (common_eq : ∀ item, commonOutputs item = (common item).output)
variable (angular_eq : ∀ item, angularOutputs item = (correction item).output)

/-- Assemble actual local physical source admissions into three retained finite output folds.

Every local addition is derived by finite polynomial FTC from its true
whole-cell coefficient identity and original paid singleton models. The
original chart-dependent angular source is not set to zero or identified
with a period. Repeated occurrences and supplied observations stay ordered.
-/
def finiteBank (_sourceDefined : ∀ item time, 0 ≤ time → time ≤ 1 →
    (sourceCurves item).denominatorAt time ≠ 0)
    (_commonDefined : ∀ item time, 0 ≤ time → time ≤ 1 → (commonCurves item).denominatorAt time ≠ 0)
    (inventory : List Item) : RefinementProgram.OutputSumAddition source common correction inventory :=
  RefinementProgram.outputSum_add_ofObservations source common correction sourceOutputs commonOutputs angularOutputs
    source_eq common_eq angular_eq inventory (fun item _ =>
      (sourceAdmission item).add_output_equivalent_ofOutputs (commonAdmission item) (angularAdmission item)
        (localCoefficients item) (sourceOutputs item) (commonOutputs item) (angularOutputs item)
        (source_eq item) (common_eq item) (angular_eq item))

/-- An actual common physical seam reverses its curve and genuine tangent in the same retained form bank. -/
abbrev Opposite (first last : Item) : Prop :=
  commonForms last = commonForms first ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
    (commonCurves last).point time = (commonCurves first).point (1 - time) ∧
      (commonDifferentials last).tangent time = -(commonDifferentials first).tangent (1 - time)

/-- Sew an already retained local frame-source bank along genuinely opposite physical occurrences.

The full source, common and angular folds remain the supplied objects.
Independent actual common-source admissions and physical reversal of both
position and tangent derive internal cancellation. The original incidence
permutation preserves every signed occurrence and its actual observation.
-/
def sewn_ofBank (inventory outer : List Item) (pairs : List (Item × Item))
    (retained : RefinementProgram.OutputSumAddition source common correction inventory)
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Opposite commonForms commonCurves commonDifferentials pair.1 pair.2)
    (outerOutput : CoherentNamed) (outer_eq : outerOutput = RefinementProgram.outputSum (outer.map common)) :
    Equivalence.NamedEquivalent retained.first.name (CoherentNamed.add outerOutput retained.third).name := by
  have cancelled := RefinementProgram.outputSum_sewn_zero_ofObservations common commonOutputs common_eq
    inventory outer pairs incidence (by
      intro pair member
      apply (commonAdmission pair.1).reverse_output_zero_ofOutputs (commonAdmission pair.2) _
        (commonOutputs pair.1) (commonOutputs pair.2) (common_eq pair.1) (common_eq pair.2)
      intro time lower upper
      have actual := opposite pair member
      rewrite [actual.1]
      have geometric := actual.2 time lower upper
      exact RationalForm.coefficient_reverse (commonForms pair.1) (commonDifferentials pair.1)
        (commonDifferentials pair.2) time geometric.1 geometric.2)
    retained.second outerOutput retained.second_eq outer_eq
  exact retained.equivalent.trans
    (Congruence.coherentAdd_respects retained.second outerOutput retained.third retained.third
      cancelled (Equivalence.NamedEquivalent.refl _))

/-- Sew actual common physical seams and retain the original signed angular source word.

The supplied incidence permutation accounts for every original occurrence.
Opposite physical curves and tangents derive local source cancellation from
independently admitted programs. The returned comparison is derived from
those cancellations and local finite FTC, not supplied as a balance premise.
Inverse transition and traversal signs must be accounted for separately;
there is no claim that all frame corrections cancel across chart seams.
-/
def sewn (inventory outer : List Item) (pairs : List (Item × Item))
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Opposite commonForms commonCurves commonDifferentials pair.1 pair.2)
    (outerOutput : CoherentNamed) (outer_eq : outerOutput = RefinementProgram.outputSum (outer.map common)) :
    Σ retained : RefinementProgram.OutputSumAddition source common correction inventory,
      Equivalence.NamedEquivalent retained.first.name (CoherentNamed.add outerOutput retained.third).name := by
  let retained := finiteBank source common correction sourceForms commonForms angularForms sourceCurves commonCurves
    sourceDifferentials commonDifferentials sourceAdmission commonAdmission angularAdmission localCoefficients
    sourceOutputs commonOutputs angularOutputs source_eq common_eq angular_eq _sourceDefined _commonDefined inventory
  exact ⟨retained, sewn_ofBank (source := source) (common := common) (correction := correction)
    (commonForms := commonForms) (commonCurves := commonCurves)
    (commonDifferentials := commonDifferentials) (commonAdmission := commonAdmission)
    (commonOutputs := commonOutputs) (common_eq := common_eq)
    inventory outer pairs retained incidence opposite outerOutput outer_eq⟩

end

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.List

/-- Combine one paired correction with the retained ordered tail. -/
private def pairedAngular_step (left right phase rest remaining : CoherentNamed)
    (head : Equivalence.NamedEquivalent (CoherentNamed.add left right).name phase.name)
    (tail : Equivalence.NamedEquivalent rest.name remaining.name) :
    Equivalence.NamedEquivalent (CoherentNamed.add left (CoherentNamed.add right rest)).name
      (CoherentNamed.add phase remaining).name :=
  (Arithmetic.Add.coherentAdd_assoc left right rest).symm.trans
    (Congruence.coherentAdd_respects (CoherentNamed.add left right) phase rest remaining head tail)

/-- Group retained angular sides by their independently indexed original seam occurrences. -/
private def pairedAngularIndexed {Item : Type} (heads : Item → CoherentNamed) :
    (pairs : List (Item × Item)) → (phases : Fin pairs.length → CoherentNamed) →
    (∀ index : Fin pairs.length, Equivalence.NamedEquivalent
      (CoherentNamed.add (heads (pairs.get index).1) (heads (pairs.get index).2)).name (phases index).name) →
    Sum.OutputComparison ((pairs.flatMap (fun pair => [pair.1, pair.2])).map heads) (List.ofFn phases)
  | [], _, _ => ⟨CoherentNamed.Coherence.exact 0, CoherentNamed.Coherence.exact 0,
      ⟨Equivalence.NamedEquivalent.refl _, rfl, rfl⟩⟩
  | pair :: tail, phases, meanings =>
      let retained := pairedAngularIndexed heads tail (fun index => phases index.succ)
        (fun index => meanings index.succ)
      let left := heads pair.1
      let right := heads pair.2
      let phase := phases 0
      let comparison := pairedAngular_step left right phase retained.1 retained.2.1
        (meanings 0) retained.2.2.val
      ⟨CoherentNamed.add left (CoherentNamed.add right retained.1), CoherentNamed.add phase retained.2.1,
        ⟨comparison, congrArg (fun value => CoherentNamed.add left (CoherentNamed.add right value))
          retained.2.2.property.1, by
            rw [OfFn.Basic.ofFn_succ]
            exact congrArg (CoherentNamed.add phase) retained.2.2.property.2⟩⟩

/-- Group the original seam list when each phase depends only on its two side labels. -/
private def pairedAngular {Item : Type} (heads : Item → CoherentNamed)
    (phases : Item × Item → CoherentNamed) :
    (pairs : List (Item × Item)) →
    (∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (heads pair.1) (heads pair.2)).name (phases pair).name) →
    Sum.OutputComparison ((pairs.flatMap (fun pair => [pair.1, pair.2])).map heads) (pairs.map phases)
  | [], _ => ⟨CoherentNamed.Coherence.exact 0, CoherentNamed.Coherence.exact 0,
      ⟨Equivalence.NamedEquivalent.refl _, rfl, rfl⟩⟩
  | pair :: tail, meanings =>
      let retained := pairedAngular heads phases tail (fun entry member => meanings entry (List.Mem.tail pair member))
      let left := heads pair.1
      let right := heads pair.2
      let phase := phases pair
      let comparison := pairedAngular_step left right phase retained.1 retained.2.1
        (meanings pair (List.Mem.head tail)) retained.2.2.val
      ⟨CoherentNamed.add left (CoherentNamed.add right retained.1), CoherentNamed.add phase retained.2.1,
        ⟨comparison, congrArg (fun value => CoherentNamed.add left (CoherentNamed.add right value))
          retained.2.2.property.1, congrArg (fun value => CoherentNamed.add phase value) retained.2.2.property.2⟩⟩

/-- Read the signed exterior-minus-full frame charge through the original paired observations.

Both whole sources and every original occurrence are retained. Each local
paired comparison can use its own admitted chart clocks and completed
observation controllers. Unpaired angular contributions remain present.
-/
private def angular_charge_ofComparedPairs {Item : Type}
    {chart common correction : Item → RefinementProgram}
    {inventory outer unpaired : List Item} {pairs : List (Item × Item)}
    (full : RefinementProgram.OutputSumAddition chart common correction inventory)
    (boundary : RefinementProgram.OutputSumAddition chart common correction outer)
    (incidence : List.Perm inventory ((outer ++ unpaired) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (heads : Item → CoherentNamed) (original : ∀ side, heads side = (correction side).output)
    {phaseHeads : List CoherentNamed}
    (paired : Sum.OutputComparison ((pairs.flatMap (fun pair => [pair.1, pair.2])).map heads) phaseHeads)
    (unpairedWhole phaseWhole : CoherentNamed)
    (unpairedOriginal : unpairedWhole = Sum.sumList (unpaired.map heads))
    (phaseOriginal : phaseWhole = Sum.sumList phaseHeads) :
    Equivalence.NamedEquivalent (CoherentNamed.add boundary.third (CoherentNamed.neg full.third)).name
      (CoherentNamed.neg (CoherentNamed.add unpairedWhole phaseWhole)).name := by
  let pairedWord := pairs.flatMap (fun pair => [pair.1, pair.2])
  let innerWord := unpaired ++ pairedWord
  let inner := Sum.sumList (innerWord.map heads)
  let joined := Sum.sumList ((outer ++ innerWord).map heads)
  let views := fun item => GeometricApproximation.ofNamed (heads item).name
  have headFoldOriginal (word : List Item) :
      RefinementProgram.outputSum (word.map correction) = Sum.sumList (word.map heads) := by
    rw [RefinementProgram.outputSum_eq_sumList, Map.map_map]
    exact congrArg Sum.sumList (Map.map_congr_left (fun item _ => (original item).symm))
  have adoptedFull := full.third_eq.trans (headFoldOriginal inventory)
  have adoptedOuter := boundary.third_eq.trans (headFoldOriginal outer)
  have reordered : List.Perm inventory (outer ++ innerWord) :=
    Append.append_assoc outer unpaired pairedWord ▸ incidence
  let order := Sum.reordering_ofObservations heads views (fun _ => rfl) reordered full.third joined
    (Sum.geometricList (inventory.map views)) (Sum.geometricList ((outer ++ innerWord).map views))
    adoptedFull rfl rfl rfl
  let appended := Sum.append_ofObservations heads outer innerWord boundary.third inner joined adoptedOuter rfl rfl
  let unpairedAdded := Sum.append_ofObservations heads unpaired pairedWord unpairedWhole paired.1 inner
    unpairedOriginal paired.2.2.property.1 rfl
  let adopted := paired.2.2.val.transport rfl (congrArg CoherentNamed.name
    (paired.2.2.property.2.trans phaseOriginal.symm))
  let interior := CoherentNamed.add unpairedWhole phaseWhole
  let interiorRead := unpairedAdded.trans
    (Congruence.coherentAdd_respects unpairedWhole unpairedWhole paired.1 phaseWhole
      (Equivalence.NamedEquivalent.refl _) adopted)
  let exterior := boundary.third
  let fullRead := order.trans (appended.trans
    (Congruence.coherentAdd_respects exterior exterior inner interior
      (Equivalence.NamedEquivalent.refl _) interiorRead))
  let negRead := (coherentNeg_respects full.third (CoherentNamed.add exterior interior) fullRead).trans
    (coherentNeg_add exterior interior).symm
  exact (Congruence.coherentAdd_respects exterior exterior (CoherentNamed.neg full.third)
    (CoherentNamed.add (CoherentNamed.neg exterior) (CoherentNamed.neg interior))
    (Equivalence.NamedEquivalent.refl _) negRead).trans
    ((Arithmetic.Add.coherentAdd_assoc exterior (CoherentNamed.neg exterior) (CoherentNamed.neg interior)).symm.trans
      ((Congruence.coherentAdd_respects (CoherentNamed.add exterior (CoherentNamed.neg exterior))
        (CoherentNamed.Coherence.exact 0) (CoherentNamed.neg interior) (CoherentNamed.neg interior)
        (Arithmetic.Neg.coherentAdd_neg_right exterior) (Equivalence.NamedEquivalent.refl _)).trans
          (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.neg interior))))

/-- Read the exterior-minus-full frame charge in its original bounded seam order.

The bounded position identifies each saved phase controller even when
two distinct ordered occurrences carry the same original side labels.
-/
def angular_charge_ofIndexedPairedObservations {Item : Type}
    {chart common correction : Item → RefinementProgram}
    {inventory outer unpaired : List Item} {pairs : List (Item × Item)}
    (full : RefinementProgram.OutputSumAddition chart common correction inventory)
    (boundary : RefinementProgram.OutputSumAddition chart common correction outer)
    (incidence : List.Perm inventory ((outer ++ unpaired) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (heads : Item → CoherentNamed) (original : ∀ side, heads side = (correction side).output)
    (phaseHeads : Fin pairs.length → CoherentNamed)
    (pairedReadings : ∀ index : Fin pairs.length, Equivalence.NamedEquivalent
      (CoherentNamed.add (heads (pairs.get index).1) (heads (pairs.get index).2)).name (phaseHeads index).name)
    (unpairedWhole phaseWhole : CoherentNamed)
    (unpairedOriginal : unpairedWhole = Sum.sumList (unpaired.map heads))
    (phaseOriginal : phaseWhole = Sum.sumList (List.ofFn phaseHeads)) :
    Equivalence.NamedEquivalent (CoherentNamed.add boundary.third (CoherentNamed.neg full.third)).name
      (CoherentNamed.neg (CoherentNamed.add unpairedWhole phaseWhole)).name :=
  angular_charge_ofComparedPairs full boundary incidence heads original
    (pairedAngularIndexed heads pairs phaseHeads pairedReadings) unpairedWhole phaseWhole unpairedOriginal
    phaseOriginal

/-- Read ordered paired chart phases when the phase table is indexed by side labels. -/
def angular_charge_ofPairedObservations {Item : Type}
    {chart common correction : Item → RefinementProgram}
    {inventory outer unpaired : List Item} {pairs : List (Item × Item)}
    (full : RefinementProgram.OutputSumAddition chart common correction inventory)
    (boundary : RefinementProgram.OutputSumAddition chart common correction outer)
    (incidence : List.Perm inventory ((outer ++ unpaired) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (heads : Item → CoherentNamed) (original : ∀ side, heads side = (correction side).output)
    (phaseHeads : Item × Item → CoherentNamed)
    (pairedReadings : ∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (heads pair.1) (heads pair.2)).name (phaseHeads pair).name)
    (unpairedWhole phaseWhole : CoherentNamed)
    (unpairedOriginal : unpairedWhole = Sum.sumList (unpaired.map heads))
    (phaseOriginal : phaseWhole = Sum.sumList (pairs.map phaseHeads)) :
    Equivalence.NamedEquivalent (CoherentNamed.add boundary.third (CoherentNamed.neg full.third)).name
      (CoherentNamed.neg (CoherentNamed.add unpairedWhole phaseWhole)).name :=
  angular_charge_ofComparedPairs full boundary incidence heads original
    (pairedAngular heads phaseHeads pairs pairedReadings) unpairedWhole phaseWhole unpairedOriginal phaseOriginal

/-- Read the signed exterior-minus-full frame charge from its actual paired and unpaired interior observations.

Both supplied chart-frame additions retain their original whole and exterior
angular outputs. The incidence permutation determines the interior rows.
Any unpaired angular observations remain as supplied, including those of
collapsed physical sides. Each transition comparison is derived from its
actual coefficient admission and the two retained angular side admissions.
-/
def angular_charge_ofObservations {Item : Type}
    {chart common correction : Item → RefinementProgram}
    {inventory outer unpaired : List Item} {pairs : List (Item × Item)}
    (full : RefinementProgram.OutputSumAddition chart common correction inventory)
    (boundary : RefinementProgram.OutputSumAddition chart common correction outer)
    (incidence : List.Perm inventory ((outer ++ unpaired) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (coefficients : Item → Rational → Canonical) (defined : ∀ side, (correction side).Admits (coefficients side))
    (heads : Item → CoherentNamed) (original : ∀ side, heads side = (correction side).output)
    (programs : Item × Item → RefinementProgram) (phaseCoefficients : Item × Item → Rational → Canonical)
    (phaseAdmitted : ∀ pair ∈ pairs, (programs pair).Admits (phaseCoefficients pair))
    (phaseHeads : Item × Item → CoherentNamed)
    (phaseHeadOriginal : ∀ pair, phaseHeads pair = (programs pair).output)
    (added : ∀ pair ∈ pairs, ∀ time, 0 ≤ time → time ≤ 1 →
      phaseCoefficients pair time = coefficients pair.1 time + coefficients pair.2 time)
    (unpairedWhole phaseWhole : CoherentNamed)
    (unpairedOriginal : unpairedWhole = Sum.sumList (unpaired.map heads))
    (phaseOriginal : phaseWhole = Sum.sumList (pairs.map phaseHeads)) :
    Equivalence.NamedEquivalent (CoherentNamed.add boundary.third (CoherentNamed.neg full.third)).name
      (CoherentNamed.neg (CoherentNamed.add unpairedWhole phaseWhole)).name :=
  angular_charge_ofPairedObservations full boundary incidence heads original phaseHeads
    (fun pair member =>
      ((phaseAdmitted pair member).add_output_equivalent_ofOutputs (defined pair.1) (defined pair.2)
        (added pair member) (phaseHeads pair) (heads pair.1) (heads pair.2)
        (phaseHeadOriginal pair) (original pair.1) (original pair.2)).symm)
    unpairedWhole phaseWhole unpairedOriginal phaseOriginal

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Surfaces
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

universe u

/-- A retained chart composition supplies the original physical target operand of a source bank.

The source preparation and complete target composition remain the supplied
owners. Actual source-chart membership and physical overlap derive the saved
target curve's domain and position. Its original programme admission then
admits both the pulled source form and numeric Jacobian contraction, using
the same first banks and actual metric-map Differential. Every signed
orientation, including zero, retains its own coefficient readback.
-/
theorem target_of_composition
    {Ambient : Type u} {sourcePosition targetPosition : Point Rational → Ambient}
    {targetCoordinates : Ambient → Point Rational}
    {sourceDomain targetDomain : Point Rational → Prop} {targetRegion : Ambient → Prop}
    {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
    {chart : RationalMap} (value : prepared.Composition chart)
    (transition : Atlas.Transition sourcePosition targetCoordinates sourceDomain targetRegion chart)
    (targetChart : Atlas.Chart targetPosition targetCoordinates targetDomain targetRegion)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → sourceDomain (prepared.chartPoint time))
    (overlap : ∀ time, 0 ≤ time → time ≤ 1 → targetRegion (sourcePosition (prepared.chartPoint time)))
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (chartExpressions : RationalMap.Expressions chart)
    (forms composed : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm chart forms composed)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (formsDefined : ∀ point, targetDomain point → ∀ component,
      (forms.get component).Defined (Point.environment point))
    (mapAdmitted : ∀ time, 0 ≤ time → time ≤ 1 → chartExpressions.Admitted (prepared.chartPoint time))
    (mapData : ∀ time lower upper, RationalMap.Differential chartExpressions
      (prepared.chartPoint time) (mapAdmitted time lower upper))
    (program : RefinementProgram)
    (admitted : program.Admits (fun time =>
      RationalForm.coefficient forms value.target.curve value.differential time)) :
    (∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      targetDomain (⟨(value.target.curve.point time).re, (value.target.curve.point time).im⟩ : Point Rational) ∧
      targetPosition (⟨(value.target.curve.point time).re, (value.target.curve.point time).im⟩ : Point Rational) =
        sourcePosition (prepared.chartPoint time)) ∧
    program.Admits (fun time =>
      (⟨RationalForm.value (RationalMap.pullbackForm chartExpressions composed)
        (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical)) ∧
    program.Admits (fun time => (⟨RationalForm.value forms (chart.eval (prepared.chartPoint time))
      (Point.Vector.transform
        (Matrix.RationalFunctions.eval
          (Point.environment (prepared.chartPoint time)) chartExpressions.jacobian)
        (prepared.chartTangent time)), 0⟩ : Canonical)) ∧
    (∀ (orientation time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalForm.coefficient forms value.target.curve value.differential time *
        (⟨orientation, 0⟩ : Canonical) =
      (⟨orientation * RationalForm.value forms (mapData time lower upper).image
        (Point.Vector.transform (mapData time lower upper).jacobian (prepared.chartTangent time)), 0⟩ :
          Canonical)) := by
  have chartDefined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    transition.defined _ (inside time lower upper) (overlap time lower upper)
  have actualPoint (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (⟨(value.target.curve.point time).re, (value.target.curve.point time).im⟩ : Point Rational) =
        chart.eval (prepared.chartPoint time) := by
    have reading := value.target.point time
      (value.result_defined time (sourceDefined time lower upper) (chartDefined time lower upper))
    rewrite [value.result_eval time (sourceDefined time lower upper) (chartDefined time lower upper)] at reading
    exact Point.ext (congrArg Basic.re reading) (congrArg Basic.im reading)
  have formDefined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    formsDefined _ (transition.target_mem targetChart _ (inside time lower upper) (overlap time lower upper))
  have coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    RationalMap.pullbackForm_compositionCoefficient value chartExpressions
      sourceFirst sourceEquations targetFirst targetEquations forms composed composedOriginal time
      (sourceDefined time lower upper) (chartDefined time lower upper) (formDefined time lower upper)
  have pulled := admitted.congr (fun time lower upper => coefficient time lower upper)
  have numeric (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    RationalMap.pullbackForm_value chartExpressions composedOriginal
      (prepared.chartPoint time) (prepared.chartTangent time)
      (chartDefined time lower upper) (formDefined time lower upper)
  refine ⟨?_, pulled, ?_, ?_⟩
  · intro time lower upper
    rewrite [actualPoint time lower upper]
    exact ⟨transition.target_mem targetChart _ (inside time lower upper) (overlap time lower upper),
      transition.position targetChart _ (inside time lower upper) (overlap time lower upper)⟩
  · apply pulled.congr
    intro time lower upper
    exact congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical)) (numeric time lower upper)
  · intro orientation time lower upper
    have original := numeric time lower upper
    rewrite [← (mapData time lower upper).image_eq, ← (mapData time lower upper).jacobian_eq] at original
    have unscaled := (coefficient time lower upper).trans
      (congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical)) original)
    rewrite [unscaled]
    apply Basic.ext
    · change _ * orientation - 0 * 0 = orientation * _
      ring1
    · change _ * 0 + 0 * orientation = 0
      ring1

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank

end
