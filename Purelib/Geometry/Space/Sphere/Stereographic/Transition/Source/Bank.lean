module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map

/-!
# Finite retained two-chart connection source banks

Each original occurrence keeps its base, restoring window, supplied curve
differential, chart caches and three physical source meanings. The local
whole-cell seam comparison supplies the nonzero correction. Original
finite operational source assembly preserves every ordered occurrence,
including repeated positions, without a Stokes or period premise.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Bank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List

variable {Index : Type}

variable (base : Index → Canonical) (anchor stop : Index → Rational)
variable (differential : ∀ index, RationalCurve.Differential (Circle.circle (base index)))
variable (mapAdmission : ∀ index parameter,
  expressions.Admitted (point (base index) (anchor index) (parameter * stop index)))
variable (mapData : ∀ index parameter,
  RationalMap.Differential expressions (point (base index) (anchor index) (parameter * stop index))
    (mapAdmission index parameter))
variable {partials : Field.Expressions metric} {connectionExpressions : Connection.Expressions metric partials}
variable {curvature : Curvature.Expressions connectionExpressions}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
variable (admission : ∀ index parameter, metric.Admitted (mapData index parameter).image)
variable (data : ∀ index parameter,
  Field.Differential metric (mapData index parameter).image (admission index parameter))
variable (retained : ∀ index parameter, (data index parameter).expressions = partials)
variable (connections : ∀ index parameter, Connection (data index parameter))
variable (derivatives : ∀ index parameter, Connection.Differential connectionExpressions (data index parameter)
  (retained index parameter) (connections index parameter))
variable (frames : ∀ index parameter,
  Gram.Frame (data index parameter).form (densityFactor.parameterMap (data index parameter))
    (⟨1, 0⟩ : Point Rational))
variable {sourcePartials : Field.Expressions metric}
variable {sourceExpressions : Connection.Expressions metric sourcePartials}
variable {sourceCurvature : Curvature.Expressions sourceExpressions}
variable (sourceScaled : Connection.Scaled sourceCurvature densityFactor.factorization)
variable (sourceAdmission : ∀ index parameter,
  metric.Admitted (point (base index) (anchor index) (parameter * stop index)))
variable (sourceData : ∀ index parameter,
  Field.Differential metric (point (base index) (anchor index) (parameter * stop index))
    (sourceAdmission index parameter))
variable (sourceRetained : ∀ index parameter, (sourceData index parameter).expressions = sourcePartials)
variable (sourceConnections : ∀ index parameter, Connection (sourceData index parameter))
variable (sourceDerivatives : ∀ index parameter,
  Connection.Differential sourceExpressions (sourceData index parameter) (sourceRetained index parameter)
    (sourceConnections index parameter))

include differential mapAdmission mapData scaled admission data retained connections derivatives frames
include sourceScaled sourceAdmission sourceData sourceRetained sourceConnections sourceDerivatives

/-- Genuine local physical source admissions sew a finite supplied two-chart word to its same original correction bank.

Each occurrence uses the original point/tangent/Jacobian/frame caches and
the source's actual singleton stage cells. The same local connection source
comparison derives its signed correction before finite assembly. The word
and correction-bank equations adopt supplied original caches; they are
construction readbacks, not integral or output-equality premises.
-/
def output_sewn (change : Connection.Scaled.FrameChange scaled pullback)
    (indices : List Index) (unit : ∀ index, Canonical.normSq (base index) = 1)
    (original source target correction opposite : Index → RefinementProgram)
    (source_eq : ∀ index, source index = (original index).scale (⟨0, 1⟩ : Canonical))
    (target_eq : ∀ index, target index = (original index).scale (⟨0, -1⟩ : Canonical))
    (correction_eq : ∀ index, correction index = (original index).scale (⟨0, 2⟩ : Canonical))
    (opposite_eq : ∀ index, opposite index = (target index).scale (-1))
    (singletons : ∀ index stage, ∃ cell, ((original index).model stage).cells = [cell])
    (admitted : ∀ index, Circle.Logarithm.RestoredAdmission (differential index) (original index)
      (anchor index) (stop index))
    (originalWord corrections : List RefinementProgram)
    (word_eq : originalWord = RefinementProgram.Bank.word indices source opposite)
    (corrections_eq : corrections = indices.map correction) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum originalWord).name
      (RefinementProgram.outputSum corrections).name := by
  have localComparison (index : Index) : Equivalence.NamedEquivalent
      (CoherentNamed.add (source index).output (opposite index).output).name (correction index).output.name :=
    Source.sewn_output_equivalent (differential index) (mapAdmission index) (mapData index) scaled
      (admission index) (data index) (retained index) (connections index) (derivatives index) (frames index)
      sourceScaled (sourceAdmission index) (sourceData index) (sourceRetained index) (sourceConnections index)
      (sourceDerivatives index) change (unit index) (original index) (source index) (target index) (correction index)
      (opposite index) (source_eq index) (target_eq index) (correction_eq index) (opposite_eq index)
      (singletons index) (admitted index)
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

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Bank
