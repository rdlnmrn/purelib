module

import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Source
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Tactic.Ring

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original sources for the actual quotient frame expression

Whole-cell residuals of the original ordered circle programs admit the
retained quotient expression under the same restoring maps. Its genuine
derivative and the same original frame caches identify that coefficient.
Independent source models are compared by their actual finite samples.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program

variable {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}
variable {change : FrameChange scaled pullback} {index : Quadrant}

/-- Multiply real scalar `stop` with `(⟨v, 0⟩ * ⟨w, 0⟩)` in `Canonical`. -/
private theorem mul_real_real (stop v w : Rational) :
    (⟨stop, 0⟩ : Canonical) * (⟨v, 0⟩ * ⟨w, 0⟩) = ⟨stop * (v * w), 0⟩ := by
  apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- Multiply `(⟨0, 2⟩ : Canonical)` with `⟨0, stop * t⟩`. -/
private theorem mul_twoI_imag (stop t : Rational) :
    (⟨stop * (-2 * t), 0⟩ : Canonical) = (⟨0, 2⟩ : Canonical) * ⟨0, stop * t⟩ := by
  apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- Nested scaling `(-2) * (⟨0, -1⟩ * x)` equals `⟨0, 2⟩ * x`. -/
private theorem scale_negTwo_negI (x : Canonical) :
    (-2 : Canonical) * ((⟨0, -1⟩ : Canonical) * x) = (⟨0, 2⟩ : Canonical) * x := by
  rewrite [show (-2 : Canonical) = ⟨-2, 0⟩ by decide]
  apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- Read the retained quotient expression through the actual supplied restoring expression and its genuine derivative.

The original scalar expression, restoring quotient and source endpoint
remain inputs. This operation builds no composition, derivative bank,
source program or scanner.
-/
@[expose] def quotientCoefficient (trace : FrameChange.Trace change (preparations.get index))
    (restoring : RationalPolynomial) (stop parameter : Rational) : Canonical :=
  (⟨stop, 0⟩ : Canonical) *
    (trace.integrand.expression.eval (restoring.eval (Cast.Path.ofCoordinate (parameter * stop))) *
      restoring.derivativeEval (Cast.Path.ofCoordinate (parameter * stop)))

section

variable (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
variable (trace : FrameChange.Trace change (preparations.get index))
variable {mapAdmitted : ∀ time, expressions.Admitted (boundaries.point index 1 time)}
variable (maps : ∀ time, RationalMap.Differential expressions (boundaries.point index 1 time) (mapAdmitted time))
variable {targetAdmitted : ∀ time, metric.Admitted (maps time).image}
variable {data : ∀ time, Field.Differential metric (maps time).image (targetAdmitted time)}
variable (frames : ∀ time,
  Gram.Frame (data time).form (densityFactor.parameterMap (data time)) (⟨1, 0⟩ : Point Rational))
variable (connections : ∀ time, Connection (data time))

include maps frames connections

/-- The actual new quotient and original polynomial frame edge have the same genuine restored turning coefficient. -/
theorem quotient_restored_turning (anchor time : Rational) :
    restoredTurning trace.output.outputPrepared.edge trace.output.edgePartials anchor time =
      restoredTurning (edges.get index).val (partials.get index).val anchor time := by
  let target := (anchor + time) / (1 - anchor * time)
  have actual := trace.turning target (boundaries.defined index 1 target) (maps target) (frames target)
  have original := frame_turning edges partials index target (maps target) (frames target)
    (connections target) change
  change change.alongCurve (preparations.get index) target = _ at original
  dsimp only [restoredTurning]
  rewrite [← actual, original]
  rfl

/-- Original whole-cell frame payments admit the exact new quotient edge with its same retained derivative bank. -/
theorem quotient_restored_admission {program : RefinementProgram} {anchor stop : Rational}
    (admitted : RestoredAdmission (edges.get index).val (partials.get index).val program anchor stop) :
    RestoredAdmission trace.output.outputPrepared.edge trace.output.edgePartials program anchor stop := by
  intro depth parameter lower upper
  have original := admitted depth parameter lower upper
  refine ⟨original.1, ?_⟩
  intro cell member
  rewrite [quotient_restored_turning edges partials index trace maps frames connections]
  exact original.2 cell member

omit connections

/-- The supplied restoring quotient and retained scalar expression read the genuine new-edge source coefficient. -/
theorem quotient_coefficient (restoring : RationalPolynomial) (anchor stop parameter : Rational)
    (restoring_eq : restoring = Circle.Parameter.restore anchor)
    (guard : 1 - anchor * (parameter * stop) ≠ 0) :
    quotientCoefficient trace restoring stop parameter =
      (⟨stop * restoredTurning trace.output.outputPrepared.edge trace.output.edgePartials anchor
          (parameter * stop), 0⟩ :
        Canonical) := by
  let target := (anchor + parameter * stop) / (1 - anchor * (parameter * stop))
  have expression := trace.expression_eval target (boundaries.defined index 1 target) (maps target) (frames target)
  have turning := trace.turning target (boundaries.defined index 1 target) (maps target) (frames target)
  dsimp only [quotientCoefficient, restoredTurning]
  rewrite [restoring_eq, Circle.Parameter.restore_eval anchor _ guard,
    Circle.Parameter.restore_derivative anchor _ guard]
  change (⟨stop, 0⟩ : Canonical) *
    (trace.integrand.expression.eval (Cast.Path.ofCoordinate target) *
      ⟨(1 + anchor ^ 2) / (1 - anchor * (parameter * stop)) ^ 2, 0⟩) = _
  rewrite [expression, turning]
  dsimp only [RationalEmbedding.PolynomialEmbedding.coordinate, target]
  exact mul_real_real stop _ _

include connections

/-- The original admitted source cells pay the actual new quotient expression on the same supplied restoring map.

Both actual quotient domains are retained: the original restoring source
point and the scalar integrand at its true image. Each original model cell
keeps its own displaced polynomial and weighted allowance.
-/
theorem quotient_source_cell {program : RefinementProgram} {anchor stop : Rational}
    (admitted : RestoredAdmission (edges.get index).val (partials.get index).val program anchor stop)
    (restoring : RationalPolynomial) (restoring_eq : restoring = Circle.Parameter.restore anchor)
    (depth : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    restoring.Defined (Cast.Path.ofCoordinate (parameter * stop)) ∧
      trace.integrand.expression.Defined (restoring.eval (Cast.Path.ofCoordinate (parameter * stop))) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Norm.Basic.normSq (cell.displacement *
          Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval cell.polynomial (Cast.Path.ofCoordinate parameter) -
            quotientCoefficient trace restoring stop parameter) ≤ cell.weightedAllowance := by
  have original := admitted depth parameter lower upper
  have guard : 1 - anchor * (parameter * stop) ≠ 0 := by
    intro zero
    apply original.1
    rewrite [Circle.Parameter.restore_denominator, zero]
    rfl
  refine ⟨restoring_eq.symm ▸ original.1, ?_, ?_⟩
  · rewrite [restoring_eq, Circle.Parameter.restore_eval anchor _ guard]
    exact trace.expression_defined _ (boundaries.defined index 1 _) (maps _) (frames _)
  · intro cell member
    rewrite [quotient_coefficient index trace maps frames restoring anchor stop parameter restoring_eq guard]
    exact (quotient_restored_admission edges partials index trace maps frames connections admitted
      depth parameter lower upper).2 cell member

/-- Original singleton witnesses and whole-cell payments give actual admission of the retained quotient expression. -/
theorem quotient_expression_admits {program : RefinementProgram} {anchor stop : Rational}
    (admitted : RestoredAdmission (edges.get index).val (partials.get index).val program anchor stop)
    (restoring : RationalPolynomial) (restoring_eq : restoring = Circle.Parameter.restore anchor)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    program.Admits (quotientCoefficient trace restoring stop) := by
  apply RefinementProgram.Admits.ofCells program _ singletons
  intro depth parameter lower upper cell member
  exact (quotient_source_cell edges partials index trace maps frames connections admitted restoring restoring_eq
    depth parameter lower upper).2.2 cell member

include edges partials

/-- The new quotient coefficient reads twice the imaginary scaling of the original restored circle coefficient. -/
theorem quotient_circle_coefficient
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    (restoring : RationalPolynomial) (anchor stop parameter : Rational)
    (restoring_eq : restoring = Circle.Parameter.restore anchor)
    (guard : 1 - anchor * (parameter * stop) ≠ 0) :
    quotientCoefficient trace restoring stop parameter =
      (⟨0, 2⟩ : Canonical) *
        ⟨0, stop * Circle.Logarithm.restoredTurning (Sector.base index) differential anchor (parameter * stop)⟩ := by
  rewrite [quotient_coefficient index trace maps frames restoring anchor stop parameter restoring_eq guard,
    quotient_restored_turning edges partials index trace maps frames connections,
    restored_turning_eq edges partials index differential differential_eq]
  exact mul_twoI_imag stop _

/-- The original directly scaled source programs admit the retained quotient expression under its original map. -/
theorem quotient_circle_admits
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    {program : RefinementProgram} {anchor stop : Rational}
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop)
    (restoring : RationalPolynomial) (restoring_eq : restoring = Circle.Parameter.restore anchor)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    (program.scale (⟨0, 2⟩ : Canonical)).Admits (quotientCoefficient trace restoring stop) := by
  apply quotient_expression_admits edges partials index trace maps frames connections
    (restored_admission edges partials index differential differential_eq admitted) restoring restoring_eq
  intro stage
  obtain ⟨cell, same⟩ := singletons stage
  refine ⟨cell.scale (⟨0, 2⟩ : Canonical), ?_⟩
  change ((program.model stage).cells.map _) = _
  rewrite [same]
  rfl

/-- Scaling the actual retained real-circle source by minus two admits the same actual new quotient expression.

The two original integrand-scaling operations keep their own source cells,
observations and weighted allowances. Their pointwise physical reading is
derived from the genuine quotient and circle differential laws.
-/
theorem quotient_nested_admits
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    {program : RefinementProgram} {anchor stop : Rational}
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop)
    (restoring : RationalPolynomial) (restoring_eq : restoring = Circle.Parameter.restore anchor)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    ((program.scale (⟨0, -1⟩ : Canonical)).scale (-2)).Admits
      (quotientCoefficient trace restoring stop) := by
  have raw : program.Admits (fun parameter => (⟨0,
      stop * Circle.Logarithm.restoredTurning (Sector.base index) differential anchor (parameter * stop)⟩ :
        Canonical)) := by
    apply RefinementProgram.Admits.ofCells program _ singletons
    intro stage parameter lower upper cell member
    exact (admitted stage parameter lower upper).2 cell member
  apply ((raw.scale (⟨0, -1⟩ : Canonical)).scale (-2)).congr
  intro parameter lower upper
  have domain := (admitted 0 parameter lower upper).1
  have guard : 1 - anchor * (parameter * stop) ≠ 0 := by
    intro zero
    apply domain
    rewrite [Circle.Parameter.restore_denominator, zero]
    rfl
  rewrite [quotient_circle_coefficient edges partials index trace maps frames connections differential
    differential_eq restoring anchor stop parameter restoring_eq guard]
  exact scale_negTwo_negI _

/-- Every same ordered circle-source occurrence admits the new quotient expression after its actual two scalings.

The supplied restoring quotient is retained at each original window. The
same singleton witnesses and source payments are read through the original
ordered relation, preserving all program occurrences and their windows.
-/
theorem quotient_nested_admissions
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    (programs : List RefinementProgram) (windows : List (Rational × Rational))
    (admitted : List.Forall₂ (fun program (window : Rational × Rational) =>
      Circle.Logarithm.RestoredAdmission differential program window.1 window.2) programs windows)
    (restorings : Rational → RationalPolynomial)
    (restoring_eq : ∀ window, window ∈ windows → restorings window.1 = Circle.Parameter.restore window.1)
    (singletons : ∀ program, program ∈ programs → ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      program.Admits (quotientCoefficient trace (restorings window.1) window.2))
      ((programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))).map
        (fun program => program.scale (-2))) windows := by
  revert restoring_eq singletons
  induction admitted with
  | nil => intro _ _; exact .nil
  | @cons program window programs windows admitted remaining induction =>
      intro restoring_eq singletons
      refine .cons (quotient_nested_admits edges partials index trace maps frames connections differential
        differential_eq admitted (restorings window.1) (restoring_eq window (.head _))
          (singletons program (.head _))) ?_
      exact induction (fun window member => restoring_eq window (.tail _ member))
        (fun program member => singletons program (.tail _ member))

end

/-- The two actual original source-scaling constructions have the same finite model sample at every stage. -/
theorem quotient_source_sample (program : RefinementProgram) (stage : Nat) :
    (((program.scale (⟨0, -1⟩ : Canonical)).scale (-2)).model stage).integralSample =
      ((program.scale (⟨0, 2⟩ : Canonical)).model stage).integralSample := by
  rewrite [RefinementProgram.scale_integralSample, RefinementProgram.scale_integralSample,
    RefinementProgram.scale_integralSample]
  exact scale_negTwo_negI _

/-- Map followed by `foldr` agrees with direct `foldr` when the element contributions are equal. -/
private theorem foldr_map_congr {α : Type} (m : α → α) (f g : α → Canonical)
    (h : ∀ x, f (m x) = g x) :
    ∀ xs : List α, (xs.map m).foldr (fun x acc => f x + acc) 0 = xs.foldr (fun x acc => g x + acc) 0
  | [] => rfl
  | x :: xs => by
      change f (m x) + (xs.map m).foldr (fun x acc => f x + acc) 0 =
        g x + xs.foldr (fun x acc => g x + acc) 0
      rw [h x, foldr_map_congr m f g h xs]

/-- The same ordered original occurrences have equal nested-scaled and directly scaled source-model sample sums. -/
private theorem quotient_source_samples (programs : List RefinementProgram) (stage : Nat) :
    (programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))).foldr
        (fun program total => ((program.scale (-2)).model stage).integralSample + total) 0 =
      programs.foldr (fun program total =>
        ((program.scale (⟨0, 2⟩ : Canonical)).model stage).integralSample + total) 0 :=
  foldr_map_congr _ _ _ (fun program => quotient_source_sample program stage) programs

/-- Actual source-model samples compare the new quotient-expression output with the retained physical-frame output.

Both outputs and their supplied original geometric views remain retained.
The new source scales the already retained real-circle bank by minus two;
the original physical bank scales the original logarithm sources by twice
the imaginary unit. Exact finite samples derive their operational equality.
-/
def quotient_source_equivalent (programs circlePrograms : List RefinementProgram)
    (circlePrograms_eq : circlePrograms = programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (quotient physical : CoherentNamed) (quotientView physicalView : GeometricApproximation)
    (quotientEquivalent : Equivalence.NamedEquivalent quotient.name (geometricNamed quotientView).name)
    (physicalEquivalent : Equivalence.NamedEquivalent physical.name (geometricNamed physicalView).name)
    (quotientSamples : ∀ stage, quotientView.sample stage = circlePrograms.foldr (fun program total =>
      ((program.scale (-2)).model stage).integralSample + total) 0)
    (physicalSamples : ∀ stage, physicalView.sample stage = programs.foldr (fun program total =>
      ((program.scale (⟨0, 2⟩ : Canonical)).model stage).integralSample + total) 0) :
    Equivalence.NamedEquivalent quotient.name physical.name := by
  have samples (stage : Nat) : quotientView.sample stage = physicalView.sample stage := by
    rewrite [quotientSamples stage, circlePrograms_eq, physicalSamples stage]
    exact quotient_source_samples programs stage
  have compared := Comparison.geometricNamed_equivalent_of_samples_close quotientView physicalView 0 (by decide) (by
    intro stage
    rewrite [samples stage, Basic.sub_self, Norm.Basic.normSq_zero,
      quarterRadius_eq_mul_pow,
      Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
    exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  exact quotientEquivalent.trans (compared.trans physicalEquivalent.symm)

/-- The actual new quotient-expression source output has the same derived minus-two operational circle period.

The original physical period is constructed from its actual source samples
before composition with the new source-model comparison. Scanner values,
exponential endpoints and proposed integral equalities are not premises.
-/
def quotient_source_period (programs circlePrograms : List RefinementProgram)
    (circlePrograms_eq : circlePrograms = programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (quotient physical circle : CoherentNamed)
    (quotientView physicalView circleView : GeometricApproximation)
    (quotientEquivalent : Equivalence.NamedEquivalent quotient.name (geometricNamed quotientView).name)
    (physicalEquivalent : Equivalence.NamedEquivalent physical.name (geometricNamed physicalView).name)
    (circleEquivalent : Equivalence.NamedEquivalent circle.name (geometricNamed circleView).name)
    (quotientSamples : ∀ stage, quotientView.sample stage = circlePrograms.foldr (fun program total =>
      ((program.scale (-2)).model stage).integralSample + total) 0)
    (physicalSamples : ∀ stage, physicalView.sample stage = programs.foldr (fun program total =>
      ((program.scale (⟨0, 2⟩ : Canonical)).model stage).integralSample + total) 0)
    (circleSamples : ∀ stage, circleView.sample stage = programs.foldr (fun program total =>
      ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) :
    Equivalence.NamedEquivalent quotient.name (intMultiple (-2) circle).name :=
  (quotient_source_equivalent programs circlePrograms circlePrograms_eq quotient physical quotientView physicalView
    quotientEquivalent physicalEquivalent quotientSamples physicalSamples).trans
      (source_period programs physical circle physicalView circleView physicalEquivalent circleEquivalent
        physicalSamples circleSamples)

namespace Traces.Comparisons

variable {traces : Traces (change := change) preparations}

/-- Retain a completed source-period controller beside the integer computed by its original quotient comparisons.

The supplied controller is the original minus-two period reading, derived
from the retained source models. The separate geometric cut law identifies
that coefficient with the actual quotient bank's computed integer. Only
this missing integer/controller pair is constructed; no source, period,
geometric view, trace or scanner is rebuilt.
-/
def sourceReading (comparisons : Comparisons traces) (source circle : CoherentNamed)
    (original : Equivalence.NamedEquivalent source.name (intMultiple (-2) circle).name) :
    (count : Int) × Equivalence.NamedEquivalent source.name (intMultiple count circle).name :=
  let count := comparisons.wholeCrossings
  have actual : count = -2 := comparisons.wholeCrossings_eq
  ⟨count, actual.symm ▸ original⟩

/-- Projection of the constructed pair keeps its same computed original comparison count. -/
private theorem sourceReading_count_proof (comparisons : Comparisons traces) (source circle : CoherentNamed)
    (original : Equivalence.NamedEquivalent source.name (intMultiple (-2) circle).name) :
    (comparisons.sourceReading source circle original).1 = comparisons.wholeCrossings := rfl

/-- The retained source reading stores the count from the same original quotient comparison bank. -/
theorem sourceReading_count (comparisons : Comparisons traces) (source circle : CoherentNamed)
    (original : Equivalence.NamedEquivalent source.name (intMultiple (-2) circle).name) :
    (comparisons.sourceReading source circle original).1 = comparisons.wholeCrossings :=
  sourceReading_count_proof comparisons source circle original

end Traces.Comparisons

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
