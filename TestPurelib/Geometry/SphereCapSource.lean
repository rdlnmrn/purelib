module
import Purelib.Approximation.Matrix.Operational.Named

import Purelib.Geometry.Space.Sphere.Stereographic.Primitive

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Logarithm
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Differential
import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Anchored
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Vector.Basic
import Purelib.Integration.Program.Gaussian.Combination

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original cap outward sources and independently retained circle programs

The boundary, preparation and source-quarter banks are retained before
comparison. The original stored arc differential is transported to its
equal canonical curve index. Nonlinear middle-window readbacks, whole-cell
coefficient error and the complete original sample comparison consume these
same caches, separately from any sphere integral or period assignment.
-/

namespace TestPurelib.Geometry.SphereCapSource

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original retained curved-sector boundary coefficient bank. -/
private def boundaries := Boundaries.ofQuadrants

/-- The original quotient derivative bank is computed once before its preparation bank. -/
private def differentials := Boundaries.Differentials.ofCurves boundaries

/-- The stored original quarter preparations adopt those same supplied derivative caches. -/
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- The retained first-arc derivative is viewed at its exact original canonical unit-circle index. -/
private def differential : RationalCurve.Differential (Circle.circle 1) :=
  (show boundaries.curve 0 1 = Circle.circle 1 from boundaries.arc_curve 0) ▸
    (preparations.get 0).differential

/-- The actual independent logarithm source starts at the original unit anchor. -/
private def sourceChart : Chart.Anchored.AnchoredChart
    (CoherentNamed.Coherence.exact ((Circle.circle 1).point 0)) := Chart.Anchor.Unit.exactOneAnchor

/-- The complete original quarter is built once and retained separately from the cap boundary models. -/
private def source := Circle.Logarithm.quarter 1 (by decide) sourceChart

/-- The actual three original program occurrences are read from that same retained source path. -/
private def programs := source.2.programs

/-- The first original cap model boundary is retained before adopting the supplied family. -/
private def initial := Cap.Integral.boundary 0

/-- The actual supplied original cap family returns its same initial cache and original later coefficient models. -/
private def family : Cap.Integral.ModelFamily :=
  fun
    | 0 => initial
    | depth + 1 => Cap.Integral.boundary (depth + 1)

/-- The original middle restoring expression is retained before coefficient comparison. -/
private def middleChange := Circle.Parameter.restore (1 / 3)

/-- The independently retained source path contains its actual three original program occurrences. -/
example : programs.length = 3 := Circle.Logarithm.quarter_programs_length 1 (by decide) sourceChart

/-- Each actual source stage keeps its original single stored cell. -/
example (program) (member : program ∈ programs) (stage : Nat) :
    ∃ cell, (program.model stage).cells = [cell] :=
  Circle.Logarithm.quarter_model_singletons 1 (by decide) sourceChart program member stage

/-- The original middle window is genuinely nonlinear at the actual unit-cell midpoint. -/
example : middleChange.eval (Cast.Path.ofCoordinate (3 / 22)) = (⟨31 / 63, 0⟩ : Canonical) := by
  rewrite [middleChange, Circle.Parameter.restore_eval _ _ (by decide)]
  apply congrArg RationalEmbedding.PolynomialEmbedding.coordinate
  rewrite [show (22 : Rational) = Fraction.Cast.fromInt 22 from
    Fraction.Cast.natCast_eq_fromInt 22,
    show (31 : Rational) = Fraction.Cast.fromInt 31 from
      Fraction.Cast.natCast_eq_fromInt 31,
    show (63 : Rational) = Fraction.Cast.fromInt 63 from
      Fraction.Cast.natCast_eq_fromInt 63]
  decide

/-- Every original middle-window point pays the true angular pullback error with its same actual quotient tangent. -/
example (stage : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Norm.Basic.normSq
      (Evaluation.eval (family stage).rightSource.polynomial
          (middleChange.eval (Cast.Path.ofCoordinate ((3 / 11) * parameter))) *
        (middleChange.derivativeEval (Cast.Path.ofCoordinate ((3 / 11) * parameter)) *
          (⟨3 / 11, 0⟩ : Canonical)) -
        Circle.kernel.eval (Cast.Path.ofCoordinate ((3 / 11) * parameter)) * (⟨3 / 11, 0⟩ : Canonical)) ≤
      quarterRadius 64 stage :=
  Cap.Boundary.restored_right_error_le stage (family stage) middleChange rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) lower upper

/-- The complete original outward sample is compared with the same retained real-scaled source bank at every stage. -/
example (stage : Nat) :
    Norm.Basic.normSq ((family stage).rightSource.integralSample - programs.foldr (fun program total =>
      ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) ≤
      quarterRadius (Cap.Boundary.quarterScale programs) stage :=
  Cap.Boundary.quarter_sample_error_le stage (family stage) 1 (by decide) sourceChart programs rfl differential

/-- Supplied original geometric views adopt the actual boundary and source readbacks. -/
private def output_equivalence (outer turning : GeometricApproximation)
    (outerSamples : ∀ stage, outer.sample stage = (family stage).rightSource.integralSample)
    (turningSamples : ∀ stage, turning.sample stage = programs.foldr (fun program total =>
      ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) :
    Equivalence.NamedEquivalent (geometricNamed outer).name (geometricNamed turning).name :=
  Cap.Boundary.quarter_geometric_equivalent family 1 (by decide) sourceChart programs rfl differential
    outer turning outerSamples turningSamples

namespace ConnectionSources

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The retained original quarter contains its actual middle source occurrence. -/
private theorem middleBound : 1 < programs.length := by
  change 1 < (Circle.Logarithm.quarter 1 (by decide) sourceChart).2.programs.length
  rewrite [Circle.Logarithm.quarter_programs_length]
  decide

/-- Read the same original middle Horner source once from the stored quarter bank. -/
private def original := programs[1]'middleBound

/-- The original middle occurrence retains its actual singleton cell at every stage. -/
private theorem singleton (stage : Nat) : ∃ cell, (original.model stage).cells = [cell] :=
  Circle.Logarithm.quarter_model_singletons 1 (by decide) sourceChart original
    (List.getElem_mem middleBound) stage

/-- The actual middle occurrence admits the nonlinear restoring window throughout its same whole source cell. -/
private theorem admitted : Circle.Logarithm.RestoredAdmission differential original (1 / 3) (3 / 11) := by
  have originalAdmission := Circle.Logarithm.quarter_admission 1 (by decide) sourceChart differential
  have atMiddle (values : List RefinementProgram) (bound : 1 < values.length)
      (evidence : List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.RestoredAdmission differential program window.1 window.2)
        values [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]) :
      Circle.Logarithm.RestoredAdmission differential (values[1]'bound) (1 / 3) (3 / 11) := by
    cases evidence with
    | cons _ remaining =>
      cases remaining with
      | cons middle _ => exact middle
  exact atMiddle programs middleBound originalAdmission

/-- Retain the genuine sphere metric partials used by both original chart coefficient owners. -/
private def metricPartials := Field.Expressions.ofMetric metric

/-- The original metric partial bank supplies the retained Levi–Civita expression cache once. -/
private def connectionExpressions := Connection.Expressions.ofPartials metricPartials

/-- Retain the actual curvature expressions before the scaled connection and original frame correction. -/
private def curvatureExpressions := Curvature.Expressions.ofConnection connectionExpressions

/-- Both original stereographic charts use this same coefficient bank at their distinct actual coordinate points. -/
private def scaled := Connection.Scaled.ofCurvature curvatureExpressions densityFactor.factorization

/-- The original nonlinear transition supplies its same retained frame-coordinate/partial/correction bank. -/
private def change := Connection.Scaled.FrameChange.ofPullback scaled Transition.pullback

/-- The physical source point retains the actual middle-window circle parameter. -/
private def originalPoint (parameter : Rational) := Transition.Source.point 1 (1 / 3) (parameter * (3 / 11))

/-- The original restored point retains its actual unit-circle domain. -/
private theorem unit (parameter : Rational) : radiusSquared.eval (Point.environment (originalPoint parameter)) = 1 :=
  Transition.Source.point_unit (by decide : Canonical.normSq 1 = 1) _ _

/-- The same point has the actual positive overlap denominator. -/
private theorem overlap (parameter : Rational) : Transition.Overlap (originalPoint parameter) := by
  change 0 < radiusSquared.eval (Point.environment (originalPoint parameter))
  rewrite [unit]
  decide

/-- Retain the actual original nonlinear overlap image, quotient Jacobian and inverse/partial banks. -/
private def mapData (parameter : Rational) := Transition.differential (originalPoint parameter) (overlap parameter)

/-- Retain the source metric's actual inverse and derivative banks at the same physical point. -/
private def sourceData (parameter : Rational) :=
  Field.Differential.ofPoint metricPartials (originalPoint parameter) (metric_admitted _)

/-- The same source derivative cache constructs its genuine original Levi–Civita connection once. -/
private def sourceConnection (parameter : Rational) := Connection.ofDifferential (sourceData parameter)

/-- Retain the differentiated source connection rather than rebuild it in the source comparison. -/
private def sourceDerivative (parameter : Rational) := Connection.Differential.ofConnection connectionExpressions
  (sourceData parameter) rfl (sourceConnection parameter)

/-- Retain the opposite-chart metric's actual derivative banks at the original cached image. -/
private def targetData (parameter : Rational) :=
  Field.Differential.ofPoint metricPartials (mapData parameter).image (metric_admitted _)

/-- The opposite-chart connection consumes that same target cache. -/
private def targetConnection (parameter : Rational) := Connection.ofDifferential (targetData parameter)

/-- Retain the genuine differentiated target connection at the original image. -/
private def targetDerivative (parameter : Rational) := Connection.Differential.ofConnection connectionExpressions
  (targetData parameter) rfl (targetConnection parameter)

/-- Retain the original positive coordinate frame at that same target metric cache. -/
private def frames (parameter : Rational) := densityFactor.frame (targetData parameter)

/-- Materialize the actual source-chart integrand models once from the same original Horner occurrence. -/
private def sourceProgram := original.scale (⟨0, 1⟩ : Canonical)

/-- Materialize the actual opposite-chart pullback models independently with their norm-one payment. -/
private def targetProgram := original.scale (⟨0, -1⟩ : Canonical)

/-- Materialize the actual frame-correction models with their genuine squared-factor-four payment. -/
private def correctionProgram := original.scale (⟨0, 2⟩ : Canonical)

/-- Retain the actual signed target occurrence independently of geometric path reversal. -/
private def oppositeProgram := targetProgram.scale (-1)

/-- The actual retained frame correction has a nonzero physical coefficient at the original middle-window start. -/
example : RationalForm.value change.forms (originalPoint 0)
    (Transition.Source.velocity differential (1 / 3) (3 / 11) 0) = -(12 / 11) := by
  unfold RationalForm.value
  rewrite [Transition.frame_forms_along_circle (mapData 0) (frames 0) (targetConnection 0) change (unit 0)]
  change -2 * ((Transition.Source.point 1 (1 / 3) (0 * (3 / 11))).x *
    (Transition.Source.velocity differential (1 / 3) (3 / 11) 0).y -
    (Transition.Source.point 1 (1 / 3) (0 * (3 / 11))).y *
      (Transition.Source.velocity differential (1 / 3) (3 / 11) 0).x) = _
  rewrite [Transition.Source.angular_value (by decide : Canonical.normSq 1 = 1) differential (1 / 3) (3 / 11) 0,
    Circle.Logarithm.restored_eta 1 (by decide) differential (1 / 3) (0 * (3 / 11)) (by decide), Circle.kernel_eval]
  change -2 * ((3 / 11 : Rational) * (2 / (1 + (0 * (3 / 11)) ^ 2))) = -(12 / 11)
  decide

/-- The same actual stored arc derivative is preserved at its canonical original circle index. -/
example (time : Rational) : differential.tangent time = (preparations.get 0).differential.tangent time :=
  (preparations.get 0).differential.cast_tangent (boundaries.arc_curve 0) time

/-- Genuine original source/target/frame banks admit the same three retained middle-window source programs. -/
private def comparison : Equivalence.NamedEquivalent sourceProgram.output.name
    (CoherentNamed.add targetProgram.output correctionProgram.output).name :=
  Transition.Source.seam_output_equivalent differential
    (fun parameter => Transition.admitted (originalPoint parameter) (overlap parameter)) mapData scaled
    (fun parameter => metric_admitted (mapData parameter).image) targetData (fun _ => rfl)
    targetConnection targetDerivative frames scaled (fun parameter => metric_admitted (originalPoint parameter))
    sourceData (fun _ => rfl) sourceConnection sourceDerivative change (by decide) original
    sourceProgram targetProgram correctionProgram rfl rfl rfl singleton admitted

/-- The two same-parameter signed seam occurrences give the actual admitted frame-correction output. -/
private def sewn : Equivalence.NamedEquivalent (CoherentNamed.add sourceProgram.output oppositeProgram.output).name
    correctionProgram.output.name :=
  Transition.Source.sewn_output_equivalent differential
    (fun parameter => Transition.admitted (originalPoint parameter) (overlap parameter)) mapData scaled
    (fun parameter => metric_admitted (mapData parameter).image) targetData (fun _ => rfl)
    targetConnection targetDerivative frames scaled (fun parameter => metric_admitted (originalPoint parameter))
    sourceData (fun _ => rfl) sourceConnection sourceDerivative change (by decide) original
    sourceProgram targetProgram correctionProgram oppositeProgram rfl rfl rfl rfl singleton admitted

/-- Retain both original signed seam programs at distinct original bounded occurrence positions. -/
private def signedPrograms : Purelib.Data.Vector RefinementProgram 2 :=
  .cons sourceProgram (.cons oppositeProgram .nil)

/-- The original pair's whole-cell comparison retains its same actual frame-correction output. -/
private def signedPair (pair : Fin 2 × Fin 2) (member : pair ∈ ([(0, 1)] : List (Fin 2 × Fin 2))) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add (signedPrograms.get pair.1).output (signedPrograms.get pair.2).output).name
      correctionProgram.output.name := by
  have original : pair = (0, 1) := by
    cases member with
    | head => rfl
    | tail _ absent => nomatch absent
  cases original
  exact sewn

/-- Finite original occurrence sewing retains the genuine nonzero frame-correction source.

The reversed inventory order keeps both original program owners and the
same nonlinear restoring window. Actual chart/connection/frame admissions
derive the local comparison, and the independent two-position incidence
assembles it without rebuilding any source or assigning a period.
-/
private def sewnInventory : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum (([1, 0] : List (Fin 2)).map signedPrograms.get)).name
    correctionProgram.output.name := by
  have comparison := RefinementProgram.outputSum_sewn signedPrograms.get [1, 0] [] [(0, 1)]
    (.swap 0 1 []) (fun _ => correctionProgram.output) signedPair
  exact comparison.trans
    ((Arithmetic.Add.coherentAdd_zero_left _).trans (Arithmetic.Add.coherentAdd_zero_right _))

/-- The original signed seam inventory realizes its same retained actual frame-correction program. -/
example : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum (([1, 0] : List (Fin 2)).map signedPrograms.get)).name
    correctionProgram.output.name := sewnInventory

/-- The original physical source program admits the negative sphere primitive on its true restored curve.

The retained programme, singleton cells, metric/connection data, actual
restoring window and original allowance are unchanged. The general
full-point sphere contraction law identifies the primitive coefficient;
no new source, geometric view, output controller or chart is constructed.
-/
private theorem primitive_admission : sourceProgram.Admits (fun parameter =>
    (⟨-Primitive.value (originalPoint parameter)
      (Transition.Source.velocity differential (1 / 3) (3 / 11) parameter), 0⟩ : Canonical)) := by
  have physical := Transition.Source.connection_admission differential scaled
    (fun parameter => metric_admitted (originalPoint parameter)) sourceData (fun _ => rfl)
    sourceConnection sourceDerivative (by decide) singleton admitted
  apply physical.congr
  intro parameter _ _
  exact congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical))
    (scaled_primitive_value scaled (sourceDerivative parameter)
      (Transition.Source.velocity differential (1 / 3) (3 / 11) parameter))

/-- The original signed-source assembly retains a genuinely admitted primitive on its same physical source program. -/
example : sourceProgram.Admits (fun parameter =>
    (⟨-Primitive.value (originalPoint parameter)
      (Transition.Source.velocity differential (1 / 3) (3 / 11) parameter), 0⟩ : Canonical)) :=
  primitive_admission

end ConnectionSources

end TestPurelib.Geometry.SphereCapSource
