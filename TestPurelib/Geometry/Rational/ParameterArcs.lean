module

import Purelib.RationalFunctions.Curve.Canonical.Line.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Independently admitted arcs in two original quadratic parameters

The retained factor two carries the original parameter twenty to parameter
five. Two actual affine curves, supplied derivative/preparation caches and
independent scanners remain distinct. Their true whole-cell bounds produce
the original rational source programs before their source-unit comparison.
-/

namespace TestPurelib.Geometry.Rational.ParameterArcs

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Geometry.Projective.Homography

/-- Retain the actual non-unit map from the original parameter twenty to parameter five. -/
private def change : Pair.ParameterMap Rational 20 5 := Pair.ParameterMap.ofFactor 2 (by decide) (by decide)

/-- The original physical arc starts on the included positive-real axis. -/
private def start : Canonical := ⟨1, 0⟩

/-- The original physical arc finishes on the positive-imaginary axis. -/
private def finish : Canonical := ⟨0, 1⟩

/-- Retain the original affine source curve once. -/
private def source := segment start finish

/-- Retain its actual parameter-map image curve once. -/
private def image := parameterSegment change start finish

/-- Retain the genuine original source quotient derivative once. -/
private def sourceDifferential := RationalCurve.Differential.ofCurve source

/-- Retain the genuine original image quotient derivative once. -/
private def imageDifferential := RationalCurve.Differential.ofCurve image

/-- Adopt the same retained source derivative in its original preparation. -/
private def sourcePrepared := Prepared.ofDifferential sourceDifferential 0 1

/-- Adopt the same retained image derivative in its independent original preparation. -/
private def imagePrepared := Prepared.ofDifferential imageDifferential 0 1

/-- The actual source side has genuine whole-cell norm bounds in its original parameter twenty. -/
private theorem source_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Diamond.lower 20 ≤ (sourcePrepared.position 20 time).norm ∧
      (sourcePrepared.position 20 time).norm ≤ Diamond.upper 20 := by
  exact Diamond.side_norm_bounds 20 (by decide) 0 time lower upper

/-- The exact retained parameter map derives the same whole-cell norm bounds for the actual image curve. -/
private theorem image_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Diamond.lower 20 ≤ (imagePrepared.position 5 time).norm ∧
      (imagePrepared.position 5 time).norm ≤ Diamond.upper 20 := by
  have norm := parameter_norm change start finish sourcePrepared imagePrepared time
  exact ⟨(source_bounds time lower upper).1.trans_eq norm.symm,
    norm.trans_le (source_bounds time lower upper).2⟩

/-- Construct the same original source's retained rational coefficient expression once. -/
private def sourceExpression := turningExpression start finish 20 0 1

/-- Construct the actual image's independent rational coefficient expression once. -/
private def imageExpression := turningExpression (parameterPoint change start) (parameterPoint change finish) 5 0 1

/-- The source expression's genuine bounds concern the same original whole-cell geometry. -/
private theorem sourceExpression_bounds :
    RefinementProgram.RationalBounds sourceExpression (Diamond.lower 20) (Diamond.upper 20) 1 := by
  apply turningExpression_bounds source start finish rfl sourcePrepared 20 sourceExpression rfl
    (Diamond.lower 20) (Diamond.upper 20) (Diamond.lower_pos 20 (by decide))
  intro time lower upper
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact source_bounds time lower upper

/-- The image's independent coefficient expression retains its genuine scaled numerator and same positive norm floor. -/
private theorem imageExpression_bounds :
    RefinementProgram.RationalBounds imageExpression (Diamond.lower 20) (Diamond.upper 20) 4 := by
  apply turningExpression_bounds image (parameterPoint change start) (parameterPoint change finish) rfl
    imagePrepared 5 imageExpression rfl (Diamond.lower 20) (Diamond.upper 20)
      (Diamond.lower_pos 20 (by decide))
  intro time lower upper
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact image_bounds time lower upper

/-- Compute the original admitted source program from its same retained coefficient table and whole-cell bounds. -/
private def sourceProgram := RefinementProgram.ofRational sourceExpression (Diamond.lower 20) (Diamond.upper 20) 1
  sourceExpression_bounds

/-- Compute the actual image's independently admitted original program once from its own coefficient table. -/
private def imageProgram := RefinementProgram.ofRational imageExpression (Diamond.lower 20) (Diamond.upper 20) 4
  imageExpression_bounds

/-- The actual original source program admits its original prepared coefficient throughout the whole unit cell. -/
private theorem sourceAdmitted : sourceProgram.Admits (sourcePrepared.turningCoefficient 20) := by
  apply (RefinementProgram.ofRational_admits sourceExpression _ _ _ sourceExpression_bounds).congr
  intro time lower upper
  apply turningExpression_coefficient source start finish rfl sourcePrepared 20 sourceExpression rfl
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact ((Diamond.lower_pos 20 (by decide)).trans_le (source_bounds time lower upper).1).ne'

/-- The independent image program admits its genuine parameter-five coefficient throughout the original unit cell. -/
private theorem imageAdmitted : imageProgram.Admits (imagePrepared.turningCoefficient 5) := by
  apply (RefinementProgram.ofRational_admits imageExpression _ _ _ imageExpression_bounds).congr
  intro time lower upper
  apply turningExpression_coefficient image (parameterPoint change start) (parameterPoint change finish) rfl
    imagePrepared 5 imageExpression rfl
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact ((Diamond.lower_pos 20 (by decide)).trans_le (image_bounds time lower upper).1).ne'

/-- Retain the actual scaled original source program once for all finite-stage and output comparisons. -/
private def scaledSource := sourceProgram.scale ⟨change.factor, 0⟩

/-- Genuine admissions derive the image/source-unit output comparison from the same three retained programs. -/
private def sourceComparison : Equivalence.NamedEquivalent imageProgram.output.name scaledSource.output.name :=
  parameter_output_equivalent change start finish sourcePrepared imagePrepared sourceProgram imageProgram scaledSource
    rfl sourceAdmitted imageAdmitted

/-- The actual retained source comparison concerns both independently constructed original program outputs. -/
example : Equivalence.NamedEquivalent imageProgram.output.name scaledSource.output.name := sourceComparison

/-- Parameter scaling keeps the actual signed width on the same original reversed interval. -/
example (time : Rational) : (imagePrepared.restrict 1 0).turningCoefficient 5 time =
    (⟨change.factor, 0⟩ : Canonical) * (sourcePrepared.restrict 1 0).turningCoefficient 20 time :=
  parameter_coefficient change start finish (sourcePrepared.restrict 1 0) (imagePrepared.restrict 1 0) time

/-- The original coincident-endpoint views also satisfy the same true coefficient law. -/
example (time : Rational) : (imagePrepared.restrict (1 / 3) (1 / 3)).turningCoefficient 5 time =
    (⟨change.factor, 0⟩ : Canonical) *
      (sourcePrepared.restrict (1 / 3) (1 / 3)).turningCoefficient 20 time :=
  parameter_coefficient change start finish
    (sourcePrepared.restrict (1 / 3) (1 / 3)) (imagePrepared.restrict (1 / 3) (1 / 3)) time

/-- The finite sample comparison pays the actual independently retained programs' original error scales. -/
example (stage : Nat) : normSq
    ((imageProgram.model stage).integralSample - (scaledSource.model stage).integralSample) ≤
      quarterRadius
        (4 * (imageProgram.errorScale + scaledSource.errorScale)) stage :=
  parameter_sample_le change start finish sourcePrepared imagePrepared sourceProgram imageProgram scaledSource rfl
    sourceAdmitted imageAdmitted stage

/-- The source preparation still contains the supplied original source derivative cache. -/
example : sourcePrepared.differential = sourceDifferential := rfl

/-- The image preparation still contains the independently supplied original image derivative cache. -/
example : imagePrepared.differential = imageDifferential := rfl

/-- Independently scan the same original source edge using its true affine geometry and derived cofactor clearance. -/
private def sourceScan := Path.Winding.Comparison.ofAffine sourcePrepared.edge (by decide : (0 : Rational) < 20)
  start finish (segment_edge_real _ _ sourcePrepared) (segment_edge_imaginary _ _ sourcePrepared)
    (segment_edge_start _ _ sourcePrepared) (segment_edge_stop _ _ sourcePrepared) (by decide)

/-- Independently scan the actual image edge from its true parameter-map coordinates and genuine clearance. -/
private def imageScan :=
  parameterComparison change (by decide : (0 : Rational) < 5) start finish imagePrepared (by decide)

/-- The two independently scanned original arcs realize the genuine non-unit parameter transport of the signed lift. -/
example : imageScan.traversal.turn = Lifted.transport change (by decide) (by decide) sourceScan.traversal.turn :=
  parameter_turn change (by decide) (by decide) (by decide) start finish
    sourcePrepared imagePrepared sourceScan imageScan (by decide)

/-- The retained original image lift preserves the independently computed signed integer winding. -/
example : imageScan.traversal.turn.winding = sourceScan.traversal.turn.winding :=
  congrArg Lifted.winding (parameter_turn change (by decide) (by decide) (by decide) start finish sourcePrepared
    imagePrepared sourceScan imageScan (by decide))

/-- The original source raw scan keeps its own endpoint phases and independently computed signed crossings. -/
example : sourcePrepared.edge.doubledWinding =
    Path.Winding.quarterPhase sourcePrepared.edge sourcePrepared.edge.stop -
      Path.Winding.quarterPhase sourcePrepared.edge sourcePrepared.edge.start + 4 * sourceScan.traversal.crossings :=
  sourceScan.raw_eq

/-- The image raw scan retains its own original endpoint phases and independently computed signed crossings. -/
example : imagePrepared.edge.doubledWinding =
    Path.Winding.quarterPhase imagePrepared.edge imagePrepared.edge.stop -
      Path.Winding.quarterPhase imagePrepared.edge imagePrepared.edge.start + 4 * imageScan.traversal.crossings :=
  imageScan.raw_eq

/-- The original factor-two arc retains its actual positive endpoint-weight matrix once. -/
private def weightedParameter := Parameter.endpointWeights 1 change.factor

/-- The retained non-unit matrix has the true fractional-linear denominator rather than an affine parameter. -/
example : weightedParameter = ⟨2, 0, 1, 1⟩ := rfl

/-- Both actual source endpoints remain fixed by the retained non-unit homography. -/
example : Parameter.value weightedParameter 0 = 0 ∧ Parameter.value weightedParameter 1 = 1 :=
  Parameter.endpointWeights_endpoints 1 change.factor (by decide) (by decide)

/-- The actual retained original parameter has its independently computed interior image. -/
example : Parameter.value weightedParameter (1 / 3) = 1 / 2 := by decide

/-- Its true quotient derivative is computed at the same actual interior parameter. -/
example : Parameter.derivative weightedParameter (1 / 3) = 9 / 8 := by decide

/-- The retained non-unit parameter has a genuine whole-cell denominator floor derived from both endpoint weights. -/
private theorem weighted_floor (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    1 ≤ Parameter.denominator weightedParameter time := by
  exact Parameter.endpointWeights_floor 1 change.factor time inside

/-- The same original matrix is positive and maps the entire closed cell into its actual unit source interval. -/
example (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < Parameter.denominator weightedParameter time ∧
      0 ≤ Parameter.value weightedParameter time ∧ Parameter.value weightedParameter time ≤ 1 :=
  ⟨Parameter.endpointWeights_positive 1 change.factor time (by decide) (by decide) inside,
    Parameter.endpointWeights_inside 1 change.factor time (by decide) (by decide) inside⟩

/-- Actual whole-cell denominator evidence bounds the true derivative of the same retained non-unit matrix. -/
example (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Parameter.derivative weightedParameter time ^ 2 ≤ 4 := by
  exact Parameter.derivative_square_le weightedParameter time 1 (by decide) (weighted_floor time inside)

/-- The original reverse-weight matrix recovers every same retained closed-cell parameter. -/
example (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Parameter.value (Parameter.endpointWeights change.factor 1) (Parameter.value weightedParameter time) = time :=
  Parameter.endpointWeights_inverse 1 change.factor time (by decide) (by decide) inside

/-- The original prepared arcs have genuine positive-scale radial correspondence at every actual parameter. -/
private theorem weighted_position (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    imagePrepared.position 5 time = Pair.scale (Parameter.denominator weightedParameter time)
      (sourcePrepared.position 5 (Parameter.value weightedParameter time)) := by
  have defined := (Parameter.endpointWeights_positive 1 change.factor time (by decide) (by decide) inside).ne'
  have first := Parameter.endpointWeights_scaled_complement 1 change.factor time defined
  have last := Parameter.endpointWeights_scaled_value 1 change.factor time defined
  refine (parameter_position change start finish sourcePrepared imagePrepared time).trans ?_
  dsimp only [Prepared.position, source]
  rewrite [segment_point, segment_point]
  apply Pair.ext
  · change 1 + time * (0 - 1) = Parameter.denominator weightedParameter time *
      (1 + Parameter.value weightedParameter time * (0 - 1))
    calc
      _ = (1 : Rational) * (1 - time) := by ring1
      _ = (1 - Parameter.value weightedParameter time) * Parameter.denominator weightedParameter time := first.symm
      _ = _ := by ring1
  · change change.factor * (0 + time * (1 - 0)) = Parameter.denominator weightedParameter time *
      (0 + Parameter.value weightedParameter time * (1 - 0))
    calc
      _ = change.factor * time := by ring1
      _ = Parameter.value weightedParameter time * Parameter.denominator weightedParameter time := last.symm
      _ = _ := by ring1

/-- Retain the actual canonical parameter-five coefficient table on the same original source segment. -/
private def canonicalExpression := turningExpression start finish 5 0 1

/-- The same original source preparation has genuine whole-cell bounds in parameter five. -/
private theorem canonical_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Diamond.lower 5 ≤ (sourcePrepared.position 5 time).norm ∧
      (sourcePrepared.position 5 time).norm ≤ Diamond.upper 5 :=
  Diamond.side_norm_bounds 5 (by decide) 0 time lower upper

/-- The retained canonical coefficient has true original numerator and denominator bounds. -/
private theorem canonicalExpression_bounds :
    RefinementProgram.RationalBounds canonicalExpression (Diamond.lower 5) (Diamond.upper 5) 1 := by
  apply turningExpression_bounds source start finish rfl sourcePrepared 5 canonicalExpression rfl
    (Diamond.lower 5) (Diamond.upper 5) (Diamond.lower_pos 5 (by decide))
  intro time lower upper
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact canonical_bounds time lower upper

/-- Retain the genuinely admitted canonical program independently of the original image program. -/
private def canonicalProgram := RefinementProgram.ofRational canonicalExpression
  (Diamond.lower 5) (Diamond.upper 5) 1 canonicalExpression_bounds

/-- Actual whole-cell bounds admit this same retained canonical program and preparation. -/
private theorem canonicalAdmitted : canonicalProgram.Admits (sourcePrepared.turningCoefficient 5) := by
  apply (RefinementProgram.ofRational_admits canonicalExpression _ _ _ canonicalExpression_bounds).congr
  intro time lower upper
  apply turningExpression_coefficient source start finish rfl sourcePrepared 5 canonicalExpression rfl
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact ((Diamond.lower_pos 5 (by decide)).trans_le (canonical_bounds time lower upper).1).ne'

/-- The same original canonical curve is nonzero throughout its actual positive-parameter unit cell. -/
private theorem canonical_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    sourcePrepared.position 5 time ≠ 0 := by
  intro zero
  have actual := congrArg (fun point : Pair Rational 5 => point.norm) zero
  have zeroNorm : (0 : Pair Rational 5).norm = 0 := by decide
  exact ((Diamond.lower_pos 5 (by decide)).trans_le (canonical_bounds time lower upper).1).ne'
    (actual.trans zeroNorm)

/-- Retain the actual canonical program output once for the weighted-source adopter. -/
private def canonicalOutput := canonicalProgram.output

/-- Retain the existing original image program's output once for the same weighted-source adopter. -/
private def weightedOutput := imageProgram.output

/-- Genuine independent admissions derive this non-unit radial source comparison from the actual weighted parameter.

Both original programs and these retained output heads remain operands.
The original source preparation is read in parameter five, while the same
existing image preparation and program retain their original quotient and
clearance caches. No source, winding or period comparison is assumed.
-/
private def weightedSourceComparison :
    Equivalence.NamedEquivalent canonicalOutput.name weightedOutput.name :=
  weighted_output_equivalent start finish 1 change.factor sourcePrepared imagePrepared weightedParameter rfl
    (by decide) (by decide) (by decide) 1 4 4 (by decide) (by decide) (by decide)
    canonicalProgram imageProgram canonicalAdmitted imageAdmitted canonical_nonzero
    canonicalOutput weightedOutput rfl rfl

/-- The actual positive non-unit radial map compares both retained original source output heads. -/
example : Equivalence.NamedEquivalent canonicalOutput.name weightedOutput.name := weightedSourceComparison

/-- The same actual program models satisfy the derived all-stage finite weighted-source discrepancy bound. -/
example (stage : Nat) : normSq
    ((canonicalProgram.model stage).integralSample - (imageProgram.model stage).integralSample) ≤
      quarterRadius
        (4 * (4 * canonicalProgram.errorScale + imageProgram.errorScale)) stage :=
  weighted_sample_le start finish 1 change.factor sourcePrepared imagePrepared weightedParameter rfl
    (by decide) (by decide) (by decide) 1 4 4 (by decide) (by decide) (by decide)
    canonicalProgram imageProgram canonicalAdmitted imageAdmitted canonical_nonzero stage

end TestPurelib.Geometry.Rational.ParameterArcs
