module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Program
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Parameter
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.Data.Fin.Cases
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Quadrant
import Purelib.Tactic.Ring

/-!
# Full source periods under original quadratic-parameter maps

Both positive-parameter source banks remain the original retained owners.
The actual diagonal matrix, its inverse, partitions and exhaustive bounded
cell pairing produce the image-loop comparison. True original source
admissions certify retained scaled image programs through the genuine
parameter-map position/tangent law; no source-period equality is a premise.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cases (quarticCycleFinFourCases)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective.Homography
open Purelib.Data.List.Bijection (ListBijection)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {source target : Rational}

/-- Actual diagonal-image vertices identify the same original parameter-map image curves. -/
private theorem image_curve (change : Pair.ParameterMap Rational source target)
    (map : Matrix2.Invertible Rational) (matrix_eq : map.matrix = ⟨1, 0, 0, change.factor⟩)
    (vertices : VectorData Canonical 4) (original : ∀ side, vertices side = imageVertices map.matrix side)
    (curves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side))) (side : Quadrant) :
    curves side = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩ := by
  have point (index : Quadrant) : vertices index =
      parameterPoint change ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩ := by
    rewrite [original index, imageVertices_at, matrix_eq]
    apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [transform, parameterPoint]
    all_goals ring1
  exact (curves_eq side).trans (congrArg₂ segment (point side) (point (Quadrant.next side)))

/-- Original curve equations transport true source admission to the same retained scaled image program. -/
private theorem image_admitted (change : Pair.ParameterMap Rational source target) (side : Quadrant)
    {curve image : RationalCurve} (curve_eq : curve = diamondSide side)
    (image_eq : image = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    {first last : Rational} (original : Prepared curve first last) (prepared : Prepared image first last)
    (program scaled : RefinementProgram) (scaled_eq : scaled = program.scale ⟨change.factor, 0⟩)
    (admitted : program.Admits (original.turningCoefficient source)) :
    scaled.Admits (prepared.turningCoefficient target) := by
  cases curve_eq
  cases image_eq
  exact Line.parameter_admitted change _ _ original prepared program scaled scaled_eq admitted

/-- The original source bank derives genuine whole-arc image admissions for its same retained scaled programs. -/
theorem parameter_whole_admitted (change : Pair.ParameterMap Rational source target) (unitSource : Source source)
    (curves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (preparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (programs : VectorData RefinementProgram 4)
    (programs_eq : ∀ side, programs side = (unitSource.programs side).scale ⟨change.factor, 0⟩) (side : Quadrant) :
    (programs side).Admits ((preparations.get side).turningCoefficient target) :=
  image_admitted change side (unitSource.curves_eq side) (curves_eq side)
    (unitSource.preparations.get side) (preparations.get side) (unitSource.programs side) (programs side)
    (programs_eq side) (unitSource.admitted side)

/-- Genuine original subcell admissions derive image admissions on those same retained bounded occurrences. -/
theorem parameter_cells_admitted (change : Pair.ParameterMap Rational source target) (unitSource : Source source)
    (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) (curves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (originals : PreparationBank vertices actual unitSource.curves) (images : PreparationBank vertices actual curves)
    (programs scaled : ProgramBank vertices actual)
    (scaled_eq : ∀ occurrence : Occurrence vertices actual, (scaled.get occurrence.1) occurrence.2 =
      ((programs.get occurrence.1) occurrence.2).scale ⟨change.factor, 0⟩)
    (admitted : ∀ occurrence : Occurrence vertices actual, ((programs.get occurrence.1) occurrence.2).Admits
      (((originals.get occurrence.1).get occurrence.2).turningCoefficient source))
    (occurrence : Occurrence vertices actual) : ((scaled.get occurrence.1) occurrence.2).Admits
      (((images.get occurrence.1).get occurrence.2).turningCoefficient target) :=
  image_admitted change occurrence.1 (unitSource.curves_eq occurrence.1) (curves_eq occurrence.1)
    ((originals.get occurrence.1).get occurrence.2) ((images.get occurrence.1).get occurrence.2)
    ((programs.get occurrence.1) occurrence.2) ((scaled.get occurrence.1) occurrence.2)
    (scaled_eq occurrence) (admitted occurrence)

/-- The actual diagonal image reassembles the retained source bank in its genuine target-parameter period units.

The matrix, original partitions, homographies, inverse pairing, source
admissions and all fold caches are supplied original data. Parameter
transport derives the image admissions; the actual matrix-loop construction
derives the period comparison from both exhaustive reassemblies. Both
original positive-parameter Source banks remain indices and retained inputs.
-/
def parameter_period_compare (change : Pair.ParameterMap Rational source target)
    (unitSource : Source source) (targetSource : Source target) (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (matrix_eq : map.matrix = ⟨1, 0, 0, change.factor⟩)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (bijection : ListBijection (occurrences vertices sources) (occurrences preimages targets))
    (bijection_eq : bijection = pairingOfTables map inverse inverse_eq positive vertices preimages original
      inverseOriginal sources targets selected maps backSelected backMaps
      selected_eq maps_eq backSelected_eq backMaps_eq)
    (curves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (wholePreparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (unitPreparations : PreparationBank vertices sources unitSource.curves)
    (imagePreparations : PreparationBank vertices sources curves)
    (projectedPreparations : ProjectedPreparationBank vertices sources curves maps)
    (canonicalPreparations : PreparationBank preimages targets targetSource.curves)
    (normalized : ParameterBank vertices sources) (minima : FloorBank vertices sources)
    (normalized_eq : ∀ source : Occurrence vertices sources,
      (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
        (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper)
    (minima_eq : ∀ source : Occurrence vertices sources,
      (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
        (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
    (wholePrograms : VectorData RefinementProgram 4)
    (wholePrograms_eq : ∀ side, wholePrograms side = (unitSource.programs side).scale ⟨change.factor, 0⟩)
    (unitPrograms imagePrograms : ProgramBank vertices sources) (canonicalPrograms : ProgramBank preimages targets)
    (imagePrograms_eq : ∀ occurrence : Occurrence vertices sources,
      (imagePrograms.get occurrence.1) occurrence.2 =
        ((unitPrograms.get occurrence.1) occurrence.2).scale ⟨change.factor, 0⟩)
    (unitAdmitted : ∀ occurrence : Occurrence vertices sources, ((unitPrograms.get occurrence.1) occurrence.2).Admits
      (((unitPreparations.get occurrence.1).get occurrence.2).turningCoefficient source))
    (canonicalAdmitted : ∀ occurrence : Occurrence preimages targets,
      ((canonicalPrograms.get occurrence.1) occurrence.2).Admits
        (((canonicalPreparations.get occurrence.1).get occurrence.2).turningCoefficient target))
    (wholeWords wholeCanonicalWords sourceWords pairedWords canonicalWords : VectorData (List RefinementProgram) 4)
    (wholeWords_eq : ∀ side, wholeWords side = [wholePrograms side])
    (wholeCanonicalWords_eq : ∀ side, wholeCanonicalWords side = [targetSource.programs side])
    (sourceWords_eq : ∀ side, sourceWords side = List.ofFn (fun position => (imagePrograms.get side) position))
    (pairedWords_eq : ∀ side, pairedWords side = List.ofFn (fun position : Fin (sources.get side).count =>
      let target := bijection.forward ⟨side, position⟩
      (canonicalPrograms.get target.1) target.2))
    (canonicalWords_eq : ∀ side, canonicalWords side =
      List.ofFn (fun position => (canonicalPrograms.get side) position))
    (wholeFolds wholeCanonicalFolds canonicalPieceFolds : VectorData CoherentNamed 4)
    (wholeFolds_eq : ∀ side, wholeFolds side = RefinementProgram.outputSum (wholeWords side))
    (wholeCanonicalFolds_eq : ∀ side, wholeCanonicalFolds side = RefinementProgram.outputSum (wholeCanonicalWords side))
    (canonicalPieceFolds_eq : ∀ side, canonicalPieceFolds side = RefinementProgram.outputSum (canonicalWords side))
    (pairedGeometric canonicalGeometric : GeometricApproximation)
    (pairedGeometric_eq : pairedGeometric = RefinementProgram.geometricSum
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => pairedWords side)))
    (canonicalGeometric_eq : canonicalGeometric = RefinementProgram.geometricSum
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => canonicalWords side))) :
    RefinementProgram.OutputSumComparison
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => wholeWords side))
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => wholeCanonicalWords side)) :=
  let actual := image_curve change map matrix_eq vertices original curves curves_eq
  let wholeAdmitted := parameter_whole_admitted change unitSource curves actual wholePreparations
    wholePrograms wholePrograms_eq
  let imageAdmitted := parameter_cells_admitted change unitSource vertices sources curves actual
    unitPreparations imagePreparations unitPrograms imagePrograms imagePrograms_eq unitAdmitted
  full_period_compare map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets
    selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq bijection bijection_eq
    curves targetSource.curves curves_eq targetSource.curves_eq wholePreparations targetSource.preparations
    imagePreparations projectedPreparations canonicalPreparations normalized minima normalized_eq minima_eq
    wholePrograms targetSource.programs imagePrograms canonicalPrograms target targetSource.positive
    wholeAdmitted targetSource.admitted imageAdmitted canonicalAdmitted
    wholeWords wholeCanonicalWords sourceWords pairedWords canonicalWords
    wholeWords_eq wholeCanonicalWords_eq sourceWords_eq pairedWords_eq canonicalWords_eq
    wholeFolds wholeCanonicalFolds canonicalPieceFolds wholeFolds_eq wholeCanonicalFolds_eq canonicalPieceFolds_eq
    pairedGeometric canonicalGeometric pairedGeometric_eq canonicalGeometric_eq

/-- The original positive parameter factor gives the radial scale of the same retained canonical axis. -/
def parameterWeight (change : Pair.ParameterMap Rational source target) (side : Quadrant) : Rational :=
  (Quadrant.axis side).x * (Quadrant.axis side).x +
    change.factor * (Quadrant.axis side).y * (Quadrant.axis side).y

/-- Each original canonical axis receives exactly the unit or the supplied actual parameter factor. -/
private theorem parameterWeight_cases (change : Pair.ParameterMap Rational source target) (side : Quadrant) :
    parameterWeight change side = 1 ∨ parameterWeight change side = change.factor := by
  rcases quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · exact Or.inl (by change (1 : Rational) * 1 + change.factor * 0 * 0 = 1; ring1)
  · exact Or.inr (by change (0 : Rational) * 0 + change.factor * 1 * 1 = change.factor; ring1)
  · exact Or.inl (by change (-1 : Rational) * -1 + change.factor * 0 * 0 = 1; ring1)
  · exact Or.inr (by change (0 : Rational) * 0 + change.factor * -1 * -1 = change.factor; ring1)

/-- A positive original parameter factor makes every actual canonical endpoint weight positive. -/
theorem parameterWeight_positive (change : Pair.ParameterMap Rational source target)
    (positive : 0 < change.factor) (side : Quadrant) : 0 < parameterWeight change side := by
  rcases parameterWeight_cases change side with unit | factor
  · exact (show (0 : Rational) < 1 by decide).trans_eq unit.symm
  · exact positive.trans_eq factor.symm

/-- Actual diagonal parameter transport reads the same retained axis times its genuine radial endpoint weight. -/
theorem parameterWeight_point (change : Pair.ParameterMap Rational source target) (side : Quadrant) :
    parameterPoint change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩ =
      (⟨parameterWeight change side * (Quadrant.axis side).x,
        parameterWeight change side * (Quadrant.axis side).y⟩ : Canonical) := by
  rcases quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · apply Purelib.Data.Gaussian.Basic.ext
    · change (1 : Rational) = (1 * 1 + change.factor * 0 * 0) * 1
      ring1
    · change change.factor * 0 = (1 * 1 + change.factor * 0 * 0) * 0
      ring1
  · apply Purelib.Data.Gaussian.Basic.ext
    · change (0 : Rational) = (0 * 0 + change.factor * 1 * 1) * 0
      ring1
    · change change.factor * 1 = (0 * 0 + change.factor * 1 * 1) * 1
      ring1
  · apply Purelib.Data.Gaussian.Basic.ext
    · change (-1 : Rational) = (-1 * -1 + change.factor * 0 * 0) * -1
      ring1
    · change change.factor * 0 = (-1 * -1 + change.factor * 0 * 0) * 0
      ring1
  · apply Purelib.Data.Gaussian.Basic.ext
    · change (0 : Rational) = (0 * 0 + change.factor * -1 * -1) * 0
      ring1
    · change change.factor * -1 = (0 * 0 + change.factor * -1 * -1) * -1
      ring1

/-- The same parameter map weights the two actual inverse-rotated coordinates by their original endpoint factors.

All four original quadrants retain their signed coordinate rotations.
The weights come from the same original axis images, including both axes;
no normalized point, prefix parameter or source comparison is supplied.
-/
theorem parameterWeight_local (change : Pair.ParameterMap Rational source target) (side : Quadrant)
    (value : Canonical) :
    Quadrant.unrotate side ⟨(parameterPoint change value).re, (parameterPoint change value).im⟩ =
      ⟨parameterWeight change side * (Quadrant.unrotate side ⟨value.re, value.im⟩).x,
        parameterWeight change (Quadrant.next side) * (Quadrant.unrotate side ⟨value.re, value.im⟩).y⟩ := by
  rcases quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · apply Point.ext
    · change value.re = (1 * 1 + change.factor * 0 * 0) * value.re
      ring1
    · change change.factor * value.im = (0 * 0 + change.factor * 1 * 1) * value.im
      ring1
  · apply Point.ext
    · change change.factor * value.im = (0 * 0 + change.factor * 1 * 1) * value.im
      ring1
    · change -value.re = (-1 * -1 + change.factor * 0 * 0) * -value.re
      ring1
  · apply Point.ext
    · change -value.re = (-1 * -1 + change.factor * 0 * 0) * -value.re
      ring1
    · change -(change.factor * value.im) = (0 * 0 + change.factor * -1 * -1) * -value.im
      ring1
  · apply Point.ext
    · change -(change.factor * value.im) = (0 * 0 + change.factor * -1 * -1) * -value.im
      ring1
    · change value.re = (1 * 1 + change.factor * 0 * 0) * value.re
      ring1

/-- Every actual diagonal image side is the original canonical side with its two derived radial endpoint weights. -/
theorem parameterWeight_curve (change : Pair.ParameterMap Rational source target) (side : Quadrant) :
    parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩ =
        segment ⟨parameterWeight change side * (Quadrant.axis side).x,
          parameterWeight change side * (Quadrant.axis side).y⟩
          ⟨parameterWeight change (Quadrant.next side) * (Quadrant.axis (Quadrant.next side)).x,
            parameterWeight change (Quadrant.next side) * (Quadrant.axis (Quadrant.next side)).y⟩ :=
  congrArg₂ segment (parameterWeight_point change side) (parameterWeight_point change (Quadrant.next side))

/-- Retain the actual endpoint-weight homography for a supplied original canonical side and parameter map. -/
def parameterWeights (change : Pair.ParameterMap Rational source target) (side : Quadrant) : Matrix2 Rational :=
  Parameter.endpointWeights (parameterWeight change side) (parameterWeight change (Quadrant.next side))

/-- The original opaque axis-weight constructor retains its literal endpoint-weight procedure. -/
private theorem parameterWeights_readback (change : Pair.ParameterMap Rational source target) (side : Quadrant) :
    parameterWeights change side =
      Parameter.endpointWeights (parameterWeight change side) (parameterWeight change (Quadrant.next side)) := rfl

/-- The retained original axis-weight matrix has its literal endpoint-weight constructor provenance. -/
theorem parameterWeights_eq (change : Pair.ParameterMap Rational source target) (side : Quadrant) :
    parameterWeights change side =
      Parameter.endpointWeights (parameterWeight change side) (parameterWeight change (Quadrant.next side)) :=
  parameterWeights_readback change side

/-- The actual axis-weight homography has precisely the original parameter-map factor as its determinant. -/
theorem parameterWeights_determinant (change : Pair.ParameterMap Rational source target) (side : Quadrant) :
    (parameterWeights change side).determinant = change.factor := by
  dsimp only [parameterWeights]
  rewrite [Parameter.endpointWeights_determinant]
  rcases quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · change (1 * 1 + change.factor * 0 * 0) * (0 * 0 + change.factor * 1 * 1) = change.factor
    ring1
  · change (0 * 0 + change.factor * 1 * 1) * (-1 * -1 + change.factor * 0 * 0) = change.factor
    ring1
  · change (-1 * -1 + change.factor * 0 * 0) * (0 * 0 + change.factor * -1 * -1) = change.factor
    ring1
  · change (0 * 0 + change.factor * -1 * -1) * (1 * 1 + change.factor * 0 * 0) = change.factor
    ring1

/-- Original canonical side geometry excludes zero throughout the actual closed unit cell. -/
private theorem canonical_nonzero {parameter : Rational} (positive : 0 < parameter) (side : Quadrant)
    {curve : RationalCurve} (curve_eq : curve = diamondSide side) (prepared : Prepared curve 0 1)
    (time : Rational) (start : 0 ≤ time) (stop : time ≤ 1) : prepared.position parameter time ≠ 0 := by
  cases curve_eq
  have bounds := side_norm_bounds parameter positive side time start stop
  intro zero
  have actual := congrArg (fun point : Pair Rational parameter => point.norm) zero
  have zeroNorm : (0 : Pair Rational parameter).norm = 0 := by
    change (0 : Rational) * 0 + parameter * 0 * 0 = 0
    ring1
  exact ((lower_pos parameter positive).trans_le bounds.1).ne' (actual.trans zeroNorm)

/-- Exact original curve provenance adopts both supplied preparations into the genuine weighted source comparison. -/
private def weighted_quarter {parameter : Rational} (positive : 0 < parameter) (side : Quadrant)
    (initial terminal : Rational) (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    {curve image : RationalCurve} (curve_eq : curve = diamondSide side)
    (image_eq : image = segment
      ⟨initial * (Quadrant.axis side).x, initial * (Quadrant.axis side).y⟩
      ⟨terminal * (Quadrant.axis (Quadrant.next side)).x,
        terminal * (Quadrant.axis (Quadrant.next side)).y⟩)
    (original : Prepared curve 0 1) (weighted : Prepared image 0 1)
    (matrix : Matrix2 Rational) (matrix_eq : matrix = Parameter.endpointWeights initial terminal)
    (floor tangentBound remainderBound : Rational) (floor_eq : floor = min initial terminal)
    (tangent_eq : tangentBound = matrix.determinant ^ 2 / floor ^ 4)
    (remainder_eq : remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)
    (originalProgram weightedProgram : RefinementProgram)
    (originalAdmitted : originalProgram.Admits (original.turningCoefficient parameter))
    (weightedAdmitted : weightedProgram.Admits (weighted.turningCoefficient parameter))
    (originalOutput weightedOutput : CoherentNamed)
    (originalOutput_eq : originalOutput = originalProgram.output)
    (weightedOutput_eq : weightedOutput = weightedProgram.output) :
    NamedEquivalent originalOutput.name weightedOutput.name := by
  have nonzero := canonical_nonzero positive side curve_eq original
  cases curve_eq
  cases image_eq
  exact Line.weighted_output_equivalent _ _ initial terminal original weighted matrix matrix_eq positive
    initialPositive terminalPositive floor tangentBound remainderBound floor_eq tangent_eq remainder_eq
    originalProgram weightedProgram originalAdmitted weightedAdmitted nonzero
    originalOutput weightedOutput originalOutput_eq weightedOutput_eq

/-- Actual positive parameter transport compares a canonical source quarter with its retained scaled image program.

Both original positive-parameter source banks and actual image preparation
remain operands. Original source admission derives the scaled image's
admission; genuine endpoint weights and the actual quotient parameter then
compare it to the independent target quarter. No source/period or scanner
comparison is supplied as a premise.
-/
def parameter_weighted_quarter (change : Pair.ParameterMap Rational source target)
    (sourceBank : Source source) (targetBank : Source target) (positive : 0 < change.factor) (side : Quadrant)
    {image : RationalCurve}
    (image_eq : image = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (prepared : Prepared image 0 1) (matrix : Matrix2 Rational)
    (matrix_eq : matrix = parameterWeights change side)
    (floor tangentBound remainderBound : Rational)
    (floor_eq : floor = min (parameterWeight change side) (parameterWeight change (Quadrant.next side)))
    (tangent_eq : tangentBound = matrix.determinant ^ 2 / floor ^ 4)
    (remainder_eq : remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)
    (scaled : RefinementProgram) (scaled_eq : scaled = (sourceBank.programs side).scale ⟨change.factor, 0⟩)
    (targetOutput scaledOutput : CoherentNamed)
    (targetOriginal : targetOutput = (targetBank.programs side).output)
    (scaledOriginal : scaledOutput = scaled.output) : NamedEquivalent targetOutput.name scaledOutput.name :=
  let admitted := image_admitted change side (sourceBank.curves_eq side) image_eq
    (sourceBank.preparations.get side) prepared (sourceBank.programs side) scaled scaled_eq
      (sourceBank.admitted side)
  weighted_quarter targetBank.positive side (parameterWeight change side)
    (parameterWeight change (Quadrant.next side))
    (parameterWeight_positive change positive side) (parameterWeight_positive change positive (Quadrant.next side))
    (targetBank.curves_eq side) (image_eq.trans (parameterWeight_curve change side))
    (targetBank.preparations.get side) prepared matrix matrix_eq
    floor tangentBound remainderBound floor_eq tangent_eq remainder_eq
    (targetBank.programs side) scaled (targetBank.admitted side) admitted
    targetOutput scaledOutput targetOriginal scaledOriginal

/-- Actual canonical quarter source heads scale by the original positive parameter factor.

Both Source banks, the genuine weighted image preparation, matrix/bounds,
original scaled program and all three actual output heads remain supplied
owners. The same two original geometric views derive scalar-program
meaning; neither a period nor a desired output comparison is assumed.
-/
def parameter_quarter_output (change : Pair.ParameterMap Rational source target)
    (sourceBank : Source source) (targetBank : Source target) (positive : 0 < change.factor) (side : Quadrant)
    {image : RationalCurve}
    (image_eq : image = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (prepared : Prepared image 0 1) (matrix : Matrix2 Rational)
    (matrix_eq : matrix = parameterWeights change side)
    (floor tangentBound remainderBound : Rational)
    (floor_eq : floor = min (parameterWeight change side) (parameterWeight change (Quadrant.next side)))
    (tangent_eq : tangentBound = matrix.determinant ^ 2 / floor ^ 4)
    (remainder_eq : remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)
    (factor : Canonical) (factor_eq : factor = ⟨change.factor, 0⟩)
    (scaled : RefinementProgram) (scaled_eq : scaled = (sourceBank.programs side).scale factor)
    (sourceOutput targetOutput scaledOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = (sourceBank.programs side).output)
    (targetOriginal : targetOutput = (targetBank.programs side).output)
    (scaledOriginal : scaledOutput = scaled.output) (sourceGeometric scaledGeometric : GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = (sourceBank.programs side).geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric) :
    NamedEquivalent targetOutput.name (Arithmetic.Mul.scaleName factor sourceOutput).name :=
  let comparison := parameter_weighted_quarter change sourceBank targetBank positive side image_eq prepared matrix
    matrix_eq floor tangentBound remainderBound floor_eq tangent_eq remainder_eq scaled
    (scaled_eq.trans (congrArg (fun scalar => (sourceBank.programs side).scale scalar) factor_eq))
    targetOutput scaledOutput targetOriginal scaledOriginal
  let scaledMeaning := Program.Comparison.scaleProgram_output_equivalent_ofObservations factor
    (sourceBank.programs side) scaled scaled_eq sourceOutput scaledOutput sourceGeometric scaledGeometric
    sourceOriginal scaledOriginal sourceGeometricOriginal scaledGeometricOriginal
  comparison.trans scaledMeaning.symm

/-- Derive full canonical period scaling from both actual original banks, genuine quarter geometry and supplied folds.

Each quarter comparison is materialized once before the original ordered
fold consumes it. The same scaled head bank feeds both the quarter fold
and the source-scaling fold. Both original source banks, actual image
preparations, matrix/bound tables, original program heads and all supplied
whole output/geometric folds remain retained; no observer is replayed and
no desired period or integer relation is a premise.
-/
def parameter_weighted_period (change : Pair.ParameterMap Rational source target)
    (sourceBank : Source source) (targetBank : Source target) (positive : 0 < change.factor)
    (images : VectorData RationalCurve 4)
    (images_eq : ∀ side, images side = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (preparations : DependentVector (fun side : Quadrant => Prepared (images side) 0 1))
    (matrices : VectorData (Matrix2 Rational) 4) (matrices_eq : ∀ side, matrices side = parameterWeights change side)
    (floors tangents remainders : VectorData Rational 4)
    (floors_eq : ∀ side, floors side =
      min (parameterWeight change side) (parameterWeight change (Quadrant.next side)))
    (tangents_eq : ∀ side, tangents side = (matrices side).determinant ^ 2 / (floors side) ^ 4)
    (remainders_eq : ∀ side, remainders side =
      ((matrices side).determinant * (matrices side).c) ^ 2 / (floors side) ^ 6)
    (scaled : VectorData RefinementProgram 4)
    (scaled_eq : ∀ side, scaled side = (sourceBank.programs side).scale ⟨change.factor, 0⟩)
    (sourceHeads targetHeads scaledHeads : VectorData CoherentNamed 4)
    (sourceOriginal : ∀ side, sourceHeads side = (sourceBank.programs side).output)
    (targetOriginal : ∀ side, targetHeads side = (targetBank.programs side).output)
    (scaledOriginal : ∀ side, scaledHeads side = (scaled side).output)
    (sourceOutput targetOutput scaledOutput : CoherentNamed)
    (sourceOutput_eq : sourceOutput = RefinementProgram.outputSum sourceBank.word)
    (targetOutput_eq : targetOutput = RefinementProgram.outputSum targetBank.word)
    (scaledOutput_eq : scaledOutput = RefinementProgram.outputSum ([0, 1, 2, 3].map (fun side => scaled side)))
    (sourceGeometric scaledGeometric : GeometricApproximation)
    (sourceGeometric_eq : sourceGeometric = RefinementProgram.geometricSum sourceBank.word)
    (scaledGeometric_eq : scaledGeometric =
      RefinementProgram.geometricSum ([0, 1, 2, 3].map (fun side => scaled side))) :
    NamedEquivalent targetOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨change.factor, 0⟩ : Canonical)) sourceOutput).name :=
  let quarters : DependentVector (fun side : Quadrant =>
      NamedEquivalent (targetHeads side).name (scaledHeads side).name) :=
    DependentVector.ofFn fun side : Quadrant =>
      parameter_weighted_quarter change sourceBank targetBank positive side (images_eq side)
        (preparations.get side) (matrices side) (matrices_eq side)
        (floors side) (tangents side) (remainders side) (floors_eq side) (tangents_eq side) (remainders_eq side)
        (scaled side) (scaled_eq side) (targetHeads side) (scaledHeads side) (targetOriginal side) (scaledOriginal side)
  let paired := RefinementProgram.outputSum_map_compare_ofObservations (fun side => targetBank.programs side)
    (fun side => scaled side) targetHeads scaledHeads targetOriginal scaledOriginal (fun side => quarters.get side)
    [0, 1, 2, 3] targetOutput scaledOutput targetOutput_eq scaledOutput_eq
  have first : paired.first = targetOutput := paired.source_eq.trans targetOutput_eq.symm
  have last : paired.last = scaledOutput := paired.target_eq.trans scaledOutput_eq.symm
  let compared : NamedEquivalent targetOutput.name scaledOutput.name :=
    Eq.ndrec (motive := fun name => NamedEquivalent name scaledOutput.name)
      (Eq.ndrec (motive := fun name => NamedEquivalent paired.first.name name) paired.equivalent
        (congrArg (fun output : CoherentNamed => output.name) last))
      (congrArg (fun output : CoherentNamed => output.name) first)
  let scaling := RefinementProgram.outputSum_scale_ofObservations (fun side => sourceBank.programs side)
    (fun side => scaled side) ⟨change.factor, 0⟩ scaled_eq sourceHeads scaledHeads sourceOriginal scaledOriginal
    [0, 1, 2, 3] sourceOutput scaledOutput sourceGeometric scaledGeometric
    sourceOutput_eq scaledOutput_eq sourceGeometric_eq scaledGeometric_eq
  compared.trans scaling

/-- Exact original curve provenance adopts actual signed interval preparations and their genuine source programs. -/
private def weighted_interval {parameter : Rational} (positive : 0 < parameter) (side : Quadrant)
    (initial terminal : Rational) (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    {curve image : RationalCurve} (curve_eq : curve = diamondSide side)
    (image_eq : image = segment
      ⟨initial * (Quadrant.axis side).x, initial * (Quadrant.axis side).y⟩
      ⟨terminal * (Quadrant.axis (Quadrant.next side)).x,
        terminal * (Quadrant.axis (Quadrant.next side)).y⟩)
    (original : Prepared curve 0 1) (weighted : Prepared image 0 1)
    (matrix : Matrix2 Rational) (matrix_eq : matrix = Parameter.endpointWeights initial terminal)
    (floor : Rational) (floor_eq : floor = min initial terminal)
    (wholeProgram weightedProgram : RefinementProgram)
    (first last : Rational) (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (imageFirst imageLast : Rational) (imageFirst_eq : imageFirst = Parameter.value matrix first)
    (imageLast_eq : imageLast = Parameter.value matrix last)
    (canonicalInterval : Prepared curve imageFirst imageLast) (weightedInterval : Prepared image first last)
    (restricted : Matrix2 Rational) (restricted_eq : restricted = Parameter.restrict matrix first last)
    (tangent remainder : Rational) (tangent_eq : tangent = restricted.determinant ^ 2 / floor ^ 4)
    (remainder_eq : remainder = (restricted.determinant * restricted.c) ^ 2 / floor ^ 6)
    (targetProgram : RefinementProgram)
    (wholeAdmitted : wholeProgram.Admits (original.turningCoefficient parameter))
    (targetAdmitted : targetProgram.Admits (canonicalInterval.turningCoefficient parameter))
    (intervalAdmitted : weightedProgram.Admits (weightedInterval.turningCoefficient parameter))
    (targetOutput weightedOutput : CoherentNamed) (targetOriginal : targetOutput = targetProgram.output)
    (weightedOriginal : weightedOutput = weightedProgram.output) :
    NamedEquivalent targetOutput.name weightedOutput.name := by
  have nonzero := canonical_nonzero positive side curve_eq original
  cases curve_eq
  cases image_eq
  exact Line.weighted_interval_output_equivalent _ _ initial terminal original weighted matrix matrix_eq positive
    initialPositive terminalPositive floor floor_eq wholeProgram weightedProgram first last firstInside lastInside
    imageFirst imageLast imageFirst_eq imageLast_eq canonicalInterval weightedInterval restricted restricted_eq
    tangent remainder tangent_eq remainder_eq targetProgram wholeAdmitted targetAdmitted intervalAdmitted nonzero
    targetOutput weightedOutput targetOriginal weightedOriginal

/-- Actual positive parameter transport compares independently admitted original signed canonical interval sources.

Both original Source banks, supplied whole/interval preparations and
actual source/scaled/target programs remain retained. The source interval's
genuine admission derives its actual scaled image admission. The one
original target whole-side primitive then derives the target interval
comparison through the retained restricted homography, including zero or
descending endpoints. No period, scanner, quotient or desired source
comparison is a premise.
-/
def parameter_weighted_interval (change : Pair.ParameterMap Rational source target)
    (sourceBank : Source source) (targetBank : Source target) (positive : 0 < change.factor) (side : Quadrant)
    {image : RationalCurve}
    (image_eq : image = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (wholeImage : Prepared image 0 1) (matrix : Matrix2 Rational)
    (matrix_eq : matrix = parameterWeights change side) (floor : Rational)
    (floor_eq : floor = min (parameterWeight change side) (parameterWeight change (Quadrant.next side)))
    (first last : Rational) (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (imageFirst imageLast : Rational) (imageFirst_eq : imageFirst = Parameter.value matrix first)
    (imageLast_eq : imageLast = Parameter.value matrix last)
    (sourceInterval : Prepared (sourceBank.curves side) first last)
    (targetInterval : Prepared (targetBank.curves side) imageFirst imageLast)
    (imageInterval : Prepared image first last)
    (restricted : Matrix2 Rational) (restricted_eq : restricted = Parameter.restrict matrix first last)
    (tangent remainder : Rational) (tangent_eq : tangent = restricted.determinant ^ 2 / floor ^ 4)
    (remainder_eq : remainder = (restricted.determinant * restricted.c) ^ 2 / floor ^ 6)
    (sourceProgram targetProgram scaled : RefinementProgram)
    (scaled_eq : scaled = sourceProgram.scale ⟨change.factor, 0⟩)
    (sourceAdmitted : sourceProgram.Admits (sourceInterval.turningCoefficient source))
    (targetAdmitted : targetProgram.Admits (targetInterval.turningCoefficient target))
    (targetOutput scaledOutput : CoherentNamed) (targetOriginal : targetOutput = targetProgram.output)
    (scaledOriginal : scaledOutput = scaled.output) : NamedEquivalent targetOutput.name scaledOutput.name :=
  let admitted := image_admitted change side (sourceBank.curves_eq side) image_eq
    sourceInterval imageInterval sourceProgram scaled scaled_eq sourceAdmitted
  weighted_interval targetBank.positive side (parameterWeight change side)
    (parameterWeight change (Quadrant.next side))
    (parameterWeight_positive change positive side) (parameterWeight_positive change positive (Quadrant.next side))
    (targetBank.curves_eq side) (image_eq.trans (parameterWeight_curve change side))
    (targetBank.preparations.get side) wholeImage matrix (matrix_eq.trans (parameterWeights_eq change side))
    floor floor_eq (targetBank.programs side) scaled first last firstInside lastInside
    imageFirst imageLast imageFirst_eq imageLast_eq targetInterval imageInterval restricted restricted_eq
    tangent remainder tangent_eq remainder_eq targetProgram (targetBank.admitted side) targetAdmitted admitted
    targetOutput scaledOutput targetOriginal scaledOriginal

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
