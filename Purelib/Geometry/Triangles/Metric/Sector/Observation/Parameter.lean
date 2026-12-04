module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
public import Purelib.Geometry.Triangles.Metric.Sector.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Parameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Parameter
import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Parameter
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Plane.Quadrant
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Integration.Program.Gaussian.Name
import Purelib.Integration.Program.Gaussian.Approximation

/-!
# Positive-parameter source readings of original isometric sectors

The original sector isometry derives its actual transported signed turn.
A cast adopts the same completed target observation at that index; both
independent source banks, physical periods and paid quotients remain intact.
Actual image preparations and source admissions then derive their normalized
reading comparison, without requiring equal Gram forms or a supplied source
relation.
-/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector.Observation

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Name.Coherent.Exact
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Arithmetic

variable {form otherForm : Gram Rational} {positive : form.Positive} {otherPositive : otherForm.Positive}
  {sector : Sector form} {otherSector : Sector otherForm}
  {canonical : Diamond.Source form.determinant} {otherSource : Diamond.Source otherForm.determinant}
  {originalWord otherWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
  {otherComparison : RefinementProgram.OutputSumComparison otherWord otherSource.word}
  {outputs otherOutputs : VectorData CoherentNamed 4} {period otherPeriod : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first} {otherDenominator : Division.Prepared otherComparison.first}

/-- The same original sector isometry transports both retained complete signed turns. -/
theorem isometry_turn (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod
      otherDenominator) :
    last.turn = Lifted.transport chart.change.parameterMap chart.change.positive otherSource.positive first.turn :=
  last.turn_eq.trans ((chart.lifted positive otherPositive).trans
    (congrArg (Lifted.transport chart.change.parameterMap chart.change.positive otherSource.positive)
      first.turn_eq.symm))

/-- Adopt the same completed target source observation at its geometrically derived transported turn.

Only an equality cast changes the index. The complete original target
source observation, including its cached prefix, outputs, period and paid
quotient, is retained without any preparation or observation replay.
-/
def parameterSource (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod
      otherDenominator) :=
  last.source.cast (isometry_turn chart first last)

/-- The parameter-index adopter retains the complete original target observation. -/
theorem parameterSource_original (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod
      otherDenominator) :
    HEq (parameterSource chart first last) last.source :=
  last.source.cast_original (isometry_turn chart first last)

/-- The adopted observation reads the same original completed target reading. -/
theorem parameterSource_reading (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod
      otherDenominator) :
    (parameterSource chart first last).reading = last.source.reading :=
  last.source.cast_reading (isometry_turn chart first last)

/-- Genuine parameter-image source geometry compares both completed original sector readings.

The isometry derives the complete target turn, retaining its original
observation through a certified index cast. Both independent source and
period banks, cached weighted maps and image preparations, genuine programs
and supplied heads derive the source relations. Their same positive factor
cancels through the two original paid quotients; no desired source, reading,
period or winding relation is supplied.
-/
def isometry_parameter_reading (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod otherDenominator)
    (images : VectorData RationalCurve 4)
    (imagesOriginal : ∀ side, images side = Line.parameterSegment chart.change.parameterMap ⟨(Quadrant.axis side).x,
      (Quadrant.axis side).y⟩ ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (preparations : DependentVector (fun side : Quadrant => Prepared (images side) 0 1))
    (matrices : VectorData (Matrix2 Rational) 4)
    (matricesOriginal : ∀ side, matrices side = Diamond.parameterWeights chart.change.parameterMap side)
    (floors tangents remainders : VectorData Rational 4)
    (floorsOriginal : ∀ side, floors side =
      min (Diamond.parameterWeight chart.change.parameterMap side)
        (Diamond.parameterWeight chart.change.parameterMap (Quadrant.next side)))
    (tangentsOriginal : ∀ side, tangents side = (matrices side).determinant ^ 2 / (floors side) ^ 4)
    (remaindersOriginal : ∀ side, remainders side =
      ((matrices side).determinant * (matrices side).c) ^ 2 / (floors side) ^ 6)
    (factor : Canonical) (factorOriginal : factor = ⟨chart.change.parameterMap.factor, 0⟩)
    (coefficient : CoherentNamed) (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (scaled : VectorData RefinementProgram 4)
    (scaledOriginal : ∀ side, scaled side = (canonical.programs side).scale factor)
    (scaledHeads : VectorData CoherentNamed 4) (scaledHeadsOriginal : ∀ side, scaledHeads side = (scaled side).output)
    (sourceViews scaledViews : VectorData GeometricApproximation 4)
    (sourceViewsOriginal : ∀ side, sourceViews side = (canonical.programs side).geometric)
    (scaledViewsOriginal : ∀ side, scaledViews side = (scaled side).geometric)
    (imageInterval : Prepared (images first.source.arc.quadrant) 0 first.source.arc.time)
    (restricted : Matrix2 Rational)
    (restrictedOriginal : restricted = Parameter.restrict (matrices first.source.arc.quadrant) 0 first.source.arc.time)
    (arcTangent arcRemainder : Rational)
    (arcTangentOriginal : arcTangent = restricted.determinant ^ 2 / (floors first.source.arc.quadrant) ^ 4)
    (arcRemainderOriginal : arcRemainder =
      (restricted.determinant * restricted.c) ^ 2 / (floors first.source.arc.quadrant) ^ 6)
    (scaledPrefix : RefinementProgram) (scaledPrefixOriginal : scaledPrefix = first.source.arc.program.scale factor)
    (scaledPrefixHead : CoherentNamed) (scaledPrefixHeadOriginal : scaledPrefixHead = scaledPrefix.output)
    (prefixView scaledPrefixView : GeometricApproximation)
    (prefixViewOriginal : prefixView = first.source.arc.program.geometric)
    (scaledPrefixViewOriginal : scaledPrefixView = scaledPrefix.geometric)
    (quarterWord : List Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWord : List (Option Quadrant))
    (prefixWordOriginal : prefixWord = Endpoint.occurrences first.source.arc.quadrant) :
    NamedEquivalent first.source.reading.name last.source.reading.name := by
  let target := parameterSource chart first last
  let relation := Diamond.Source.TurnObservation.parameter_equivalent chart.change.parameterMap chart.change.positive
    first.turn first.source target
    images imagesOriginal preparations matrices matricesOriginal floors tangents remainders
    floorsOriginal tangentsOriginal remaindersOriginal factor factorOriginal coefficient coefficientOriginal
    scaled scaledOriginal scaledHeads scaledHeadsOriginal sourceViews scaledViews
    sourceViewsOriginal scaledViewsOriginal
    imageInterval restricted restrictedOriginal arcTangent arcRemainder arcTangentOriginal arcRemainderOriginal
    scaledPrefix scaledPrefixOriginal scaledPrefixHead scaledPrefixHeadOriginal prefixView scaledPrefixView
    prefixViewOriginal scaledPrefixViewOriginal quarterWord quarterWordOriginal prefixWord prefixWordOriginal
  exact Eq.ndrec (motive := fun reading : CoherentNamed =>
    NamedEquivalent first.source.reading.name reading.name) relation (parameterSource_reading chart first last)

/-- Compare the same completed sector observations using one retained original parameter-image cache bank.

Only the actual image-cache projections enter the general isometry law.
The supplied original prefix preparation, restricted map, scaled program,
head and views remain independent retained values; all source comparisons
and normalized reading transport are derived rather than stored.
-/
def isometry_parameter_reading_ofImages (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod otherDenominator)
    (images : Diamond.Source.ParameterImages chart.change.parameterMap canonical)
    (imageInterval : Prepared (images.curves first.source.arc.quadrant) 0 first.source.arc.time)
    (restricted : Matrix2 Rational)
    (restrictedOriginal : restricted =
      Parameter.restrict (images.matrices first.source.arc.quadrant) 0 first.source.arc.time)
    (arcTangent arcRemainder : Rational)
    (arcTangentOriginal : arcTangent = restricted.determinant ^ 2 / (images.floors first.source.arc.quadrant) ^ 4)
    (arcRemainderOriginal : arcRemainder =
      (restricted.determinant * restricted.c) ^ 2 / (images.floors first.source.arc.quadrant) ^ 6)
    (scaledPrefix : RefinementProgram)
    (scaledPrefixOriginal : scaledPrefix = first.source.arc.program.scale images.factor)
    (scaledPrefixHead : CoherentNamed) (scaledPrefixHeadOriginal : scaledPrefixHead = scaledPrefix.output)
    (prefixView scaledPrefixView : GeometricApproximation)
    (prefixViewOriginal : prefixView = first.source.arc.program.geometric)
    (scaledPrefixViewOriginal : scaledPrefixView = scaledPrefix.geometric)
    (quarterWord : List Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWord : List (Option Quadrant))
    (prefixWordOriginal : prefixWord = Endpoint.occurrences first.source.arc.quadrant) :
    NamedEquivalent first.source.reading.name last.source.reading.name :=
  isometry_parameter_reading chart first last images.curves images.curves_eq images.preparations
    images.matrices images.matrices_eq images.floors images.tangents images.remainders
    images.floors_eq images.tangents_eq images.remainders_eq images.factor images.factor_eq
    images.coefficient images.coefficient_eq images.programs images.programs_eq images.heads images.heads_eq
    images.sourceViews images.scaledViews images.sourceViews_eq images.scaledViews_eq
    imageInterval restricted restrictedOriginal arcTangent arcRemainder arcTangentOriginal arcRemainderOriginal
    scaledPrefix scaledPrefixOriginal scaledPrefixHead scaledPrefixHeadOriginal prefixView scaledPrefixView
    prefixViewOriginal scaledPrefixViewOriginal quarterWord quarterWordOriginal prefixWord prefixWordOriginal

/-- Compare both completed sector readings from their retained whole-image and actual prefix cache banks.

The supplied prefix retains its complete original interval Preparation,
restricted map, scaled program, head and geometric views. Their literal
construction laws feed the same genuine all-factor source comparison;
no desired reading, source, period or integer relation is stored.
-/
def isometry_parameter_reading_ofPrefix (chart : Isometry sector otherSector)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource otherComparison otherOutputs otherPeriod otherDenominator)
    (images : Diamond.Source.ParameterImages chart.change.parameterMap canonical)
    (arcImages : Diamond.Source.ParameterImages.Prefix images first.source.arc)
    (quarterWord : List Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWord : List (Option Quadrant))
    (prefixWordOriginal : prefixWord = Endpoint.occurrences first.source.arc.quadrant) :
    NamedEquivalent first.source.reading.name last.source.reading.name :=
  isometry_parameter_reading_ofImages chart first last images
    arcImages.interval arcImages.matrix arcImages.matrix_eq arcImages.tangent arcImages.remainder
    arcImages.tangent_eq arcImages.remainder_eq arcImages.program arcImages.program_eq
    arcImages.head arcImages.head_eq arcImages.sourceView arcImages.scaledView
    arcImages.sourceView_eq arcImages.scaledView_eq
    quarterWord quarterWordOriginal prefixWord prefixWordOriginal

section PhysicalCorner

variable {parameter : Rational} {canonical : Diamond.Source parameter}
  {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- A genuinely scanned stationary exterior source gives its retained corner head the same full sector meaning.

The actual framed affine ray law derives the complete half-turn complement.
Canonical source composition and the original half/full observations derive
the normalized addition, while the genuine open programme Reading retains
both endpoints and its independently scanned cut count. The actual
twice-half controller keeps the physical period and negative exterior sign.
-/
def physical_corner {form : Gram Rational} (positive : form.Positive) (sector : Sector form)
    (change : Pair.ParameterMap Rational form.determinant parameter) (changePositive : 0 < change.factor)
    (axis : Point Rational) (frame : Gram.Frame form change axis)
    {edge : PolynomialEdge} (scan : Path.Winding.Comparison edge parameter)
    (start : edge.start = 0) (stop : edge.stop = 1) (factor : Rational → Rational)
    (factorPositive : ∀ time, scan.interval.Contains time → 0 < factor time)
    (values : ∀ time, scan.interval.Contains time → Path.value edge parameter time =
      let first := transform frame.map.matrix (opposite sector.corner.right)
      let last := transform frame.map.matrix sector.corner.left
      Pair.scale (factor time) ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
    (first : TurnObservation canonical (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction)
      comparison outputs period denominator)
    (motion : TurnObservation canonical scan.traversal.turn comparison outputs period denominator)
    (product : TurnObservation canonical
      (Lifted.compose (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs period denominator)
    (corner : TurnObservation canonical (Lifted.transport change changePositive canonical.positive
      (sector.lifted positive)) comparison outputs period denominator)
    (half : TurnObservation canonical (Lifted.halfTurn canonical.positive) comparison outputs period denominator)
    (full : TurnObservation canonical (Lifted.integerTurns canonical.positive 1) comparison outputs period denominator)
    (program : RefinementProgram) (observation : program.Observation)
    (quotient : Division.Prepared.Quotient observation.output comparison.first)
    (reading : Endpoint.Reading observation.output first.endpoint.1 product.endpoint.1 period.1
      scan.traversal.crossings)
    (halfUnit head : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name period.1.name)
    (headOriginal : head = Coherent.Additive.subtractName halfUnit observation.output)
    (diagonalForm : Gram Rational) (diagonal : diagonalForm.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    {sectorCanonical : Diamond.Source form.determinant} {sectorWord : List RefinementProgram}
    {sectorComparison : RefinementProgram.OutputSumComparison sectorWord sectorCanonical.word}
    {sectorOutputs : VectorData CoherentNamed 4} {sectorPeriod : CoherentNamed × GeometricApproximation}
    {sectorDenominator : Division.Prepared sectorComparison.first}
    (observed : Observation positive sector sectorCanonical sectorComparison
      sectorOutputs sectorPeriod sectorDenominator)
    (images : Diamond.Source.ParameterImages change sectorCanonical)
    (arcImages : Diamond.Source.ParameterImages.Prefix images observed.source.arc)
    (quarterWord : List Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWord : List (Option Quadrant))
    (prefixWordOriginal : prefixWord = Endpoint.occurrences observed.source.arc.quadrant) :
    NamedEquivalent head.name (CoherentNamed.mul period.1 observed.source.reading).name := by
  let cornerTurn := Lifted.transport change changePositive canonical.positive (sector.lifted positive)
  have exterior := sector.corner.exterior_scan_turn_of_positive_scale positive canonical.positive changePositive frame
    scan factor factorPositive start stop values
  have joined : Lifted.compose cornerTurn scan.traversal.turn = Lifted.halfTurn canonical.positive := by
    rewrite [exterior]
    change Lifted.compose cornerTurn (Lifted.compose (Lifted.halfTurn canonical.positive) cornerTurn.inverse) = _
    rewrite [← Lifted.compose_assoc, Lifted.compose_comm cornerTurn (Lifted.halfTurn canonical.positive),
      Lifted.compose_assoc, Lifted.compose_inverse, Lifted.compose_zero]
    rfl
  let total := half.cast joined.symm
  have sourceAddition := (TurnObservation.composeFromQuarters corner motion total diagonalForm diagonal quarters
    periodProgram periodOriginal).2
  have addition : NamedEquivalent (CoherentNamed.add corner.reading motion.reading).name half.reading.name :=
    Eq.mp (congrArg (fun selected : CoherentNamed =>
      NamedEquivalent (CoherentNamed.add corner.reading motion.reading).name selected.name)
      (half.cast_reading joined.symm)) sourceAddition
  have halfReading := TurnObservation.half_reading diagonalForm diagonal quarters periodProgram periodOriginal half full
  have physical := TurnObservation.physical_reading scan first motion product program observation quotient reading
    diagonalForm diagonal quarters periodProgram periodOriginal
  let actualCorner := CoherentNamed.mul period.1 corner.reading
  let actualMotion := CoherentNamed.mul period.1 motion.reading
  have totalPhysical : NamedEquivalent (CoherentNamed.add actualCorner observation.output).name halfUnit.name :=
    (coherentAdd_respects actualCorner actualCorner observation.output actualMotion
      (NamedEquivalent.refl _) physical).trans
      ((Distributive.coherentMul_add_left period.1 corner.reading motion.reading).symm.trans
        ((Congruence.coherentMul_respects period.1 period.1 (CoherentNamed.add corner.reading motion.reading)
          (CoherentNamed.Coherence.exact (1 / 2)) (NamedEquivalent.refl _) (addition.trans halfReading)).trans
          (Coherent.Additive.Multiple.half_of_twice halfUnit period.1 twiceHalf).symm))
  have corrected : NamedEquivalent (Coherent.Additive.subtractName halfUnit observation.output).name
      actualCorner.name :=
    (coherentAdd_respects halfUnit (CoherentNamed.add actualCorner observation.output)
      (CoherentNamed.neg observation.output) (CoherentNamed.neg observation.output)
      totalPhysical.symm (NamedEquivalent.refl _)).trans
        ((Add.coherentAdd_assoc actualCorner observation.output (CoherentNamed.neg observation.output)).trans
          ((coherentAdd_respects actualCorner actualCorner
            (CoherentNamed.add observation.output (CoherentNamed.neg observation.output))
            (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl _)
            (Neg.coherentAdd_neg_right observation.output)).trans
              (Add.coherentAdd_zero_right actualCorner)))
  have physicalCorner : NamedEquivalent head.name actualCorner.name :=
    Eq.mpr (congrArg (fun selected : CoherentNamed =>
      NamedEquivalent selected.name actualCorner.name) headOriginal) corrected
  have turnOriginal := congrArg (Lifted.transport change changePositive canonical.positive) observed.turn_eq.symm
  let aligned := corner.cast turnOriginal
  have parameterReading := TurnObservation.parameter_equivalent change changePositive observed.turn
    observed.source aligned
    images.curves images.curves_eq images.preparations images.matrices images.matrices_eq
    images.floors images.tangents images.remainders images.floors_eq images.tangents_eq images.remainders_eq
    images.factor images.factor_eq images.coefficient images.coefficient_eq images.programs images.programs_eq
    images.heads images.heads_eq images.sourceViews images.scaledViews images.sourceViews_eq images.scaledViews_eq
    arcImages.interval arcImages.matrix arcImages.matrix_eq arcImages.tangent arcImages.remainder
    arcImages.tangent_eq arcImages.remainder_eq
    arcImages.program arcImages.program_eq arcImages.head arcImages.head_eq arcImages.sourceView arcImages.scaledView
    arcImages.sourceView_eq arcImages.scaledView_eq quarterWord quarterWordOriginal prefixWord prefixWordOriginal
  have sectorReading : NamedEquivalent observed.source.reading.name corner.reading.name :=
    Eq.mp (congrArg (fun selected : CoherentNamed =>
      NamedEquivalent observed.source.reading.name selected.name) (corner.cast_reading turnOriginal)) parameterReading
  exact physicalCorner.trans (Congruence.coherentMul_respects period.1 period.1 corner.reading observed.source.reading
    (NamedEquivalent.refl _) sectorReading.symm)

end PhysicalCorner

end Purelib.Geometry.Triangles.Metric.Sector.Observation
