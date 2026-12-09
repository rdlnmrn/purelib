module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Approximation.Gaussian.Name.Coherent

/-!
# Retained slope-kernel source banks

Actual paired preparations retain their original selected coefficient and
formal derivative tables. One ordered construction captures their genuine
Horner/Taylor values, physical floors, common radii/factors and symmetric
kernel sources. No source output, geometric count or target admission is
selected by this cache construction.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial

variable
  {count : Nat}
  (curves : Fin count → Fin 2 → RationalCurve) (spans : Fin count → Fin 2 → Interval.Bounds)
  (prepared : ∀ index side, Prepared (curves index side)
    (spans index side).lower (spans index side).upper)
  (cells : ∀ index, Path.HalfPlane (prepared index 0).edge (spans index 0))
  (first last : Fin count → Canonical)
  (axes : VectorData Bool count)
  (pivots transverses pivotDerivatives transverseDerivatives :
    VectorData (VectorData CoordinatePolynomial 2) count)

namespace SlopeSources

set_option genInjectivity false in
/-- Exact provenance equations for retained slope-kernel input tables and computed stage caches. -/
structure Laws
    (values : DependentVector fun index : Fin count => DependentVector fun side : Fin 2 =>
      Quotient.Values ((transverses index) side) ((pivots index) side)
        ((transverseDerivatives index) side) ((pivotDerivatives index) side) (spans index side))
    (floors : VectorData (VectorData Rational 2) count)
    (radii factors : VectorData Rational count) : Prop where
  /-- Each chosen axis matches the strict source cell. -/
  axes_eq : ∀ index, axes index = (cells index).axis
  /-- Each pivot table matches its chosen edge coordinate. -/
  pivots_eq : ∀ index side, (pivots index) side =
    if axes index then (prepared index side).edge.imagPart else (prepared index side).edge.realPart
  /-- Each transverse table matches its chosen edge coordinate. -/
  transverses_eq : ∀ index side, (transverses index) side =
    if axes index then -(prepared index side).edge.realPart else (prepared index side).edge.imagPart
  /-- Each pivot derivative matches the formal derivative of the pivot table. -/
  pivotDerivatives_eq : ∀ index side,
    (pivotDerivatives index) side = Dense.Derivative.derivative ((pivots index) side)
  /-- Each transverse derivative matches the formal derivative of the transverse table. -/
  transverseDerivatives_eq : ∀ index side,
    (transverseDerivatives index) side = Dense.Derivative.derivative ((transverses index) side)
  /-- The source floor remains the original strict certificate's actual squared reading. -/
  cellFloor_eq : ∀ index, (floors index) 0 = (cells index).pivotCertificate.squaredFloor
  /-- The target floor retains the actual chosen-coordinate endpoint minimum. -/
  chordFloor_eq : ∀ index, (floors index) 1 =
    min ((if axes index then (first index).im else (first index).re) ^ 2)
      ((if axes index then (last index).im else (last index).re) ^ 2)
  /-- Each stored radius is derived from the same retained source quotient bound and floor. -/
  radius_eq : ∀ index, radii index =
    Path.HalfPlane.ratioRadius ((values.get index).get 0).numeratorBounds ((floors index) 0)
  /-- Each stored normalization factor is the reciprocal of twice that same radius. -/
  factor_eq : ∀ index, factors index = 1 / (2 * radii index)

end SlopeSources

set_option genInjectivity false in
/-- Original slope tables own one ordered bank of genuine quotient bounds and common kernel sources.

The structure retains five computed stages together with their exact provenance
equations in `laws`. Its original prepared curves, strict source cells,
selected coefficient and derivative tables remain indices with their actual
provenance. Every finite bound and source is constructed on those same tables;
no output or count relation is a field.
-/
structure SlopeSources where
  /-- The same retained four-Horner/two-Taylor bank without refolding its input tables. -/
  values : DependentVector fun index : Fin count => DependentVector fun side : Fin 2 =>
    Quotient.Values ((transverses index) side) ((pivots index) side)
      ((transverseDerivatives index) side) ((pivotDerivatives index) side) (spans index side)
  /-- The original source/chord floor table from its retained computed stage. -/
  floors : VectorData (VectorData Rational 2) count
  /-- The source-derived common radius table without repeating bound arithmetic. -/
  radii : VectorData Rational count
  /-- The same cached reciprocal normalization factors. -/
  factors : VectorData Rational count
  /-- The retained original symmetric circle sources on their actual cached signed endpoints. -/
  sources : DependentVector fun index : Fin count => RefinementProgram.AffineSource Circle.kernel
    ⟨-radii index, radii index⟩ 1
    (1 + 2 * ((-radii index) ^ 2 + (radii index - -radii index) ^ 2))
    (4 * (radii index - -radii index) ^ 2)
  /-- Exact provenance equations for every retained input table and computed stage cache. -/
  laws : SlopeSources.Laws curves spans prepared cells first last axes pivots transverses
    pivotDerivatives transverseDerivatives values floors radii factors

namespace SlopeSources

section Projections

variable {curves spans prepared cells first last axes pivots transverses
  pivotDerivatives transverseDerivatives}
  (actual : SlopeSources curves spans prepared cells first last axes pivots transverses
    pivotDerivatives transverseDerivatives)

include actual

/-- Each chosen axis matches the strict source cell. -/
theorem axes_original : ∀ index, axes index = (cells index).axis :=
  actual.laws.axes_eq

/-- Each pivot table matches its chosen edge coordinate. -/
theorem pivots_original : ∀ index side, (pivots index) side =
    if axes index then (prepared index side).edge.imagPart else (prepared index side).edge.realPart :=
  actual.laws.pivots_eq

/-- Each transverse table matches its chosen edge coordinate. -/
theorem transverses_original : ∀ index side, (transverses index) side =
    if axes index then -(prepared index side).edge.realPart else (prepared index side).edge.imagPart :=
  actual.laws.transverses_eq

/-- Each pivot derivative matches the formal derivative of the pivot table. -/
theorem pivotDerivatives_original : ∀ index side,
    (pivotDerivatives index) side = Dense.Derivative.derivative ((pivots index) side) :=
  actual.laws.pivotDerivatives_eq

/-- Each transverse derivative matches the formal derivative of the transverse table. -/
theorem transverseDerivatives_original : ∀ index side,
    (transverseDerivatives index) side = Dense.Derivative.derivative ((transverses index) side) :=
  actual.laws.transverseDerivatives_eq

/-- The source floor remains the original strict certificate's actual squared reading. -/
theorem sourceFloor_original : ∀ index, (actual.floors index) 0 = (cells index).pivotCertificate.squaredFloor :=
  actual.laws.cellFloor_eq

/-- The target floor retains the actual chosen-coordinate endpoint minimum. -/
theorem targetFloor_original : ∀ index, (actual.floors index) 1 =
    min ((if axes index then (first index).im else (first index).re) ^ 2)
      ((if axes index then (last index).im else (last index).re) ^ 2) :=
  actual.laws.chordFloor_eq

/-- Each stored radius is derived from the same retained source quotient bound and floor. -/
theorem radius_original : ∀ index, actual.radii index =
    Path.HalfPlane.ratioRadius ((actual.values.get index).get 0).numeratorBounds ((actual.floors index) 0) :=
  actual.laws.radius_eq

/-- Each stored normalization factor is the reciprocal of twice that same radius. -/
theorem factor_original : ∀ index, actual.factors index = 1 / (2 * actual.radii index) :=
  actual.laws.factor_eq

end Projections

/-- Construct only the missing quotient, floor, radius, factor and symmetric-source stages once.

The supplied coefficient and formal derivative tables are retained original
objects. Their actual preparation/cell provenance and cached physical floors
remain certified. The construction follows that field order and creates no
preparation, target program, output, observation or whole fold.
-/
def ofCaches
    (axesOriginal : ∀ index, axes index = (cells index).axis)
    (pivotsOriginal : ∀ index side, (pivots index) side =
      if axes index then (prepared index side).edge.imagPart else (prepared index side).edge.realPart)
    (transversesOriginal : ∀ index side, (transverses index) side =
      if axes index then -(prepared index side).edge.realPart else (prepared index side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ index side,
      (pivotDerivatives index) side = Dense.Derivative.derivative ((pivots index) side))
    (transverseDerivativesOriginal : ∀ index side,
      (transverseDerivatives index) side = Dense.Derivative.derivative ((transverses index) side))
    (sourceFloors targetFloors : Fin count → Rational)
    (sourceFloorsOriginal : ∀ index, sourceFloors index = (cells index).pivotCertificate.squaredFloor)
    (targetFloorsOriginal : ∀ index, targetFloors index =
      min ((if axes index then (first index).im else (first index).re) ^ 2)
        ((if axes index then (last index).im else (last index).re) ^ 2)) :
    SlopeSources curves spans prepared cells first last axes pivots transverses
      pivotDerivatives transverseDerivatives := by
  let values := DependentVector.ofFn (fun index : Fin count => DependentVector.ofFn (fun side : Fin 2 =>
    Quotient.Values.ofPolynomials ((transverses index) side) ((pivots index) side)
      ((transverseDerivatives index) side) ((pivotDerivatives index) side) (spans index side)))
  let floors := vectorOfFn (fun index : Fin count => vectorOfFn (fun side : Fin 2 =>
    if side = 0 then sourceFloors index else targetFloors index))
  let radii := vectorOfFn (fun index : Fin count =>
    Path.HalfPlane.ratioRadius ((values.get index).get 0).numeratorBounds ((floors index) 0))
  let factors := vectorOfFn (fun index : Fin count => 1 / (2 * radii index))
  let sources := DependentVector.ofFn (fun index : Fin count => Circle.Source.interval (-radii index) (radii index))
  refine ⟨values, floors, radii, factors, sources,
    ⟨axesOriginal, pivotsOriginal, transversesOriginal, pivotDerivativesOriginal,
      transverseDerivativesOriginal, ?_, ?_, fun index => vectorOfFn_apply _ index,
      fun index => vectorOfFn_apply _ index⟩⟩
  · intro index
    dsimp only [floors]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, ite_eq_left (rfl : (0 : Fin 2) = 0)]
    exact sourceFloorsOriginal index
  · intro index
    dsimp only [floors]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact targetFloorsOriginal index

end SlopeSources

section RadialSources

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms cuts)

variable
  {curve : RationalCurve} {interval : Interval.Bounds}
  (original : Prepared curve interval.lower interval.upper)
  (cell : Path.HalfPlane original.edge interval)
  (firstPoint lastPoint : Canonical)
  (firstOriginal : firstPoint = curve.point interval.lower)
  (lastOriginal : lastPoint = curve.point interval.upper)
  (domain : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
  (target : RationalCurve) (targetOriginal : target = Line.segment firstPoint lastPoint)
  (chord : Prepared target 0 1) (pivot : CoordinatePolynomial)
  (pivotOriginal : pivot = if cell.axis then chord.edge.imagPart else chord.edge.realPart)
  (minimum ceiling : Rational)
  (minimumOriginal : minimum = min
    ((if cell.axis then firstPoint.im else firstPoint.re) ^ 2)
    ((if cell.axis then lastPoint.im else lastPoint.re) ^ 2))
  (ceilingOriginal : ceiling = firstPoint.normSq + lastPoint.normSq)
  (reciprocal : Rational) (block : Nat)
  (reciprocalOriginal : reciprocal = ceiling⁻¹)
  (blockOriginal : block = Purelib.Data.Rat.Geometric.Contraction.block minimum ceiling)
  (partition : AxisPartition 0 1 (cuts firstPoint lastPoint))
  (targetView : { value : RationalCurve // value = target })

/-- Genuine source-cell geometry constructs radial programs on the same retained physical endpoint chord.

The original physical point and domain witnesses derive the cached minimum's
positive endpoint-square bounds and same coordinate sign. The original
segment law gives its true whole norm bounds, then the one intrinsic radial
factory retains the supplied chord, partition, reciprocal and block while
constructing each missing row/program/head once. No target admission,
scanner count or source-output relation is supplied.
-/
def halfPlane_segment_cellPrograms : CellPrograms target firstPoint lastPoint 1 partition := by
  have floor := original.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
    firstPoint lastPoint firstOriginal lastOriginal
    (domain interval.lower ⟨Basic.le_refl _, interval.valid⟩)
    (domain interval.upper ⟨interval.valid, Basic.le_refl _⟩) minimum minimumOriginal
  have norms (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      minimum ≤ (chord.position 1 time).norm ∧ (chord.position 1 time).norm ≤ ceiling := by
    have actual := segment_interval_norm_bounds target firstPoint lastPoint targetOriginal chord cell.axis pivot
      pivotOriginal minimum ceiling floor.1.le floor.2.1 floor.2.2.1 floor.2.2.2.le ceilingOriginal 0 1
      (by constructor <;> decide) (by constructor <;> decide) chord time lower upper
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
    exact actual
  exact CellPrograms.ofBounds target firstPoint lastPoint targetOriginal 1 partition targetView chord
    minimum ceiling reciprocal block floor.1 norms reciprocalOriginal blockOriginal

/-- The geometry-derived supplier is the original radial factory on all the same retained cache inputs.

The independently retained positive floor and whole-norm certificates may
be used to name its original construction. Only proof arguments differ;
all original curve, preparation, partition and scalar cache data are the
same values, so no radial program or output is reconstructed by adoption.
-/
theorem halfPlane_segment_cellPrograms_original (positive : 0 < minimum)
    (norms : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      minimum ≤ (chord.position 1 time).norm ∧ (chord.position 1 time).norm ≤ ceiling) :
    halfPlane_segment_cellPrograms original cell firstPoint lastPoint firstOriginal lastOriginal domain
      target targetOriginal chord pivot pivotOriginal minimum ceiling minimumOriginal ceilingOriginal
      reciprocal block reciprocalOriginal blockOriginal partition targetView =
    CellPrograms.ofBounds target firstPoint lastPoint targetOriginal 1 partition targetView chord
      minimum ceiling reciprocal block positive norms reciprocalOriginal blockOriginal := by
  dsimp only [halfPlane_segment_cellPrograms]

end RadialSources

section SegmentSources

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Data.Rat.Geometric

variable
  (sourceCurves : Fin count → RationalCurve) (sourceIntervals : Fin count → Interval.Bounds)
  (originals : ∀ index, Prepared (sourceCurves index)
    (sourceIntervals index).lower (sourceIntervals index).upper)
  (sourceCells : ∀ index, Path.HalfPlane (originals index).edge (sourceIntervals index))
  (firstPoints lastPoints : Fin count → Canonical)
  (firstOriginal : ∀ index, firstPoints index = (sourceCurves index).point (sourceIntervals index).lower)
  (lastOriginal : ∀ index, lastPoints index = (sourceCurves index).point (sourceIntervals index).upper)
  (domains : ∀ index time, (sourceIntervals index).Contains time →
    (sourceCurves index).denominatorAt time ≠ 0)
  (targetCurves : Fin count → RationalCurve)
  (targetOriginal : ∀ index, targetCurves index = Line.segment (firstPoints index) (lastPoints index))
  (chords : ∀ index, Prepared (targetCurves index) 0 1)
  (targetPivots : Fin count → CoordinatePolynomial)
  (pivotOriginal : ∀ index, targetPivots index =
    if (sourceCells index).axis then (chords index).edge.imagPart else (chords index).edge.realPart)
  (minima ceilings : Fin count → Rational)
  (minimumOriginal : ∀ index, minima index = min
    ((if (sourceCells index).axis then (firstPoints index).im else (firstPoints index).re) ^ 2)
    ((if (sourceCells index).axis then (lastPoints index).im else (lastPoints index).re) ^ 2))
  (ceilingOriginal : ∀ index, ceilings index = (firstPoints index).normSq + (lastPoints index).normSq)
  (expressions : Fin count → RationalPolynomial)
  (expressionOriginal : ∀ index, expressions index =
    Line.turningExpression (firstPoints index) (lastPoints index) 1 0 1)
  (numeratorBounds : Fin count → Rational)
  (numeratorOriginal : ∀ index, numeratorBounds index =
    ((1 - 0) * ((firstPoints index).re * (lastPoints index).im - (firstPoints index).im * (lastPoints index).re)) ^ 2)
  (reciprocals : Fin count → Rational) (reciprocalOriginal : ∀ index, reciprocals index = (ceilings index)⁻¹)
  (scaledNumerators residuals : Fin count → ScalarPolynomial)
  (scaledOriginal : ∀ index, scaledNumerators index = Basic.scale (reciprocals index)
    (expressions index).numerator)
  (residualOriginal : ∀ index, residuals index = Reciprocal.residual
    (expressions index).denominator (reciprocals index))
  (blocks : Fin count → Nat)
  (blockOriginal : ∀ index, blocks index = Contraction.block (minima index) (ceilings index))

set_option genInjectivity false in
/-- The original ordered whole-chord programs, source views and completed heads share their actual provenance.

This structure retains the original program vector, its genuine physical
constructor equations, the same RationalSource views and their complete
cache-adopter equations, then the actual output heads. Physical source
cells/domains and all quotient tables remain original indices; no target
admission, source reading or scanner count is a field.
-/
structure SegmentSources where
  /-- The same original whole endpoint-chord program vector. -/
  programs : VectorData RefinementProgram count
  /-- Each whole program retains its original physical-cell constructor and all actual cached quotient arguments. -/
  program_original : ∀ index,
    segmentProgramOriginal (originals index) (sourceCells index)
      ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
          targetPivots index, minima index⟩,
        ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
          pivotOriginal index, minimumOriginal index⟩⟩
      ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
        numeratorBounds index, numeratorOriginal index⟩
      ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
        ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
      (programs index)
  /-- The complete original RationalSource views without rebuilding their programs or quotient fields. -/
  sources : DependentVector fun index : Fin count =>
    RefinementProgram.RationalSource (expressions index) (minima index) (ceilings index) (numeratorBounds index)
      (halfPlane_segment_bounds (originals index) (sourceCells index)
        ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
            targetPivots index, minima index⟩,
          ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
            pivotOriginal index, minimumOriginal index⟩⟩
        ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
          numeratorBounds index, numeratorOriginal index⟩)
  /-- Each original source view retains the complete source-adopter construction on the same saved program. -/
  source_original : ∀ index, sources.get index = halfPlane_segment_source (originals index) (sourceCells index)
    ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
        targetPivots index, minima index⟩,
      ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
        pivotOriginal index, minimumOriginal index⟩⟩
    ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
      numeratorBounds index, numeratorOriginal index⟩
    ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
      ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
    (programs index) (program_original index)
  /-- The retained original head vector without requesting another output. -/
  heads : VectorData CoherentNamed count
  /-- Every saved head keeps its actual original program-output provenance. -/
  head_original : ∀ index, heads index = (programs index).output

namespace SegmentSources

/-- Adopt all three completed original arrays in their original field order without any factory replay. -/
def ofCaches (programs : VectorData RefinementProgram count)
    (programsOriginal : ∀ index, segmentProgramOriginal (originals index) (sourceCells index)
      ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
          targetPivots index, minima index⟩,
        ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
          pivotOriginal index, minimumOriginal index⟩⟩
      ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
        numeratorBounds index, numeratorOriginal index⟩
      ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
        ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
      (programs index))
    (sources : DependentVector fun index : Fin count =>
      RefinementProgram.RationalSource (expressions index) (minima index) (ceilings index) (numeratorBounds index)
        (halfPlane_segment_bounds (originals index) (sourceCells index)
          ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
              targetPivots index, minima index⟩,
            ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
              pivotOriginal index, minimumOriginal index⟩⟩
          ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
            numeratorBounds index, numeratorOriginal index⟩))
    (sourcesOriginal : ∀ index, sources.get index = halfPlane_segment_source (originals index) (sourceCells index)
      ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
          targetPivots index, minima index⟩,
        ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
          pivotOriginal index, minimumOriginal index⟩⟩
      ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
        numeratorBounds index, numeratorOriginal index⟩
      ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
        ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
      (programs index) (programsOriginal index))
    (heads : VectorData CoherentNamed count) (headsOriginal : ∀ index, heads index = (programs index).output) :
    SegmentSources sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints firstOriginal
      lastOriginal domains
      targetCurves targetOriginal chords targetPivots pivotOriginal minima ceilings minimumOriginal ceilingOriginal
      expressions expressionOriginal numeratorBounds numeratorOriginal reciprocals reciprocalOriginal
      scaledNumerators residuals scaledOriginal residualOriginal blocks blockOriginal :=
  ⟨programs, programsOriginal, sources, sourcesOriginal, heads, headsOriginal⟩

/-- Construct the missing original program, source-view and output-head stages once in that order.

Every reciprocal, scaled numerator, residual and block is already retained
outside the entry factories. Original physical cells derive genuine bounds
and admissions through the existing program/source operations. The result
uses the same ofCaches branch as adoption of completed original arrays.
-/
def prepare : SegmentSources sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints firstOriginal
  lastOriginal domains
      targetCurves targetOriginal chords targetPivots pivotOriginal minima ceilings minimumOriginal ceilingOriginal
      expressions expressionOriginal numeratorBounds numeratorOriginal reciprocals reciprocalOriginal
      scaledNumerators residuals scaledOriginal residualOriginal blocks blockOriginal := by
  let programs := vectorOfFn (fun index : Fin count => halfPlane_segment_program (originals index) (sourceCells index)
    ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
        targetPivots index, minima index⟩,
      ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
        pivotOriginal index, minimumOriginal index⟩⟩
    ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
      numeratorBounds index, numeratorOriginal index⟩
    ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
      ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩)
  let sources := DependentVector.ofFn (fun index : Fin count => halfPlane_segment_source (originals index)
    (sourceCells index)
    ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
        targetPivots index, minima index⟩,
      ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
        pivotOriginal index, minimumOriginal index⟩⟩
    ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
      numeratorBounds index, numeratorOriginal index⟩
    ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
      ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
    (programs index) (vectorOfFn_apply _ index))
  let heads := vectorOfFn (fun index : Fin count => (programs index).output)
  exact ofCaches sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints firstOriginal
    lastOriginal domains
      targetCurves targetOriginal chords targetPivots pivotOriginal minima ceilings minimumOriginal ceilingOriginal
      expressions expressionOriginal numeratorBounds numeratorOriginal reciprocals reciprocalOriginal
      scaledNumerators residuals scaledOriginal residualOriginal blocks blockOriginal programs (fun index =>
        vectorOfFn_apply _ index)
    sources (fun index => DependentVector.ofFn_get _ index) heads (fun index => vectorOfFn_apply _ index)

variable {sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints firstOriginal lastOriginal domains
  targetCurves targetOriginal chords targetPivots pivotOriginal minima ceilings minimumOriginal ceilingOriginal
  expressions expressionOriginal numeratorBounds numeratorOriginal reciprocals reciprocalOriginal
  scaledNumerators residuals scaledOriginal residualOriginal blocks blockOriginal}

variable (actual : SegmentSources sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints
  firstOriginal lastOriginal domains
      targetCurves targetOriginal chords targetPivots pivotOriginal minima ceilings minimumOriginal ceilingOriginal
      expressions expressionOriginal numeratorBounds numeratorOriginal reciprocals reciprocalOriginal
      scaledNumerators residuals scaledOriginal residualOriginal blocks blockOriginal)

/-- The source view's program is the same original saved whole-chord program. -/
theorem source_program (index : Fin count) : (actual.sources.get index).program = actual.programs index := by
  rewrite [actual.source_original index]
  exact halfPlane_segment_source_program (originals index) (sourceCells index)
    ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
        targetPivots index, minima index⟩,
      ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
        pivotOriginal index, minimumOriginal index⟩⟩
    ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
      numeratorBounds index, numeratorOriginal index⟩
    ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
      ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
    (actual.programs index) (actual.program_original index)

/-- Genuine retained source bounds and original derivatives derive each whole-chord admission internally. -/
theorem admitted (index : Fin count) :
    (actual.programs index).Admits ((chords index).turningCoefficient 1) := by
  have meaning := halfPlane_segment_source_admitted (originals index) (sourceCells index)
    ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
        targetPivots index, minima index⟩,
      ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
        pivotOriginal index, minimumOriginal index⟩⟩
    ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
      numeratorBounds index, numeratorOriginal index⟩
    (actual.sources.get index)
  rewrite [actual.source_program index] at meaning
  exact meaning

/-- Cache adoption preserves the complete three original supplied arrays exactly.

Only the exact tuple is formed. The program vector, complete quotient-source
views and completed head vector are the original inputs, without any source,
output or array factory in this readback.
-/
theorem ofCaches_original (programs : VectorData RefinementProgram count)
    (programsOriginal : ∀ index, segmentProgramOriginal (originals index) (sourceCells index)
      ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
          targetPivots index, minima index⟩,
        ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
          pivotOriginal index, minimumOriginal index⟩⟩
      ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
        numeratorBounds index, numeratorOriginal index⟩
      ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
        ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
      (programs index))
    (sources : DependentVector fun index : Fin count =>
      RefinementProgram.RationalSource (expressions index) (minima index) (ceilings index) (numeratorBounds index)
        (halfPlane_segment_bounds (originals index) (sourceCells index)
          ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
              targetPivots index, minima index⟩,
            ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
              pivotOriginal index, minimumOriginal index⟩⟩
          ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
            numeratorBounds index, numeratorOriginal index⟩))
    (sourcesOriginal : ∀ index, sources.get index = halfPlane_segment_source (originals index) (sourceCells index)
      ⟨⟨firstPoints index, lastPoints index, targetCurves index, chords index,
          targetPivots index, minima index⟩,
        ⟨firstOriginal index, lastOriginal index, domains index, targetOriginal index,
          pivotOriginal index, minimumOriginal index⟩⟩
      ⟨ceilings index, ceilingOriginal index, expressions index, expressionOriginal index,
        numeratorBounds index, numeratorOriginal index⟩
      ⟨⟨reciprocals index, scaledNumerators index, residuals index, blocks index⟩,
        ⟨reciprocalOriginal index, scaledOriginal index, residualOriginal index, blockOriginal index⟩⟩
      (programs index) (programsOriginal index))
    (heads : VectorData CoherentNamed count) (headsOriginal : ∀ index, heads index = (programs index).output) :
    let adopted := ofCaches sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints firstOriginal
      lastOriginal domains
      targetCurves targetOriginal chords targetPivots pivotOriginal minima ceilings minimumOriginal ceilingOriginal
      expressions expressionOriginal numeratorBounds numeratorOriginal reciprocals reciprocalOriginal
      scaledNumerators residuals scaledOriginal residualOriginal blocks blockOriginal programs programsOriginal
        sources sourcesOriginal heads headsOriginal
    adopted.programs = programs ∧ adopted.sources = sources ∧ adopted.heads = heads := by
  constructor
  · dsimp only [ofCaches, SegmentSources.programs]
  · constructor
    · dsimp only [ofCaches, SegmentSources.sources]
    · dsimp only [ofCaches, SegmentSources.heads]

end SegmentSources

end SegmentSources

section QuadraticRadialSources

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms cuts)

variable
  {curve : RationalCurve} {interval : Interval.Bounds}
  (original : Prepared curve interval.lower interval.upper)
  (cell : Path.HalfPlane original.edge interval)
  (firstPoint lastPoint : Canonical)
  (firstOriginal : firstPoint = curve.point interval.lower)
  (lastOriginal : lastPoint = curve.point interval.upper)
  (domain : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
  (target : RationalCurve) (targetOriginal : target = Line.segment firstPoint lastPoint)
  (chord : Prepared target 0 1) (pivot : CoordinatePolynomial)
  (pivotOriginal : pivot = if cell.axis then chord.edge.imagPart else chord.edge.realPart)
  (minimum : Rational)
  (minimumOriginal : minimum = min
    ((if cell.axis then firstPoint.im else firstPoint.re) ^ 2)
    ((if cell.axis then lastPoint.im else lastPoint.re) ^ 2))
  (parameter : Rational) (positive : 0 < parameter)
  (ceiling : Rational)
  (ceilingOriginal : ceiling =
    (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter).norm +
      (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter).norm)
  (reciprocal : Rational) (block : Nat)
  (reciprocalOriginal : reciprocal = ceiling⁻¹)
  (blockOriginal : block =
    Purelib.Data.Rat.Geometric.Contraction.block (min 1 parameter * minimum) ceiling)
  (partition : AxisPartition 0 1 (cuts firstPoint lastPoint))
  (targetView : { value : RationalCurve // value = target })

/-- Adopt a complete radial-cell bank or construct its missing positive-parameter sources from the original strict cell.

The supplied whole chord, endpoint domain, pivot and scalar caches remain
original. Only the absent branch derives the weighted norm floor and calls
the existing radial factory. A supplied bank is returned before any missing
preparation, expression, programme or head is constructed.
-/
def quadratic_halfPlane_segment_cellPrograms
    (cached : Option (CellPrograms target firstPoint lastPoint parameter partition)) :
    CellPrograms target firstPoint lastPoint parameter partition :=
  match cached with
  | some actual => actual
  | none => by
    have endpoint := original.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
      firstPoint lastPoint firstOriginal lastOriginal
      (domain interval.lower ⟨Basic.le_refl _, interval.valid⟩)
      (domain interval.upper ⟨interval.valid, Basic.le_refl _⟩) minimum minimumOriginal
    have floorPositive := Arithmetic.mul_pos_direct
      (Basic.lt_min (by decide : (0 : Rational) < 1) positive) endpoint.1
    have norms (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
        min 1 parameter * minimum ≤ (chord.position parameter time).norm ∧
          (chord.position parameter time).norm ≤ ceiling := by
      rewrite [ceilingOriginal]
      exact quadratic_halfPlane_segment_norm original cell
        ⟨⟨firstPoint, lastPoint, target, chord, pivot, minimum⟩,
          ⟨firstOriginal, lastOriginal, domain, targetOriginal, pivotOriginal, minimumOriginal⟩⟩
        parameter positive time lower upper
    exact CellPrograms.ofBounds target firstPoint lastPoint targetOriginal parameter partition targetView chord
      (min 1 parameter * minimum) ceiling reciprocal block floorPositive norms reciprocalOriginal blockOriginal

/-- The complete supplied radial bank is the exact returned value, including all original cell caches. -/
theorem quadratic_halfPlane_segment_cellPrograms_some
    (cached : CellPrograms target firstPoint lastPoint parameter partition) :
    quadratic_halfPlane_segment_cellPrograms original cell firstPoint lastPoint firstOriginal lastOriginal domain
      target targetOriginal chord pivot pivotOriginal minimum minimumOriginal parameter positive ceiling ceilingOriginal
      reciprocal block reciprocalOriginal blockOriginal partition targetView (some cached) = cached := by rfl

/-- The absent branch uses precisely the original radial factory with the retained weighted bounds and scalar caches. -/
theorem quadratic_halfPlane_segment_cellPrograms_none
    (floorPositive : 0 < min 1 parameter * minimum)
    (norms : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      min 1 parameter * minimum ≤ (chord.position parameter time).norm ∧
        (chord.position parameter time).norm ≤ ceiling) :
    quadratic_halfPlane_segment_cellPrograms original cell firstPoint lastPoint firstOriginal lastOriginal domain
      target targetOriginal chord pivot pivotOriginal minimum minimumOriginal parameter positive ceiling ceilingOriginal
      reciprocal block reciprocalOriginal blockOriginal partition targetView none =
    CellPrograms.ofBounds target firstPoint lastPoint targetOriginal parameter partition targetView chord
      (min 1 parameter * minimum) ceiling reciprocal block floorPositive norms reciprocalOriginal blockOriginal := by
  rfl

/-- The complete factory equation distinguishes direct cache adoption from missing-bank construction. -/
theorem quadratic_halfPlane_segment_cellPrograms_factory
    (cached : Option (CellPrograms target firstPoint lastPoint parameter partition))
    (floorPositive : 0 < min 1 parameter * minimum)
    (norms : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      min 1 parameter * minimum ≤ (chord.position parameter time).norm ∧
        (chord.position parameter time).norm ≤ ceiling) :
    quadratic_halfPlane_segment_cellPrograms original cell firstPoint lastPoint firstOriginal lastOriginal domain
      target targetOriginal chord pivot pivotOriginal minimum minimumOriginal parameter positive ceiling ceilingOriginal
      reciprocal block reciprocalOriginal blockOriginal partition targetView cached =
    match cached with
    | some actual => actual
    | none => CellPrograms.ofBounds target firstPoint lastPoint targetOriginal parameter partition targetView chord
        (min 1 parameter * minimum) ceiling reciprocal block floorPositive norms reciprocalOriginal blockOriginal := by
  cases cached <;> rfl

/-- Every newly constructed physical cell is the exact restriction of the supplied original whole preparation. -/
theorem quadratic_halfPlane_segment_cellPrograms_physical (entry : Fin partition.count) :
    ((quadratic_halfPlane_segment_cellPrograms original cell firstPoint lastPoint firstOriginal lastOriginal domain
      target targetOriginal chord pivot pivotOriginal minimum minimumOriginal parameter positive ceiling ceilingOriginal
      reciprocal block reciprocalOriginal blockOriginal partition targetView none).get entry).physical =
      chord.restrict (Line.Radial.cellAt partition entry).lower (Line.Radial.cellAt partition entry).upper := by
  apply CellPrograms.ofBounds_physical

end QuadraticRadialSources

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end
