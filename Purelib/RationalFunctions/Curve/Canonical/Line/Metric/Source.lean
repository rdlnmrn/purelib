module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Program
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Tactic.Ring

/-!
# Original positive-Gram diamond source banks

The supplied metric image curves and preparations retain their parents.
Actual axis partitions and rational coefficient tables construct every
original whole and piece source in its own determinant parameter.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Geometry.Projective.Homography
open Radial

namespace MetricSources

/-- An actual affine-interval expression retains its exact quotient caches, constructed program and completed head.

The original endpoint and parameter values remain indices. The stored
RationalSource keeps its real reciprocal, polynomial residual and finite
contraction schedule; the final head is that same program's output.
-/
abbrev IntervalSource (first last : Canonical) (parameter initial terminal lower upper : Rational) :=
  Σ expression : { value : RationalPolynomial // value = turningExpression first last parameter initial terminal },
    Σ' bounds : RefinementProgram.RationalBounds expression.val lower upper
        (((terminal - initial) * (first.re * last.im - first.im * last.re)) ^ 2),
      Σ source : RefinementProgram.RationalSource expression.val lower upper
          (((terminal - initial) * (first.re * last.im - first.im * last.re)) ^ 2) bounds,
        { output : CoherentNamed // output = source.program.output }

namespace IntervalSource

variable {first last : Canonical} {parameter initial terminal lower upper : Rational}

/-- Read the same stored original affine coefficient table. -/
def expression (source : IntervalSource first last parameter initial terminal lower upper) : RationalPolynomial :=
  source.1.val

/-- Read the actual retained rational program without invoking its producer again. -/
def program (source : IntervalSource first last parameter initial terminal lower upper) : RefinementProgram :=
  source.2.2.1.program

/-- Read the same completed original output head. -/
def head (source : IntervalSource first last parameter initial terminal lower upper) : CoherentNamed :=
  source.2.2.2.val

/-- The retained coefficient table belongs to the same original endpoints and oriented interval. -/
theorem expression_original (source : IntervalSource first last parameter initial terminal lower upper) :
    source.expression = turningExpression first last parameter initial terminal := source.1.property

/-- The complete stored output is the output of that exact retained program. -/
theorem head_original (source : IntervalSource first last parameter initial terminal lower upper) :
    source.head = source.program.output := source.2.2.2.property

/-- Genuine original rational bounds and the supplied curve differential admit the same retained turning source. -/
theorem admitted (source : IntervalSource first last parameter initial terminal lower upper)
    (curve : RationalCurve) (original : curve = segment first last)
    (prepared : Prepared curve initial terminal) :
    source.program.Admits (prepared.turningCoefficient parameter) := by
  apply source.2.2.1.admitted.congr
  intro time start stop
  have norm := (source.2.1.1).trans_le (source.2.1.2.2 time start stop).1
  change 0 < Evaluation.scalarEval time source.expression.denominator at norm
  rewrite [turningExpression_norm curve first last original prepared parameter source.expression
    source.expression_original time] at norm
  exact turningExpression_coefficient curve first last original prepared parameter source.expression
    source.expression_original time norm.ne'

end IntervalSource

/-- Build an interval table and output once using the supplied shared reciprocal and contraction block. -/
private def intervalSource (first last : Canonical)
    (parameter initial terminal lower upper reciprocal : Rational)
    (block : Nat) (reciprocalOriginal : reciprocal = upper⁻¹)
    (blockOriginal : block = Geometric.Contraction.block lower upper)
    (expression : RationalPolynomial)
    (expressionOriginal : expression = turningExpression first last parameter initial terminal)
    (bounds : RefinementProgram.RationalBounds expression lower upper
      (((terminal - initial) * (first.re * last.im - first.im * last.re)) ^ 2)) :
    IntervalSource first last parameter initial terminal lower upper :=
  let scaled := Basic.scale reciprocal expression.numerator
  let residual := Reciprocal.residual expression.denominator reciprocal
  let program := RefinementProgram.ofRationalCaches expression lower upper
    (((terminal - initial) * (first.re * last.im - first.im * last.re)) ^ 2) reciprocal
    bounds reciprocalOriginal scaled residual rfl rfl block blockOriginal
  let source := RefinementProgram.RationalSource.ofCaches expression lower upper
    (((terminal - initial) * (first.re * last.im - first.im * last.re)) ^ 2) bounds reciprocal
    reciprocalOriginal scaled residual rfl rfl block blockOriginal program rfl
  let output := program.output
  ⟨⟨expression, expressionOriginal⟩, bounds, source,
    ⟨output, (congrArg RefinementProgram.output (RefinementProgram.RationalSource.ofCaches_program
      expression lower upper _ bounds reciprocal reciprocalOriginal scaled residual rfl rfl block blockOriginal
      program rfl)).symm⟩⟩

/-- The original canonical side is L1-normalized on its entire actual closed unit interval. -/
private theorem side_normalized (side : Quadrant) (time : Rational) (start : 0 ≤ time) (stop : time ≤ 1) :
    Fraction.abs ((diamondSide side).point time).re + Fraction.abs ((diamondSide side).point time).im = 1 := by
  let point : Point Rational := ⟨((diamondSide side).point time).re, ((diamondSide side).point time).im⟩
  have invariant : Fraction.abs (Quadrant.unrotate side point).x + Fraction.abs (Quadrant.unrotate side point).y =
      Fraction.abs point.x + Fraction.abs point.y := by
    have cases : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 :=
      (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) side
    rcases cases with rfl | rfl | rfl | rfl
    all_goals simp only [Quadrant.unrotate_zero, Quadrant.unrotate_one, Quadrant.unrotate_two,
      Quadrant.unrotate_three, Bounds.Abs.abs_neg_direct, -eq_self, -iff_self]
    all_goals ring1
  have coordinates := congrArg (fun value : Point Rational => Fraction.abs value.x + Fraction.abs value.y)
    (diamondSide_local side time)
  rewrite [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct stop),
    Bounds.Abs.abs_of_nonnegative start] at coordinates
  exact invariant.symm.trans (coordinates.trans (by ring1))

/-- The supplied first-axis Gram map sends each original axis to its actual metric-turn endpoint. -/
private theorem vertex_metric (form : Gram Rational) (map : Matrix2.Invertible Rational)
    (original : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩) (side : Quadrant) :
    Diamond.imageVertices map.matrix side =
      metricPoint form ⟨1, 0⟩ ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩ := by
  rewrite [Diamond.imageVertices_at]
  apply Basic.ext <;> dsimp only [transform, metricPoint, Gram.turn, Gram.pairing,
    Point.Determinant.positionDeterminant] <;> rewrite [original] <;> ring1

/-- The same supplied Gram map has strictly positive determinant from its original first principal minor. -/
private theorem map_positive (form : Gram Rational) (positive : form.Positive)
    (map : Matrix2.Invertible Rational) (original : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩) :
    0 < map.matrix.determinant := by
  rewrite [original]
  change 0 < form.matrix.a * 1 - form.matrix.b * 0
  exact positive.1.trans_eq (by ring1)

/-- Original image vertex and curve equations retain exactly the supplied metric-image segment owner. -/
private theorem curve_metric (form : Gram Rational) (map : Matrix2.Invertible Rational)
    (original : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (vertices : VectorData Canonical 4)
    (verticesOriginal : ∀ side, vertices side = Diamond.imageVertices map.matrix side)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (side : Quadrant) : curves side = metricSegment form ⟨1, 0⟩
      ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩ := by
  refine (curvesOriginal side).trans ?_
  dsimp only [metricSegment]
  exact congrArg₂ segment ((verticesOriginal side).trans (vertex_metric form map original side))
    ((verticesOriginal (Quadrant.next side)).trans (vertex_metric form map original (Quadrant.next side)))

/-- The supplied original image preparation reads the same actual metric turn at every physical diamond time. -/
private theorem image_position (form : Gram Rational) (map : Matrix2.Invertible Rational)
    (original : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (vertices : VectorData Canonical 4)
    (verticesOriginal : ∀ side, vertices side = Diamond.imageVertices map.matrix side)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (prepared : DependentVector (fun side => Prepared (curves side) 0 1))
    (side : Quadrant) (time : Rational) :
    (prepared.get side).position form.determinant time =
      form.turn ⟨1, 0⟩ ⟨((diamondSide side).point time).re, ((diamondSide side).point time).im⟩ := by
  change (⟨((curves side).point time).re, ((curves side).point time).im⟩ :
    Pair Rational form.determinant) = _
  rewrite [curve_metric form map original vertices verticesOriginal curves curvesOriginal, metricSegment_point]
  rfl

/-- The actual positive Gram trace bounds uniformly control the same supplied image preparation. -/
private theorem image_norm_bounds (form : Gram Rational) (positive : form.Positive)
    (map : Matrix2.Invertible Rational) (original : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (vertices : VectorData Canonical 4)
    (verticesOriginal : ∀ side, vertices side = Diamond.imageVertices map.matrix side)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (prepared : DependentVector (fun side => Prepared (curves side) 0 1))
    (side : Quadrant) (time : Rational) (start : 0 ≤ time) (stop : time ≤ 1) :
    form.quadrance ⟨1, 0⟩ * form.quadranceLowerBound ≤
        ((prepared.get side).position form.determinant time).norm ∧
      ((prepared.get side).position form.determinant time).norm ≤
        form.quadrance ⟨1, 0⟩ * form.quadranceUpperBound := by
  rewrite [image_position form map original vertices verticesOriginal curves curvesOriginal prepared, Gram.turn_norm]
  have normalized := side_normalized side time start stop
  exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct (form.quadrance_lower_of_l1 positive _ normalized)
      (form.quadrance_nonneg positive ⟨1, 0⟩),
    Arithmetic.mul_le_mul_of_nonneg_left_direct (form.quadrance_upper_of_l1 positive _ normalized)
      (form.quadrance_nonneg positive ⟨1, 0⟩)⟩

/-- The same actual physical denominator floor is positive from the original two principal minors. -/
private theorem image_floor_positive (form : Gram Rational) (positive : form.Positive) :
    0 < form.quadrance ⟨1, 0⟩ * form.quadranceLowerBound :=
  Arithmetic.mul_pos_direct (form.quadrance_pos positive ⟨1, 0⟩ (by decide))
    (form.quadranceLowerBound_pos positive)

/-- The original supplied canonical preparation has its same source bank's actual whole-cell norm bounds. -/
private theorem canonical_norm_bounds {parameter : Rational} (source : Diamond.Source parameter)
    (side : Quadrant) (time : Rational) (start : 0 ≤ time) (stop : time ≤ 1) :
    source.floor ≤ ((source.preparations.get side).position parameter time).norm ∧
      ((source.preparations.get side).position parameter time).norm ≤ source.ceiling := by
  change source.floor ≤ (⟨((source.curves side).point time).re,
      ((source.curves side).point time).im⟩ : Pair Rational parameter).norm ∧
    (⟨((source.curves side).point time).re,
      ((source.curves side).point time).im⟩ : Pair Rational parameter).norm ≤ source.ceiling
  rewrite [source.curves_eq side, source.floor_eq, source.ceiling_eq]
  exact Diamond.side_norm_bounds parameter source.positive side time start stop

end MetricSources

set_option genInjectivity false in
/-- Actual metric-image and canonical refinement sources retain their original geometric and program parents.

The two independent axis partitions, radial parameter tables and exhaustive
pairing are computed data. Image cells retain the original CellPrograms;
whole and canonical-cell quotients retain original RationalSource caches.
No integral, output balance, scanner reading or winding is a field.
-/
structure MetricSources (form : Gram Rational) (map inverse : Matrix2.Invertible Rational)
    (curves : VectorData RationalCurve 4) (canonical : Diamond.Source form.determinant) where
  /-- The original supplied Gram principal minors are positive. -/ positive : form.Positive
  /-- The same supplied map has its original first-axis Gram coefficients. -/ map_original :
    map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩
  /-- The supplied inverse belongs to that same original map. -/ inverse_original : inverse = map.inverse
  /-- The retained actual image vertices. -/ vertices : VectorData Canonical 4
  /-- Each image vertex belongs to the original map. -/ vertices_original :
    ∀ side, vertices side = Diamond.imageVertices map.matrix side
  /-- The retained actual inverse-image vertices. -/ preimages : VectorData Canonical 4
  /-- Each inverse vertex belongs to the same supplied inverse. -/ preimages_original :
    ∀ side, preimages side = Diamond.imageVertices inverse.matrix side
  /-- The supplied actual curve has these same original adjacent endpoints. -/ curves_original :
    ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side))
  /-- The original supplied whole image preparations. -/ whole :
    DependentVector (fun side => Prepared (curves side) 0 1)
  /-- The original sorted image-side coordinate event partitions. -/ sourcePartitions : Diamond.PartitionBank vertices
  /-- The independently computed inverse-image event partitions. -/ targetPartitions : Diamond.PartitionBank preimages
  /-- The shared genuine image denominator lower bound. -/ lower : Rational
  /-- The lower bound uses the same original Gram trace and quadrance. -/ lower_original :
    lower = form.quadrance ⟨1, 0⟩ * form.quadranceLowerBound
  /-- The shared genuine image denominator upper bound. -/ upper : Rational
  /-- The upper bound belongs to the same original form. -/ upper_original :
    upper = form.quadrance ⟨1, 0⟩ * form.quadranceUpperBound
  /-- The one retained reciprocal of the image ceiling. -/ reciprocal : Rational
  /-- The reciprocal retains its exact original ceiling. -/ reciprocal_original : reciprocal = upper⁻¹
  /-- The one retained image contraction block. -/ block : Nat
  /-- The schedule belongs to those same actual denominator bounds. -/ block_original :
    block = Geometric.Contraction.block lower upper
  /-- Each original image cell retains all actual quotient/program/preparation caches. -/ cells :
    DependentVector (fun side => CellPrograms (curves side) (vertices side)
      (vertices (Quadrant.next side)) form.determinant (sourcePartitions.get side))
  /-- The four genuinely constructed whole image quotient sources. -/ wholeSources :
    DependentVector (fun side => MetricSources.IntervalSource (vertices side) (vertices (Quadrant.next side))
      form.determinant 0 1 lower upper)
  /-- Canonical cells restrict the same original supplied whole preparations once. -/ canonicalPieces :
    Diamond.PreparationBank preimages targetPartitions canonical.curves
  /-- Every independently cut canonical cell retains its actual coefficient source and head. -/ canonicalSources :
    DependentVector (fun side => DependentVector (fun entry : Fin (targetPartitions.get side).count =>
      MetricSources.IntervalSource
        ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
        ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩
        form.determinant (cellAt (targetPartitions.get side) entry).lower
        (cellAt (targetPartitions.get side) entry).upper canonical.floor canonical.ceiling))
  /-- The actual image-cell midpoint quadrants. -/ selected : Diamond.QuadrantBank vertices sourcePartitions
  /-- Every retained quadrant is the original actual midpoint selection. -/ selected_original :
    Diamond.QuadrantReadback vertices sourcePartitions selected
  /-- The actual image-cell parameter matrices read the original CellPrograms. -/ parameters :
    Diamond.ParameterBank vertices sourcePartitions
  /-- Every retained image matrix has its actual original quadrant and endpoints. -/ parameters_original :
    Diamond.ParameterReadback vertices sourcePartitions selected parameters
  /-- Actual unit-interval homographies are computed once from those same retained image matrices. -/ normalized :
    Diamond.ParameterBank vertices sourcePartitions
  /-- Every normalized entry retains its exact original physical cell and cached matrix. -/ normalized_original :
    ∀ occurrence : Diamond.Occurrence vertices sourcePartitions,
      (normalized.get occurrence.1) occurrence.2 =
        Parameter.normalize ((parameters.get occurrence.1) occurrence.2)
          (cellAt (sourcePartitions.get occurrence.1) occurrence.2).lower
          (cellAt (sourcePartitions.get occurrence.1) occurrence.2).upper
  /-- The floor table reads the same original denominator floors without recomputing them. -/ minima :
    Diamond.FloorBank vertices sourcePartitions
  /-- Each floor entry is the same already retained source-cell floor. -/ minima_retained :
    ∀ occurrence : Diamond.Occurrence vertices sourcePartitions,
      (minima.get occurrence.1) occurrence.2 = (cells.get occurrence.1).minimum occurrence.2
  /-- The independently retained inverse-cell quadrants. -/ backSelected :
    Diamond.QuadrantBank preimages targetPartitions
  /-- Every inverse-cell quadrant is its actual original selection. -/ backSelected_original :
    Diamond.QuadrantReadback preimages targetPartitions backSelected
  /-- The independently retained inverse-cell homographies. -/ backParameters :
    Diamond.ParameterBank preimages targetPartitions
  /-- Every inverse parameter belongs to its actual original selected quadrant. -/ backParameters_original :
    Diamond.ParameterReadback preimages targetPartitions backSelected backParameters
  /-- The same original supplied map is positively oriented. -/ oriented : 0 < map.matrix.determinant
  /-- The actual exhaustive original bounded-occurrence pairing. -/ pairing :
    Purelib.Data.List.Bijection.ListBijection
      (Diamond.occurrences vertices sourcePartitions) (Diamond.occurrences preimages targetPartitions)
  /-- The pairing is derived from the same actual retained forward and inverse tables. -/ pairing_original :
    pairing = Diamond.pairingOfTables map inverse inverse_original oriented vertices preimages
      vertices_original preimages_original sourcePartitions targetPartitions selected parameters
      backSelected backParameters
      selected_original parameters_original backSelected_original backParameters_original

namespace MetricSources

/-- Construct actual positive-Gram image and canonical source banks from their original supplied geometric caches.

Both forward and inverse coordinate-event partitions are built by the
original executable procedure. Their actual midpoint quadrants and stored
homographies derive the exhaustive pairing. Shared genuine trace floors
pay every image quotient; canonical cells retain the supplied source's
same reciprocal and contraction block. All programs and heads are built
once in original side/cell order, with no balance or admission input.
-/
def ofPrepared (form : Gram Rational) (positive : form.Positive)
    (map inverse : Matrix2.Invertible Rational)
    (mapOriginal : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (inverseOriginal : inverse = map.inverse)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)))
    (whole : DependentVector (fun side => Prepared (curves side) 0 1))
    (canonical : Diamond.Source form.determinant) : MetricSources form map inverse curves canonical :=
  let vertices := Diamond.imageVertices map.matrix
  let preimages := Diamond.imageVertices inverse.matrix
  let sources := Diamond.partitions vertices
  let targets := Diamond.partitions preimages
  let lower := form.quadrance ⟨1, 0⟩ * form.quadranceLowerBound
  let upper := form.quadrance ⟨1, 0⟩ * form.quadranceUpperBound
  let reciprocal := upper⁻¹
  let block := Geometric.Contraction.block lower upper
  have lowerPositive : 0 < lower := image_floor_positive form positive
  have bounds := image_norm_bounds form positive map mapOriginal vertices (fun _ => rfl)
    curves curvesOriginal whole
  let cells := DependentVector.ofFn fun side : Quadrant =>
    CellPrograms.ofBounds (curves side) (vertices side) (vertices (Quadrant.next side))
      (curvesOriginal side) form.determinant (sources.get side) ⟨curves side, rfl⟩ (whole.get side)
      lower upper reciprocal block lowerPositive (bounds side) rfl rfl
  let wholeSources := DependentVector.ofFn fun side : Quadrant =>
    let expression := turningExpression (vertices side) (vertices (Quadrant.next side)) form.determinant 0 1
    have uniform (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
        lower ≤ ((whole.get side).position form.determinant (0 + (1 - 0) * time)).norm ∧
          ((whole.get side).position form.determinant (0 + (1 - 0) * time)).norm ≤ upper := by
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
      exact bounds side time first last
    have actual := turningExpression_bounds (curves side) (vertices side) (vertices (Quadrant.next side))
      (curvesOriginal side) (whole.get side) form.determinant expression rfl lower upper lowerPositive uniform
    intervalSource (vertices side) (vertices (Quadrant.next side)) form.determinant 0 1 lower upper
      reciprocal block rfl rfl expression rfl actual
  let canonicalPieces := DependentVector.ofFn fun side : Quadrant =>
    DependentVector.ofFn fun entry : Fin (targets.get side).count =>
      let cell := cellAt (targets.get side) entry
      (canonical.preparations.get side).restrict cell.lower cell.upper
  let canonicalSources := DependentVector.ofFn fun side : Quadrant =>
    DependentVector.ofFn fun entry : Fin (targets.get side).count =>
      let cell := cellAt (targets.get side) entry
      let prepared := (canonicalPieces.get side).get entry
      let first : Canonical := ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      let last : Canonical :=
        ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩
      let expression := turningExpression first last form.determinant cell.lower cell.upper
      have original : canonical.curves side = segment first last := (canonical.curves_eq side).trans rfl
      have uniform (time : Rational) (initial : 0 ≤ time) (terminal : time ≤ 1) :
          canonical.floor ≤ (prepared.position form.determinant
            (cell.lower + (cell.upper - cell.lower) * time)).norm ∧
            (prepared.position form.determinant
              (cell.lower + (cell.upper - cell.lower) * time)).norm ≤ canonical.ceiling := by
        have endpoints := (targets.get side).interval_bounds (cellAt_mem (targets.get side) entry)
        have widthNonnegative := Arithmetic.sub_nonneg_direct cell.ordered.le
        have firstBound := Arithmetic.add_le_add_direct endpoints.1
          (Arithmetic.mul_nonneg_direct widthNonnegative initial)
        rewrite [zero_add] at firstBound
        have lastBound := Arithmetic.add_le_add_direct (Basic.le_refl cell.lower)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct terminal widthNonnegative)
        have lastReading : cell.lower + (cell.upper - cell.lower) * 1 = cell.upper := by ring1
        exact canonical_norm_bounds canonical side _ firstBound
          ((lastBound.trans_eq lastReading).trans endpoints.2)
      have actual := turningExpression_bounds (canonical.curves side) first last original prepared
        form.determinant expression rfl canonical.floor canonical.ceiling canonical.floor_pos uniform
      intervalSource first last form.determinant cell.lower cell.upper canonical.floor canonical.ceiling
        canonical.reciprocal canonical.block canonical.reciprocal_eq canonical.block_eq expression rfl actual
  let selected := Diamond.quadrants vertices sources
  let parameters := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun entry : Fin (sources.get side).count => (cells.get side).matrix entry
  have selectedOriginal := Diamond.quadrants_at vertices sources
  have parametersOriginal : Diamond.ParameterReadback vertices sources selected parameters := by
    intro occurrence
    dsimp only [parameters]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    exact ((cells.get occurrence.1).matrix_original occurrence.2).trans (by
      rewrite [selectedOriginal occurrence]
      rfl)
  let normalized := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun entry : Fin (sources.get side).count =>
      Parameter.normalize ((parameters.get side) entry) (cellAt (sources.get side) entry).lower
        (cellAt (sources.get side) entry).upper
  have normalizedOriginal (occurrence : Diamond.Occurrence vertices sources) :
      (normalized.get occurrence.1) occurrence.2 =
        Parameter.normalize ((parameters.get occurrence.1) occurrence.2)
          (cellAt (sources.get occurrence.1) occurrence.2).lower
          (cellAt (sources.get occurrence.1) occurrence.2).upper := by
    dsimp only [normalized]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    rfl
  let minima := DependentVector.ofFn fun side : Quadrant => (cells.get side).minima
  have minimaRetained (occurrence : Diamond.Occurrence vertices sources) :
      (minima.get occurrence.1) occurrence.2 = (cells.get occurrence.1).minimum occurrence.2 := by
    dsimp only [minima]
    rewrite [DependentVector.ofFn_get]
    exact (cells.get occurrence.1).minima_get occurrence.2
  let backSelected := Diamond.quadrants preimages targets
  let backParameters := Diamond.parameters preimages targets backSelected
  have backSelectedOriginal := Diamond.quadrants_at preimages targets
  have backParametersOriginal := Diamond.parameters_at preimages targets backSelected
  have oriented := map_positive form positive map mapOriginal
  let pairing := Diamond.pairingOfTables map inverse inverseOriginal oriented vertices preimages
    (fun _ => rfl) (fun _ => rfl) sources targets selected parameters backSelected backParameters
    selectedOriginal parametersOriginal backSelectedOriginal backParametersOriginal
  ⟨positive, mapOriginal, inverseOriginal, vertices, (fun _ => rfl), preimages, (fun _ => rfl),
    curvesOriginal, whole, sources, targets, lower, rfl, upper, rfl, reciprocal, rfl, block, rfl,
    cells, wholeSources, canonicalPieces, canonicalSources, selected, selectedOriginal,
    parameters, parametersOriginal, normalized, normalizedOriginal, minima, minimaRetained,
    backSelected, backSelectedOriginal,
    backParameters, backParametersOriginal, oriented, pairing, rfl⟩

variable {form : Gram Rational} {map inverse : Matrix2.Invertible Rational}
  {curves : VectorData RationalCurve 4} {canonical : Diamond.Source form.determinant}

/-- The retained image denominator floor is positive in its original Gram units. -/
theorem lower_pos (source : MetricSources form map inverse curves canonical) : 0 < source.lower :=
  source.lower_original.symm ▸ image_floor_positive form source.positive

/-- Every stored whole image source genuinely admits its same original supplied preparation. -/
theorem whole_admitted (source : MetricSources form map inverse curves canonical) (side : Quadrant) :
    (source.wholeSources.get side).program.Admits ((source.whole.get side).turningCoefficient form.determinant) :=
  (source.wholeSources.get side).admitted (curves side) (source.curves_original side) (source.whole.get side)

/-- Every original image cell program admits its exact retained physical preparation. -/
theorem cell_admitted (source : MetricSources form map inverse curves canonical)
    (side : Quadrant) (entry : Fin (source.sourcePartitions.get side).count) :
    ((source.cells.get side).program entry).Admits
      (((source.cells.get side).physical entry).turningCoefficient form.determinant) :=
  (source.cells.get side).admitted entry

/-- Every constructed canonical-cell source admits the retained restriction of its supplied canonical parent. -/
theorem canonical_admitted (source : MetricSources form map inverse curves canonical)
    (side : Quadrant) (entry : Fin (source.targetPartitions.get side).count) :
    ((source.canonicalSources.get side).get entry).program.Admits
      (((source.canonicalPieces.get side).get entry).turningCoefficient form.determinant) :=
  ((source.canonicalSources.get side).get entry).admitted (canonical.curves side)
    ((canonical.curves_eq side).trans rfl) ((source.canonicalPieces.get side).get entry)

/-- Each retained original image partition has at most three actual bounded cells. -/
theorem source_count_le (source : MetricSources form map inverse curves canonical) (side : Quadrant) :
    (source.sourcePartitions.get side).count ≤ 3 :=
  Diamond.partition_count_le source.vertices source.sourcePartitions side

/-- Each independent inverse partition has at most three actual bounded cells. -/
theorem target_count_le (source : MetricSources form map inverse curves canonical) (side : Quadrant) :
    (source.targetPartitions.get side).count ≤ 3 :=
  Diamond.partition_count_le source.preimages source.targetPartitions side

/-- The stored radial denominator floor is genuinely positive at the same original image occurrence. -/
theorem minimum_pos (source : MetricSources form map inverse curves canonical)
    (side : Quadrant) (entry : Fin (source.sourcePartitions.get side).count) :
    0 < (source.cells.get side).minimum entry := by
  rewrite [(source.cells.get side).minimum_original entry]
  exact Diamond.cell_floor_positive map.matrix source.vertices source.vertices_original source.oriented
    source.sourcePartitions side (cellAt_mem (source.sourcePartitions.get side) entry)

/-- The same cached original image homography has a strictly positive denominator on its entire retained cell. -/
theorem denominator_pos (source : MetricSources form map inverse curves canonical)
    (side : Quadrant) (entry : Fin (source.sourcePartitions.get side).count) (time : Rational)
    (inside : (cellAt (source.sourcePartitions.get side) entry).lower ≤ time ∧
      time ≤ (cellAt (source.sourcePartitions.get side) entry).upper) :
    0 < Parameter.denominator ((source.cells.get side).matrix entry) time :=
  Diamond.cell_denominator_positive map.matrix source.vertices source.vertices_original source.oriented
    source.sourcePartitions side (cellAt_mem (source.sourcePartitions.get side) entry)
    ((source.cells.get side).matrix entry) ((source.cells.get side).matrix_original entry) time inside

/-- The retained pairing table reads the exact same original matrix cached in its image-cell source. -/
theorem parameters_retained (source : MetricSources form map inverse curves canonical)
    (occurrence : Diamond.Occurrence source.vertices source.sourcePartitions) :
    (source.parameters.get occurrence.1) occurrence.2 = (source.cells.get occurrence.1).matrix occurrence.2 := by
  have actual := source.parameters_original occurrence
  rewrite [source.selected_original occurrence] at actual
  exact actual.trans ((source.cells.get occurrence.1).matrix_original occurrence.2).symm

/-- The materialized floors retain their original selected quadrant, physical endpoints and actual interval. -/
theorem minima_original (source : MetricSources form map inverse curves canonical)
    (occurrence : Diamond.Occurrence source.vertices source.sourcePartitions) :
    (source.minima.get occurrence.1) occurrence.2 =
      floor ((source.selected.get occurrence.1) occurrence.2)
        (source.vertices occurrence.1) (source.vertices (Quadrant.next occurrence.1))
        (cellAt (source.sourcePartitions.get occurrence.1) occurrence.2) := by
  rewrite [source.minima_retained occurrence, (source.cells.get occurrence.1).minimum_original,
    source.selected_original occurrence]
  rfl

/-- The normalized homography keeps the same positive original radial floor on the whole unit interval. -/
theorem normalized_floor (source : MetricSources form map inverse curves canonical)
    (occurrence : Diamond.Occurrence source.vertices source.sourcePartitions) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (source.minima.get occurrence.1) occurrence.2 ≤
      Parameter.denominator ((source.normalized.get occurrence.1) occurrence.2) time := by
  rewrite [source.minima_retained occurrence]
  exact normalized_floor_le (source.vertices occurrence.1) (source.vertices (Quadrant.next occurrence.1))
    (quadrant (source.vertices occurrence.1) (source.vertices (Quadrant.next occurrence.1))
      (cellAt (source.sourcePartitions.get occurrence.1) occurrence.2))
    (cellAt (source.sourcePartitions.get occurrence.1) occurrence.2)
    ((source.parameters.get occurrence.1) occurrence.2) ((source.normalized.get occurrence.1) occurrence.2)
    ((source.parameters_retained occurrence).trans ((source.cells.get occurrence.1).matrix_original occurrence.2))
    (source.normalized_original occurrence) ((source.cells.get occurrence.1).minimum occurrence.2)
    ((source.cells.get occurrence.1).minimum_original occurrence.2)
    time inside

/-- The same cached normalized denominator is strictly positive at every unit time. -/
theorem normalized_positive (source : MetricSources form map inverse curves canonical)
    (occurrence : Diamond.Occurrence source.vertices source.sourcePartitions) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < Parameter.denominator ((source.normalized.get occurrence.1) occurrence.2) time :=
  ((source.minima_retained occurrence).symm ▸ source.minimum_pos occurrence.1 occurrence.2).trans_le
    (source.normalized_floor occurrence time inside)

/-- The original whole preparation bank is retained in full by the actual source constructor. -/
theorem ofPrepared_whole (form : Gram Rational) (positive : form.Positive)
    (map inverse : Matrix2.Invertible Rational)
    (mapOriginal : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (inverseOriginal : inverse = map.inverse)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)))
    (whole : DependentVector (fun side => Prepared (curves side) 0 1))
    (canonical : Diamond.Source form.determinant) :
    (ofPrepared form positive map inverse mapOriginal inverseOriginal curves curvesOriginal whole canonical).whole =
      whole := by
  dsimp only [ofPrepared]

/-- Each canonical preparation is the full original supplied preparation restricted to its actual retained cell. -/
theorem ofPrepared_canonical (form : Gram Rational) (positive : form.Positive)
    (map inverse : Matrix2.Invertible Rational)
    (mapOriginal : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (inverseOriginal : inverse = map.inverse)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)))
    (whole : DependentVector (fun side => Prepared (curves side) 0 1))
    (canonical : Diamond.Source form.determinant) (side : Quadrant)
    (entry : Fin ((ofPrepared form positive map inverse mapOriginal inverseOriginal curves
      curvesOriginal whole canonical).targetPartitions.get side).count) :
    let source := ofPrepared form positive map inverse mapOriginal inverseOriginal curves curvesOriginal whole canonical
    (source.canonicalPieces.get side).get entry =
      (canonical.preparations.get side).restrict (cellAt (source.targetPartitions.get side) entry).lower
        (cellAt (source.targetPartitions.get side) entry).upper := by
  let partitions := Diamond.partitions (Diamond.imageVertices inverse.matrix)
  let rows (index : Quadrant) :=
    DependentVector.ofFn (fun position : Fin ((partitions.get index).count) =>
      (canonical.preparations.get index).restrict
        (cellAt (partitions.get index) position).lower (cellAt (partitions.get index) position).upper)
  change ((DependentVector.ofFn rows).get side).get entry = _
  have selected := DependentVector.ofFn_get rows side
  exact (congrArg (fun row => row.get entry) selected).trans (DependentVector.ofFn_get _ entry)

/-- Both actual partition banks are constructed by the original event-sorting procedure at their original vertices. -/
theorem ofPrepared_partitions (form : Gram Rational) (positive : form.Positive)
    (map inverse : Matrix2.Invertible Rational)
    (mapOriginal : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (inverseOriginal : inverse = map.inverse)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)))
    (whole : DependentVector (fun side => Prepared (curves side) 0 1))
    (canonical : Diamond.Source form.determinant) :
    let source := ofPrepared form positive map inverse mapOriginal inverseOriginal curves curvesOriginal whole canonical
    source.sourcePartitions = Diamond.partitions source.vertices ∧
      source.targetPartitions = Diamond.partitions source.preimages := by
  dsimp only [ofPrepared]
  exact ⟨rfl, rfl⟩

/-- Each source-cell preparation retains the whole supplied differential restricted to the same actual interval. -/
theorem ofPrepared_cell (form : Gram Rational) (positive : form.Positive)
    (map inverse : Matrix2.Invertible Rational)
    (mapOriginal : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (inverseOriginal : inverse = map.inverse)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)))
    (whole : DependentVector (fun side => Prepared (curves side) 0 1))
    (canonical : Diamond.Source form.determinant) (side : Quadrant)
    (entry : Fin ((ofPrepared form positive map inverse mapOriginal inverseOriginal curves
      curvesOriginal whole canonical).sourcePartitions.get side).count) :
    let source := ofPrepared form positive map inverse mapOriginal inverseOriginal curves curvesOriginal whole canonical
    ((source.cells.get side).get entry).1 =
      (whole.get side).restrict (cellAt (source.sourcePartitions.get side) entry).lower
        (cellAt (source.sourcePartitions.get side) entry).upper := by
  dsimp only [ofPrepared]
  rewrite [DependentVector.ofFn_get]
  apply CellPrograms.ofBounds_physical

/-- Both constructed cell counts are the actual counts of their independent original coordinate-event partitions. -/
theorem ofPrepared_counts (form : Gram Rational) (positive : form.Positive)
    (map inverse : Matrix2.Invertible Rational)
    (mapOriginal : map.matrix = ⟨form.matrix.a, form.matrix.b, 0, 1⟩)
    (inverseOriginal : inverse = map.inverse)
    (curves : VectorData RationalCurve 4)
    (curvesOriginal : ∀ side, curves side = segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)))
    (whole : DependentVector (fun side => Prepared (curves side) 0 1))
    (canonical : Diamond.Source form.determinant) (side : Quadrant) :
    let source := ofPrepared form positive map inverse mapOriginal inverseOriginal curves curvesOriginal whole canonical
    (source.sourcePartitions.get side).count =
        ((Diamond.partitions (Diamond.imageVertices map.matrix)).get side).count ∧
      (source.targetPartitions.get side).count =
        ((Diamond.partitions (Diamond.imageVertices inverse.matrix)).get side).count := by
  dsimp only [ofPrepared]
  exact ⟨rfl, rfl⟩

end MetricSources

end Purelib.RationalFunctions.Curve.Canonical.Line
