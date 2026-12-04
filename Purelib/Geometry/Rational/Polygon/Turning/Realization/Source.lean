module
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Admitted sources on original realized affine segments

The original positive segment keeps its polynomial edge and independent
comparison. A genuine rational line preparation has its own cleared tables;
actual affine values relate the two owners. The original retained cover's
strict floors give a uniform norm bound for genuine source construction.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Segment

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Polynomial.Dense

variable {parameter : Rational} {base : Direction parameter} {turn : Lifted parameter}

/-- Every supplied realized segment's actual comparison covers its original unit parameter interval. -/
theorem comparison_interval (segment : Segment base turn) :
    segment.comparison.interval = ⟨0, 1, by decide⟩ := by
  apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
  constructor
  · exact segment.comparison.start_eq.trans ((congrArg
      Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.start segment.edge_eq).trans
        (Gaussian.Path.Segment.coordinate_parameters (point base) (point segment.product)).1)
  · exact segment.comparison.stop_eq.trans ((congrArg
      Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.stop segment.edge_eq).trans
        (Gaussian.Path.Segment.coordinate_parameters (point base) (point segment.product)).2)

/-- The supplied line preparation and retained coordinate segment have the same actual values in every pair parameter.

The coefficient tables remain distinct original owners. Their two actual
affine endpoint readbacks establish point equality without changing either
preparation or segment comparison.
-/
theorem prepared_value (segment : Segment base turn)
    (prepared : Prepared (Line.segment (point base) (point segment.product)) 0 1)
    (readingParameter time : Rational) :
    Path.value prepared.edge readingParameter time = Path.value segment.edge readingParameter time := by
  apply Pair.ext
  · change prepared.edge.realPart.eval time = segment.edge.realPart.eval time
    have retained := congrArg (fun edge : Rational.Pair.Path.Basic.PolynomialEdge => edge.realPart.eval time)
      segment.edge_eq
    exact (Line.segment_edge_real (point base) (point segment.product) prepared time).trans
      ((Gaussian.Path.Segment.coordinate_real (point base) (point segment.product) time).symm.trans retained.symm)
  · change prepared.edge.imagPart.eval time = segment.edge.imagPart.eval time
    have retained := congrArg (fun edge : Rational.Pair.Path.Basic.PolynomialEdge => edge.imagPart.eval time)
      segment.edge_eq
    exact (Line.segment_edge_imaginary (point base) (point segment.product) prepared time).trans
      ((Gaussian.Path.Segment.coordinate_imaginary (point base) (point segment.product) time).symm.trans retained.symm)

/-- The original segment's saved cover floor bounds the supplied rational line throughout the whole unit interval.

The actual original leaf-floor list and its cached minimum are retained
inputs. The original positive pair parameter scales their Euclidean lower
bound, including constant or collinear realized segments.
-/
theorem prepared_norm_lower (segment : Segment base turn)
    (prepared : Prepared (Line.segment (point base) (point segment.product)) 0 1)
    (floors : List Rational)
    (floorsOriginal : floors = segment.comparison.traversal.cover.leaves.map
      (fun leaf => leaf.2.pivotCertificate.squaredFloor))
    (floor : Rational) (floorOriginal : floor = Minimum.positiveMinimum floors)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    min 1 parameter * floor ≤ (prepared.position parameter time).norm := by
  have contained : segment.comparison.interval.Contains time := by
    rewrite [comparison_interval segment]
    exact inside
  have lower := segment.comparison.traversal.cover.norm_one_lower floors floorsOriginal contained
  rewrite [← floorOriginal] at lower
  have normOriginal : (Path.value segment.edge 1 time).norm =
      (prepared.position parameter time).re ^ 2 + (prepared.position parameter time).im ^ 2 := by
    rewrite [← prepared_value segment prepared 1 time]
    have actual := prepared.value_eq 1 time (Line.segment_defined (point base) (point segment.product) time)
    rewrite [Line.segment_denominator, show (1 : Canonical).normSq = 1 by decide] at actual
    change (Path.value prepared.edge 1 time).norm = _
    rewrite [actual]
    dsimp only [Pair.scale, Pair.norm, Prepared.position]
    ring1
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
    (Basic.lt_min (by decide : (0 : Rational) < 1) turn.positive).le
  rewrite [normOriginal] at scaled
  exact scaled.trans (Pair.scaled_square_sum_le_norm (prepared.position parameter time))

/-- The same line preparation's pair norm is bounded by the sum of its original endpoint pair norms. -/
theorem prepared_norm_upper (segment : Segment base turn)
    (prepared : Prepared (Line.segment (point base) (point segment.product)) 0 1)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (prepared.position parameter time).norm ≤ base.value.norm + segment.product.value.norm := by
  have actual : prepared.position parameter time =
      Pair.scale (1 - time) base.value + Pair.scale time segment.product.value := by
    dsimp only [Prepared.position]
    rewrite [Line.segment_point]
    apply Pair.ext
    · change base.value.re + time * (segment.product.value.re - base.value.re) =
        (1 - time) * base.value.re + time * segment.product.value.re
      ring1
    · change base.value.im + time * (segment.product.value.im - base.value.im) =
        (1 - time) * base.value.im + time * segment.product.value.im
      ring1
  rewrite [actual]
  exact Pair.norm_affine_le_endpoints turn.positive.le base.value segment.product.value
    time inside.1 inside.2

/-- Independent scans of the same realized segment and rational line retain complete cuts, turns and raw readings.

The actual interval comes from each original endpoint owner. Equal affine
values provide positive scale one, so the original whole-cover comparison
preserves all circuits, endpoint axes and cut conventions.
-/
theorem prepared_readings (segment : Segment base turn)
    (prepared : Prepared (Line.segment (point base) (point segment.product)) 0 1)
    (comparison : Comparison prepared.edge parameter) :
    comparison.traversal.crossings = segment.comparison.traversal.crossings ∧
      comparison.traversal.turn = segment.comparison.traversal.turn ∧
      prepared.edge.doubledWinding = segment.edge.doubledWinding := by
  have interval : segment.comparison.interval = comparison.interval := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    constructor
    · exact (congrArg Interval.Bounds.lower (comparison_interval segment)).trans
        (comparison.start_eq.trans prepared.edge_start).symm
    · exact (congrArg Interval.Bounds.upper (comparison_interval segment)).trans
        (comparison.stop_eq.trans prepared.edge_stop).symm
  have scaled (time : Rational) (_inside : segment.comparison.interval.Contains time) :
      Path.value prepared.edge parameter time = Pair.scale 1 (Path.value segment.edge parameter time) := by
    exact (prepared_value segment prepared parameter time).trans
      (by apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
  have positive (_time : Rational) (_inside : segment.comparison.interval.Contains _time) :
      (0 : Rational) < 1 := by decide
  exact ⟨segment.comparison.crossings_eq_of_positive_scale comparison interval (fun _ => 1) positive scaled,
    segment.comparison.turn_eq_of_positive_scale comparison interval (fun _ => 1) positive scaled,
    segment.comparison.raw_eq_of_positive_scale comparison interval (fun _ => 1) positive scaled⟩

section Construction

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric

variable (segment : Segment base turn) (curve : RationalCurve)
  (curveOriginal : curve = Line.segment (point base) (point segment.product))
  (prepared : Prepared curve 0 1) (floors : List Rational)
  (floorsOriginal : floors = segment.comparison.traversal.cover.leaves.map
    (fun leaf => leaf.2.pivotCertificate.squaredFloor))
  (floor : Rational) (floorOriginal : floor = Minimum.positiveMinimum floors)

include floorsOriginal floorOriginal

/-- The supplied original leaf-floor minimum is positive without rescanning its retained cover. -/
theorem source_floor_pos : 0 < floor :=
  floorOriginal.symm ▸ segment.comparison.traversal.cover.leaves_floor_positive floors floorsOriginal

include curveOriginal

/-- The same genuine original floor bounds both coordinates of the retained rational-line preparation. -/
private theorem prepared_floor (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    floor ≤ prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 := by
  have contained : segment.comparison.interval.Contains time := by
    rewrite [comparison_interval segment]
    exact inside
  have lower := segment.comparison.traversal.cover.norm_one_lower floors floorsOriginal contained
  rewrite [← floorOriginal] at lower
  have values := prepared_value segment (prepared.cast curveOriginal) 1 time
  rewrite [Prepared.cast_edge] at values
  have norms := congrArg (fun value : Pair Rational 1 => value.norm) values
  exact lower.trans_eq (norms.symm.trans (by
    change prepared.edge.realPart.eval time * prepared.edge.realPart.eval time +
      1 * prepared.edge.imagPart.eval time * prepared.edge.imagPart.eval time = _
    ring1))

/-- Construct only the missing independent scan of the supplied rational-line preparation.

The actual original segment cover and cached leaf-floor minimum give
whole-interval clearance of the line's own cleared tables. Its original
finite scanner constructs a new comparison once; the original segment
comparison remains supplied and unchanged.
-/
def lineComparison : Comparison prepared.edge parameter :=
  have proper : prepared.edge.start < prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    decide
  let clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate prepared.edge.realPart
      prepared.edge.imagPart ⟨prepared.edge.start, prepared.edge.stop, proper.le⟩ :=
    ⟨floor, source_floor_pos segment floors floorsOriginal floor floorOriginal, by
      intro time inside
      change prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop at inside
      rewrite [prepared.edge_start, prepared.edge_stop] at inside
      exact prepared_floor segment curve curveOriginal prepared floors floorsOriginal floor floorOriginal time inside⟩
  Comparison.scan prepared.edge turn.positive proper clearance

/-- The newly constructed line scan reads exactly the retained segment's full crossings, turn and raw normalization. -/
theorem lineComparison_readings :
    (lineComparison segment curve curveOriginal prepared floors floorsOriginal floor floorOriginal).traversal.crossings
      =
        segment.comparison.traversal.crossings ∧
      (lineComparison segment curve curveOriginal prepared floors floorsOriginal floor floorOriginal).traversal.turn =
        segment.comparison.traversal.turn ∧
      prepared.edge.doubledWinding = segment.edge.doubledWinding := by
  let actual := lineComparison segment curve curveOriginal prepared floors floorsOriginal floor floorOriginal
  let adopted := actual.cast (Prepared.cast_edge prepared curveOriginal).symm
  have readings := prepared_readings segment (prepared.cast curveOriginal) adopted
  dsimp only [adopted] at readings
  rewrite [Comparison.cast_crossings, Comparison.cast_turn, Prepared.cast_edge] at readings
  exact readings

/-- Construct genuinely admitted radial-cell sources from the same prepared line and cached original cover floor.

The pair-parameter lower bound and both endpoint norms are shared before
the original cell factory. The reciprocal and geometric-contraction block
are computed once outside its entries. Every cell keeps the original
restricted preparation, expression tables, admitted program and output head.
-/
def cellPrograms (actual : AxisPartition 0 1 (Line.Radial.cuts (point base) (point segment.product))) :
    Radial.CellPrograms curve (point base) (point segment.product) parameter actual :=
  let lower := min 1 parameter * floor
  let upper := base.value.norm + segment.product.value.norm
  let reciprocal := upper⁻¹
  let block := Contraction.block lower upper
  have positive : 0 < lower := Arithmetic.mul_pos_direct
    (Basic.lt_min (by decide : (0 : Rational) < 1) turn.positive)
    (source_floor_pos segment floors floorsOriginal floor floorOriginal)
  have bounds (time : Rational) (initial : 0 ≤ time) (terminal : time ≤ 1) :
      lower ≤ (prepared.position parameter time).norm ∧ (prepared.position parameter time).norm ≤ upper := by
    have lowerBound := prepared_norm_lower segment (prepared.cast curveOriginal)
      floors floorsOriginal floor floorOriginal time ⟨initial, terminal⟩
    have upperBound := prepared_norm_upper segment (prepared.cast curveOriginal) time ⟨initial, terminal⟩
    rewrite [Prepared.cast_position] at lowerBound upperBound
    exact ⟨lowerBound, upperBound⟩
  Radial.CellPrograms.ofBounds curve (point base) (point segment.product) curveOriginal parameter actual
    ⟨curve, rfl⟩ prepared lower upper reciprocal block positive bounds rfl rfl

end Construction

set_option genInjectivity false in
/-- Original-segment source caches retain the actual curve, preparation, independent scan, partition and admitted cells.

This exact dependent structure keeps each same original owner and index. It
contains genuine cell admissions, not a source-period, turn or count
comparison premise. No original segment or nominal path is copied.
-/
structure Sources (segment : Segment base turn) where
  /-- The exact stored original rational source curve. -/
  curve : RationalCurve
  /-- The stored curve has the genuine original segment endpoints. -/
  curve_original : curve = Line.segment (point base) (point segment.product)
  /-- The same stored preparation without rebuilding its derivative or cleared polynomial tables. -/
  prepared : Prepared curve 0 1
  /-- The actual independently stored line scan without rerunning its scanner or normalization. -/
  comparison : Comparison prepared.edge parameter
  /-- The same stored raw Cauchy result without rerunning its polynomial computation. -/
  raw : Int
  /-- The retained raw result belongs to that exact stored prepared polynomial edge. -/
  raw_original : raw = prepared.edge.doubledWinding
  /-- The same actual axis partition shared by the original radial cells. -/
  partition : AxisPartition 0 1 (Line.Radial.cuts (point base) (point segment.product))
  /-- The same stored admitted radial-cell bank with its exact curve, endpoints and partition. -/
  cells : Radial.CellPrograms curve (point base) (point segment.product) parameter partition

/-- Materialize the missing rational-line source caches once from the same original realized segment.

The supplied segment's cover is read once for its ordered strict floors
and their minimum. The new line preparation and its independent scan are
shared with every admitted radial cell. The original segment, comparison,
endpoint samples and whole cover remain unchanged.
-/
def sources (segment : Segment base turn) : Sources segment :=
  let curve := Line.segment (point base) (point segment.product)
  let prepared := Prepared.ofCurve curve 0 1
  let floors := segment.comparison.traversal.cover.leaves.map
    (fun leaf => leaf.2.pivotCertificate.squaredFloor)
  let floor := Minimum.positiveMinimum floors
  let comparison := lineComparison segment curve rfl prepared floors rfl floor rfl
  let raw := prepared.edge.doubledWinding
  let actual := Line.Radial.partition (point base) (point segment.product)
  let cells := cellPrograms segment curve rfl prepared floors rfl floor rfl actual
  ⟨curve, rfl, prepared, comparison, raw, rfl, actual, cells⟩

namespace Sources

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {segment : Segment base turn}

/-- The stored independent line scan retains the full crossings, turn and raw reading of its original segment. -/
theorem readings (value : Sources segment) :
    value.comparison.traversal.crossings = segment.comparison.traversal.crossings ∧
      value.comparison.traversal.turn = segment.comparison.traversal.turn ∧
      value.prepared.edge.doubledWinding = segment.edge.doubledWinding := by
  let adopted := value.comparison.cast (Prepared.cast_edge value.prepared value.curve_original).symm
  have actual := prepared_readings segment (value.prepared.cast value.curve_original) adopted
  dsimp only [adopted] at actual
  rewrite [Comparison.cast_crossings, Comparison.cast_turn, Prepared.cast_edge] at actual
  exact actual

/-- Every stored cell program genuinely admits the coefficient of its same retained restricted preparation. -/
theorem admitted (value : Sources segment) (entry : Fin value.partition.count) :
    (Radial.CellPrograms.program value.cells entry).Admits
      ((Radial.CellPrograms.physical value.cells entry).turningCoefficient parameter) :=
  Radial.CellPrograms.admitted value.cells entry

open Line.Radial

/-- Genuine whole-segment admission compares its supplied observation with the same saved radial cell source fold.

All supplied views retain their exact stored preparation, program and head
entries. The original axis partition gives the exhaustive ordered affine
coefficient telescope; actual cell admissions and both supplied full folds
pay the operational comparison without rebuilding a source or observation.
-/
def output_equivalent_ofObservations (value : Sources segment)
    (source : RefinementProgram) (admitted : source.Admits (value.prepared.turningCoefficient parameter))
    (pieces : DependentVector fun entry : Fin value.partition.count =>
      Prepared value.curve (cellAt value.partition entry).lower
        (cellAt value.partition entry).upper)
    (piecesOriginal : ∀ entry, pieces.get entry = CellPrograms.physical value.cells entry)
    (programs : Fin value.partition.count → RefinementProgram)
    (programsOriginal : ∀ entry, programs entry = CellPrograms.program value.cells entry)
    (heads : Fin value.partition.count → CoherentNamed)
    (headsOriginal : ∀ entry, heads entry = CellPrograms.head value.cells entry)
    (word : List RefinementProgram) (wordOriginal : word = List.ofFn programs)
    (sourceOutput cellOutput : CoherentNamed) (sourceOutputOriginal : sourceOutput = source.output)
    (cellOutputOriginal : cellOutput = RefinementProgram.outputSum word)
    (sourceGeometric cellGeometric : GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (cellGeometricOriginal : cellGeometric = RefinementProgram.geometricSum word) :
    NamedEquivalent sourceOutput.name cellOutput.name := by
  have actualAdmitted (entry : Fin value.partition.count) :
      (programs entry).Admits ((pieces.get entry).turningCoefficient parameter) := by
    rewrite [programsOriginal entry, piecesOriginal entry]
    exact CellPrograms.admitted value.cells entry
  have actualHeads (entry : Fin value.partition.count) : heads entry = (programs entry).output :=
    (headsOriginal entry).trans ((CellPrograms.head_original value.cells entry).trans
      (congrArg RefinementProgram.output (programsOriginal entry).symm))
  exact value.prepared.partition_output_equivalent_ofObservations parameter value.partition
    (cellAt value.partition) (fun _ => rfl) pieces source admitted programs actualAdmitted
    word wordOriginal heads actualHeads sourceOutput cellOutput sourceOutputOriginal cellOutputOriginal
    sourceGeometric cellGeometric sourceGeometricOriginal cellGeometricOriginal

end Sources

/-- Endpoint presentation keeps the original segment comparison's complete signed crossing cache. -/
private theorem compared_crossings (segment : Segment base turn) :
    segment.compared.traversal.crossings = segment.comparison.traversal.crossings := by
  dsimp only [Segment.compared]
  exact Comparison.cast_crossings segment.comparison segment.edge_eq

end Purelib.Geometry.Rational.Polygon.Turning.Segment

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {parameter : Rational} {positive : 0 < parameter} {Item : Type} {turns : Item → Lifted parameter}

/-- The source-bank view follows the same retained original segment spine and exact dependent endpoints.

Each cons stores only that original segment's genuine line sources beside
the original tail's view. The empty original word has no source entries.
This is a dependent tuple view, not a second nominal path or realization.
-/
@[expose] def Sources : {base : Direction parameter} → {entries : List Item} →
    Realization positive turns base entries → Type 2
  | _, _, .nil _ => PUnit
  | _, _, .cons segment tail => Segment.Sources segment × Sources tail

/-- Construct all missing source caches once along the same original realized word.

Structural recursion consumes the original cached products for every next
base ray and preserves its ordered segment spine. Every retained original
comparison remains the geometric parent of its own independent line scan
and genuinely admitted cell bank.
-/
def sources : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original
  | _, _, .nil _ => PUnit.unit
  | _, _, .cons segment tail => ⟨Segment.sources segment, sources tail⟩

namespace Sources

/-- Fold the independent line scans in their same original realized segment order. -/
def turn : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original → Lifted parameter
  | _, _, .nil _, _ => Lifted.zero positive
  | _, _, .cons _ tail, value => Lifted.compose value.1.comparison.traversal.turn (turn tail value.2)

/-- The complete source-scan turn fold is the same original geometric realization's full signed turn.

Every independent line scan is compared with its own retained original
segment by whole-cover geometry. Structural composition preserves all
circuits and endpoint phases without assuming a target total turn.
-/
theorem turn_eq : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      turn original value = original.chain.turn
  | _, _, .nil _, _ => rfl
  | _, _, .cons segment tail, value =>
      congrArg₂ Lifted.compose
        ((Segment.Sources.readings (segment := segment) value.1).2.1.trans
          (segment.comparison.cast_turn segment.edge_eq).symm)
        (turn_eq tail value.2)

/-- Fold the independently retained line scans' actual signed crossing caches in their original order. -/
def crossings : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original → Int
  | _, _, .nil _, _ => 0
  | _, _, .cons _ tail, value => value.1.comparison.traversal.crossings + crossings tail value.2

/-- The independent source scans retain the same original realization's complete signed cut count. -/
theorem crossings_eq : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      crossings original value = original.chain.crossings
  | _, _, .nil _, _ => rfl
  | _, _, .cons segment tail, value => by
      change value.1.comparison.traversal.crossings + crossings tail value.2 =
        segment.compared.traversal.crossings + tail.chain.crossings
      exact congrArg₂ Int.add
        ((Segment.Sources.readings (segment := segment) value.1).1.trans
          (Segment.compared_crossings segment).symm)
        (crossings_eq tail value.2)

/-- Sum the actual rational-line polynomial raw readings over the same original segment order. -/
def raw : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original → Int
  | _, _, .nil _, _ => 0
  | _, _, .cons _ tail, value => value.1.raw + raw tail value.2

/-- The independently prepared source lines retain the same original open raw winding and endpoint phases. -/
theorem raw_eq : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      raw original value = Purelib.Polynomial.Winding.Polygon.Basic.chainRaw
        Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial (point base) original.points
  | _, _, .nil _, _ => rfl
  | _, _, .cons segment tail, value => by
      dsimp only [raw, Realization.points, Purelib.Polynomial.Winding.Polygon.Basic.chainRaw]
      have head := value.1.raw_original.trans (Segment.Sources.readings (segment := segment) value.1).2.2
      rewrite [segment.edge_eq] at head
      exact congrArg₂ Int.add head (raw_eq tail value.2)

end Sources

end Purelib.Geometry.Rational.Polygon.Turning.Realization

namespace Purelib.Geometry.Rational.Polygon.Turning.Segment.Sources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line

variable {parameter : Rational} {base : Direction parameter} {turn : Lifted parameter}
  {segment : Segment base turn}

/-- Read the same original normalized source sample from the retained independent line scan. -/
@[expose] def initial (value : Sources segment) : Direction parameter := value.comparison.traversal.initial.direction

/-- Read the same original normalized terminal sample from the retained independent line scan. -/
@[expose] def terminal (value : Sources segment) : Direction parameter := value.comparison.traversal.terminal.direction

/-- A genuine line endpoint and actual sample-time equation identify the same retained normalized sample. -/
private theorem endpoint_direction (value : Sources segment) (time sampleTime : Rational)
    (timeOriginal : sampleTime = time) (direction : Direction parameter)
    (pointOriginal : value.curve.point time = point direction)
    (sample : Path.Sample value.prepared.edge parameter sampleTime) : sample.direction = direction := by
  have denominator : value.curve.denominatorAt time = 1 :=
    (congrArg (fun curve => curve.denominatorAt time) value.curve_original).trans
      (Line.segment_denominator (point base) (point segment.product) time)
  have defined : value.curve.denominatorAt time ≠ 0 := by
    intro zero
    exact Purelib.Data.Gaussian.BoundaryCanonical.one_ne_zero (denominator.symm.trans zero)
  have reading := value.prepared.value_eq parameter time defined
  rewrite [denominator, show (1 : Canonical).normSq = 1 by decide] at reading
  have position : value.prepared.position parameter time = direction.value := by
    apply Pair.ext
    · exact congrArg Purelib.Data.Gaussian.Basic.re pointOriginal
    · exact congrArg Purelib.Data.Gaussian.Basic.im pointOriginal
  rewrite [position] at reading
  have atSample := (congrArg (Path.value value.prepared.edge parameter) timeOriginal).trans reading
  exact sample.direction_eq_of_scale 1 (by decide) direction atSample

/-- The stored source normalization is the same original segment's actual initial ray. -/
theorem initial_eq (value : Sources segment) : value.initial = base :=
  endpoint_direction value 0 value.comparison.interval.lower
    (value.comparison.start_eq.trans value.prepared.edge_start) base
    ((congrArg (fun curve => curve.point 0) value.curve_original).trans
      (Line.segment_endpoints (point base) (point segment.product)).1)
    value.comparison.traversal.initial

/-- The stored terminal normalization is the same original segment's actual cached product ray. -/
theorem terminal_eq (value : Sources segment) : value.terminal = segment.product :=
  endpoint_direction value 1 value.comparison.interval.upper
    (value.comparison.stop_eq.trans value.prepared.edge_stop) segment.product
    ((congrArg (fun curve => curve.point 1) value.curve_original).trans
      (Line.segment_endpoints (point base) (point segment.product)).2)
    value.comparison.traversal.terminal

/-- The actual retained curve is the affine segment between its two same stored normalized endpoint samples. -/
theorem curve_endpoints (value : Sources segment) :
    value.curve = Line.segment (point value.initial) (point value.terminal) :=
  value.curve_original.trans (congrArg₂ Line.segment
    (congrArg point value.initial_eq.symm) (congrArg point value.terminal_eq.symm))

/-- Adopt the same retained partition along two actual endpoint coordinate equations. -/
private def partitionEndpoints {first last initial terminal : Canonical}
    (actual : AxisPartition 0 1 (Line.Radial.cuts first last))
    (initialOriginal : first = initial) (terminalOriginal : last = terminal) :
    AxisPartition 0 1 (Line.Radial.cuts initial terminal) := by
  subst initial
  subst terminal
  exact actual

/-- Adopt the same retained radial-cell bank beside that exact endpoint transport of its original partition. -/
private def cellEndpoints {curve : RationalCurve} {first last initial terminal : Canonical}
    {actual : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (cells : Radial.CellPrograms curve first last parameter actual)
    (initialOriginal : first = initial) (terminalOriginal : last = terminal) :
    Radial.CellPrograms curve initial terminal parameter
      (partitionEndpoints actual initialOriginal terminalOriginal) := by
  subst initial
  subst terminal
  exact cells

/-- Read the original stored axis partition at its same two independently retained normalized endpoint samples.

Only its endpoint indices are transported along the actual sample readbacks.
The original partition payload, ordered cells and retained cut data are kept.
-/
def partitionAtEndpoints (value : Sources segment) :
    AxisPartition 0 1 (Line.Radial.cuts (point value.initial) (point value.terminal)) :=
  partitionEndpoints value.partition (congrArg point value.initial_eq.symm)
    (congrArg point value.terminal_eq.symm)

/-- Read the original stored admitted cell bank at those same retained endpoint samples.

Equality elimination transports the complete supplied cell tuple beside
its original partition. No matrix, floor, derivative, program or output
head is reconstructed.
-/
def cellsAtEndpoints (value : Sources segment) :
    Radial.CellPrograms value.curve (point value.initial) (point value.terminal)
      parameter value.partitionAtEndpoints :=
  cellEndpoints value.cells (congrArg point value.initial_eq.symm)
    (congrArg point value.terminal_eq.symm)

/-- The endpoint presentation retains the complete original partition object. -/
theorem partitionAtEndpoints_original (value : Sources segment) :
    HEq value.partitionAtEndpoints value.partition := by
  have retained {first last initial terminal : Canonical}
      (actual : AxisPartition 0 1 (Line.Radial.cuts first last))
      (initialOriginal : first = initial) (terminalOriginal : last = terminal) :
      HEq (partitionEndpoints actual initialOriginal terminalOriginal) actual := by
    subst initial
    subst terminal
    rfl
  exact retained value.partition (congrArg point value.initial_eq.symm)
    (congrArg point value.terminal_eq.symm)

/-- The endpoint presentation retains the complete original admitted cell bank. -/
theorem cellsAtEndpoints_original (value : Sources segment) :
    HEq value.cellsAtEndpoints value.cells := by
  have retained {curve : RationalCurve} {first last initial terminal : Canonical}
      {actual : AxisPartition 0 1 (Line.Radial.cuts first last)}
      (cells : Radial.CellPrograms curve first last parameter actual)
      (initialOriginal : first = initial) (terminalOriginal : last = terminal) :
      HEq (cellEndpoints cells initialOriginal terminalOriginal) cells := by
    subst initial
    subst terminal
    rfl
  exact retained value.cells (congrArg point value.initial_eq.symm)
    (congrArg point value.terminal_eq.symm)

/-- The endpoint presentation retains the exact ordered original radial-cell programme word.

Only the endpoint indices are transported. Every original programme
pointer, bounded cell and its retained ordering remains unchanged.
-/
private theorem cellsAtEndpoints_word (value : Sources segment) :
    List.ofFn (fun cell : Fin value.partitionAtEndpoints.count =>
      Radial.CellPrograms.program value.cellsAtEndpoints cell) =
    List.ofFn (fun cell : Fin value.partition.count => Radial.CellPrograms.program value.cells cell) := by
  have retained {curve : RationalCurve} {first last initial terminal : Canonical}
      {actual : AxisPartition 0 1 (Line.Radial.cuts first last)}
      (cells : Radial.CellPrograms curve first last parameter actual)
      (initialOriginal : first = initial) (terminalOriginal : last = terminal) :
      List.ofFn (fun cell : Fin (partitionEndpoints actual initialOriginal terminalOriginal).count =>
        Radial.CellPrograms.program (cellEndpoints cells initialOriginal terminalOriginal) cell) =
      List.ofFn (fun cell : Fin actual.count => Radial.CellPrograms.program cells cell) := by
    subst initial
    subst terminal
    rfl
  exact retained value.cells (congrArg point value.initial_eq.symm)
    (congrArg point value.terminal_eq.symm)

end Purelib.Geometry.Rational.Polygon.Turning.Segment.Sources

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line
open Line.Radial
open Purelib.Topology.Chain

variable {parameter : Rational} {positive : 0 < parameter} {Item : Type} {turns : Item → Lifted parameter}
  {base : Direction parameter} {entries : List Item}

/-- Read the same stored rational line curve at an original bounded realized-segment position. -/
@[expose] def curve : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original → Fin entries.length → RationalCurve
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.curve value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ => curve tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read that same bounded source curve's retained derivative and cleared-edge preparation. -/
@[expose] def prepared : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → Prepared (curve original value index) 0 1
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.prepared value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ => prepared tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the exact independent line comparison stored at that same original bounded segment position. -/
@[expose] def comparison : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → Comparison (prepared original value index).edge parameter
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.comparison value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ => comparison tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the same actual bounded line's stored initial normalization direction, without a new normalization. -/
@[expose] def initial {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (value : Sources original) (index : Fin entries.length) :
    Direction parameter := (comparison original value index).traversal.initial.direction

/-- Read the same actual bounded line's stored terminal normalization direction, without a new normalization. -/
@[expose] def terminal {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (value : Sources original) (index : Fin entries.length) :
    Direction parameter := (comparison original value index).traversal.terminal.direction

/-- Every bounded curve is the genuine affine segment between those same actual retained endpoint samples. -/
theorem curve_endpoints : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) → (index : Fin entries.length) →
      curve original value index = Line.segment (point (initial original value index))
        (point (terminal original value index))
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.curve_endpoints value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      curve_endpoints tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- A nonempty source bank reads its same original realization's initial ray at position zero. -/
private theorem initial_first : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (nonempty : 0 < entries.length) → initial original value ⟨0, nonempty⟩ = base
  | _, _, .nil _, _, nonempty => False.elim (Nat.not_lt_zero _ nonempty)
  | _, _, .cons _ _, value, _ => Segment.Sources.initial_eq value.1

/-- Every actual consecutive bounded source pair has its genuine original endpoint meeting. -/
private theorem meeting : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Nat) → (next : index + 1 < entries.length) →
        terminal original value ⟨index, (Nat.lt_succ_self index).trans next⟩ =
          initial original value ⟨index + 1, next⟩
  | _, _, .nil _, _, _, next => False.elim (Nat.not_lt_zero _ next)
  | _, _, .cons _ tail, value, 0, next =>
      (Segment.Sources.terminal_eq value.1).trans
        (initial_first tail value.2 (Nat.lt_of_succ_lt_succ next)).symm
  | _, _, .cons _ tail, value, index + 1, next =>
      meeting tail value.2 index (Nat.lt_of_succ_lt_succ next)

/-- An empty original realized word ends at its same retained initial ray. -/
private theorem terminal_empty {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (empty : entries.length = 0) :
    original.terminal = base := by
  cases original with
  | nil => rfl
  | cons => cases empty

/-- The actual last stored line sample reads the same original realization's terminal ray. -/
private theorem terminal_last : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → index.val + 1 = entries.length →
        terminal original value index = original.terminal
  | _, _, .nil _, _, index, _ => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ tail, value, ⟨0, _⟩, last =>
      (Segment.Sources.terminal_eq value.1).trans (terminal_empty tail (Nat.succ.inj last).symm).symm
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩, last =>
      terminal_last tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩ (Nat.succ.inj last)

/-- The retained original bounded occurrence word is a genuine endpoint path for its same stored line-source samples.

The original realization supplies the empty, first, consecutive and final
endpoint cases. Its retained position word supplies order and multiplicity;
no desired turn, winding, count or source equation enters the incidence proof.
-/
theorem path {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (value : Sources original) :
    PathBoundary.PathEndpoints (initial original value) (terminal original value)
      original.positions base original.terminal := by
  cases original with
  | nil base => exact .nil base
  | @cons base entry remaining segment tail =>
      let original := Realization.cons segment tail
      have retained := PathBoundary.pathEndpoints_ofFn (initial original value) (terminal original value)
        (fun index : Fin (remaining.length + 1) => index)
        (fun index => meeting original value index.val (Nat.succ_lt_succ index.isLt))
      have endpoints := (retained.castStart (initial_first original value (Nat.zero_lt_succ _))).castFinish
        (terminal_last original value (Fin.last remaining.length) rfl)
      exact original.positions_eq.symm ▸ endpoints

/-- Read the same bounded stored partition with its actual normalized sample endpoints. -/
@[expose] def partition : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → AxisPartition 0 1
        (Line.Radial.cuts (point (initial original value index)) (point (terminal original value index)))
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.partitionAtEndpoints value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      partition tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the same bounded admitted source-cell bank, preserving its retained curve and partition. -/
@[expose] def cells : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → Radial.CellPrograms (curve original value index)
        (point (initial original value index)) (point (terminal original value index)) parameter
          (partition original value index)
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.cellsAtEndpoints value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      cells tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

universe u

/-- Materialize one supplied finite reader at a retained count, transporting only its dimension index. -/
private def vectorTable {Value : Type u} {size : Nat} (count : Nat) (retained : count = size)
    (reader : Fin size → Value) : VectorData Value size :=
  let actual : VectorData Value count := vectorOfFn (fun index : Fin count => reader (Fin.cast retained index))
  Eq.ndrec actual retained

/-- A retained-count materialization reads exactly the original supplied entry. -/
private theorem vectorTable_get {Value : Type u} {size : Nat} (count : Nat) (retained : count = size)
    (reader : Fin size → Value) (index : Fin size) : vectorTable count retained reader index = reader index := by
  cases retained
  exact vectorOfFn_apply _ index

/-- Materialize a supplied dependent reader at one retained count without reading an erased index list. -/
private def dependentTable {size : Nat} (count : Nat) (retained : count = size)
    {family : Fin size → Type u} (reader : (index : Fin size) → family index) : DependentVector family :=
  let actual := DependentVector.ofFn (fun index : Fin count => reader (Fin.cast retained index))
  actual.cast retained

/-- The retained-count dependent materialization keeps each complete supplied entry. -/
private theorem dependentTable_get {size : Nat} (count : Nat) (retained : count = size)
    {family : Fin size → Type u} (reader : (index : Fin size) → family index) (index : Fin size) :
    (dependentTable count retained reader).get index = reader index := by
  cases retained
  dsimp only [dependentTable]
  exact (DependentVector.cast_get rfl _ index).trans (DependentVector.ofFn_get _ index)

/-- Materialize the same bounded retained source curves once at their supplied original count.

The count and its original length equation are shared outside the entry
reader. The callback retains only its actual source-bank inputs; no erased
entry list or turn-index factory is evaluated to recover its dimension.
-/
def curveTable (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length) :
    VectorData RationalCurve entries.length :=
  vectorTable count countOriginal (fun index => curve original value index)

/-- Every stored curve-table entry is the same bounded original source curve. -/
theorem curveTable_get (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (index : Fin entries.length) : curveTable original value count countOriginal index = curve original value index :=
  vectorTable_get count countOriginal _ index

/-- Materialize preparation pointers beside a supplied exact curve table without rebuilding any preparation. -/
def preparationTable (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index) :
    DependentVector fun index => Prepared (curves index) 0 1 :=
  dependentTable count countOriginal fun index => (prepared original value index).cast (retained index).symm

/-- Each stored preparation entry is the complete same original preparation under its exact curve equation. -/
theorem preparationTable_get (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index) (index : Fin entries.length) :
    (preparationTable original value count countOriginal curves retained).get index =
      (prepared original value index).cast (retained index).symm := dependentTable_get count countOriginal _ index

/-- The same supplied preparation table keeps each complete original cleared polynomial edge. -/
private theorem preparation_edge (original : Realization positive turns base entries) (value : Sources original)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm)
    (index : Fin entries.length) : (whole.get index).edge = (prepared original value index).edge :=
  (congrArg Prepared.edge (wholeOriginal index)).trans (Prepared.cast_edge _ _)

/-- Materialize the same independent comparison pointers beside their supplied exact preparation table. -/
def comparisonTable (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm) :
    DependentVector fun index => Comparison (whole.get index).edge parameter :=
  dependentTable count countOriginal fun index => (comparison original value index).cast
    (preparation_edge original value curves retained whole wholeOriginal index).symm

/-- The complete independently scanned comparison is retained under only its exact prepared-edge equation. -/
theorem comparisonTable_original (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm)
    (index : Fin entries.length) :
    HEq ((comparisonTable original value count countOriginal curves retained whole wholeOriginal).get index)
      (comparison original value index) := by
  dsimp only [comparisonTable]
  rewrite [dependentTable_get]
  exact Comparison.cast_original _ _

/-- Materialize the same stored axis-partition pointers beside their actual retained endpoint samples. -/
def partitionTable (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length) :
    DependentVector fun index => AxisPartition 0 1
      (Line.Radial.cuts (point (initial original value index)) (point (terminal original value index))) :=
  dependentTable count countOriginal (fun index => partition original value index)

/-- Every table entry retains its same original ordered partition and bounded cuts. -/
theorem partitionTable_get (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (index : Fin entries.length) : (partitionTable original value count countOriginal).get index = partition
      original value index :=
  dependentTable_get count countOriginal _ index

/-- Adopt the complete same cell bank along exact curve and partition identities. -/
def cellsInTable {source target : RationalCurve} {first last : Purelib.Data.Gaussian.Basic.Canonical}
    {actual supplied : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (bank : Radial.CellPrograms source first last parameter actual)
    (curveOriginal : source = target) (partitionOriginal : actual = supplied) :
    Radial.CellPrograms target first last parameter supplied := by
  subst target
  subst supplied
  exact bank

/-- Materialize the same admitted cell-bank pointers beside supplied exact curve and partition tables.

Each original matrix, floor, derivative bank, program and completed output
head remains stored in its original cell tuple. The finite materialization
reads those tuples once; the two equality transports erase.
-/
def cellTable (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (curveOriginal : ∀ index, curves index = curve original value index)
    (partitions : DependentVector fun index => AxisPartition 0 1
      (Line.Radial.cuts (point (initial original value index)) (point (terminal original value index))))
    (partitionOriginal : ∀ index, partitions.get index = partition original value index) :
    DependentVector fun index => Radial.CellPrograms (curves index)
      (point (initial original value index)) (point (terminal original value index)) parameter (partitions.get index) :=
  dependentTable count countOriginal fun index => cellsInTable (cells original value index)
    (curveOriginal index).symm (partitionOriginal index).symm

/-- Exact cell-cache adoption retains the complete supplied original tuple across both erased index equalities. -/
private theorem cellsInTable_original_proof {source target : RationalCurve} {first last : Canonical}
    {actual supplied : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (bank : CellPrograms source first last parameter actual)
    (curveOriginal : source = target) (partitionOriginal : actual = supplied) :
    HEq (cellsInTable bank curveOriginal partitionOriginal) bank := by
  subst target
  subst supplied
  rfl

/-- Read the same original admitted cell tuple after exact curve and partition adoption without reconstruction. -/
theorem cellsInTable_original {source target : RationalCurve} {first last : Canonical}
    {actual supplied : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (bank : CellPrograms source first last parameter actual)
    (curveOriginal : source = target) (partitionOriginal : actual = supplied) :
    HEq (cellsInTable bank curveOriginal partitionOriginal) bank :=
  cellsInTable_original_proof bank curveOriginal partitionOriginal

/-- An exactly adopted cell entry is the same supplied program at its original transported bound. -/
private theorem cellsInTable_program_proof {source target : RationalCurve} {first last : Canonical}
    {actual supplied : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (bank : CellPrograms source first last parameter actual)
    (curveOriginal : source = target) (partitionOriginal : actual = supplied) (cell : Fin supplied.count) :
    CellPrograms.program (cellsInTable bank curveOriginal partitionOriginal) cell =
      CellPrograms.program bank (Fin.cast (congrArg AxisPartition.count partitionOriginal).symm cell) := by
  subst target
  subst supplied
  rfl

/-- Read the same original cell program after exact curve, partition and bounded-index transport. -/
theorem cellsInTable_program {source target : RationalCurve} {first last : Canonical}
    {actual supplied : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (bank : CellPrograms source first last parameter actual)
    (curveOriginal : source = target) (partitionOriginal : actual = supplied) (cell : Fin supplied.count) :
    CellPrograms.program (cellsInTable bank curveOriginal partitionOriginal) cell =
      CellPrograms.program bank (Fin.cast (congrArg AxisPartition.count partitionOriginal).symm cell) :=
  cellsInTable_program_proof bank curveOriginal partitionOriginal cell

/-- Exact adoption keeps the complete ordered word of original cell programs. -/
theorem cellsInTable_word {source target : RationalCurve} {first last : Canonical}
    {actual supplied : AxisPartition 0 1 (Line.Radial.cuts first last)}
    (bank : CellPrograms source first last parameter actual)
    (curveOriginal : source = target) (partitionOriginal : actual = supplied) :
    List.ofFn (fun cell : Fin supplied.count =>
      CellPrograms.program (cellsInTable bank curveOriginal partitionOriginal) cell) =
        List.ofFn (fun cell : Fin actual.count => CellPrograms.program bank cell) := by
  exact (OfFn.Basic.ofFn_congr (fun cell => cellsInTable_program bank curveOriginal partitionOriginal cell)).trans
    (OfFn.Basic.ofFn_cast (congrArg AxisPartition.count partitionOriginal).symm _)

/-- Every supplied table row is the complete same original admitted cell bank under exact index transport. -/
theorem cellTable_original (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (curveOriginal : ∀ index, curves index = curve original value index)
    (partitions : DependentVector fun index => AxisPartition 0 1
      (Line.Radial.cuts (point (initial original value index)) (point (terminal original value index))))
    (partitionOriginal : ∀ index, partitions.get index = partition original value index)
    (index : Fin entries.length) :
    HEq ((cellTable original value count countOriginal curves curveOriginal partitions partitionOriginal).get index)
      (cells original value index) := by
  dsimp only [cellTable]
  rewrite [dependentTable_get]
  exact cellsInTable_original _ _ _

/-- Each supplied table row retains the exact ordered programmes of its same original radial-cell bank.

Curve and partition equations transport only dependent indices. The
retained programme word is read from the original supplied cell tuple;
no source, head or fold is reconstructed.
-/
theorem cellTable_word (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (curveOriginal : ∀ index, curves index = curve original value index)
    (partitions : DependentVector fun index => AxisPartition 0 1
      (Line.Radial.cuts (point (initial original value index)) (point (terminal original value index))))
    (partitionOriginal : ∀ index, partitions.get index = partition original value index)
    (index : Fin entries.length) :
    List.ofFn (fun cell : Fin (partitions.get index).count => CellPrograms.program
      ((cellTable original value count countOriginal curves curveOriginal partitions partitionOriginal).get index)
        cell) =
    List.ofFn (fun cell : Fin (partition original value index).count =>
      CellPrograms.program (cells original value index) cell) := by
  dsimp only [cellTable]
  rewrite [dependentTable_get]
  exact cellsInTable_word _ _ _

/-- Read the same bounded stored raw Cauchy result without repeating its polynomial computation. -/
@[expose] def entryRaw : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original → Fin entries.length → Int
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.raw value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ => entryRaw tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- An integer reading commutes with the same retained finite ordered map and fold. -/
private theorem foldMap {Index : Type} (reading : Index → Int) (word : List Index) :
    (word.map reading).foldr Int.add 0 = word.foldr (fun index total => reading index + total) 0 := by
  induction word with
  | nil => rfl
  | cons head tail retained => exact congrArg (Int.add (reading head)) retained

/-- The ordered table of actual signed crossing caches is the same structural source-bank fold. -/
private theorem table_crossings : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (List.ofFn (fun index : Fin entries.length => (comparison original value index).traversal.crossings)).foldr
        Int.add 0 = crossings original value
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ tail, value => by
      rewrite [OfFn.Basic.ofFn_succ]
      change value.1.comparison.traversal.crossings +
        (List.ofFn (fun index => (comparison tail value.2 index).traversal.crossings)).foldr Int.add 0 =
          value.1.comparison.traversal.crossings + crossings tail value.2
      exact congrArg (Int.add value.1.comparison.traversal.crossings) (table_crossings tail value.2)

/-- The actual original occurrence word reads the same complete signed cut count as the retained source spine. -/
private theorem fold_crossings {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (value : Sources original) :
    original.positions.foldr (fun index total => (comparison original value index).traversal.crossings + total) 0 =
      crossings original value := by
  rewrite [original.positions_eq]
  have mapped := congrArg (fun values : List Int => values.foldr Int.add 0)
    (OfFn.Basic.map_ofFn (function := fun index : Fin entries.length => index)
      (transform := fun index => (comparison original value index).traversal.crossings))
  exact (foldMap _ _).symm.trans (mapped.trans (table_crossings original value))

/-- The ordered table of retained raw Cauchy values is the same structural source-bank fold. -/
private theorem table_raw : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (List.ofFn (entryRaw original value)).foldr Int.add 0 = raw original value
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ tail, value => by
      rewrite [OfFn.Basic.ofFn_succ]
      change value.1.raw + (List.ofFn (entryRaw tail value.2)).foldr Int.add 0 = value.1.raw + raw tail value.2
      exact congrArg (Int.add value.1.raw) (table_raw tail value.2)

/-- The same original ordered word folds the retained raw caches, including its genuine endpoint phases. -/
theorem fold_raw {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (value : Sources original) :
    original.positions.foldr (fun index total => entryRaw original value index + total) 0 = raw original value := by
  rewrite [original.positions_eq]
  have mapped := congrArg (fun values : List Int => values.foldr Int.add 0)
    (OfFn.Basic.map_ofFn (function := fun index : Fin entries.length => index)
      (transform := entryRaw original value))
  exact (foldMap _ _).symm.trans (mapped.trans (table_raw original value))

/-- The ordered table of actual full scanner turns is the same structural source-bank composition. -/
private theorem table_turns : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      Lifted.sum positive id (List.ofFn (fun index : Fin entries.length =>
        (comparison original value index).traversal.turn)) = turn original value
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ tail, value => by
      rewrite [OfFn.Basic.ofFn_succ]
      change Lifted.compose value.1.comparison.traversal.turn
        (Lifted.sum positive id (List.ofFn (fun index => (comparison tail value.2 index).traversal.turn))) =
          Lifted.compose value.1.comparison.traversal.turn (turn tail value.2)
      exact congrArg (Lifted.compose value.1.comparison.traversal.turn) (table_turns tail value.2)

/-- The original occurrence word preserves the full independent source-scan lift, including every integer circuit. -/
private theorem comparison_sum {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (value : Sources original) :
    Lifted.sum positive (fun index => (comparison original value index).traversal.turn) original.positions =
      turn original value := by
  rewrite [original.positions_eq]
  have mapped := congrArg (Lifted.sum positive id)
    (OfFn.Basic.map_ofFn (function := fun index : Fin entries.length => index)
      (transform := fun index => (comparison original value index).traversal.turn))
  exact (Lifted.sum_map positive id (fun index => (comparison original value index).traversal.turn)
    (List.ofFn fun index : Fin entries.length => index)).symm.trans (mapped.trans (table_turns original value))

/-- The bounded retained raw cache belongs to that exact original prepared polynomial edge. -/
theorem entryRaw_original : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → entryRaw original value index =
        (prepared original value index).edge.doubledWinding
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | _, _, .cons _ _, value, ⟨0, _⟩ => Segment.Sources.raw_original value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      entryRaw_original tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The supplied exact preparation table reads the same already-computed raw cache at each original position. -/
theorem preparationTable_raw (original : Realization positive turns base entries) (value : Sources original)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm)
    (index : Fin entries.length) : entryRaw original value index = (whole.get index).edge.doubledWinding :=
  (entryRaw_original original value index).trans
    (congrArg (fun edge => edge.doubledWinding)
      (preparation_edge original value curves retained whole wholeOriginal index).symm)

/-- Every tabled comparison keeps its same independent scan's complete signed count and lifted turn. -/
theorem comparisonTable_readings (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm)
    (index : Fin entries.length) :
    ((comparisonTable original value count countOriginal curves retained whole wholeOriginal).get
      index).traversal.crossings =
      (comparison original value index).traversal.crossings ∧
    ((comparisonTable original value count countOriginal curves retained whole wholeOriginal).get
      index).traversal.turn =
      (comparison original value index).traversal.turn := by
  dsimp only [comparisonTable]
  rewrite [dependentTable_get]
  exact ⟨Comparison.cast_crossings _ _, Comparison.cast_turn _ _⟩

/-- Pointwise retained integer readings preserve the same ordered occurrence fold. -/
private theorem foldReadings {Index : Type} (word : List Index) (first last : Index → Int)
    (same : ∀ index ∈ word, first index = last index) :
    word.foldr (fun index total => first index + total) 0 = word.foldr (fun index total => last index + total) 0 := by
  induction word with
  | nil => rfl
  | cons head tail retained =>
      exact congrArg₂ Int.add (same head (.head tail))
        (retained (fun index member => same index (.tail head member)))

/-- The actual supplied comparison table and original occurrence word retain the complete original signed cut fold. -/
theorem comparisonTable_crossings (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm) :
    original.positions.foldr (fun index total =>
      ((comparisonTable original value count countOriginal curves retained whole wholeOriginal).get
        index).traversal.crossings + total)
        0 =
        crossings original value :=
  (foldReadings original.positions _ _ (fun index _ =>
    (comparisonTable_readings original value count countOriginal curves retained whole wholeOriginal index).1)).trans
      (fold_crossings original value)

/-- The actual supplied comparison table and original occurrence word retain every circuit of the original full lift. -/
theorem comparisonTable_turn (original : Realization positive turns base entries) (value : Sources original)
    (count : Nat) (countOriginal : count = entries.length)
    (curves : VectorData RationalCurve entries.length)
    (retained : ∀ index, curves index = curve original value index)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (prepared original value index).cast (retained index).symm) :
    Lifted.sum positive (fun index =>
      ((comparisonTable original value count countOriginal curves retained whole wholeOriginal).get
        index).traversal.turn)
        original.positions =
        turn original value :=
  (Lifted.sum_congr positive original.positions _ _ (fun index _ =>
    (comparisonTable_readings original value count countOriginal curves retained whole wholeOriginal index).2)).trans
      (comparison_sum original value)

/-- Adopt the same complete source tuple across its original realization's exact base-direction transport. -/
def castBase {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) (value : Sources original) :
    Sources (original.castBase same) := by
  cases same
  exact Eq.ndrec (motive := fun actual : Realization positive turns first entries => Sources actual)
    value (eq_of_heq (Realization.castBase_original original rfl)).symm

/-- Exact source-family transport retains the complete supplied original payload through equality elimination. -/
private theorem transportSource_original {first : Direction parameter} {entries : List Item}
    {original target : Realization positive turns first entries} (same : original = target) (value : Sources original) :
    HEq (Eq.ndrec (motive := fun actual : Realization positive turns first entries => Sources actual) value same)
      value := by
  cases same
  exact HEq.rfl

/-- Base-direction transport retains the exact original source payload object. -/
theorem castBase_original {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) (value : Sources original) :
    HEq (castBase original same value) value := by
  cases same
  exact transportSource_original (eq_of_heq (Realization.castBase_original original rfl)).symm value

/-- Adopt each supplied original segment source tuple in the same arbitrary endpoint-checked segment word.

The exact original realization factory remains the result index. Structural
recursion consumes the original ordered word and reads one supplied source
tuple per occurrence. Only tuple pairing and erased base/index transports
are needed; no curve, preparation, cell, scan, source or head is rebuilt.
-/
def ofSegments (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
        Sources (Realization.ofSegments positive turns initial segments word path)
  | [], first, _, path =>
      @Eq.ndrec (Realization positive turns first []) (Realization.nil first)
        (fun actual => Sources actual) PUnit.unit (Realization.ofSegments positive turns initial segments [] path)
        (Realization.ofSegments_nil positive turns initial segments path).symm
  | entry :: remaining, first, _, path =>
      let tail := Realization.ofSegments positive turns initial segments remaining path.cons_tail
      let old := Realization.cons (segments entry) tail
      let retained : Sources old := ⟨supplied entry,
        ofSegments positive turns initial segments supplied remaining path.cons_tail⟩
      Eq.ndrec (motive := fun actual : Realization positive turns first (entry :: remaining) => Sources actual)
        (castBase old path.cons_start.symm retained)
        (Realization.ofSegments_cons positive turns initial segments entry remaining path).symm

/-- A supplied source-family reader respects the exact same original equality transport. -/
private theorem read_transportSource {Value : Type u} {ray : Direction parameter} {entries : List Item}
    (read : (actual : Realization positive turns ray entries) → Sources actual → Value)
    {first last : Realization positive turns ray entries} (same : first = last) (value : Sources first) :
    read last (Eq.ndrec (motive := fun actual : Realization positive turns ray entries => Sources actual)
      value same) = read first value := by
  cases same
  rfl

/-- Every supplied source-family reader keeps its original result across the same erased base transport. -/
private theorem read_castBase {Value : Type u} {first last : Direction parameter} {entries : List Item}
    (read : {ray : Direction parameter} → (actual : Realization positive turns ray entries) → Sources actual → Value)
    (original : Realization positive turns first entries) (same : first = last) (value : Sources original) :
    read (original.castBase same) (castBase original same value) = read original value := by
  cases same
  exact read_transportSource (fun actual retained => read actual retained)
    (eq_of_heq (Realization.castBase_original original rfl)).symm value

/-- A supplied source-family reader sees the actual same retained head tuple and recursive tail on nonempty adoption. -/
private theorem read_ofSegments_cons {Value : Type u} (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (entry : Item) (remaining : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun item => (segments item).product) (entry :: remaining) first last)
    (read : {ray : Direction parameter} → (actual : Realization positive turns ray (entry :: remaining)) →
      Sources actual → Value) :
    let tail := Realization.ofSegments positive turns initial segments remaining path.cons_tail
    let retained : Sources (Realization.cons (segments entry) tail) :=
      ⟨supplied entry, ofSegments positive turns initial segments supplied remaining path.cons_tail⟩
    read (Realization.ofSegments positive turns initial segments (entry :: remaining) path)
      (ofSegments positive turns initial segments supplied (entry :: remaining) path) =
        read (Realization.cons (segments entry) tail) retained := by
  dsimp only
  have transported := read_transportSource (fun actual value => read actual value)
    (Realization.ofSegments_cons positive turns initial segments entry remaining path).symm
      (castBase (Realization.cons (segments entry)
        (Realization.ofSegments positive turns initial segments remaining path.cons_tail)) path.cons_start.symm
          ⟨supplied entry, ofSegments positive turns initial segments supplied remaining path.cons_tail⟩)
  exact transported.trans (read_castBase read _ path.cons_start.symm _)

/-- The bounded original curve reader follows the exact supplied entry of the same original occurrence word. -/
private theorem ofSegments_curve_proof (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      curve (Realization.ofSegments positive turns initial segments word path)
        (ofSegments positive turns initial segments supplied word path) index =
          (supplied (word[index.val]'index.isLt)).curve
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => curve actual retained ⟨0, bound⟩)
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => curve actual retained ⟨index + 1, bound⟩)).trans
          (ofSegments_curve_proof positive turns initial segments supplied remaining path.cons_tail
            ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- The assembled source spine's bounded curve reader retains the exact supplied original entry and word index.

Structural recursion follows only the original occurrence list. Its exact
head and tail transports preserve the independently stored original curve
at every bounded index, including repeated and arbitrarily signed entries.
No source, curve, normalization or observation factory is evaluated.
-/
theorem ofSegments_curve (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    curve (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index =
        (supplied (word[index.val]'index.isLt)).curve :=
  ofSegments_curve_proof positive turns initial segments supplied word path index

/-- Equality of two original curve/preparation cache pairs retains their exact dependent preparation payloads. -/
private theorem preparedCache_heq {first last : RationalCurve}
    {left : Prepared first 0 1} {right : Prepared last 0 1}
    (same : (⟨first, left⟩ : PSigma fun curve : RationalCurve => Prepared curve 0 1) = ⟨last, right⟩) :
    HEq left right := by
  cases same
  exact HEq.rfl

/-- The bounded source reader retains each same complete original curve/preparation pair in the supplied word. -/
private theorem ofSegments_preparedCache (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      (⟨curve (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        prepared (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index⟩ :
          PSigma fun actual : RationalCurve => Prepared actual 0 1) =
            ⟨(supplied (word[index.val]'index.isLt)).curve, (supplied (word[index.val]'index.isLt)).prepared⟩
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨curve actual retained ⟨0, bound⟩, prepared actual retained ⟨0, bound⟩⟩ :
          PSigma fun source : RationalCurve => Prepared source 0 1))
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨curve actual retained ⟨index + 1, bound⟩,
          prepared actual retained ⟨index + 1, bound⟩⟩ :
            PSigma fun source : RationalCurve => Prepared source 0 1))).trans
            (ofSegments_preparedCache positive turns initial segments supplied remaining path.cons_tail
              ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- The assembled source spine retains the complete original preparation at its exact supplied word entry.

The original curve and preparation remain one dependent cache pair.
Structural word readback and exact equality elimination identify the same
preparation without rebuilding its derivative, cleared edge or scanner.
-/
theorem ofSegments_prepared (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    HEq (prepared (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index)
        (supplied (word[index.val]'index.isLt)).prepared :=
  preparedCache_heq (ofSegments_preparedCache positive turns initial segments supplied word path index)

/-- The complete comparison in a retained curve/preparation/comparison tuple respects its exact tuple equality. -/
private theorem comparisonCache_heq {first last : RationalCurve}
    {leftPrepared : Prepared first 0 1} {rightPrepared : Prepared last 0 1}
    {left : Comparison leftPrepared.edge parameter} {right : Comparison rightPrepared.edge parameter}
    (same : (⟨first, leftPrepared, left⟩ : PSigma fun curve : RationalCurve =>
      PSigma fun whole : Prepared curve 0 1 => Comparison whole.edge parameter) =
        ⟨last, rightPrepared, right⟩) : HEq left right := by
  cases same
  exact HEq.rfl

/-- Each recursive source read retains the supplied curve, preparation and independent comparison tuple. -/
private theorem ofSegments_comparisonCache (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      (⟨curve (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        prepared (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        comparison (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index⟩ :
        PSigma fun source : RationalCurve =>
          PSigma fun whole : Prepared source 0 1 => Comparison whole.edge parameter) =
      ⟨(supplied (word[index.val]'index.isLt)).curve, (supplied (word[index.val]'index.isLt)).prepared,
        (supplied (word[index.val]'index.isLt)).comparison⟩
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨curve actual retained ⟨0, bound⟩, prepared actual retained ⟨0, bound⟩,
          comparison actual retained ⟨0, bound⟩⟩ : PSigma fun source : RationalCurve =>
            PSigma fun whole : Prepared source 0 1 => Comparison whole.edge parameter))
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨curve actual retained ⟨index + 1, bound⟩,
          prepared actual retained ⟨index + 1, bound⟩, comparison actual retained ⟨index + 1, bound⟩⟩ :
            PSigma fun source : RationalCurve =>
              PSigma fun whole : Prepared source 0 1 => Comparison whole.edge parameter))).trans
        (ofSegments_comparisonCache positive turns initial segments supplied remaining path.cons_tail
          ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- Every adopted segment word retains its complete independently computed original comparison at the actual occurrence.

The original ordered word chooses the supplied source tuple. Exact
curve/preparation index transports preserve the entire comparison payload,
including its genuine scanner traversal and all signed turns and cuts.
-/
theorem ofSegments_comparison (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    HEq (comparison (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index)
        (supplied (word[index.val]'index.isLt)).comparison :=
  comparisonCache_heq (ofSegments_comparisonCache positive turns initial segments supplied word path index)

/-- A bounded recursive source read retains the same independent scan's original initial direction. -/
private theorem ofSegments_initialCache (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      Sources.initial (Realization.ofSegments positive turns initial segments word path)
        (ofSegments positive turns initial segments supplied word path) index =
          (supplied (word[index.val]'index.isLt)).initial
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => Sources.initial actual retained ⟨0, bound⟩)
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => Sources.initial actual retained ⟨index + 1, bound⟩)).trans
      (ofSegments_initialCache positive turns initial segments supplied remaining path.cons_tail
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- Each adopted source occurrence has the actual initial ray of its same supplied original segment. -/
theorem ofSegments_initial (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    Sources.initial (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index = initial (word[index.val]'index.isLt) :=
  (ofSegments_initialCache positive turns initial segments supplied word path index).trans
    (supplied (word[index.val]'index.isLt)).initial_eq

/-- A bounded recursive source read retains the same independent scan's original terminal direction. -/
private theorem ofSegments_terminalCache (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      terminal (Realization.ofSegments positive turns initial segments word path)
        (ofSegments positive turns initial segments supplied word path) index =
          (supplied (word[index.val]'index.isLt)).terminal
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => terminal actual retained ⟨0, bound⟩)
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => terminal actual retained ⟨index + 1, bound⟩)).trans
      (ofSegments_terminalCache positive turns initial segments supplied remaining path.cons_tail
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- Each adopted source occurrence has the actual cached product ray of its same supplied original segment. -/
theorem ofSegments_terminal (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    terminal (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index =
        (segments (word[index.val]'index.isLt)).product :=
  (ofSegments_terminalCache positive turns initial segments supplied word path index).trans
    (supplied (word[index.val]'index.isLt)).terminal_eq

/-- The original partition payload respects an equality of its complete retained endpoint/partition tuple. -/
private theorem partitionCache_heq {first last otherFirst otherLast : Direction parameter}
    {left : AxisPartition 0 1 (cuts (point first) (point last))}
    {right : AxisPartition 0 1 (cuts (point otherFirst) (point otherLast))}
    (same : (⟨first, last, left⟩ : PSigma fun first : Direction parameter =>
      PSigma fun last : Direction parameter => AxisPartition 0 1 (cuts (point first) (point last))) =
        ⟨otherFirst, otherLast, right⟩) : HEq left right := by
  cases same
  exact HEq.rfl

/-- Recursive source readback retains the entire same endpoint-indexed partition tuple at each occurrence. -/
private theorem ofSegments_partitionCache (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      (⟨Sources.initial (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        terminal (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        partition (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index⟩ :
        PSigma fun first : Direction parameter => PSigma fun last : Direction parameter =>
          AxisPartition 0 1 (cuts (point first) (point last))) =
      ⟨(supplied (word[index.val]'index.isLt)).initial, (supplied (word[index.val]'index.isLt)).terminal,
        (supplied (word[index.val]'index.isLt)).partitionAtEndpoints⟩
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨Sources.initial actual retained ⟨0, bound⟩, terminal actual retained ⟨0, bound⟩,
          partition actual retained ⟨0, bound⟩⟩ : PSigma fun first : Direction parameter =>
            PSigma fun last : Direction parameter => AxisPartition 0 1 (cuts (point first) (point last))))
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨Sources.initial actual retained ⟨index + 1, bound⟩,
          terminal actual retained ⟨index + 1, bound⟩, partition actual retained ⟨index + 1, bound⟩⟩ :
            PSigma fun first : Direction parameter => PSigma fun last : Direction parameter =>
              AxisPartition 0 1 (cuts (point first) (point last))))).trans
        (ofSegments_partitionCache positive turns initial segments supplied remaining path.cons_tail
          ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- Each adopted occurrence retains its entire original partition, including its ordered cuts and cells.

Only the actual independent initial and terminal sample indices are
transported. The complete supplied partition is unchanged; no cuts,
partition construction or cell cache is evaluated again.
-/
theorem ofSegments_partition (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    HEq (partition (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index)
        (supplied (word[index.val]'index.isLt)).partition :=
  (partitionCache_heq (ofSegments_partitionCache positive turns initial segments supplied word path index)).trans
    (supplied (word[index.val]'index.isLt)).partitionAtEndpoints_original

/-- An equality of complete curve/endpoint/partition/cell tuples retains the same original cell payload. -/
private theorem cellsCache_heq {firstCurve lastCurve : RationalCurve}
    {first last otherFirst otherLast : Direction parameter}
    {firstPartition : AxisPartition 0 1 (cuts (point first) (point last))}
    {lastPartition : AxisPartition 0 1 (cuts (point otherFirst) (point otherLast))}
    {left : CellPrograms firstCurve (point first) (point last) parameter firstPartition}
    {right : CellPrograms lastCurve (point otherFirst) (point otherLast) parameter lastPartition}
    (same : (⟨firstCurve, first, last, firstPartition, left⟩ :
      PSigma fun curve : RationalCurve => PSigma fun first : Direction parameter =>
        PSigma fun last : Direction parameter =>
          PSigma fun actual : AxisPartition 0 1 (cuts (point first) (point last)) =>
            CellPrograms curve (point first) (point last) parameter actual) =
        ⟨lastCurve, otherFirst, otherLast, lastPartition, right⟩) : HEq left right := by
  cases same
  exact HEq.rfl

/-- Recursive source readback retains the entire same original curve, endpoint, partition and cell tuple. -/
private theorem ofSegments_cellsCache (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) :
    (word : List Item) → {first last : Direction parameter} →
      (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last) →
      (index : Fin word.length) →
      (⟨curve (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        Sources.initial (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        terminal (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        partition (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index,
        cells (Realization.ofSegments positive turns initial segments word path)
          (ofSegments positive turns initial segments supplied word path) index⟩ :
        PSigma fun curve : RationalCurve => PSigma fun first : Direction parameter =>
          PSigma fun last : Direction parameter =>
            PSigma fun actual : AxisPartition 0 1 (cuts (point first) (point last)) =>
              CellPrograms curve (point first) (point last) parameter actual) =
      ⟨(supplied (word[index.val]'index.isLt)).curve,
        (supplied (word[index.val]'index.isLt)).initial, (supplied (word[index.val]'index.isLt)).terminal,
        (supplied (word[index.val]'index.isLt)).partitionAtEndpoints,
        (supplied (word[index.val]'index.isLt)).cellsAtEndpoints⟩
  | [], _, _, _, index => False.elim (Nat.not_lt_zero _ index.isLt)
  | entry :: remaining, _, _, path, ⟨0, bound⟩ =>
      read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨curve actual retained ⟨0, bound⟩, Sources.initial actual retained ⟨0, bound⟩,
          terminal actual retained ⟨0, bound⟩, partition actual retained ⟨0, bound⟩,
          cells actual retained ⟨0, bound⟩⟩ :
            PSigma fun curve : RationalCurve => PSigma fun first : Direction parameter =>
              PSigma fun last : Direction parameter =>
                PSigma fun actual : AxisPartition 0 1 (cuts (point first) (point last)) =>
                  CellPrograms curve (point first) (point last) parameter actual))
  | entry :: remaining, _, _, path, ⟨index + 1, bound⟩ =>
      (read_ofSegments_cons positive turns initial segments supplied entry remaining path
        (fun actual retained => (⟨curve actual retained ⟨index + 1, bound⟩,
          Sources.initial actual retained ⟨index + 1, bound⟩, terminal actual retained ⟨index + 1, bound⟩,
          partition actual retained ⟨index + 1, bound⟩, cells actual retained ⟨index + 1, bound⟩⟩ :
            PSigma fun curve : RationalCurve => PSigma fun first : Direction parameter =>
              PSigma fun last : Direction parameter =>
                PSigma fun actual : AxisPartition 0 1 (cuts (point first) (point last)) =>
                  CellPrograms curve (point first) (point last) parameter actual))).trans
        (ofSegments_cellsCache positive turns initial segments supplied remaining path.cons_tail
          ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

/-- Each adopted source occurrence retains the entire original admitted radial-cell cache.

Its curve, endpoint and partition transports preserve the same matrices,
floors, physical/projected preparations, programs and completed heads.
Structural word lookup selects only the supplied original cache payload.
-/
theorem ofSegments_cells (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    HEq (cells (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index)
        (supplied (word[index.val]'index.isLt)).cells :=
  (cellsCache_heq (ofSegments_cellsCache positive turns initial segments supplied word path index)).trans
    (supplied (word[index.val]'index.isLt)).cellsAtEndpoints_original

/-- Every adopted source occurrence retains its exact supplied ordered radial-cell programme word.

The original recursive cache readback preserves its curve, both endpoint
samples, partition and complete admitted cell tuple together. The word
reader transports these same indices and retains all programme pointers.
-/
theorem ofSegments_cell_word (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (supplied : ∀ entry, Segment.Sources (segments entry)) (word : List Item)
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last)
    (index : Fin word.length) :
    List.ofFn (fun cell : Fin (partition (Realization.ofSegments positive turns initial segments word path)
      (ofSegments positive turns initial segments supplied word path) index).count =>
      CellPrograms.program (cells (Realization.ofSegments positive turns initial segments word path)
        (ofSegments positive turns initial segments supplied word path) index) cell) =
    List.ofFn (fun cell : Fin (supplied (word[index.val]'index.isLt)).partition.count =>
      CellPrograms.program (supplied (word[index.val]'index.isLt)).cells cell) := by
  have same := ofSegments_cellsCache positive turns initial segments supplied word path index
  have mapped := congrArg (fun retained :
      PSigma fun curve : RationalCurve => PSigma fun first : Direction parameter =>
        PSigma fun last : Direction parameter =>
          PSigma fun actual : AxisPartition 0 1 (cuts (point first) (point last)) =>
            CellPrograms curve (point first) (point last) parameter actual =>
      List.ofFn (fun cell : Fin retained.2.2.2.1.count => CellPrograms.program retained.2.2.2.2 cell)) same
  exact mapped.trans (supplied (word[index.val]'index.isLt)).cellsAtEndpoints_word

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources

namespace Purelib.Geometry.Rational.Polygon.Turning.Segment.Sources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line
open Line.Radial

variable {count : Nat} {parameter : Rational} {initial : Fin count → Direction parameter}
  {turns : Fin count → Lifted parameter}
  {segments : DependentVector fun index => Segment (initial index) (turns index)}
  (supplied : DependentVector fun index => Sources (segments.get index))

/-- Materialize the same original source-curve pointers in their actual bounded segment order. -/
def curveRows : VectorData RationalCurve count := vectorOfFn fun index => (supplied.get index).curve

/-- Every curve entry is the same already retained original source curve. -/
theorem curveRows_get (index : Fin count) : curveRows supplied index = (supplied.get index).curve :=
  vectorOfFn_apply _ index

/-- Adopt the same complete preparations beside a supplied exact curve table without another derivative or scan. -/
def preparationRows (curves : VectorData RationalCurve count)
    (original : ∀ index, curves index = (supplied.get index).curve) :
    DependentVector fun index => Prepared (curves index) 0 1 :=
  .ofFn fun index => (supplied.get index).prepared.cast (original index).symm

/-- Each adopted preparation is the complete same cache under only its exact retained curve equality. -/
theorem preparationRows_get (curves : VectorData RationalCurve count)
    (original : ∀ index, curves index = (supplied.get index).curve) (index : Fin count) :
    (preparationRows supplied curves original).get index =
      (supplied.get index).prepared.cast (original index).symm := DependentVector.ofFn_get _ index

/-- A supplied exact preparation table preserves each original cleared polynomial edge. -/
theorem preparationRows_edge (curves : VectorData RationalCurve count)
    (curveOriginal : ∀ index, curves index = (supplied.get index).curve)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (wholeOriginal : ∀ index, whole.get index = (supplied.get index).prepared.cast (curveOriginal index).symm)
    (index : Fin count) : (whole.get index).edge = (supplied.get index).prepared.edge :=
  (congrArg Prepared.edge (wholeOriginal index)).trans (Prepared.cast_edge _ _)

/-- Materialize the same independent comparison pointers through their genuine retained cleared-edge readbacks. -/
def comparisonRows (curves : VectorData RationalCurve count)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (original : ∀ index, (whole.get index).edge = (supplied.get index).prepared.edge) :
    DependentVector fun index => Comparison (whole.get index).edge parameter :=
  .ofFn fun index => (supplied.get index).comparison.cast (original index).symm

/-- Each saved comparison retains its original scan with only the erased exact cleared-edge transport. -/
theorem comparisonRows_get (curves : VectorData RationalCurve count)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (original : ∀ index, (whole.get index).edge = (supplied.get index).prepared.edge) (index : Fin count) :
    (comparisonRows supplied curves whole original).get index =
      (supplied.get index).comparison.cast (original index).symm := DependentVector.ofFn_get _ index

/-- The complete independent source comparison stays the same cache after its exact cleared-edge adoption. -/
theorem comparisonRows_original (curves : VectorData RationalCurve count)
    (whole : DependentVector fun index => Prepared (curves index) 0 1)
    (original : ∀ index, (whole.get index).edge = (supplied.get index).prepared.edge) (index : Fin count) :
    HEq ((comparisonRows supplied curves whole original).get index) (supplied.get index).comparison :=
  (heq_of_eq (comparisonRows_get supplied curves whole original index)).trans (Comparison.cast_original _ _)

/-- Materialize the same original ordered partition pointers at their genuine retained segment endpoints. -/
def partitionRows : DependentVector fun index => AxisPartition 0 1
    (cuts (point (initial index)) (point (segments.get index).product)) :=
  .ofFn fun index => (supplied.get index).partition

/-- Every materialized partition is the same original source-row cut and interval cache. -/
theorem partitionRows_get (index : Fin count) : (partitionRows supplied).get index =
    (supplied.get index).partition := DependentVector.ofFn_get _ index

/-- Adopt the complete same source-cell tuples beside exact supplied curve and partition tables.

Matrices, restrictions, floors, physical/projected preparations, programs
and completed heads remain in their original retained tuples. The finite
builder changes only the two defining table indices; it executes no
source, output, scanner, coefficient or cell-program factory.
-/
def cellRows (curves : VectorData RationalCurve count)
    (curveOriginal : ∀ index, curves index = (supplied.get index).curve)
    (partitions : DependentVector fun index => AxisPartition 0 1
      (cuts (point (initial index)) (point (segments.get index).product)))
    (partitionOriginal : ∀ index, partitions.get index = (supplied.get index).partition) :
    DependentVector fun index => CellPrograms (curves index) (point (initial index))
      (point (segments.get index).product) parameter (partitions.get index) :=
  .ofFn fun index => Realization.Sources.cellsInTable (supplied.get index).cells
    (curveOriginal index).symm (partitionOriginal index).symm

/-- Each adopted full source-cell row is exactly the original two-index cache transport. -/
theorem cellRows_get (curves : VectorData RationalCurve count)
    (curveOriginal : ∀ index, curves index = (supplied.get index).curve)
    (partitions : DependentVector fun index => AxisPartition 0 1
      (cuts (point (initial index)) (point (segments.get index).product)))
    (partitionOriginal : ∀ index, partitions.get index = (supplied.get index).partition) (index : Fin count) :
    (cellRows supplied curves curveOriginal partitions partitionOriginal).get index =
      Realization.Sources.cellsInTable (supplied.get index).cells
        (curveOriginal index).symm (partitionOriginal index).symm := DependentVector.ofFn_get _ index

/-- The entire original cell payload remains unchanged across the exact supplied table indices. -/
theorem cellRows_original (curves : VectorData RationalCurve count)
    (curveOriginal : ∀ index, curves index = (supplied.get index).curve)
    (partitions : DependentVector fun index => AxisPartition 0 1
      (cuts (point (initial index)) (point (segments.get index).product)))
    (partitionOriginal : ∀ index, partitions.get index = (supplied.get index).partition) (index : Fin count) :
    HEq ((cellRows supplied curves curveOriginal partitions partitionOriginal).get index)
      (supplied.get index).cells :=
  (heq_of_eq (cellRows_get supplied curves curveOriginal partitions partitionOriginal index)).trans
    (Realization.Sources.cellsInTable_original _ _ _)

/-- A source bank indexed by an actual comparison's initial ray and complete turn retains its cut crossings.

The original source and normalized segment scans remain supplied caches.
Their independently proved whole turns and actual initial sample identity
identify the final absolute lift; no crossing or source-output relation is
a premise, and no scan or endpoint normalization is reconstructed.
-/
theorem crossings_eq {edge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge}
    (comparison : Comparison edge parameter)
    (segment : Segment comparison.traversal.initial.direction comparison.traversal.turn)
    (value : Sources segment) :
    value.comparison.traversal.crossings = comparison.traversal.crossings := by
  have turns : value.comparison.traversal.turn = comparison.traversal.turn :=
    value.readings.2.1.trans segment.turn_eq
  have initialSame : value.comparison.traversal.initial.direction = comparison.traversal.initial.direction :=
    value.initial_eq
  have actual := value.comparison.traversal.final_winding
  rewrite [initialSame, turns] at actual
  exact actual.symm.trans comparison.traversal.final_winding

end Purelib.Geometry.Rational.Polygon.Turning.Segment.Sources

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {parameter : Rational} {positive : 0 < parameter} {Item : Type} {turns : Item → Lifted parameter}

/-- Transport the same complete source tuple along its original segment's base equality. -/
private def segmentSource {first last : Direction parameter} {turn : Lifted parameter}
    (retained : Segment first turn) (same : first = last) (value : Segment.Sources retained) :
    Segment.Sources (Eq.ndrec (motive := fun ray => Segment ray turn) retained same) := by
  cases same
  exact value

/-- Base transport preserves the supplied complete source's original curve. -/
private theorem segmentSource_curve {first last : Direction parameter} {turn : Lifted parameter}
    (retained : Segment first turn) (same : first = last) (value : Segment.Sources retained) :
    (segmentSource retained same value).curve = value.curve := by
  cases same
  rfl

/-- Base transport preserves the complete source's original differential preparation. -/
private theorem segmentSource_prepared {first last : Direction parameter} {turn : Lifted parameter}
    (retained : Segment first turn) (same : first = last) (value : Segment.Sources retained) :
    HEq (segmentSource retained same value).prepared value.prepared := by
  cases same
  exact HEq.rfl

/-- Base transport preserves the complete source's independently computed scan. -/
private theorem segmentSource_comparison {first last : Direction parameter} {turn : Lifted parameter}
    (retained : Segment first turn) (same : first = last) (value : Segment.Sources retained) :
    HEq (segmentSource retained same value).comparison value.comparison := by
  cases same
  exact HEq.rfl

/-- Read the complete source tuple of the same bounded original segment.

The returned tuple is the retained source payload in the supplied spine.
Its complete segment index comes from the original realization reader; no
curve, differential, scanner, partition or programme is constructed.
-/
def segment : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → Sources original → (index : Fin entries.length) →
      Segment.Sources (Realization.segment original index).2
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, value, ⟨0, _⟩ =>
      segmentSource retained retained.initial_direction.symm value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      segment tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The selected complete source tuple contains exactly the original bounded curve cache. -/
theorem segment_curve : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → (segment original value index).curve = curve original value index
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, value, ⟨0, _⟩ =>
      segmentSource_curve retained retained.initial_direction.symm value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      segment_curve tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The complete source tuple keeps the same bounded preparation with its actual curve index. -/
theorem segment_prepared : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → HEq (segment original value index).prepared (prepared original value index)
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, value, ⟨0, _⟩ =>
      segmentSource_prepared retained retained.initial_direction.symm value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      segment_prepared tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The complete source tuple keeps the same independently retained bounded scan. -/
theorem segment_comparison : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) → HEq (segment original value index).comparison (comparison original value index)
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, value, ⟨0, _⟩ =>
      segmentSource_comparison retained retained.initial_direction.symm value.1
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      segment_comparison tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Reading position zero retains the entire supplied head source tuple under its exact base-index transport. -/
theorem segment_cons_zero {base : Direction parameter} {entry : Item} {remaining : List Item}
    (retained : Segment base (turns entry))
    (tail : Realization positive turns retained.product remaining)
    (value : Sources (Realization.cons retained tail)) (bound : 0 < (entry :: remaining).length) :
    HEq (segment (Realization.cons retained tail) value ⟨0, bound⟩) value.1 := by
  have unchanged {first last : Direction parameter} {turn : Lifted parameter}
      (original : Segment first turn) (same : first = last) (source : Segment.Sources original) :
      HEq (segmentSource original same source) source := by
    cases same
    exact HEq.rfl
  exact unchanged retained retained.initial_direction.symm value.1

/-- The opaque selector follows the same original tail with its complete source payload. -/
private theorem segment_cons_succ_proof {base : Direction parameter} {entry : Item} {remaining : List Item}
    (retained : Segment base (turns entry))
    (tail : Realization positive turns retained.product remaining)
    (value : Sources (Realization.cons retained tail)) (index : Nat)
    (bound : index + 1 < (entry :: remaining).length) :
    segment (Realization.cons retained tail) value ⟨index + 1, bound⟩ =
      segment tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩ := rfl

/-- Reading a successor position retains the exact complete source tuple selected in the original tail. -/
theorem segment_cons_succ {base : Direction parameter} {entry : Item} {remaining : List Item}
    (retained : Segment base (turns entry))
    (tail : Realization positive turns retained.product remaining)
    (value : Sources (Realization.cons retained tail)) (index : Nat)
    (bound : index + 1 < (entry :: remaining).length) :
    segment (Realization.cons retained tail) value ⟨index + 1, bound⟩ =
      segment tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩ :=
  segment_cons_succ_proof retained tail value index bound

open Purelib.RationalFunctions.Curve.Canonical.Line

/-- Base transport retains the complete same ordered original cell-programme word. -/
private theorem segmentSource_word {first last : Direction parameter} {turn : Lifted parameter}
    (retained : Segment first turn) (same : first = last) (value : Segment.Sources retained) :
    List.ofFn (fun cell : Fin (segmentSource retained same value).partition.count =>
      Radial.CellPrograms.program
        (segmentSource retained same value).cells cell) =
    List.ofFn (fun cell : Fin value.partition.count =>
      Radial.CellPrograms.program value.cells cell) := by
  cases same
  rfl

/-- The selected complete segment source keeps the original row's exact ordered programme occurrences.

Only the stored base and endpoint sample indices are transported. Both
words use the same original partition and admitted-cell payloads; no
source, cell, programme, head or observation is constructed.
-/
private theorem segment_word_proof : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) →
      List.ofFn (fun cell : Fin (segment original value index).partition.count =>
        Radial.CellPrograms.program
          (segment original value index).cells cell) =
      List.ofFn (fun cell : Fin (partition original value index).count =>
        Radial.CellPrograms.program
          (cells original value index) cell)
  | _, _, .nil _, _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, value, ⟨0, _⟩ =>
      (segmentSource_word retained retained.initial_direction.symm value.1).trans
        (Segment.Sources.cellsAtEndpoints_word value.1).symm
  | _, _, .cons _ tail, value, ⟨index + 1, bound⟩ =>
      segment_word_proof tail value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The selected complete source row retains the original ordered programme word through its same endpoint casts. -/
theorem segment_word : {base : Direction parameter} → {entries : List Item} →
    (original : Realization positive turns base entries) → (value : Sources original) →
      (index : Fin entries.length) →
      List.ofFn (fun cell : Fin (segment original value index).partition.count =>
        Radial.CellPrograms.program
          (segment original value index).cells cell) =
      List.ofFn (fun cell : Fin (partition original value index).count =>
        Radial.CellPrograms.program
          (cells original value index) cell) :=
  segment_word_proof

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources
