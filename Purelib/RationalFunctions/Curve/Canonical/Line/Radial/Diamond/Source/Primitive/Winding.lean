module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Winding
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Geometric
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Ring.IntCast
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.Ring

/-!
# Source primitive residuals on the original scanner branch

The actual radial cell endpoints determine both their canonical primitive
increments and their independent cover-prefix readings. The included-cut
point potential retains the supplied original period cache, so finite
endpoint telescoping keeps its residual separate from full-period copies.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data (Sign)
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn.Basic (length_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Sign.Pair
open Purelib.Algebra.Ring
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → AxisInterval
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Algebra.FiniteSum.Rational
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Gaussian
open Purelib.Polynomial.Geometry.Grid

/-- A nonzero actual radial denominator identifies its terminal reading with the same local first axis coordinate. -/
private theorem terminal_iff (entry : Quadrant) (start finish : Canonical) (time : Rational)
    (defined : Parameter.denominator (parameterMatrix entry start finish) time ≠ 0) :
    Parameter.value (parameterMatrix entry start finish) time = 1 ↔
      (Quadrant.unrotate entry (coordinates start finish time)).x = 0 := by
  rewrite [parameterMatrix_denominator] at defined
  rewrite [parameterMatrix_value]
  let point := Quadrant.unrotate entry (coordinates start finish time)
  change point.x + point.y ≠ 0 at defined
  change point.y / (point.x + point.y) = 1 ↔ point.x = 0
  constructor
  · intro reading
    have cancel := Fraction.Field.div_mul_cancel_of_ne point.y (point.x + point.y) defined
    rewrite [reading] at cancel
    have sum : point.x + point.y = point.y := (Fraction.one_mul _).symm.trans cancel
    calc
      point.x = (point.x + point.y) - point.y := by ring1
      _ = point.y - point.y := congrArg (fun value : Rational => value - point.y) sum
      _ = 0 := by ring1
  · intro zero
    rewrite [zero, Fraction.zero_add]
    have nonzero : point.y ≠ 0 := by
      intro same
      exact defined (by rewrite [zero, same]; ring1)
    exact (Fraction.Field.div_eq_mul_inv_direct _ _).trans (Fraction.Field.mul_inv_cancel _ nonzero)

/-- A quadrant-three radial endpoint has exactly the original included-cut source correction.

The original closed cell and its nonzero actual point prove denominator
positivity. Neither an orientation restriction nor a scanner reading is a
premise, so stationary and descending physical segments remain included.
-/
theorem branchCorrection_at (period : Canonical) (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish)) {cell : AxisInterval} (member : cell ∈ actual.intervals)
    (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper)
    (nonzero : coordinates start finish time ≠ ⟨0, 0⟩) :
    branchCorrection period (quadrant start finish cell)
        (Parameter.value (parameterMatrix (quadrant start finish cell) start finish) time) =
      if (quadrant start finish cell).val = 3 then
        (1 - (Cut.lowerIndicator (Sign.ofCoordinate (coordinates start finish time).y) : Canonical)) * period
      else 0 := by
  by_cases third : (quadrant start finish cell).val = 3
  · have equal : quadrant start finish cell = 3 := Fin.ext third
    have signs := quadrant_contains start finish actual member time inside
    have positive := radius_positive_of_coordinates start finish actual member time inside nonzero
    have defined : Parameter.denominator (parameterMatrix (quadrant start finish cell) start finish) time ≠ 0 := by
      rewrite [parameterMatrix_denominator]
      exact positive.ne.symm
    have terminal := terminal_iff (quadrant start finish cell) start finish time defined
    rewrite [equal] at signs terminal ⊢
    have nonpositive : (coordinates start finish time).y ≤ 0 := by
      have reflected := Arithmetic.neg_le_neg_direct signs.1
      change -(-(coordinates start finish time).y) ≤ -(0 : Rational) at reflected
      rewrite [show -(-(coordinates start finish time).y) = (coordinates start finish time).y by ring1,
        show -(0 : Rational) = 0 by ring1] at reflected
      exact reflected
    by_cases axis : (coordinates start finish time).y = 0
    · have reading : Parameter.value (parameterMatrix 3 start finish) time = 1 := terminal.mpr (by
        change -(coordinates start finish time).y = 0
        rewrite [axis]
        ring1)
      rewrite [branchCorrection_eq, ite_eq_left (show (3 : Quadrant).val = 3 from rfl), ite_eq_left reading,
        Path.indicator_of_nonnegative (by rewrite [axis]; exact Basic.le_refl _), IntCast.cast_zero]
      change period = (1 - (0 : Canonical)) * period
      ring1
    · have negative : (coordinates start finish time).y < 0 :=
        ⟨nonpositive, fun reverse => axis (Basic.le_antisymm _ _ nonpositive reverse)⟩
      have reading : Parameter.value (parameterMatrix 3 start finish) time ≠ 1 := by
        intro same
        have zero := terminal.mp same
        change -(coordinates start finish time).y = 0 at zero
        exact axis (by
          calc
            (coordinates start finish time).y = -(-(coordinates start finish time).y) := by ring1
            _ = -(0 : Rational) := congrArg Neg.neg zero
            _ = 0 := by ring1)
      rewrite [branchCorrection_eq, ite_eq_left (show (3 : Quadrant).val = 3 from rfl), ite_eq_right reading,
        Path.indicator_of_negative negative]
      change (0 : Canonical) = (1 - 1) * period
      ring1
  · rewrite [branchCorrection_eq, ite_eq_right third, ite_eq_right third]
    rfl

/-- The actual source cut corrections differ by precisely the same original cover-prefix increment times its period.

The independently retained cover supplies the signed count. The original
physical preparation and exhaustive axis cell prove its endpoint signs;
no period/source equality or desired winding value is supplied.
-/
theorem branchCorrection_prefix (period : Canonical) (start finish : Canonical)
    (curve : RationalCurve) (curve_original : curve = segment start finish)
    (whole : RationalCurve.Turning.Prepared curve 0 1) (parameter : Rational)
    (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) {cell : AxisInterval} (member : cell ∈ actual.intervals) :
    branchCorrection period (quadrant start finish cell)
        (Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.upper) -
      branchCorrection period (quadrant start finish cell)
        (Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.lower) =
      ((comparison.traversal.cover.prefixCount cell.upper -
        comparison.traversal.cover.prefixCount cell.lower : Int) : Canonical) * period := by
  have bounds := actual.interval_bounds member
  have lowerNonzero := coordinates_nonzero_of_comparison start finish curve curve_original whole parameter comparison
    cell.lower ⟨bounds.1, cell.ordered.le.trans bounds.2⟩
  have upperNonzero := coordinates_nonzero_of_comparison start finish curve curve_original whole parameter comparison
    cell.upper ⟨bounds.1.trans cell.ordered.le, bounds.2⟩
  rewrite [branchCorrection_at period start finish actual member cell.upper
    ⟨cell.ordered.le, Basic.le_refl _⟩ upperNonzero,
    branchCorrection_at period start finish actual member cell.lower
      ⟨Basic.le_refl _, cell.ordered.le⟩ lowerNonzero,
    Radial.Winding.cell_prefix_difference start finish curve curve_original whole parameter comparison
      actual cell member]
  cases curve_original
  rewrite [segment_edge_imaginary, segment_edge_imaginary, coordinates_eq, coordinates_eq]
  by_cases third : (quadrant start finish cell).val = 3
  · rewrite [ite_eq_left third, ite_eq_left third, ite_eq_left third, IntCast.sub]
    ring1
  · rewrite [ite_eq_right third, ite_eq_right third, ite_eq_right third, IntCast.cast_zero]
    ring1

/-- Read the included-cut source potential at the same actual Cartesian point.

The original finite quadrant selector supplies its closed region. The
retained primitive bank and supplied period preparation determine the
local radial reading, including shared-axis and positive-cut endpoints.
-/
def pointValue {cells : Cells} (bank : Bank cells) {program : CertifiedProgram.Program periodOperations}
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (point : Point Rational) : Canonical :=
  let entry := (Quadrant.select point).val
  let rotated := Quadrant.unrotate entry point
  branchValue bank prepared entry (rotated.y / (rotated.x + rotated.y))

/-- Read one actual retained cell's canonical primitive increment from its original radial matrix.

The supplied primitive bank remains unchanged. The finite coordinate
selector and matrix are retained local values, and the same primitive is
evaluated at the actual upper and lower physical parameters.
-/
def cellValue {cells : Cells} (bank : Bank cells) (start finish : Canonical) (cell : AxisInterval) : Canonical :=
  let entry := quadrant start finish cell
  let matrix := parameterMatrix entry start finish
  let primitive := bank.get entry
  primitive.value.eval ⟨Parameter.value matrix cell.upper, 0⟩ -
    primitive.value.eval ⟨Parameter.value matrix cell.lower, 0⟩

/-- The original cell reader has its same literal cached-primitive and actual radial-endpoint expression. -/
private theorem cellValue_readback {cells : Cells} (bank : Bank cells) (start finish : Canonical)
    (cell : AxisInterval) : cellValue bank start finish cell =
      let entry := quadrant start finish cell
      let matrix := parameterMatrix entry start finish
      (bank.get entry).value.eval (⟨Parameter.value matrix cell.upper, 0⟩ : Canonical) -
        (bank.get entry).value.eval (⟨Parameter.value matrix cell.lower, 0⟩ : Canonical) := rfl

/-- Read the actual original cell's same retained primitive at its original radial endpoints. -/
theorem cellValue_eq {cells : Cells} (bank : Bank cells) (start finish : Canonical)
    (cell : AxisInterval) : cellValue bank start finish cell =
      let entry := quadrant start finish cell
      let matrix := parameterMatrix entry start finish
      (bank.get entry).value.eval (⟨Parameter.value matrix cell.upper, 0⟩ : Canonical) -
        (bank.get entry).value.eval (⟨Parameter.value matrix cell.lower, 0⟩ : Canonical) :=
  cellValue_readback bank start finish cell

/-- Values along the same actual increasing walk telescope through its retained endpoint incidences. -/
private theorem value_sum_walk (reading : Rational → Canonical) {intervals : List AxisInterval} :
    {first last : Rational} → (walk : AxisWalks.IncreasingWalk intervals first last) →
      Norm.Sum.Basic.gaussianSum (walk.edges.map (fun cell => reading cell.upper - reading cell.lower)) =
        reading last - reading first
  | _, _, .nil _ => by change (0 : Canonical) = _ - _; ring1
  | _, finish, .cons cell _ tail => by
      change reading cell.upper - reading cell.lower +
        Norm.Sum.Basic.gaussianSum (tail.edges.map (fun cell => reading cell.upper - reading cell.lower)) = _
      rewrite [value_sum_walk reading tail]
      change reading cell.upper - reading cell.lower + (reading finish - reading cell.upper) =
        reading finish - reading cell.lower
      ring1

/-- The same actual finite occurrence budgets retain their common quarter-radius decay exactly. -/
theorem sum_decay {Item : Type} (budget : Item → Rational) (stage : Nat) : ∀ items : List Item,
    Squares.coordinateSum (items.map (fun item => quarterRadius (budget item) stage)) =
      quarterRadius (Squares.coordinateSum (items.map budget)) stage
  | [] => by
      change (0 : Rational) = quarterRadius 0 stage
      rewrite [quarterRadius_eq_mul_pow]
      ring1
  | item :: tail => by
      change quarterRadius (budget item) stage +
        Squares.coordinateSum (tail.map (fun item => quarterRadius (budget item) stage)) =
          quarterRadius (budget item + Squares.coordinateSum (tail.map budget)) stage
      rewrite [sum_decay budget stage tail, quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = decay
      ring1

section GeometricValues

variable {parameter : Rational} (source : Source parameter)
  (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
  {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
  (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
  (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
    Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive.ofPolynomial
      (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)

include source original cells_original bank_original

/-- Every original closed-quadrant endpoint reads the same retained point potential.

The actual shared nonzero coordinates derive the canonical endpoint
identifications. No source reading, scan equality or desired period
balance is supplied, and the original primitive records remain retained.
-/
theorem pointValue_at (entry : Quadrant) (start finish : Canonical) (time : Rational)
    (contains : Quadrant.Contains entry (coordinates start finish time))
    (nonzero : coordinates start finish time ≠ ⟨0, 0⟩) :
    branchValue bank prepared entry (Parameter.value (parameterMatrix entry start finish) time) =
      pointValue bank prepared (coordinates start finish time) := by
  let point := coordinates start finish time
  let actual : Canonical := ⟨point.x, point.y⟩
  let selected := (Quadrant.select point).val
  have same : point = coordinates actual actual 0 := by
    rewrite [coordinates_eq]
    apply Point.ext <;> dsimp only [actual] <;> ring1
  have target : Quadrant.Contains selected (coordinates actual actual 0) := by
    rewrite [← same]
    exact Quadrant.select_contains point
  have joined := branchValue_join source program original prepared cells cells_original bank bank_original
    entry selected start finish actual actual time 0 same contains target nonzero
  rewrite [parameterMatrix_value selected actual actual 0, ← same] at joined
  exact joined

/-- Any actual closed quadrant reads the same original nonzero point potential through its true radial fraction.

The original quadrant and Cartesian point remain unchanged. The same
cached primitive bank and supplied period preparation identify shared-axis
endpoints on the included-positive-cut branch as well as nonaxis points.
-/
theorem pointValue_quadrant (entry : Quadrant) (point : Point Rational)
    (contains : Quadrant.Contains entry point) (nonzero : point ≠ ⟨0, 0⟩) :
    pointValue bank prepared point = branchValue bank prepared entry
      ((Quadrant.unrotate entry point).y /
        ((Quadrant.unrotate entry point).x + (Quadrant.unrotate entry point).y)) := by
  let actual : Canonical := ⟨point.x, point.y⟩
  have same : coordinates actual actual 0 = point := by
    rewrite [coordinates_eq]
    apply Point.ext <;> dsimp only [actual] <;> ring1
  have reading := pointValue_at source program original prepared cells cells_original bank bank_original
    entry actual actual 0 (by rewrite [same]; exact contains) (by rewrite [same]; exact nonzero)
  rewrite [parameterMatrix_value, same] at reading
  exact reading.symm

/-- Positive scalar normalization preserves the same original included-cut point potential.

Both actual nonzero point owners use one retained primitive bank and the
same supplied period preparation. The proof preserves a closed quadrant,
cancels its genuine common radial factor and includes original axes; no
source, winding or normalized reading equality is supplied.
-/
theorem pointValue_scale (point : Point Rational) (nonzero : point ≠ ⟨0, 0⟩)
    (factor : Rational) (positive : 0 < factor) :
    pointValue bank prepared (Point.Vector.scale factor point) = pointValue bank prepared point := by
  let entry := (Quadrant.select point).val
  have contains := Quadrant.select_contains point
  have scaledNonzero : Point.Vector.scale factor point ≠ ⟨0, 0⟩ := by
    intro zero
    have recovered := congrArg (Point.Vector.scale factor⁻¹) zero
    rewrite [Point.Vector.scale_scale, Fraction.Field.inv_mul_cancel _ positive.ne',
      Point.Vector.scale_one] at recovered
    exact nonzero (recovered.trans (by apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1))
  rewrite [pointValue_quadrant source program original prepared cells cells_original bank bank_original
    entry (Point.Vector.scale factor point) (Quadrant.contains_scale entry point contains factor positive.le)
      scaledNonzero,
    pointValue_quadrant source program original prepared cells cells_original bank bank_original
      entry point contains nonzero, Quadrant.unrotate_scale]
  apply congrArg (branchValue bank prepared entry)
  change (factor * (Quadrant.unrotate entry point).y) /
      (factor * (Quadrant.unrotate entry point).x + factor * (Quadrant.unrotate entry point).y) = _
  rewrite [show factor * (Quadrant.unrotate entry point).x + factor * (Quadrant.unrotate entry point).y =
    factor * ((Quadrant.unrotate entry point).x + (Quadrant.unrotate entry point).y) by ring1]
  exact Fraction.Field.mul_div_mul_left_direct _ _ _ positive.ne'

/-- Normalizing the same original nonzero quadratic pair preserves its actual included-cut point potential.

The retained parameter, original pair and its genuine normalization remain
indices of the comparison. One positive reciprocal scale transports the
same primitive and period caches; no turn, source or winding equality is a
premise.
-/
theorem pointValue_ofPair (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    pointValue bank prepared ⟨(Direction.ofPair value nonzero).value.re,
      (Direction.ofPair value nonzero).value.im⟩ = pointValue bank prepared ⟨value.re, value.im⟩ := by
  have coordinatesNonzero : (⟨value.re, value.im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact nonzero (Pair.ext (congrArg Point.x zero) (congrArg Point.y zero))
  change pointValue bank prepared
    (Point.Vector.scale value.l1Norm⁻¹ ⟨value.re, value.im⟩) = _
  exact pointValue_scale source program original prepared cells cells_original bank bank_original
    ⟨value.re, value.im⟩ coordinatesNonzero value.l1Norm⁻¹
    (Field.inv_pos_direct (value.l1Norm_pos nonzero))

/-- Each original radial cell separates into an actual endpoint residual and its same independently scanned periods.

The local finite primitive is unchanged. Actual closed-cell geometry
identifies both endpoint potentials, and the original cover proves the
signed positive-cut count in the same retained source-period units.
-/
theorem cell_increment (start finish : Canonical) (curve : RationalCurve)
    (curve_original : curve = segment start finish) (whole : RationalCurve.Turning.Prepared curve 0 1)
    (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) {cell : AxisInterval} (member : cell ∈ actual.intervals) :
    let entry := quadrant start finish cell
    let matrix := parameterMatrix entry start finish
    (bank.get entry).value.eval (⟨Parameter.value matrix cell.upper, 0⟩ : Canonical) -
        (bank.get entry).value.eval (⟨Parameter.value matrix cell.lower, 0⟩ : Canonical) =
      pointValue bank prepared (coordinates start finish cell.upper) -
        pointValue bank prepared (coordinates start finish cell.lower) +
          ((comparison.traversal.cover.prefixCount cell.upper -
            comparison.traversal.cover.prefixCount cell.lower : Int) : Canonical) * prepared.cache.sample := by
  have bounds := actual.interval_bounds member
  have lowerNonzero := coordinates_nonzero_of_comparison start finish curve curve_original whole parameter comparison
    cell.lower ⟨bounds.1, cell.ordered.le.trans bounds.2⟩
  have upperNonzero := coordinates_nonzero_of_comparison start finish curve curve_original whole parameter comparison
    cell.upper ⟨bounds.1.trans cell.ordered.le, bounds.2⟩
  have increment := branchValue_increment bank prepared (quadrant start finish cell)
    (Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.lower)
    (Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.upper)
  rewrite [pointValue_at source program original prepared cells cells_original bank bank_original
    (quadrant start finish cell) start finish cell.upper
    (quadrant_contains start finish actual member cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩) upperNonzero,
    pointValue_at source program original prepared cells cells_original bank bank_original
      (quadrant start finish cell) start finish cell.lower
      (quadrant_contains start finish actual member cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩) lowerNonzero,
    branchCorrection_prefix prepared.cache.sample start finish curve curve_original whole parameter comparison
      actual member] at increment
  exact increment

/-- The entire original radial partition has its actual endpoint residual plus the same scanned whole-period count.

Every retained cell occurrence appears in its original order. The exact
primitive increments telescope through the original exhaustive increasing
walk, and only the supplied cover's cached crossings multiply the same
stored period sample. Physical sample error bounds remain separate.
-/
theorem partition_increment (start finish : Canonical) (curve : RationalCurve)
    (curve_original : curve = segment start finish) (whole : RationalCurve.Turning.Prepared curve 0 1)
    (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) :
    Norm.Sum.Basic.gaussianSum (actual.intervals.map (cellValue bank start finish)) =
      pointValue bank prepared (coordinates start finish 1) - pointValue bank prepared (coordinates start finish 0) +
        (comparison.traversal.crossings : Canonical) * prepared.cache.sample := by
  let reading := fun time => pointValue bank prepared (coordinates start finish time) +
    (comparison.traversal.cover.prefixCount time : Canonical) * prepared.cache.sample
  have pointwise (cell : AxisInterval) (member : cell ∈ actual.intervals) :
      cellValue bank start finish cell = reading cell.upper - reading cell.lower := by
    have actual := cell_increment source program original prepared cells cells_original bank bank_original
      start finish curve curve_original whole comparison actual member
    dsimp only at actual
    change cellValue bank start finish cell = _ at actual
    exact actual.trans (by dsimp only [reading]; rewrite [IntCast.sub]; ring1)
  have same := Purelib.Data.List.Map.map_congr_left pointwise
  have telescope := value_sum_walk reading actual.walk
  rewrite [actual.walk_edges] at telescope
  have result := (congrArg Norm.Sum.Basic.gaussianSum same).trans telescope
  have lower := comparison.traversal.cover.prefix_lower
  have upper := comparison.traversal.cover.prefix_upper
  rewrite [comparison.start_eq, whole.edge_start] at lower
  rewrite [comparison.stop_eq, whole.edge_stop] at upper
  have crossing : comparison.traversal.cover.prefixCount 1 = comparison.traversal.crossings :=
    upper.trans comparison.traversal.crossings_eq.symm
  dsimp only [reading] at result
  rewrite [lower, crossing, IntCast.cast_zero] at result
  exact result.trans (by ring1)

/-- Actual admitted physical source occurrences have a paid endpoint-residual and same-period scanner comparison.

The original bounded cells index materialized matrix, floor, preparation
and program banks. Every physical admission pays its genuine sample error;
the same stored canonical primitives provide the exact endpoint telescope.
The supplied ordered geometric fold remains the actual source observation,
and the heterogeneous finite bound counts all original occurrences.
-/
theorem partition_sample_le (start finish : Canonical) (curve : RationalCurve)
    (curve_original : curve = segment start finish) (whole : RationalCurve.Turning.Prepared curve 0 1)
    (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish))
    (matrices restricted : VectorData (Matrix2 Rational) actual.count) (minimum : VectorData Rational actual.count)
    (matrices_original : ∀ entry, matrices entry = parameterMatrix
      (quadrant start finish (cellAt actual entry)) start finish)
    (restricted_original : ∀ entry, restricted entry = Parameter.restrict (matrices entry)
      (cellAt actual entry).lower (cellAt actual entry).upper)
    (minimum_original : ∀ entry, minimum entry = Radial.floor
      (quadrant start finish (cellAt actual entry)) start finish (cellAt actual entry))
    (physical : DependentVector fun entry : Fin actual.count =>
      RationalCurve.Turning.Prepared curve (cellAt actual entry).lower (cellAt actual entry).upper)
    (projected : DependentVector fun entry : Fin actual.count =>
      RationalCurve.Turning.Prepared (project curve (matrices entry))
        (cellAt actual entry).lower (cellAt actual entry).upper)
    (programs : VectorData RefinementProgram actual.count)
    (admitted : ∀ entry, (programs entry).Admits ((physical.get entry).turningCoefficient parameter))
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      ((List.ofFn (fun entry : Fin actual.count => entry)).map programs)) :
    Norm.Basic.normSq
      (pointValue bank prepared (coordinates start finish 1) - pointValue bank prepared (coordinates start finish 0) +
        (comparison.traversal.crossings : Canonical) * prepared.cache.sample - geometric.sample prepared.index) ≤
      quarterRadius ((actual.count : Rational) * Squares.coordinateSum
        ((List.ofFn (fun entry : Fin actual.count => entry)).map (fun entry =>
          4 * ((restricted entry).determinant ^ 2 / minimum entry ^ 4 *
            (source.programs (quadrant start finish (cellAt actual entry))).errorScale +
              (programs entry).errorScale)))) prepared.index := by
  let indices := List.ofFn (fun entry : Fin actual.count => entry)
  let budget := fun entry : Fin actual.count => 4 * ((restricted entry).determinant ^ 2 / minimum entry ^ 4 *
    (source.programs (quadrant start finish (cellAt actual entry))).errorScale + (programs entry).errorScale)
  have paid (entry : Fin actual.count) (_ : entry ∈ indices) :
      Norm.Basic.normSq (cellValue bank start finish (cellAt actual entry) -
        ((programs entry).model prepared.index).integralSample) ≤ quarterRadius (budget entry) prepared.index := by
    have estimate := sample_le source program original prepared cells cells_original bank bank_original
      start finish actual (cell := cellAt actual entry) (cellAt_mem actual entry) curve curve_original
      (matrices entry) (restricted entry) (minimum entry) (matrices_original entry)
      (restricted_original entry) (minimum_original entry)
      whole (physical.get entry) (projected.get entry) comparison (programs entry) (admitted entry)
    dsimp only at estimate
    rewrite [matrices_original entry] at estimate
    dsimp only [budget, cellValue]
    exact estimate
  have bound := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum indices
    (fun entry => cellValue bank start finish (cellAt actual entry))
    (fun entry => ((programs entry).model prepared.index).integralSample)
    (fun entry => quarterRadius (budget entry) prepared.index) paid
  have primitiveSum : Norm.Sum.Basic.gaussianSum
      (indices.map (fun entry => cellValue bank start finish (cellAt actual entry))) =
        pointValue bank prepared (coordinates start finish 1) - pointValue bank prepared (coordinates start finish 0) +
          (comparison.traversal.crossings : Canonical) * prepared.cache.sample := by
    change Norm.Sum.Basic.gaussianSum
      (indices.map ((cellValue bank start finish) ∘ (cellAt actual))) = _
    rewrite [← Purelib.Data.List.Map.map_map, cellAt_word]
    exact partition_increment source program original prepared cells cells_original bank bank_original
      start finish curve curve_original whole comparison actual
  have samples := RefinementProgram.geometricSum_sample_eq_gaussianSum (indices.map programs) prepared.index
  rewrite [Purelib.Data.List.Map.map_map] at samples
  have sourceSamples := (congrArg (fun actual : GeometricApproximation => actual.sample prepared.index)
    geometric_original).trans samples
  change geometric.sample prepared.index = Norm.Sum.Basic.gaussianSum
    (indices.map (fun entry => ((programs entry).model prepared.index).integralSample)) at sourceSamples
  rewrite [primitiveSum, ← sourceSamples] at bound
  exact bound.trans_eq (by
    rewrite [sum_decay budget prepared.index indices]
    dsimp only [indices]
    rewrite [length_ofFn, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ prepared.index = decay
    ring1)

end GeometricValues

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
