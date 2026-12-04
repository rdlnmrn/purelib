module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Vector.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual first-column phase on the original reference triangle

The supplied formal Jacobian bank and its same shared square clearing determine
the original three affine image edges. Their independently retained scans keep
both open endpoint phases and signed cut counts. Positivity of the actual first
column and genuine triangle closure derive zero complete phase, winding and raw
sum without constructing a second clearing, scan bank or filling.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data renaming Vector → VectorData
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The supplied original first-column clearing reads a strictly positive real polynomial on its same triangle. -/
private theorem column_positive (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (source : Source (fun axis => (expressions.first.get 0).get axis))
    (columns : VectorData (Sparse Rational 2) 2) (original : columns = source.squareCoordinates)
    (point : Point Rational) (inside : Contains index point) :
    0 < (columns.get 0).eval (Point.environment point) := by
  have mapDefined := toSector_defined index point
  have defined : source.Defined (Point.environment point) :=
    ⟨expressions.first_defined point mapDefined 0 0,
      expressions.first_defined point mapDefined 0 1⟩
  have denominatorNonzero := (source.defined_iff (Point.environment point)).mp defined
  have squarePositive := Arithmetic.exact_rational_sq_pos denominatorNonzero
  have firstReading : ((expressions.first.get 0).get 0).eval (Point.environment point) =
      (Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian).a := by
    rewrite [expressions.jacobian_eq]
    rfl
  have quotientPositive := (toSector_firstColumn_positive index expressions point inside).trans_eq
    firstReading.symm
  have positive := Arithmetic.mul_pos_direct squarePositive quotientPositive
  rewrite [original]
  exact positive.trans_eq (source.squareCoordinates_zero (Point.environment point) defined).symm

/-- The three independently retained scans of the actual column restrictions have zero total cut count.

Every sample stays in the same original triangle. The three genuine affine
restrictions consume one supplied shared clearing, so their original endpoint
values meet literally. Each comparison keeps its own resolution and count.
-/
private theorem triangle_readings (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (source : Source (fun axis => (expressions.first.get 0).get axis))
    (columns : VectorData (Sparse Rational 2) 2) (original : columns = source.squareCoordinates)
    (first middle last : Canonical)
    (firstInside : ∀ time, 0 ≤ time → time ≤ 1 → Contains index
      (⟨(Affine.line first (middle - first) time).re,
        (Affine.line first (middle - first) time).im⟩ : Point Rational))
    (middleInside : ∀ time, 0 ≤ time → time ≤ 1 → Contains index
      (⟨(Affine.line middle (last - middle) time).re,
        (Affine.line middle (last - middle) time).im⟩ : Point Rational))
    (lastInside : ∀ time, 0 ≤ time → time ≤ 1 → Contains index
      (⟨(Affine.line last (first - last) time).re,
        (Affine.line last (first - last) time).im⟩ : Point Rational))
    (firstScan : Comparison (Grid.segment (columns.get 0) (columns.get 1) first middle) 1)
    (middleScan : Comparison (Grid.segment (columns.get 0) (columns.get 1) middle last) 1)
    (lastScan : Comparison (Grid.segment (columns.get 0) (columns.get 1) last first) 1) :
    firstScan.traversal.crossings + middleScan.traversal.crossings + lastScan.traversal.crossings = 0 ∧
      Lifted.compose firstScan.traversal.turn
        (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn) = Lifted.zero (by decide) ∧
      (Lifted.compose firstScan.traversal.turn
        (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn)).winding = 0 ∧
      (Grid.segment (columns.get 0) (columns.get 1) first middle).doubledWinding +
        (Grid.segment (columns.get 0) (columns.get 1) middle last).doubledWinding +
          (Grid.segment (columns.get 0) (columns.get 1) last first).doubledWinding = 0 := by
  let horizontal := columns.get 0
  let vertical := columns.get 1
  have realPositive (start finish : Canonical)
      (domain : ∀ time, 0 ≤ time → time ≤ 1 → Contains index
        (⟨(Affine.line start (finish - start) time).re,
          (Affine.line start (finish - start) time).im⟩ : Point Rational))
      (scan : Comparison (Grid.segment horizontal vertical start finish) 1)
      (time : Rational) (inside : scan.interval.Contains time) :
      0 < (Grid.segment horizontal vertical start finish).realPart.eval time := by
    have lower := inside.1
    have upper := inside.2
    rewrite [scan.start_eq, (Grid.segment_unit horizontal vertical start finish).1] at lower
    rewrite [scan.stop_eq, (Grid.segment_unit horizontal vertical start finish).2] at upper
    have geometric := column_positive index expressions source columns original _
      (domain time lower upper)
    have reading := congrArg (fun value => value.re)
      (Grid.segment_value horizontal vertical start finish time)
    exact geometric.trans_eq reading.symm
  have products (start finish : Canonical)
      (domain : ∀ time, 0 ≤ time → time ≤ 1 → Contains index
        (⟨(Affine.line start (finish - start) time).re,
          (Affine.line start (finish - start) time).im⟩ : Point Rational))
      (scan : Comparison (Grid.segment horizontal vertical start finish) 1) :
      Comparison.CoordinateProducts scan false := by
    intro time inside
    exact Arithmetic.mul_pos_direct
      (realPositive start finish domain scan scan.interval.lower ⟨Basic.le_refl _, scan.interval.valid⟩)
      (realPositive start finish domain scan time inside)
  have startValue (start finish : Canonical) :
      Path.value (Grid.segment horizontal vertical start finish) 1
          (Grid.segment horizontal vertical start finish).start =
        ⟨(Grid.image horizontal vertical start).x, (Grid.image horizontal vertical start).y⟩ := by
    rewrite [(Grid.segment_unit horizontal vertical start finish).1]
    exact (Grid.segment_value horizontal vertical start finish 0).trans (by
      rewrite [Affine.line_zero]
      rfl)
  have stopValue (start finish : Canonical) :
      Path.value (Grid.segment horizontal vertical start finish) 1
          (Grid.segment horizontal vertical start finish).stop =
        ⟨(Grid.image horizontal vertical finish).x, (Grid.image horizontal vertical finish).y⟩ := by
    rewrite [(Grid.segment_unit horizontal vertical start finish).2]
    exact (Grid.segment_value horizontal vertical start finish 1).trans (by
      rewrite [Affine.line_one]
      rfl)
  have count := firstScan.triangle_crossings_eq_zero_of_coordinate_products middleScan lastScan false
    (products first middle firstInside firstScan)
    (products middle last middleInside middleScan)
    (products last first lastInside lastScan)
    ((stopValue first middle).trans (startValue middle last).symm)
    ((stopValue middle last).trans (startValue last first).symm)
    ((stopValue last first).trans (startValue first middle).symm)
  have firstMeeting : firstScan.traversal.terminal.direction = middleScan.traversal.initial.direction := by
    apply Path.Sample.direction_eq_of_source_eq
    rewrite [firstScan.stop_eq, middleScan.start_eq]
    exact (stopValue first middle).trans (startValue middle last).symm
  have middleMeeting : middleScan.traversal.terminal.direction = lastScan.traversal.initial.direction := by
    apply Path.Sample.direction_eq_of_source_eq
    rewrite [middleScan.stop_eq, lastScan.start_eq]
    exact (stopValue middle last).trans (startValue last first).symm
  have lastMeeting : lastScan.traversal.terminal.direction = firstScan.traversal.initial.direction := by
    apply Path.Sample.direction_eq_of_source_eq
    rewrite [lastScan.stop_eq, firstScan.start_eq]
    exact (stopValue last first).trans (startValue first middle).symm
  let edges : VectorData _ 3 :=
    .cons (Grid.segment horizontal vertical first middle)
      (.cons (Grid.segment horizontal vertical middle last)
        (.cons (Grid.segment horizontal vertical last first) .nil))
  let scans (index : Fin 3) : Comparison (edges.get index) 1 :=
    Fin.cases firstScan (fun rest => Fin.cases middleScan
      (fun rest => Fin.cases lastScan (fun empty => Fin.elim0 empty) rest) rest) index
  let initial := fun index => (scans index).traversal.initial.direction
  let terminal := fun index => (scans index).traversal.terminal.direction
  let word : List (Fin 3) := [0, 1, 2]
  have path : PathEndpoints initial terminal word (initial 0) (initial 0) := by
    have empty : PathEndpoints initial terminal [] (terminal 2) (initial 0) :=
      PathEndpoints.castStart lastMeeting.symm (.nil (initial 0))
    have tail : PathEndpoints initial terminal [2] (initial 2) (initial 0) := .cons empty
    have remaining : PathEndpoints initial terminal [1, 2] (initial 1) (initial 0) :=
      .cons (PathEndpoints.castStart middleMeeting.symm tail)
    exact .cons (PathEndpoints.castStart firstMeeting.symm remaining)
  have countFold : (word.map (fun index => (scans index).traversal.crossings)).foldl Int.add 0 = 0 := by
    change 0 + firstScan.traversal.crossings + middleScan.traversal.crossings + lastScan.traversal.crossings = 0
    omega0
  have lifted := Comparison.sum_initial_compose_turn scans (by decide) word path
  rewrite [countFold] at lifted
  have zeroInteger : Lifted.integerTurns (by decide : (0 : Rational) < 1) 0 = Lifted.zero (by decide) := rfl
  have sumZero : Lifted.sum (by decide) (fun index => (scans index).traversal.turn) word =
      Lifted.zero (by decide) := by
    apply Lifted.compose_left_cancel (Lifted.positiveTurn (by decide) (initial 0))
    exact lifted.trans (congrArg (Lifted.compose (Lifted.positiveTurn (by decide) (initial 0))) zeroInteger)
  have sumReading : Lifted.sum (by decide) (fun index => (scans index).traversal.turn) word =
      Lifted.compose firstScan.traversal.turn
        (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn) := by
    change Lifted.compose firstScan.traversal.turn (Lifted.compose middleScan.traversal.turn
      (Lifted.compose lastScan.traversal.turn (Lifted.zero (by decide)))) = _
    exact congrArg (Lifted.compose firstScan.traversal.turn)
      (congrArg (Lifted.compose middleScan.traversal.turn) (Lifted.compose_zero (by decide) _))
  have wholeZero := sumReading.symm.trans sumZero
  have raw := Comparison.closed_sum_raw scans word path
  rewrite [countFold] at raw
  have rawZero : (word.map (fun index => (edges.get index).doubledWinding)).foldl Int.add 0 = 0 :=
    raw.trans (by decide)
  have rawReading : (word.map (fun index => (edges.get index).doubledWinding)).foldl Int.add 0 =
      (Grid.segment horizontal vertical first middle).doubledWinding +
        (Grid.segment horizontal vertical middle last).doubledWinding +
          (Grid.segment horizontal vertical last first).doubledWinding := by
    change 0 + (Grid.segment horizontal vertical first middle).doubledWinding +
      (Grid.segment horizontal vertical middle last).doubledWinding +
        (Grid.segment horizontal vertical last first).doubledWinding = _
    omega0
  exact ⟨count, wholeZero, congrArg Lifted.winding wholeZero, rawReading.symm.trans rawZero⟩

/-- Read the original affine reference parameter point in the canonical pair representation. -/
abbrev parameterPair (index : Quadrant) (first second : Rational) : Canonical :=
  ⟨(parameterize index first second).x, (parameterize index first second).y⟩

/-- The original three-vertex affine parameterization preserves the same actual segment points. -/
theorem reference_line (index : Quadrant) (first second third fourth time : Rational) :
    (⟨(Affine.line (parameterPair index first second)
        (parameterPair index third fourth - parameterPair index first second) time).re,
      (Affine.line (parameterPair index first second)
        (parameterPair index third fourth - parameterPair index first second) time).im⟩ : Point Rational) =
      parameterize index (first + time * (third - first)) (second + time * (fourth - second)) := by
  let start := parameterize index first second
  let finish := parameterize index third fourth
  let actual : Point Rational :=
    ⟨(Affine.line (parameterPair index first second)
        (parameterPair index third fourth - parameterPair index first second) time).re,
      (Affine.line (parameterPair index first second)
        (parameterPair index third fourth - parameterPair index first second) time).im⟩
  have coordinates : actual =
      ⟨start.x + time * (finish.x - start.x), start.y + time * (finish.y - start.y)⟩ := by
    apply Point.ext
    · change start.x + (time * (finish.x - start.x) - 0 * (finish.y - start.y)) = _
      ring1
    · change start.y + (time * (finish.y - start.y) + 0 * (finish.x - start.x)) = _
      ring1
  have native := Quadrant.unrotate_affine index start finish time
  have startNative : Quadrant.unrotate index start = ⟨first, second⟩ := by
    dsimp only [start]
    rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    rfl
  have finishNative : Quadrant.unrotate index finish = ⟨third, fourth⟩ := by
    dsimp only [finish]
    rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    rfl
  rewrite [startNative, finishNative] at native
  exact (Quadrant.rotate_unrotate index actual).symm.trans
    ((congrArg (Quadrant.rotate index)
      ((congrArg (Quadrant.unrotate index) coordinates).trans native)).trans
        (parameterize_readback index _ _).symm)

/-- The original three reference-edge scans derive the complete zero phase and its cut, winding and raw readings.

The actual first bank, shared clearing and retained squared-coordinate
equation remain the original inputs. Each affine reference edge keeps its
own supplied comparison, resolution and endpoint samples. Strict real
positivity and genuine chronological closure derive the four readings;
no individual open crossing or endpoint phase is discarded.
-/
theorem firstColumn_readings (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (source : Source (fun axis => (expressions.first.get 0).get axis))
    (columns : VectorData (Sparse Rational 2) 2) (original : columns = source.squareCoordinates)
    (firstScan : Comparison (Grid.segment (columns.get 0) (columns.get 1)
      (parameterPair index 0 0) (parameterPair index 1 0)) 1)
    (middleScan : Comparison (Grid.segment (columns.get 0) (columns.get 1)
      (parameterPair index 1 0) (parameterPair index 0 1)) 1)
    (lastScan : Comparison (Grid.segment (columns.get 0) (columns.get 1)
      (parameterPair index 0 1) (parameterPair index 0 0)) 1) :
    firstScan.traversal.crossings + middleScan.traversal.crossings + lastScan.traversal.crossings = 0 ∧
      Lifted.compose firstScan.traversal.turn
        (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn) = Lifted.zero (by decide) ∧
      (Lifted.compose firstScan.traversal.turn
        (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn)).winding = 0 ∧
      (Grid.segment (columns.get 0) (columns.get 1) (parameterPair index 0 0)
        (parameterPair index 1 0)).doubledWinding +
        (Grid.segment (columns.get 0) (columns.get 1) (parameterPair index 1 0)
          (parameterPair index 0 1)).doubledWinding +
          (Grid.segment (columns.get 0) (columns.get 1) (parameterPair index 0 1)
            (parameterPair index 0 0)).doubledWinding = 0 := by
  have firstInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : Contains index
      (⟨(Affine.line (parameterPair index 0 0)
          (parameterPair index 1 0 - parameterPair index 0 0) time).re,
        (Affine.line (parameterPair index 0 0)
          (parameterPair index 1 0 - parameterPair index 0 0) time).im⟩ : Point Rational) := by
    rewrite [reference_line]
    have horizontal : (0 : Rational) + time * (1 - 0) = time := by ring1
    have vertical : (0 : Rational) + time * (0 - 0) = 0 := by ring1
    rewrite [horizontal, vertical]
    apply parameterize_contains index time 0 lower (Basic.le_refl 0)
    rewrite [show time + (0 : Rational) = time by ring1]
    exact upper
  have middleInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : Contains index
      (⟨(Affine.line (parameterPair index 1 0)
          (parameterPair index 0 1 - parameterPair index 1 0) time).re,
        (Affine.line (parameterPair index 1 0)
          (parameterPair index 0 1 - parameterPair index 1 0) time).im⟩ : Point Rational) := by
    rewrite [reference_line]
    have horizontal : (1 : Rational) + time * (0 - 1) = 1 - time := by ring1
    have vertical : (0 : Rational) + time * (1 - 0) = time := by ring1
    rewrite [horizontal, vertical]
    apply parameterize_contains index (1 - time) time (Arithmetic.sub_nonneg_direct upper) lower
    rewrite [show (1 : Rational) - time + time = 1 by ring1]
    exact Basic.le_refl 1
  have lastInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : Contains index
      (⟨(Affine.line (parameterPair index 0 1)
          (parameterPair index 0 0 - parameterPair index 0 1) time).re,
        (Affine.line (parameterPair index 0 1)
          (parameterPair index 0 0 - parameterPair index 0 1) time).im⟩ : Point Rational) := by
    rewrite [reference_line]
    have horizontal : (0 : Rational) + time * (0 - 0) = 0 := by ring1
    have vertical : (1 : Rational) + time * (0 - 1) = 1 - time := by ring1
    rewrite [horizontal, vertical]
    apply parameterize_contains index 0 (1 - time) (Basic.le_refl 0)
      (Arithmetic.sub_nonneg_direct upper)
    rewrite [show (0 : Rational) + (1 - time) = 1 - time by ring1]
    exact (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  exact triangle_readings index expressions source columns original _ _ _
    firstInside middleInside lastInside firstScan middleScan lastScan


section Readings

variable (index : Quadrant)
  (expressions : RationalMap.Expressions (toSector index))
  (source : Source (fun axis => (expressions.first.get 0).get axis))
  (columns : VectorData (Sparse Rational 2) 2) (original : columns = source.squareCoordinates)
  (firstScan : Comparison (Grid.segment (columns.get 0) (columns.get 1)
    (parameterPair index 0 0) (parameterPair index 1 0)) 1)
  (middleScan : Comparison (Grid.segment (columns.get 0) (columns.get 1)
    (parameterPair index 1 0) (parameterPair index 0 1)) 1)
  (lastScan : Comparison (Grid.segment (columns.get 0) (columns.get 1)
    (parameterPair index 0 1) (parameterPair index 0 0)) 1)

include original firstScan middleScan lastScan

/-- The same three independently retained reference-edge scans have zero total cut count. -/
theorem firstColumn_crossings : firstScan.traversal.crossings + middleScan.traversal.crossings +
    lastScan.traversal.crossings = 0 :=
  (firstColumn_readings index expressions source columns original firstScan middleScan lastScan).1

/-- The actual chronological column-phase word has zero complete lifted turn at the original parameter one. -/
theorem firstColumn_turn : Lifted.compose firstScan.traversal.turn
    (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn) = Lifted.zero (by decide) :=
  (firstColumn_readings index expressions source columns original firstScan middleScan lastScan).2.1

/-- The same complete column-phase word has zero winding after its actual endpoint carry cancels. -/
theorem firstColumn_winding : (Lifted.compose firstScan.traversal.turn
    (Lifted.compose middleScan.traversal.turn lastScan.traversal.turn)).winding = 0 :=
  (firstColumn_readings index expressions source columns original firstScan middleScan lastScan).2.2.1

/-- The original three raw programs sum to zero through their actual closed endpoints and factor-four normalization. -/
theorem firstColumn_raw :
    (Grid.segment (columns.get 0) (columns.get 1) (parameterPair index 0 0)
      (parameterPair index 1 0)).doubledWinding +
      (Grid.segment (columns.get 0) (columns.get 1) (parameterPair index 1 0)
        (parameterPair index 0 1)).doubledWinding +
        (Grid.segment (columns.get 0) (columns.get 1) (parameterPair index 0 1)
          (parameterPair index 0 0)).doubledWinding = 0 :=
  (firstColumn_readings index expressions source columns original firstScan middleScan lastScan).2.2.2

end Readings

/-- The original bilinear second bank gives the actual directional variation of the global first column. -/
private theorem firstColumn_jet (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) (u v : Rational) (velocity : Point Rational) :
    let point := parameterize index u v
    let direction := Quadrant.rotate index velocity
    let variation := Matrix2.add
      (Matrix2.scalarScale direction.x
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
      (Matrix2.scalarScale direction.y
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
    let denominator := 1 + v * v
    let a := (1 + v) / denominator
    let b := (1 - 2 * v - v * v) / (denominator * denominator)
    let c := (2 * v * v * v + 6 * v * v - 6 * v - 2) / (denominator * denominator * denominator)
    (⟨variation.a, variation.c⟩ : Point Rational) =
      if index.val = 0 ∨ index.val = 2 then
        ⟨b * velocity.y, (a + v * b) * velocity.y⟩
      else
        ⟨velocity.x * (a + v * b) + u * (2 * b + v * c) * velocity.y,
          -velocity.x * b - u * c * velocity.y⟩ := by
  have actual := toSector_second index expressions u v velocity
    (Quadrant.unrotate index (⟨1, 0⟩ : Point Rational))
  dsimp only at actual ⊢
  rewrite [Quadrant.rotate_unrotate] at actual
  dsimp only [transform] at actual
  have addZero (value : Rational) : value + 0 = value :=
    (Fraction.Field.add_comm value 0).trans (Fraction.Field.zero_add value)
  simp only [Fraction.Field.mul_one_direct, Fraction.Field.mul_zero_direct,
    addZero] at actual
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals first
    | rewrite [ite_eq_left (show (0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2 from Or.inl rfl)]
    | rewrite [ite_eq_right (by decide : ¬ ((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2))]
    | rewrite [ite_eq_left (show (2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2 from Or.inr rfl)]
    | rewrite [ite_eq_right (by decide : ¬ ((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2))]
  all_goals
    simp only [-eq_self, -iff_self, Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two,
      Quadrant.rotate_three, Quadrant.unrotate_zero, Quadrant.unrotate_one,
      Quadrant.unrotate_two, Quadrant.unrotate_three] at actual ⊢
    apply Point.ext
  all_goals first
    | exact (congrArg Point.x actual).trans (by ring1)
    | exact (congrArg Point.y actual).trans (by ring1)

/-- The odd-quadrant first column retains its genuine horizontal and vertical angular terms. -/
private theorem odd_column_eta (u v du dv a b c : Rational) :
    Turn.Differential.eta
      (⟨1 + u * (a + v * b), -(u * b)⟩ : Pair Rational 1)
      ⟨du * (a + v * b) + u * (2 * b + v * c) * dv, -du * b - u * c * dv⟩ =
      (-b * du + (-u * c + u * u * (2 * b * b - a * c)) * dv) /
        ((1 + u * (a + v * b)) ^ 2 + (u * b) ^ 2) := by
  dsimp only [Turn.Differential.eta, Pair.norm]
  apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1

/-- The same first-column Jacobian and second bank give its signed angular coefficient in every quadrant.

The velocity uses the original unrotated source coordinates. Even quadrants
have the vertical kernel; odd quadrants retain both directional terms of
the global first column. No phase sum or programme identity is assumed.
-/
theorem firstColumn_coefficient (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (u v : Rational) (velocity : Point Rational) (verticalNonnegative : 0 ≤ v) :
    let point := parameterize index u v
    let direction := Quadrant.rotate index velocity
    let jacobian := Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian
    let variation := Matrix2.add
      (Matrix2.scalarScale direction.x
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
      (Matrix2.scalarScale direction.y
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
    let denominator := 1 + v * v
    let a := (1 + v) / denominator
    let b := (1 - 2 * v - v * v) / (denominator * denominator)
    let c := (2 * v * v * v + 6 * v * v - 6 * v - 2) / (denominator * denominator * denominator)
    Turn.Differential.eta (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ⟨variation.a, variation.c⟩ =
      if index.val = 0 ∨ index.val = 2 then velocity.y / (1 + v * v)
      else (-b * velocity.x + (-u * c + u * u * (2 * b * b - a * c)) * velocity.y) /
        ((1 + u * (a + v * b)) ^ 2 + (u * b) ^ 2) := by
  intro point direction jacobian variation denominator a b c
  have second := firstColumn_jet index expressions u v velocity
  change (⟨variation.a, variation.c⟩ : Point Rational) = _ at second
  have first := toSector_jacobian index expressions point
  have native : Quadrant.unrotate index point = (⟨u, v⟩ : Point Rational) := by
    dsimp only [point]
    rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    rfl
  dsimp only at first
  rewrite [native] at first
  change jacobian = (if index.val = 0 ∨ index.val = 2 then
    (⟨a, u * b, v * a, 1 + u * a + v * u * b⟩ : Matrix2 Rational)
    else ⟨1 + u * a + v * u * b, -(v * a), -(u * b), a⟩) at first
  by_cases even : index.val = 0 ∨ index.val = 2
  · rewrite [ite_eq_left even] at first second ⊢
    have pairSecond : (⟨variation.a, variation.c⟩ : Pair Rational 1) =
        ⟨b * velocity.y, (a + v * b) * velocity.y⟩ :=
      Pair.ext (congrArg Point.x second) (congrArg Point.y second)
    rewrite [first, pairSecond]
    have squareNonnegative : 0 ≤ v * v := (Arithmetic.sq_nonneg_direct v).trans_eq (by ring1)
    have denominatorPositive : 0 < denominator :=
      Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) squareNonnegative
    have aPositive : 0 < a := Fraction.Order.Field.div_pos_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) verticalNonnegative) denominatorPositive
    have nonzero : (⟨1, v⟩ : Pair Rational 1) ≠ 0 := by
      intro zero
      exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.re zero)
    have position : (⟨a, v * a⟩ : Pair Rational 1) = Pair.scale a ⟨1, v⟩ := by
      apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
    have tangent : (⟨b * velocity.y, (a + v * b) * velocity.y⟩ : Pair Rational 1) =
        Pair.scale a ⟨0, velocity.y⟩ + Pair.scale (b * velocity.y) ⟨1, v⟩ := by
      apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
    rewrite [position, tangent, Turn.Differential.scale_radial (by decide : (0 : Rational) < 1)
      _ _ nonzero a (b * velocity.y) aPositive.ne']
    dsimp only [Turn.Differential.eta, Pair.norm]
    apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1
  · rewrite [ite_eq_right even] at first second ⊢
    have pairSecond : (⟨variation.a, variation.c⟩ : Pair Rational 1) =
        ⟨velocity.x * (a + v * b) + u * (2 * b + v * c) * velocity.y,
          -velocity.x * b - u * c * velocity.y⟩ :=
      Pair.ext (congrArg Point.x second) (congrArg Point.y second)
    rewrite [first, pairSecond]
    have same : 1 + u * a + v * u * b = 1 + u * (a + v * b) := by ring1
    rewrite [same]
    exact odd_column_eta u v velocity.x velocity.y a b c

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Two actual nonnegative scalar bounds add without an ordered-ring instance. -/
private theorem column_add_nonnegative {first last : Rational} (firstNonnegative : 0 ≤ first)
    (lastNonnegative : 0 ≤ last) : 0 ≤ first + last :=
  (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct firstNonnegative lastNonnegative)

/-- The actual rational map coefficients have bounded signed values on the retained unit coordinate. -/
private theorem column_parameter_bounds (v : Rational) (lower : 0 ≤ v) (upper : v ≤ 1) :
    1 ≤ (1 + v) / (1 + v * v) ∧
      -1 ≤ 2 * ((1 - 2 * v - v * v) / ((1 + v * v) * (1 + v * v))) ∧
        (1 - 2 * v - v * v) / ((1 + v * v) * (1 + v * v)) ≤ 1 := by
  have square : 0 ≤ v * v := (Arithmetic.sq_nonneg_direct v).trans_eq (by ring1)
  have positive : 0 < 1 + v * v := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) square
  have productPositive := Arithmetic.mul_pos_direct positive positive
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos positive).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.mul_nonneg_direct lower (Arithmetic.sub_nonneg_direct upper)).trans_eq (by ring1)
  constructor
  · have scale : 2 * ((1 - 2 * v - v * v) / ((1 + v * v) * (1 + v * v))) =
        (2 * (1 - 2 * v - v * v)) / ((1 + v * v) * (1 + v * v)) := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rewrite [scale]
    apply (Fraction.Order.Field.le_div_iff_pos productPositive).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    have first := Arithmetic.sq_nonneg_direct (v - 1)
    have last := column_add_nonnegative (Arithmetic.sq_nonneg_direct (v + 1)) (by decide : (0 : Rational) ≤ 2)
    exact (Arithmetic.mul_nonneg_direct first last).trans_eq (by ring1)
  · apply (Fraction.Order.Field.div_le_iff_pos productPositive).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    have first := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lower
    have middle := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) square
    have last := Arithmetic.sq_nonneg_direct (v * v)
    exact (column_add_nonnegative first (column_add_nonnegative middle last)).trans_eq (by ring1)

/-- The actual odd-quadrant column enters one fixed proper unit-slope cone after multiplication by two plus i. -/
private theorem odd_column_unit_cone (u v a b : Rational) (uLower : 0 ≤ u) (uUpper : u ≤ 1)
    (vLower : 0 ≤ v) (vUpper : v ≤ 1) (aLower : 1 ≤ a) (bLower : -1 ≤ 2 * b) (bUpper : b ≤ 1) :
    let x := 1 + u * (a + v * b)
    let y := -(u * b)
    1 ≤ 2 * x - y ∧ 0 ≤ x + 2 * y ∧ x + 2 * y ≤ 2 * x - y := by
  intro x y
  have da := Arithmetic.sub_nonneg_direct aLower
  have db := Arithmetic.sub_nonneg_direct bUpper
  have eb : 0 ≤ 2 * b + 1 := (Arithmetic.sub_nonneg_direct bLower).trans_eq (by ring1)
  have du := Arithmetic.sub_nonneg_direct uUpper
  have dv := Arithmetic.sub_nonneg_direct vUpper
  have twoV : 0 ≤ 2 - v :=
    (column_add_nonnegative (by decide : (0 : Rational) ≤ 1) dv).trans_eq (by ring1)
  have threeV : 0 ≤ v + 3 := column_add_nonnegative vLower (by decide)
  have twoVOne : 0 ≤ 2 * v + 1 :=
    column_add_nonnegative (Arithmetic.mul_nonneg_direct (by decide) vLower) (by decide)
  have halfV : 0 ≤ 3 - 2 * v :=
    (column_add_nonnegative (by decide : (0 : Rational) ≤ 1)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) dv)).trans_eq (by ring1)
  have initial := column_add_nonnegative (column_add_nonnegative da
    (Arithmetic.mul_nonneg_direct twoV db)) vLower
  have terminal := column_add_nonnegative
    (column_add_nonnegative (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) da)
      (Arithmetic.mul_nonneg_direct threeV eb)) dv
  have pivot := column_add_nonnegative
    (column_add_nonnegative (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) da)
      (Arithmetic.mul_nonneg_direct twoVOne eb)) halfV
  constructor
  · apply (by decide : (1 : Rational) ≤ 2).trans
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.mul_nonneg_direct uLower pivot).trans_eq (by dsimp only [x, y]; ring1)
  constructor
  · exact (column_add_nonnegative du (Arithmetic.mul_nonneg_direct uLower initial)).trans_eq
      (by dsimp only [x, y]; ring1)
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (column_add_nonnegative
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) du)
      (Arithmetic.mul_nonneg_direct uLower terminal)).trans_eq (by dsimp only [x, y]; ring1)

/-- The genuine first column has a unit-slope cone in each original quadrant after one fixed nonzero complex factor.

Even quadrants use the original column. Odd quadrants multiply it by two
plus i. Both readings use the same supplied Jacobian and actual triangle
coordinates, with a uniform positive pivot and both closed cone walls.
-/
theorem firstColumn_unit_cone (index : Quadrant) (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) (inside : Contains index point) :
    let jacobian := Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian
    let pivot := if index.val = 0 ∨ index.val = 2 then jacobian.a else 2 * jacobian.a - jacobian.c
    let transverse := if index.val = 0 ∨ index.val = 2 then jacobian.c else jacobian.a + 2 * jacobian.c
    1 ≤ pivot ∧ 0 ≤ transverse ∧ transverse ≤ pivot := by
  intro jacobian pivot transverse
  let native := Quadrant.unrotate index point
  have uLower : 0 ≤ native.x := inside.1.2.1
  have vLower : 0 ≤ native.y := inside.1.2.2
  have sum : native.x + native.y ≤ 1 := inside.2
  have uUpper : native.x ≤ 1 := Arithmetic.le_of_sub_nonneg_direct
    ((column_add_nonnegative (Arithmetic.sub_nonneg_direct sum) vLower).trans_eq (by ring1))
  have vUpper : native.y ≤ 1 := Arithmetic.le_of_sub_nonneg_direct
    ((column_add_nonnegative (Arithmetic.sub_nonneg_direct sum) uLower).trans_eq (by ring1))
  have parameters := column_parameter_bounds native.y vLower vUpper
  let a := (1 + native.y) / (1 + native.y * native.y)
  let b := (1 - 2 * native.y - native.y * native.y) /
    ((1 + native.y * native.y) * (1 + native.y * native.y))
  have original := toSector_jacobian index expressions point
  change jacobian = (if index.val = 0 ∨ index.val = 2 then
    ⟨a, native.x * b, native.y * a, 1 + native.x * a + native.y * native.x * b⟩
    else ⟨1 + native.x * a + native.y * native.x * b, -(native.y * a), -(native.x * b), a⟩) at original
  by_cases even : index.val = 0 ∨ index.val = 2
  · rewrite [ite_eq_left even] at original
    have p : pivot = a := by
      dsimp only [pivot]
      rewrite [ite_eq_left even, original]
      rfl
    have t : transverse = native.y * a := by
      dsimp only [transverse]
      rewrite [ite_eq_left even, original]
      rfl
    have nonnegative := Arithmetic.mul_nonneg_direct vLower ((by decide : (0 : Rational) ≤ 1).trans parameters.1)
    have upper := (Arithmetic.mul_le_mul_of_nonneg_right_direct vUpper
      ((by decide : (0 : Rational) ≤ 1).trans parameters.1)).trans_eq (show (1 : Rational) * a = a by ring1)
    exact ⟨parameters.1.trans_eq p.symm, nonnegative.trans_eq t.symm, t.trans_le (upper.trans_eq p.symm)⟩
  · rewrite [ite_eq_right even] at original
    let x := 1 + native.x * (a + native.y * b)
    let y := -(native.x * b)
    have p : pivot = 2 * x - y := by
      dsimp only [pivot]
      rewrite [ite_eq_right even, original]
      dsimp only [x, y]
      ring1
    have t : transverse = x + 2 * y := by
      dsimp only [transverse]
      rewrite [ite_eq_right even, original]
      dsimp only [x, y]
      ring1
    have actual := odd_column_unit_cone native.x native.y a b uLower uUpper vLower vUpper
      parameters.1 parameters.2.1 parameters.2.2
    exact ⟨actual.1.trans_eq p.symm, actual.2.1.trans_eq t.symm, t.trans_le (actual.2.2.trans_eq p.symm)⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end
