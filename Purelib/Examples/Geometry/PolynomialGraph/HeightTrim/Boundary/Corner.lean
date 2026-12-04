module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary
public import Purelib.Geometry.Plane.Metric.Turning.Axis
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Integration.Partition.Interval.Reading
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.NormalizedDensity
import Purelib.Tactic.Ring

/-! # Original induced-metric corner readings at the bracketed bottom meet -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment environment_zero environment_one)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original induced metric at a candidate of the bottom meet. -/
@[expose] public def bottomForm (x : Rational) : Gram Rational := (polynomialMetric height).formAt ⟨x, 0⟩

/-- Read the true induced-metric corner at a rational candidate with both original clocks.

Each candidate uses the two original directed rays of the bottom and the
height level through that chart point. The candidate's normalization
retains the given quarter-period grid and the evaluated original metric.
-/
public def cornerReading (grid clock : Quadrature) (x : Rational) : Rational :=
  (bottomForm x).affineCornerReading grid clock bottomRay (levelRay ⟨x, 0⟩)

/-- A native corner connector has horizontal coefficient one minus time and the outgoing contribution. -/
private def horizontal (x time : Rational) : Rational := (1 - time) - time * (x * (1 / 2))

/-- The connector's original graph-metric quadrance as a sum of three squares. -/
private def quadrance (x time : Rational) : Rational :=
  (horizontal x time) ^ 2 + time ^ 2 + (2 * x * (1 - time)) ^ 2

/-- The ordinary rational half division equals multiplication by the literal half coefficient. -/
private theorem half_mul (x : Rational) : x / 2 = x * (1 / 2) := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact congrArg (fun value : Rational => x * value) (by decide +kernel)

/-- The induced metric retains both formal height partials at the bottom candidate. -/
private theorem bottomForm_eq (x : Rational) : bottomForm x = gram ⟨2 * x, x ^ 2⟩ := by
  rw [bottomForm, polynomialMetric_formAt, slope_eq]
  congr 1
  apply Point.ext
  · dsimp only
    ring1
  · rfl

/-- The original graph metric on the original affine connector has exactly the scalar quadrance. -/
private theorem quadrance_eq (x time : Rational) :
    (bottomForm x).quadrance (affineCombination (1 - time) bottomRay time (levelRay ⟨x, 0⟩)) =
      quadrance x time := by
  rw [bottomForm_eq]
  dsimp only [Gram.quadrance, Gram.pairing]
  rw [gram, Gram.ofCoefficients_matrix]
  dsimp only [bottomRay, levelRay, affineCombination, tangentX, tangentY, Vector3.dot, quadrance, horizontal]
  have cancel : (x * (1 / 2)) * 2 = x :=
    (congrArg (fun result => result * 2) (half_mul x).symm).trans
      (Fraction.Field.div_mul_cancel_of_ne x 2 (by decide +kernel))
  have vertical : 2 * x * ((1 - time) - time * (x * (1 / 2))) + x ^ 2 * time = 2 * x * (1 - time) := by
    calc
      _ = 2 * x * (1 - time) - time * x * ((x * (1 / 2)) * 2) + x ^ 2 * time := by ring1
      _ = _ := by rw [cancel]; ring1
  rw [half_mul]
  calc
    _ = (((1 - time) - time * (x * (1 / 2))) ^ 2 + time ^ 2) +
        (2 * x * ((1 - time) - time * (x * (1 / 2))) + x ^ 2 * time) ^ 2 := by ring1
    _ = _ := by rw [vertical]

/-- The original affine connector retains the positive signed numerator one. -/
private theorem affineTurningForm_eq (x time : Rational) :
    (bottomForm x).affineTurningForm bottomRay (levelRay ⟨x, 0⟩) time = (quadrance x time)⁻¹ := by
  rw [Gram.affineTurningForm, Gram.turningForm, quadrance_eq]
  have numerator : positionDeterminant (affineCombination (1 - time) bottomRay time (levelRay ⟨x, 0⟩))
      ⟨(levelRay ⟨x, 0⟩).x - bottomRay.x, (levelRay ⟨x, 0⟩).y - bottomRay.y⟩ = 1 := by
    dsimp only [positionDeterminant, affineCombination, bottomRay, levelRay]
    ring1
  rw [numerator, Fraction.Field.div_eq_mul_inv_direct, one_mul]

/-- The original corner quadrance has a uniform positive floor on both tag and meet intervals. -/
private theorem quadrance_floor {x time : Rational} (xInside : unit.Contains x) (tag : unit.Contains time) :
    (1 / 16 : Rational) ≤ quadrance x time := by
  let width := horizontal x time
  let lift := 2 * x * (1 - time)
  have tNonnegative : 0 ≤ time := tag.1
  have xUpper : x ≤ 1 := xInside.2
  have hSq := Arithmetic.sq_nonneg_direct width
  have tSq := Arithmetic.sq_nonneg_direct time
  have lSq := Arithmetic.sq_nonneg_direct lift
  change (1 / 16 : Rational) ≤ width ^ 2 + time ^ 2 + lift ^ 2
  by_cases early : time ≤ 1 / 2
  · have half : x * (1 / 2) ≤ 1 / 2 :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct xUpper
        (show (0 : Rational) ≤ 1 / 2 by decide +kernel)).trans_eq (by decide +kernel)
    have product : time * (x * (1 / 2)) ≤ 1 / 4 :=
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct half tNonnegative).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct early
          (show (0 : Rational) ≤ 1 / 2 by decide +kernel))).trans_eq (by decide +kernel)
    have sum := Arithmetic.add_le_add_direct early product
    have hLower : (1 / 4 : Rational) ≤ width := by
      calc
        _ = 1 - (1 / 2 + 1 / 4) := by decide +kernel
        _ ≤ 1 - (time + time * (x * (1 / 2))) := Arithmetic.sub_le_sub_left_direct sum 1
        _ = _ := by dsimp only [width, horizontal]; ring1
    have lower := Arithmetic.mul_le_mul_direct hLower hLower
      (show (0 : Rational) ≤ 1 / 4 by decide +kernel)
      ((show (0 : Rational) ≤ 1 / 4 by decide +kernel).trans hLower)
    have squared : (1 / 16 : Rational) ≤ width ^ 2 :=
      (show (1 / 16 : Rational) = (1 / 4) * (1 / 4) by decide +kernel).trans_le
        (lower.trans_eq (by ring1))
    exact (show (1 / 16 : Rational) = 1 / 16 + 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct squared tSq) lSq)
  · have late : (1 / 2 : Rational) ≤ time := (Arithmetic.lt_of_not_ge_direct early).le
    have lower := Arithmetic.mul_le_mul_direct late late
      (show (0 : Rational) ≤ 1 / 2 by decide +kernel) tNonnegative
    have squared : (1 / 16 : Rational) ≤ time ^ 2 :=
      (show (1 / 16 : Rational) ≤ (1 / 2) * (1 / 2) by decide +kernel).trans
        (lower.trans_eq (by ring1))
    exact (show (1 / 16 : Rational) = 0 + 1 / 16 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hSq squared) lSq)

/-- The actual determinant of the original graph metric at the bottom candidate. -/
private theorem determinant_eq (x : Rational) :
    (bottomForm x).determinant = 1 + (2 * x) ^ 2 + (x ^ 2) ^ 2 := by
  rw [bottomForm_eq, gram_determinant]

/-- The original determinant is between one and six throughout the parameter interval. -/
private theorem determinant_range {x : Rational} (inside : unit.Contains x) :
    1 ≤ (bottomForm x).determinant ∧ (bottomForm x).determinant ≤ 6 := by
  have xNonnegative : 0 ≤ x := inside.1
  have xUpper : x ≤ 1 := inside.2
  have squared : x ^ 2 ≤ 1 := by
    have bound := Arithmetic.mul_le_mul_direct xUpper xUpper xNonnegative (by decide +kernel)
    exact (show x ^ 2 = x * x by ring1).trans_le (bound.trans_eq (by decide +kernel))
  have fourth : (x ^ 2) ^ 2 ≤ 1 := by
    have bound := Arithmetic.mul_le_mul_direct squared squared (Arithmetic.sq_nonneg_direct x) (by decide +kernel)
    exact (show (x ^ 2) ^ 2 = x ^ 2 * x ^ 2 by ring1).trans_le (bound.trans_eq (by decide +kernel))
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct squared (show (0 : Rational) ≤ 4 by decide +kernel)
  refine ⟨(bottomForm_eq x).symm ▸ gram_determinant_floor _, ?_⟩
  rw [determinant_eq]
  calc
    _ = 1 + 4 * x ^ 2 + (x ^ 2) ^ 2 := by ring1
    _ ≤ 1 + 4 * 1 + 1 := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct le_rfl first) fourth
    _ = _ := by decide +kernel

/-- The scalar affine connector quadrance as a polynomial on the original candidate and clock. -/
private def quadranceModel : Sparse Rational 2 :=
  let one : Sparse Rational 2 := Sparse.constant 1
  let x : Sparse Rational 2 := Sparse.atom 0
  let time : Sparse Rational 2 := Sparse.atom 1
  let horizontal := (one.sub time).sub (time.mul (x.mul (Sparse.constant (1 / 2))))
  let vertical := ((Sparse.constant 2).mul x).mul (one.sub time)
  ((horizontal.mul horizontal).add (time.mul time)).add (vertical.mul vertical)

/-- The sparse model is exactly the original connector quadrance at each candidate and tag. -/
private theorem quadranceModel_eval (x time : Rational) :
    quadranceModel.eval (⟨x, time⟩ : Point Rational).environment = quadrance x time := by
  dsimp only [quadranceModel]
  simp only [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom,
    environment_zero, environment_one]
  dsimp only [quadrance, horizontal]
  ring1

/-- The sparse determinant model keeps the original first derivative coefficients. -/
private def determinantModel : Sparse Rational 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  let first := (Sparse.constant 2).mul x
  let second := x.mul x
  (((Sparse.constant 1).add (first.mul first)).add (second.mul second))

/-- Evaluation gives the actual bottom metric determinant, independently of the tag clock. -/
private theorem determinantModel_eval (x time : Rational) :
    determinantModel.eval (⟨x, time⟩ : Point Rational).environment = (bottomForm x).determinant := by
  dsimp only [determinantModel]
  simp only [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom, environment_zero]
  rw [determinant_eq]
  ring1

/-- The existing original sparse secant enclosure pays the candidate-coordinate variation. -/
private def secantRate (model : Sparse Rational 2) : Rational :=
  (model.encloseSecant (fun _ => unit) 0).magnitude

/-- Changing just the original bottom coordinate pays the sparse variation on the same unit tag. -/
private theorem model_secant (model : Sparse Rational 2) {x y time : Rational}
    (firstInside : unit.Contains x) (lastInside : unit.Contains y) (clockInside : unit.Contains time) :
    Fraction.abs (model.eval (⟨x, time⟩ : Point Rational).environment -
      model.eval (⟨y, time⟩ : Point Rational).environment) ≤ secantRate model * Fraction.abs (x - y) := by
  let first := (⟨x, time⟩ : Point Rational).environment
  let last := (⟨y, time⟩ : Point Rational).environment
  have casesTwo : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  have firstContained : ∀ index, (fun _ : Fin 2 => unit) index |>.Contains (first index) := by
    intro index
    rcases casesTwo index with rfl | rfl
    · exact firstInside
    · exact clockInside
  have lastContained : ∀ index, (fun _ : Fin 2 => unit) index |>.Contains (last index) := by
    intro index
    rcases casesTwo index with rfl | rfl
    · exact lastInside
    · exact clockInside
  have same : ∀ index, index ≠ 0 → last index = first index := by
    intro index nonzero
    rcases casesTwo index with zero | one
    · exact False.elim (nonzero zero)
    · rw [one]
      rfl
  obtain ⟨slope, slopeInside, factor⟩ :=
    model.eval_sub_eq_mul_secant (fun _ => unit) 0 last first lastContained firstContained same
  change model.eval first - model.eval last = (x - y) * slope at factor
  change Fraction.abs (model.eval first - model.eval last) ≤ _
  rw [factor, abs_mul_direct, Fraction.Field.mul_comm]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Interval.Bounds.abs_le_magnitude slopeInside) (Arithmetic.abs_nonneg_direct _)

/-- A positive connector quadrance acquires its explicit reciprocal ceiling. -/
private theorem inverse_bound {value : Rational} (floor : (1 / 16 : Rational) ≤ value) :
    0 < value⁻¹ ∧ value⁻¹ ≤ 16 := by
  have positive : (0 : Rational) < 1 / 16 := by decide +kernel
  exact ⟨Field.inv_pos_direct (positive.trans_le floor),
    (Field.inv_le_inv_of_pos_direct positive floor).trans_eq (by decide +kernel)⟩

/-- Reciprocal variation of the original quadrances pays the product of the two uniform inverse ceilings. -/
private theorem inverse_secant {first last : Rational} (firstFloor : (1 / 16 : Rational) ≤ first)
    (lastFloor : (1 / 16 : Rational) ≤ last) :
    Fraction.abs (first⁻¹ - last⁻¹) ≤ 256 * Fraction.abs (first - last) := by
  have floorPositive : (0 : Rational) < 1 / 16 := by decide +kernel
  have firstPositive := floorPositive.trans_le firstFloor
  have lastPositive := floorPositive.trans_le lastFloor
  have factor := Fraction.Field.div_sub_div_direct 1 first 1 last firstPositive.ne' lastPositive.ne'
  rw [Fraction.Field.div_eq_mul_inv_direct 1 first, Fraction.Field.div_eq_mul_inv_direct 1 last,
    one_mul, one_mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct] at factor
  have rewritten : first⁻¹ - last⁻¹ = (last - first) * (first⁻¹ * last⁻¹) :=
    factor.trans (by ring1)
  rw [rewritten, abs_mul_direct, abs_sub_comm_direct last first,
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct (inverse_bound firstFloor).1.le (inverse_bound lastFloor).1.le)]
  have product := Arithmetic.mul_le_mul_direct (inverse_bound firstFloor).2 (inverse_bound lastFloor).2
    (inverse_bound lastFloor).1.le (by decide +kernel)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct product (Arithmetic.abs_nonneg_direct (first - last))
  exact paid.trans_eq (by ring1)

/-- The secant cost before normalizing by the shared positive full-turn denominator. -/
private def rawRate : Rational := 4 * secantRate determinantModel * 16 + 12 * (256 * secantRate quadranceModel)

/-- An executable full-turn variation coefficient for the original bottom corner.

It combines the original polynomial determinant and connector quadrance
secants, uniform reciprocal floors, and the same period denominator floor.
-/
public def cornerRate : Rational := rawRate * (1 / 4)

/-- Both original enclosure magnitudes give a nonnegative combined corner rate. -/
public theorem cornerRate_nonnegative : 0 ≤ cornerRate := by
  have dets : 0 ≤ secantRate determinantModel :=
    (determinantModel.encloseSecant (fun _ => unit) 0).magnitude_nonneg
  have values : 0 ≤ secantRate quadranceModel :=
    (quadranceModel.encloseSecant (fun _ => unit) 0).magnitude_nonneg
  have left : 0 ≤ 4 * secantRate determinantModel * 16 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) dets) (by decide +kernel)
  have right : 0 ≤ 12 * (256 * secantRate quadranceModel) :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide +kernel) values)
  exact Arithmetic.mul_nonneg_direct
    ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct left right))
    (by decide +kernel)

/-- The original tagged coefficient uses the corner vertex's retained rational period density. -/
public def weightedCorner (grid : Quadrature) (x time : Rational) : Rational :=
  grid.density (bottomForm x).determinant *
    (bottomForm x).affineTurningForm bottomRay (levelRay ⟨x, 0⟩) time

/-- The weighted tag retains both original directed rays and the induced bottom metric. -/
public theorem weightedCorner_eq (grid : Quadrature) (x time : Rational) :
    weightedCorner grid x time = grid.density (bottomForm x).determinant *
      (bottomForm x).affineTurningForm bottomRay (levelRay ⟨x, 0⟩) time := by
  unfold weightedCorner
  rfl

/-- The original retained corner is the exact original weighted clock divided by the same period. -/
public theorem cornerReading_eq_weighted (grid clock : Quadrature) (x : Rational) :
    cornerReading grid clock x = Cell.taggedReading clock.cells (weightedCorner grid x) / grid.fullTurnDenominator := by
  unfold cornerReading weightedCorner
  rfl

/-- The retained period weight has a uniform nonnegative bound twelve on the original determinant range. -/
private theorem weight_bound (grid : Quadrature) {x : Rational} (inside : unit.Contains x) :
    0 ≤ grid.density (bottomForm x).determinant ∧ grid.density (bottomForm x).determinant ≤ 12 := by
  have range := determinant_range inside
  have bounded := grid.density_bounds (lower := 1) (upper := 6) (by decide +kernel) le_rfl range.1 range.2
  exact ⟨bounded.1, bounded.2.trans_eq (by decide +kernel)⟩

/-- The original bottom connector has a uniform clock variation rate before period normalization. -/
public def cornerClockRate : Rational :=
  (12 * 256) * (quadranceModel.encloseSecant (fun _ => unit) 1).magnitude

/-- Its computed original sparse clock rate is nonnegative. -/
public theorem cornerClockRate_nonnegative : 0 ≤ cornerClockRate :=
  Arithmetic.mul_nonneg_direct (by decide +kernel)
    (quadranceModel.encloseSecant (fun _ => unit) 1).magnitude_nonneg

/-- Moving the original tag at a fixed bottom vertex pays the same clock variation bound. -/
public theorem weightedCorner_clock_sub_le (grid : Quadrature) {x first last : Rational}
    (inside : unit.Contains x) (firstIn : unit.Contains first) (lastIn : unit.Contains last) :
    Fraction.abs (weightedCorner grid x first - weightedCorner grid x last) ≤
      cornerClockRate * Fraction.abs (first - last) := by
  let a := (⟨x, first⟩ : Point Rational).environment
  let b := (⟨x, last⟩ : Point Rational).environment
  have casesTwo : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  have contain (time : Rational) (tag : unit.Contains time) (index : Fin 2) :
      unit.Contains ((⟨x, time⟩ : Point Rational).environment index) := by
    rcases casesTwo index with rfl | rfl
    · exact inside
    · exact tag
  have same : ∀ index, index ≠ 1 → a index = b index := by
    intro index other
    rcases casesTwo index with rfl | rfl
    · rfl
    · exact False.elim (other rfl)
  obtain ⟨slope, slopeInside, factor⟩ := quadranceModel.eval_sub_eq_mul_secant
    (fun _ => unit) 1 b a (contain last lastIn) (contain first firstIn) (fun i other => (same i other).symm)
  change quadranceModel.eval a - quadranceModel.eval b = (first - last) * slope at factor
  have exactFactor : quadrance x first - quadrance x last = (first - last) * slope := by
    rw [← quadranceModel_eval x first, ← quadranceModel_eval x last]
    exact factor
  have quadranceNear : Fraction.abs (quadrance x first - quadrance x last) ≤
      (quadranceModel.encloseSecant (fun _ => unit) 1).magnitude * Fraction.abs (first - last) := by
    rw [exactFactor, abs_mul_direct, Fraction.Field.mul_comm]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Interval.Bounds.abs_le_magnitude slopeInside) (Arithmetic.abs_nonneg_direct _)
  have invNear := (inverse_secant (quadrance_floor inside firstIn) (quadrance_floor inside lastIn)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct quadranceNear (by decide +kernel))
  have w := weight_bound grid inside
  rw [weightedCorner, weightedCorner, affineTurningForm_eq, affineTurningForm_eq]
  let weight := grid.density (bottomForm x).determinant
  let delta := (quadrance x first)⁻¹ - (quadrance x last)⁻¹
  rw [show weight * (quadrance x first)⁻¹ - weight * (quadrance x last)⁻¹ = weight * delta by
    unfold delta
    ring1, abs_mul_direct, abs_of_nonnegative w.1]
  refine (Arithmetic.mul_le_mul_direct w.2 invNear (Arithmetic.abs_nonneg_direct _)
    (by decide +kernel)).trans_eq ?_
  unfold cornerClockRate
  ring1

/-- Every original common clock tag obeys the same candidate-coordinate variation. -/
private theorem weightedCorner_sub_le (grid : Quadrature) {x y time : Rational}
    (first : unit.Contains x) (last : unit.Contains y) (tag : unit.Contains time) :
    Fraction.abs (weightedCorner grid x time - weightedCorner grid y time) ≤ rawRate * Fraction.abs (x - y) := by
  let w₁ := grid.density (bottomForm x).determinant
  let w₂ := grid.density (bottomForm y).determinant
  let q₁ := (quadrance x time)⁻¹
  let q₂ := (quadrance y time)⁻¹
  let distance := Fraction.abs (x - y)
  have firstFloor := quadrance_floor first tag
  have lastFloor := quadrance_floor last tag
  have determinantNear := model_secant determinantModel first last tag
  rw [determinantModel_eval, determinantModel_eval] at determinantNear
  have quadranceNear := model_secant quadranceModel first last tag
  rw [quadranceModel_eval, quadranceModel_eval] at quadranceNear
  have weightNear : Fraction.abs (w₁ - w₂) ≤ (4 * secantRate determinantModel) * distance := by
    have secant := grid.density_secant (lower := 1) (by decide +kernel) le_rfl
      (determinant_range first).1 (determinant_range last).1
    rw [show ((1 / 2 : Rational)⁻¹) ^ 2 = 4 by decide +kernel] at secant
    exact secant.trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct determinantNear (by decide +kernel)).trans_eq (by ring1))
  have inverseNear : Fraction.abs (q₁ - q₂) ≤ (256 * secantRate quadranceModel) * distance :=
    (inverse_secant firstFloor lastFloor).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct quadranceNear (by decide +kernel)).trans_eq (by ring1))
  rw [weightedCorner, weightedCorner, affineTurningForm_eq, affineTurningForm_eq]
  change Fraction.abs (w₁ * q₁ - w₂ * q₂) ≤ rawRate * distance
  have qPositive : 0 < q₁ := (inverse_bound firstFloor).1
  have wNonnegative : 0 ≤ w₂ := (weight_bound grid last).1
  calc
    _ = Fraction.abs ((w₁ - w₂) * q₁ + w₂ * (q₁ - q₂)) := by
      apply congrArg Fraction.abs
      ring1
    _ ≤ Fraction.abs ((w₁ - w₂) * q₁) + Fraction.abs (w₂ * (q₁ - q₂)) := abs_add_le_direct _ _
    _ = Fraction.abs (w₁ - w₂) * q₁ + w₂ * Fraction.abs (q₁ - q₂) := by
      rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative qPositive.le, abs_of_nonnegative wNonnegative]
    _ ≤ ((4 * secantRate determinantModel) * distance) * 16 +
        12 * ((256 * secantRate quadranceModel) * distance) :=
      Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_direct weightNear (inverse_bound firstFloor).2 qPositive.le
          ((Arithmetic.abs_nonneg_direct _).trans weightNear))
        (Arithmetic.mul_le_mul_direct (weight_bound grid last).2 inverseNear
          (Arithmetic.abs_nonneg_direct _) (by decide +kernel))
    _ = _ := by dsimp only [rawRate]; ring1

/-- The original corner readings at two rational candidates share a uniform full-turn variation bound.

Both clocks are kept fixed to the caller's original quadratures. The
estimate compares the actual signed readings of the same geometric rays.
-/
public theorem cornerReading_sub_le (grid clock : Quadrature) {x y : Rational}
    (first : unit.Contains x) (last : unit.Contains y) :
    Fraction.abs (cornerReading grid clock x - cornerReading grid clock y) ≤ cornerRate * Fraction.abs (x - y) := by
  let a := Cell.taggedReading clock.cells (weightedCorner grid x)
  let b := Cell.taggedReading clock.cells (weightedCorner grid y)
  let d := grid.fullTurnDenominator
  have payment := clock.chain.weightedReading_sub_le clock.ordered
    (fun cell => weightedCorner grid x cell.start) (fun cell => weightedCorner grid y cell.start)
    (fun cell member => weightedCorner_sub_le grid first last (clock.contained member).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at payment
  have paid : Fraction.abs (a - b) ≤ rawRate * Fraction.abs (x - y) := payment
  have four : (0 : Rational) < 4 := by decide +kernel
  have inversePositive : 0 < d⁻¹ := Field.inv_pos_direct (four.trans_le grid.four_le_fullTurnDenominator)
  have inverseCeiling : d⁻¹ ≤ 1 / 4 :=
    (Field.inv_le_inv_of_pos_direct four grid.four_le_fullTurnDenominator).trans_eq (by decide +kernel)
  change Fraction.abs (a / d - b / d) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct a d, Fraction.Field.div_eq_mul_inv_direct b d,
    show a * d⁻¹ - b * d⁻¹ = (a - b) * d⁻¹ by ring1,
    abs_mul_direct, abs_of_nonnegative inversePositive.le]
  have scaled := Arithmetic.mul_le_mul_direct paid inverseCeiling inversePositive.le
    ((Arithmetic.abs_nonneg_direct _).trans paid)
  exact scaled.trans_eq (by dsimp only [cornerRate]; ring1)

namespace Slab

/-- The original bottom corner at the retained inside endpoint of the actual trim bracket. -/
@[expose] public def bottomCorner (grid clock : Quadrature) {depth : Nat} (saved : Slab unit depth) : Rational :=
  cornerReading grid clock saved.lower.interval.lower

/-- The exact finite error budget from the same retained bottom bracket width. -/
@[expose] public def bottomCornerError {depth : Nat} (saved : Slab unit depth) : Rational :=
  cornerRate * saved.lower.interval.width

/-- The executable bottom-corner error is paid by the original bracket's exact dyadic width. -/
public theorem bottomCornerError_eq {depth : Nat} (saved : Slab unit depth) :
    saved.bottomCornerError = cornerRate * ((1 / 2 : Rational) ^ depth * (1 / 2)) := by
  have width := congrArg (fun value : Interval.Bisection.Bracket (fiber unit.lower) (1 / 2) =>
    value.interval.width) saved.lower_eq
  have bound := bracket_width unit.lower ⟨saved.within.1, unit.valid.trans saved.within.2⟩ depth
  exact congrArg (fun value => cornerRate * value) (width.trans bound)

/-- The retained original corner reading covers every candidate in its actual bottom bracket.

This gives a shrinking signed enclosure for the nonrational meet using
only its rational bracket, its true tangent data, and the same period clocks.
-/
public theorem bottomCorner_paid (grid clock : Quadrature) {depth : Nat} (saved : Slab unit depth)
    {candidate : Rational} (inside : saved.lower.interval.Contains candidate) :
    Fraction.abs (cornerReading grid clock candidate - saved.bottomCorner grid clock) ≤ saved.bottomCornerError := by
  have within := saved.refines.1
  have low := (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans within.1
  have origin : saved.lower.interval.Contains saved.lower.interval.lower := ⟨le_rfl, saved.lower.interval.valid⟩
  have first : unit.Contains candidate := ⟨low.trans inside.1, inside.2.trans within.2⟩
  have last : unit.Contains saved.lower.interval.lower := ⟨low, origin.2.trans within.2⟩
  have distance := saved.lower.interval.abs_sub_le_width inside origin
  have comparison := cornerReading_sub_le grid clock first last
  exact comparison.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance cornerRate_nonnegative)

/-- The computed signed interval encloses the original bottom corner using its actual retained payment. -/
public def bottomCornerBounds (grid clock : Quadrature) {depth : Nat} (saved : Slab unit depth) : Bounds :=
  let center := saved.bottomCorner grid clock
  let error := saved.bottomCornerError
  have nonnegative : 0 ≤ error :=
    Arithmetic.mul_nonneg_direct cornerRate_nonnegative saved.lower.interval.width_nonneg
  ⟨center - error, center + error, by
    have low := Arithmetic.sub_le_sub_left_direct nonnegative center
    have high := Arithmetic.add_le_add_right_direct nonnegative center
    exact (low.trans_eq (by ring1)).trans ((show center = 0 + center by ring1).trans_le
      (high.trans_eq (by ring1)))⟩

/-- Every candidate's signed turn is in the computed interval of the original bottom bracket. -/
public theorem bottomCornerBounds_contains (grid clock : Quadrature) {depth : Nat} (saved : Slab unit depth)
    {candidate : Rational} (inside : saved.lower.interval.Contains candidate) :
    (saved.bottomCornerBounds grid clock).Contains (cornerReading grid clock candidate) := by
  let center := saved.bottomCorner grid clock
  let value := cornerReading grid clock candidate
  let error := saved.bottomCornerError
  have paid : Fraction.abs (value - center) ≤ error := saved.bottomCorner_paid grid clock inside
  have low : center - value ≤ error := by
    have reversed := (abs_sub_comm_direct center value).trans_le paid
    exact (Basic.le_max_left (center - value) (-(center - value))).trans reversed
  have high : value - center ≤ error := (Basic.le_max_left (value - center) (-(value - center))).trans paid
  refine ⟨?_, ?_⟩
  · change center - error ≤ value
    have shifted := Arithmetic.sub_le_sub_left_direct low center
    exact shifted.trans_eq (by ring1)
  · change value ≤ center + error
    have shifted := Arithmetic.add_le_add_right_direct high center
    exact (show value = value - center + center by ring1).trans_le (shifted.trans_eq (by ring1))

/-- A later original bottom-corner reading stays within the earlier bracket payment. -/
public theorem bottomCorner_later_le (grid clock : Quadrature) {earlier later : Nat}
    (first : Slab unit earlier) (last : Slab unit later) (ordered : earlier ≤ later) :
    Fraction.abs (last.bottomCorner grid clock - first.bottomCorner grid clock) ≤ first.bottomCornerError := by
  have nested := first.bottomBracket_refines last ordered
  exact first.bottomCorner_paid grid clock ⟨nested.1, last.lower.interval.valid.trans nested.2⟩

end Slab

/-- Changing the bottom corner period pays one uniform rate for every original abscissa. -/
public def cornerPeriodRate : Rational :=
  16 * (Quadrature.densityTimeSlope 1 6 + 12 * (16 * Quadrature.densityTimeSlope 1 1))

/-- Compare the original bottom corner at the same candidate and independent auxiliary period grids. -/
private theorem cornerReading_period_sub_le (firstGrid lastGrid clock : Quadrature) {x : Rational}
    (inside : unit.Contains x) :
    Fraction.abs (cornerReading firstGrid clock x - cornerReading lastGrid clock x) ≤
      cornerPeriodRate * ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
  let weight (grid : Quadrature) := grid.density (bottomForm x).determinant / grid.fullTurnDenominator
  let source (grid : Quadrature) (time : Rational) := weightedCorner grid x time / grid.fullTurnDenominator
  have range := determinant_range inside
  have weights := firstGrid.normalized_density_depth_error lastGrid
    (lower := 1) (upper := 6) (by decide +kernel) le_rfl range.1 range.2
  have normalize (grid : Quadrature) (time : Rational) : source grid time = (quadrance x time)⁻¹ * weight grid := by
    unfold source weight weightedCorner
    rw [affineTurningForm_eq]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have tags (cell : Cell) (member : cell ∈ clock.cells) :
      Fraction.abs (source firstGrid cell.start - source lastGrid cell.start) ≤
        cornerPeriodRate * ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
    let time := cell.start
    let raw := (quadrance x time)⁻¹
    have inverse := inverse_bound (quadrance_floor inside (clock.contained member).1)
    rw [normalize, normalize]
    change Fraction.abs (raw * weight firstGrid - raw * weight lastGrid) ≤ _
    rw [show raw * weight firstGrid - raw * weight lastGrid = raw * (weight firstGrid - weight lastGrid) by ring1,
      abs_mul_direct, abs_of_nonnegative inverse.1.le]
    refine (Arithmetic.mul_le_mul_direct inverse.2 weights
      (Arithmetic.abs_nonneg_direct _) (by decide +kernel)).trans_eq ?_
    rw [show (6 : Rational) * (1 / 2)⁻¹ = 12 by decide +kernel]
    unfold cornerPeriodRate
    ring1
  have paid := clock.chain.weightedReading_sub_le clock.ordered
    (fun cell => source firstGrid cell.start) (fun cell => source lastGrid cell.start) tags
  rw [cornerReading_eq_weighted, cornerReading_eq_weighted, ← Cell.taggedReading_div, ← Cell.taggedReading_div]
  exact paid.trans_eq (by rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul])

/-- Independently changing original bottom-corner tags pays their true overlap widths. -/
private theorem cornerReading_clock_sub_le (grid firstClock lastClock : Quadrature) {x : Rational}
    (inside : unit.Contains x) :
    Fraction.abs (cornerReading grid firstClock x - cornerReading grid lastClock x) ≤
      (cornerClockRate * ((1 / 2 : Rational) ^ firstClock.depth + (1 / 2 : Rational) ^ lastClock.depth)) * (1 / 4) := by
  let read := weightedCorner grid x
  let error := cornerClockRate * ((1 / 2 : Rational) ^ firstClock.depth + (1 / 2 : Rational) ^ lastClock.depth)
  have ordered (clock : Quadrature) (cell : Cell) (member : cell ∈ clock.cells) :
      0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1 :=
    ⟨(clock.contained member).1.1, clock.ordered cell member, (clock.contained member).2.2⟩
  have actual := firstClock.chain.taggedReading_sub_le (region := ⟨0, 1⟩) lastClock.chain
    (by decide +kernel) (ordered firstClock) (ordered lastClock) read (error := error)
    (fun a ha b hb overlap => by
      have localBound := weightedCorner_clock_sub_le grid inside
        (firstClock.contained ha).1 (lastClock.contained hb).1
      have distance := Cell.abs_sub_start_le (firstClock.ordered a ha) (lastClock.ordered b hb) overlap
      rw [firstClock.signedLength ha, lastClock.signedLength hb] at distance
      exact localBound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance cornerClockRate_nonnegative))
  change Fraction.abs (Cell.taggedReading firstClock.cells read - Cell.taggedReading lastClock.cells read) ≤
    (1 - 0) * error at actual
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at actual
  rw [cornerReading_eq_weighted, cornerReading_eq_weighted]
  let a := Cell.taggedReading firstClock.cells read
  let b := Cell.taggedReading lastClock.cells read
  let d := grid.fullTurnDenominator
  have four : (0 : Rational) < 4 := by decide +kernel
  have inversePos := Field.inv_pos_direct (four.trans_le grid.four_le_fullTurnDenominator)
  have ceiling : d⁻¹ ≤ 1 / 4 :=
    (Field.inv_le_inv_of_pos_direct four grid.four_le_fullTurnDenominator).trans_eq (by decide +kernel)
  change Fraction.abs (a / d - b / d) ≤ _
  rw [show a / d - b / d = (a - b) * d⁻¹ by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]; ring1,
    abs_mul_direct, abs_of_nonnegative inversePos.le]
  exact Arithmetic.mul_le_mul_direct actual ceiling inversePos.le ((Arithmetic.abs_nonneg_direct _).trans actual)

namespace Slab

/-- The same original bracketed bottom corner compares independent endpoint, period and corner clocks. -/
public theorem bottomCorner_refinement {early late : Nat} (saved : Slab unit early) (next : Slab unit late)
    (nested : early ≤ late) (firstGrid lastGrid firstClock lastClock : Quadrature) :
    Fraction.abs (saved.bottomCorner firstGrid firstClock - next.bottomCorner lastGrid lastClock) ≤
      saved.bottomCornerError +
      (cornerClockRate * ((1 / 2 : Rational) ^ firstClock.depth + (1 / 2 : Rational) ^ lastClock.depth)) * (1 / 4) +
      cornerPeriodRate * ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
  let x := next.lower.interval.lower
  have inside : unit.Contains x :=
    ⟨(by decide +kernel : (0 : Rational) ≤ 1 / 2).trans next.refines.1.1,
      next.lower.interval.valid.trans next.refines.1.2⟩
  let a := saved.bottomCorner firstGrid firstClock
  let b := next.bottomCorner firstGrid firstClock
  let c := next.bottomCorner firstGrid lastClock
  let d := next.bottomCorner lastGrid lastClock
  have anchor := (abs_sub_comm_direct a b).trans_le (bottomCorner_later_le firstGrid firstClock saved next nested)
  have clocks := cornerReading_clock_sub_le firstGrid firstClock lastClock inside
  have periods := cornerReading_period_sub_le firstGrid lastGrid lastClock inside
  change Fraction.abs (a - d) ≤ _
  rw [show a - d = ((a - b) + (b - c)) + (c - d) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct anchor clocks)) periods)

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
