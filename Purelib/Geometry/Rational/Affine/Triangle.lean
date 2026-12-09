module

public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-!
# Affine triangle readings and their vertex bounds

Two unit parameters retain the original three vertices. Collinear readings
follow their same source line, and synchronized readings preserve a common
squared-distance bound on the three paired vertex observations.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle

open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Reading three points of one original affine segment interpolates their same scalar parameters. -/
private theorem point_line (source finish : Basic.Canonical)
    (first second third outer inner : Fraction.Rational) :
    point (line source (finish - source) first) (line source (finish - source) second)
        (line source (finish - source) third) outer inner =
      line source (finish - source) (first + outer * (second + inner * (third - second) - first)) := by
  unfold point
  rewrite [line_between, line_between]
  rfl

/-- Synchronized filled triangles preserve a common squared-distance bound on their three paired vertices.

Both readings use the original two unit parameters. The inner interpolation
preserves its paired endpoint bound, then the outer interpolation combines
that same error with the first retained vertex error.
-/
private theorem normSq_sub_le_of_vertex_bounds (first second third a b c : Basic.Canonical)
    {bound outer inner : Fraction.Rational}
    (firstBound : Norm.Basic.normSq (first - a) ≤ bound)
    (secondBound : Norm.Basic.normSq (second - b) ≤ bound)
    (thirdBound : Norm.Basic.normSq (third - c) ≤ bound)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    Norm.Basic.normSq (point first second third outer inner - point a b c outer inner) ≤ bound :=
  Segment.normSq_line_sub_line_le_of_endpoint_bounds _ _ _ _ firstBound
    (Segment.normSq_line_sub_line_le_of_endpoint_bounds second third b c secondBound thirdBound innerUnit)
    outerUnit

/-- Strict paired vertex bounds hold throughout the two synchronized filled triangles. -/
private theorem normSq_sub_lt_of_vertex_bounds (first second third a b c : Basic.Canonical)
    {bound outer inner : Fraction.Rational}
    (firstBound : Norm.Basic.normSq (first - a) < bound)
    (secondBound : Norm.Basic.normSq (second - b) < bound)
    (thirdBound : Norm.Basic.normSq (third - c) < bound)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    Norm.Basic.normSq (point first second third outer inner - point a b c outer inner) < bound := by
  have bounded := normSq_sub_le_of_vertex_bounds first second third a b c
    (Fraction.Order.Basic.le_max_left _ _)
    (Fraction.Order.Basic.le_trans _ _ _ (Fraction.Order.Basic.le_max_left _ _)
      (Fraction.Order.Basic.le_max_right _ _))
    (Fraction.Order.Basic.le_trans _ _ _ (Fraction.Order.Basic.le_max_right _ _)
      (Fraction.Order.Basic.le_max_right _ _)) outerUnit innerUnit
  have strict := Fraction.Order.Basic.max_lt firstBound (Fraction.Order.Basic.max_lt secondBound thirdBound)
  exact ⟨Fraction.Order.Basic.le_trans _ _ _ bounded strict.1,
    fun reverse => strict.2 (Fraction.Order.Basic.le_trans _ _ _ reverse bounded)⟩

/-- A triangle close to three retained segment points stays close to that same complete segment.

The original three scalar parameters interpolate explicitly inside the unit
interval. The returned point uses that same original source and finish,
while its error follows the paired triangle-vertex bounds.
-/
theorem near_segment (source finish first second third : Basic.Canonical)
    {firstTime secondTime thirdTime bound outer inner : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (secondUnit : 0 ≤ secondTime ∧ secondTime ≤ 1)
    (thirdUnit : 0 ≤ thirdTime ∧ thirdTime ≤ 1)
    (firstClose : Norm.Basic.normSq (first - line source (finish - source) firstTime) < bound)
    (secondClose : Norm.Basic.normSq (second - line source (finish - source) secondTime) < bound)
    (thirdClose : Norm.Basic.normSq (third - line source (finish - source) thirdTime) < bound)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
      Norm.Basic.normSq (point first second third outer inner - line source (finish - source) time) < bound := by
  let time := firstTime + outer * (secondTime + inner * (thirdTime - secondTime) - firstTime)
  refine ⟨time, Box.coordinate_between firstUnit
    (Box.coordinate_between secondUnit thirdUnit innerUnit) outerUnit, ?_⟩
  have close := normSq_sub_lt_of_vertex_bounds first second third _ _ _
    firstClose secondClose thirdClose outerUnit innerUnit
  rewrite [point_line] at close
  exact close

open Purelib.Data.Rat.Fraction

/-- Subdividing the second-to-third side retains the same filled-triangle point at its composed inner clock.

The first vertex and outer clock remain fixed. Both side endpoints are
read from their same original affine line, so this exact identity also
holds for stationary sides and degenerate triangles.
-/
theorem point_side_between (apex source finish : Basic.Canonical)
    (left right outer inner : Fraction.Rational) :
    point apex (line source (finish - source) left) (line source (finish - source) right) outer inner =
      point apex source finish outer (left + inner * (right - left)) :=
  congrArg (fun side : Basic.Canonical => line apex (side - apex) outer)
    (line_between source finish left right inner)

/-- A point of the closed affine triangle with both original unit parameters retained.

The first interpolation reads the second-to-third side. The second joins
the original first vertex to that side point, including all three corners
and all three closed sides.
-/
@[expose] def Contains (first second third candidate : Basic.Canonical) : Prop :=
  ∃ outer inner : Fraction.Rational, (0 ≤ outer ∧ outer ≤ 1) ∧ (0 ≤ inner ∧ inner ≤ 1) ∧
    point first second third outer inner = candidate

/-- The original first vertex belongs to its closed affine triangle. -/
theorem contains_first (first second third : Basic.Canonical) : Contains first second third first :=
  ⟨0, 0, by decide, by decide, line_zero _ _⟩

/-- The original second vertex belongs to its closed affine triangle. -/
theorem contains_second (first second third : Basic.Canonical) : Contains first second third second :=
  ⟨1, 0, by decide, by decide, (point_one _ _ _ _).trans (line_zero _ _)⟩

/-- The original third vertex belongs to its closed affine triangle. -/
theorem contains_third (first second third : Basic.Canonical) : Contains first second third third :=
  ⟨1, 1, by decide, by decide, (point_one _ _ _ _).trans (line_one _ _)⟩

/-- Every unit point on the first-to-second side belongs to the same closed triangle. -/
theorem contains_firstSide (first second third : Basic.Canonical) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : Contains first second third (line first (second - first) time) :=
  ⟨time, 0, unit, by decide,
    congrArg (fun endpoint => line first (endpoint - first) time) (line_zero _ _)⟩

/-- Every unit point on the second-to-third side belongs to the same closed triangle. -/
theorem contains_middleSide (first second third : Basic.Canonical) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : Contains first second third (line second (third - second) time) :=
  ⟨1, time, by decide, unit, point_one _ _ _ _⟩

/-- Every unit point on the first-to-third side belongs to the same closed triangle. -/
theorem contains_lastSide (first second third : Basic.Canonical) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : Contains first second third (line first (third - first) time) :=
  ⟨time, 1, unit, by decide, point_last _ _ _ _⟩

/-- A positive affine reading stays positive throughout its original closed segment.

The smaller endpoint reading is a positive common lower bound. Both unit
weights are nonnegative and sum to one, so scalar transport retains it.
-/
private theorem read_line_positive (read : Basic.Canonical → Fraction.Rational)
    (affine : ∀ first last time, read (line first (last - first) time) =
      (1 - time) * read first + time * read last)
    (first last : Basic.Canonical) (firstPositive : 0 < read first) (lastPositive : 0 < read last)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 < read (line first (last - first) time) := by
  have lower : min (read first) (read last) ≤ (1 - time) * read first + time * read last := by
    calc
      _ = (1 - time) * min (read first) (read last) + time * min (read first) (read last) := by ring1
      _ ≤ _ := Order.Arithmetic.add_le_add_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Order.Basic.min_le_left _ _)
          (Order.Arithmetic.sub_nonneg_direct unit.2))
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Order.Basic.min_le_right _ _) unit.1)
  exact ((Order.Basic.lt_min firstPositive lastPositive).trans_le lower).trans_eq (affine first last time).symm

/-- A zero affine reading supported only at the first vertex identifies that original vertex.

Both other vertex readings are strictly positive. A filled point with zero
reading must give their interpolated side weight zero, so its original
outer parameter vanishes and the point is the retained first vertex.
-/
theorem eq_first_of_read_zero (read : Basic.Canonical → Fraction.Rational)
    (affine : ∀ first last time, read (line first (last - first) time) =
      (1 - time) * read first + time * read last)
    (first second third : Basic.Canonical) (firstZero : read first = 0)
    (secondPositive : 0 < read second) (thirdPositive : 0 < read third)
    {outer inner : Fraction.Rational} (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1) (zero : read (point first second third outer inner) = 0) :
    point first second third outer inner = first := by
  let middle := line second (third - second) inner
  have positive := read_line_positive read affine second third secondPositive thirdPositive innerUnit
  have reading : read (point first second third outer inner) = outer * read middle := by
    have equal := affine first middle outer
    rewrite [firstZero] at equal
    exact equal.trans (by ring1)
  have product := reading.symm.trans zero
  have nonpositive := Order.Arithmetic.le_of_mul_le_mul_right_direct
    (product.le.trans_eq (Field.zero_mul_direct (read middle)).symm) positive
  have outerZero := Order.Basic.le_antisymm _ _ nonpositive outerUnit.1
  rewrite [outerZero]
  exact line_zero _ _

/-- A zero affine reading supported only at the second vertex identifies that original vertex.

Nonnegative unit weights first force the original outer parameter to one.
The remaining positive third-vertex reading then forces the original inner
parameter to zero, preserving both interpolation endpoints.
-/
theorem eq_second_of_read_zero (read : Basic.Canonical → Fraction.Rational)
    (affine : ∀ first last time, read (line first (last - first) time) =
      (1 - time) * read first + time * read last)
    (first second third : Basic.Canonical) (firstPositive : 0 < read first)
    (secondZero : read second = 0) (thirdPositive : 0 < read third)
    {outer inner : Fraction.Rational} (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1) (zero : read (point first second third outer inner) = 0) :
    point first second third outer inner = second := by
  let middle := line second (third - second) inner
  have middleReading : read middle = inner * read third := by
    have equal := affine second third inner
    rewrite [secondZero] at equal
    exact equal.trans (by ring1)
  have middleNonnegative : 0 ≤ read middle :=
    (Order.Arithmetic.mul_nonneg_direct innerUnit.1 thirdPositive.le).trans_eq middleReading.symm
  have reading : read (point first second third outer inner) =
      (1 - outer) * read first + outer * read middle := affine first middle outer
  have lower : (1 - outer) * read first ≤ read (point first second third outer inner) :=
    ((show (1 - outer) * read first + 0 = (1 - outer) * read first by ring1).symm.trans_le
      (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _)
      (Order.Arithmetic.mul_nonneg_direct outerUnit.1 middleNonnegative))).trans_eq reading.symm
  have nonpositive := Order.Arithmetic.le_of_mul_le_mul_right_direct
    ((lower.trans_eq zero).trans_eq (Field.zero_mul_direct (read first)).symm) firstPositive
  have shifted := Order.Arithmetic.add_le_add_right_direct nonpositive outer
  have above : 1 ≤ outer := by
    have left : (1 - outer) + outer = 1 := by ring1
    have right := Field.zero_add outer
    exact (left.symm.trans_le shifted).trans_eq right
  have outerOne := Order.Basic.le_antisymm _ _ outerUnit.2 above
  have middleZero : read middle = 0 := by
    rewrite [outerOne, point_one] at zero
    exact zero
  have innerNonpositive := Order.Arithmetic.le_of_mul_le_mul_right_direct
    ((middleReading.symm.trans middleZero).le.trans_eq (Field.zero_mul_direct (read third)).symm) thirdPositive
  have innerZero := Order.Basic.le_antisymm _ _ innerNonpositive innerUnit.1
  rewrite [outerOne, innerZero, point_one, line_zero]
  rfl

/-- The signed coordinate determinant of the same three original affine triangle vertices. -/
@[expose] def determinant (first second third : Basic.Canonical) : Fraction.Rational :=
  (second.re - first.re) * (third.im - first.im) - (second.im - first.im) * (third.re - first.re)

/-- The three directed side readings of an actual filled triangle retain its original affine weights.

The first and third readings use the two inner-side weights. The second
uses the first-vertex weight, and all three retain the same signed vertex
determinant without changing their original direction.
-/
theorem determinant_point (first second third : Basic.Canonical) (outer inner : Fraction.Rational) :
    determinant first second (point first second third outer inner) =
        outer * inner * determinant first second third ∧
      determinant second third (point first second third outer inner) =
          (1 - outer) * determinant first second third ∧
        determinant third first (point first second third outer inner) =
          outer * (1 - inner) * determinant first second third := by
  constructor
  · simp only [-eq_self, -iff_self, determinant, point, line, Basic.add_re, Basic.add_im,
      Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  · constructor
    · simp only [-eq_self, -iff_self, determinant, point, line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1
    · simp only [-eq_self, -iff_self, determinant, point, line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1

/-- A nonnegatively oriented filled triangle has nonnegative readings on every original directed side.

The original unit affine parameters give three nonnegative weights. Scalar
transport through the same point equality preserves each retained side
reading; no simplification beneath a function or universal binder is used.
-/
theorem determinants_nonnegative (first second third candidate : Basic.Canonical)
    (orientation : 0 ≤ determinant first second third) (member : Contains first second third candidate) :
    0 ≤ determinant first second candidate ∧ 0 ≤ determinant second third candidate ∧
      0 ≤ determinant third first candidate := by
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := member
  have readings := determinant_point first second third outer inner
  have firstBound := Order.Arithmetic.mul_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct outerUnit.1 innerUnit.1) orientation
  have middleBound := Order.Arithmetic.mul_nonneg_direct
    (Order.Arithmetic.sub_nonneg_direct outerUnit.2) orientation
  have lastBound := Order.Arithmetic.mul_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct outerUnit.1 (Order.Arithmetic.sub_nonneg_direct innerUnit.2)) orientation
  exact ⟨(firstBound.trans_eq readings.1.symm).trans_eq (congrArg (determinant first second) same),
    (middleBound.trans_eq readings.2.1.symm).trans_eq (congrArg (determinant second third) same),
    (lastBound.trans_eq readings.2.2.symm).trans_eq (congrArg (determinant third first) same)⟩

/-- Read one of the original first, middle or closing directed triangle sides at the supplied point. -/
@[expose] def sideReading (first second third candidate : Basic.Canonical) (side : Fin 3) : Fraction.Rational :=
  if side.val = 0 then determinant first second candidate else
    if side.val = 1 then determinant second third candidate else determinant third first candidate

/-- A negative original side reading excludes a point from the same nonnegatively oriented filled triangle. -/
theorem not_contains_of_negative_side (first second third candidate : Basic.Canonical)
    (orientation : 0 ≤ determinant first second third) (side : Fin 3)
    (negative : sideReading first second third candidate side < 0) :
    ¬ Contains first second third candidate := by
  intro member
  have readings := determinants_nonnegative first second third candidate orientation member
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact negative.2 readings.1
  · exact negative.2 readings.2.1
  · exact negative.2 readings.2.2

/-- The three original directed side readings sum to the same signed vertex determinant. -/
theorem determinant_balance (first second third candidate : Basic.Canonical) :
    determinant first second candidate + determinant second third candidate +
      determinant third first candidate = determinant first second third := by
  unfold determinant
  ring1

/-- The original signed side readings recover both coordinates after multiplication by the vertex determinant.

These identities retain the original directed vertices and point. They
hold even at zero area and require no reciprocal or orientation choice.
-/
theorem determinant_coordinates (first second third candidate : Basic.Canonical) :
    candidate.re * determinant first second third =
        first.re * determinant first second third +
          determinant third first candidate * (second.re - first.re) +
          determinant first second candidate * (third.re - first.re) ∧
      candidate.im * determinant first second third =
        first.im * determinant first second third +
          determinant third first candidate * (second.im - first.im) +
          determinant first second candidate * (third.im - first.im) := by
  unfold determinant
  constructor <;> ring1

/-- Normalize retained signed area and first/closing side readings to the original outer and inner affine parameters.

The total rational quotient sets the inner parameter to zero when both
nonnegative side readings vanish. Thus the first vertex needs no arbitrary
parameter choice, and callers may pass their cached scalars directly.
-/
@[expose] def parameters (area firstSide lastSide : Fraction.Rational) : Fraction.Rational × Fraction.Rational :=
  ((firstSide + lastSide) / area, firstSide / (firstSide + lastSide))

/-- Nonnegative side weights bounded by a positive retained area give two original unit affine parameters. -/
theorem parameters_unit {area firstSide lastSide : Fraction.Rational} (positive : 0 < area)
    (firstNonnegative : 0 ≤ firstSide) (lastNonnegative : 0 ≤ lastSide)
    (bounded : firstSide + lastSide ≤ area) :
    (0 ≤ (parameters area firstSide lastSide).1 ∧ (parameters area firstSide lastSide).1 ≤ 1) ∧
      (0 ≤ (parameters area firstSide lastSide).2 ∧ (parameters area firstSide lastSide).2 ≤ 1) := by
  have sumNonnegative : 0 ≤ firstSide + lastSide :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct firstNonnegative lastNonnegative)
  refine ⟨⟨Order.Field.div_nonneg_direct sumNonnegative positive.1,
    (Order.Field.div_le_iff_pos positive).mpr (bounded.trans_eq (by ring1))⟩, ?_⟩
  change 0 ≤ firstSide / (firstSide + lastSide) ∧ firstSide / (firstSide + lastSide) ≤ 1
  by_cases zero : firstSide + lastSide = 0
  · rewrite [zero, Field.div_zero_direct]
    exact ⟨by decide, by decide⟩
  · have sumPositive : 0 < firstSide + lastSide := ⟨sumNonnegative, fun reverse =>
      zero (Order.Basic.le_antisymm _ _ reverse sumNonnegative)⟩
    refine ⟨Order.Field.div_nonneg_direct firstNonnegative sumNonnegative,
      (Order.Field.div_le_iff_pos sumPositive).mpr ?_⟩
    exact (show firstSide = firstSide + 0 by ring1).trans_le
      ((Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl firstSide) lastNonnegative).trans_eq (by ring1))

/-- The normalized parameters preserve the complete original first and combined side weights. -/
private theorem parameters_products {area firstSide lastSide : Fraction.Rational} (nonzero : area ≠ 0)
    (firstNonnegative : 0 ≤ firstSide) (lastNonnegative : 0 ≤ lastSide) :
    (parameters area firstSide lastSide).1 * area = firstSide + lastSide ∧
      (parameters area firstSide lastSide).1 * (parameters area firstSide lastSide).2 * area = firstSide := by
  have outer := Field.div_mul_cancel_of_ne (firstSide + lastSide) area nonzero
  have inner : firstSide / (firstSide + lastSide) * (firstSide + lastSide) = firstSide := by
    by_cases zero : firstSide + lastSide = 0
    · have firstBound : firstSide ≤ 0 :=
        ((show firstSide = firstSide + 0 by ring1).trans_le
          (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl firstSide) lastNonnegative)).trans_eq zero
      have firstZero := Order.Basic.le_antisymm _ _ firstBound firstNonnegative
      rewrite [zero, Field.div_zero_direct, Field.zero_mul_direct]
      exact firstZero.symm
    · exact Field.div_mul_cancel_of_ne _ _ zero
  refine ⟨outer, ?_⟩
  change ((firstSide + lastSide) / area) * (firstSide / (firstSide + lastSide)) * area = firstSide
  calc
    _ = (firstSide / (firstSide + lastSide)) * (((firstSide + lastSide) / area) * area) := by ring1
    _ = _ := congrArg (fun value => (firstSide / (firstSide + lastSide)) * value) outer
    _ = firstSide := inner

/-- Scalar affine reconstruction follows the retained two weight products and original multiplied coordinate. -/
private theorem coordinate_of_weights (first second third candidate area outer inner firstSide lastSide :
    Fraction.Rational) (nonzero : area ≠ 0) (outerProduct : outer * area = firstSide + lastSide)
    (innerProduct : outer * inner * area = firstSide)
    (coordinate : candidate * area = first * area + lastSide * (second - first) + firstSide * (third - first)) :
    first + outer * (second + inner * (third - second) - first) = candidate := by
  apply Field.mul_right_cancel_of_ne nonzero
  calc
    _ = first * area + (outer * area - outer * inner * area) * (second - first) +
        (outer * inner * area) * (third - first) := by ring1
    _ = first * area + lastSide * (second - first) + firstSide * (third - first) := by
      rewrite [outerProduct, innerProduct]
      ring1
    _ = candidate * area := coordinate.symm

/-- Reading the original two-parameter affine point has its displayed scalar interpolation in both coordinates. -/
private theorem point_coordinates (first second third : Basic.Canonical) (outer inner : Fraction.Rational) :
    (point first second third outer inner).re =
        first.re + outer * (second.re + inner * (third.re - second.re) - first.re) ∧
      (point first second third outer inner).im =
        first.im + outer * (second.im + inner * (third.im - second.im) - first.im) := by
  constructor <;>
    simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- The normalized side readings reconstruct the same original point in every positively oriented triangle.

Nonnegativity of the first and closing readings handles their common zero
case constructively. Scalar cancellation uses only the same positive area;
no Gaussian reciprocal, inverse-coordinate certificate or point choice is
required.
-/
theorem point_parameters (first second third candidate : Basic.Canonical)
    (positive : 0 < determinant first second third)
    (firstNonnegative : 0 ≤ determinant first second candidate)
    (lastNonnegative : 0 ≤ determinant third first candidate) :
    point first second third
      (parameters (determinant first second third) (determinant first second candidate)
        (determinant third first candidate)).1
      (parameters (determinant first second third) (determinant first second candidate)
        (determinant third first candidate)).2 = candidate := by
  have products := parameters_products positive.ne' firstNonnegative lastNonnegative
  have coordinates := determinant_coordinates first second third candidate
  have readings := point_coordinates first second third
    (parameters (determinant first second third) (determinant first second candidate)
      (determinant third first candidate)).1
    (parameters (determinant first second third) (determinant first second candidate)
      (determinant third first candidate)).2
  apply Basic.ext
  · exact readings.1.trans (coordinate_of_weights _ _ _ _ _ _ _ _ _ positive.ne'
      products.1 products.2 coordinates.1)
  · exact readings.2.trans (coordinate_of_weights _ _ _ _ _ _ _ _ _ positive.ne'
      products.1 products.2 coordinates.2)

/-- Nonnegative original side readings certify the computed unit parameters and their exact point reconstruction.

The same retained first and closing readings determine both parameters.
The middle-side bound puts the outer parameter at most one, including all
closed edges and the canonical zero-weight first-vertex case.
-/
theorem parameters_spec (first second third candidate : Basic.Canonical)
    (positive : 0 < determinant first second third)
    (firstNonnegative : 0 ≤ determinant first second candidate)
    (middleNonnegative : 0 ≤ determinant second third candidate)
    (lastNonnegative : 0 ≤ determinant third first candidate) :
    let times := parameters (determinant first second third) (determinant first second candidate)
      (determinant third first candidate)
    (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
      point first second third times.1 times.2 = candidate := by
  have bounded : determinant first second candidate + determinant third first candidate ≤
      determinant first second third :=
    ((show determinant first second candidate + determinant third first candidate =
        determinant first second candidate + determinant third first candidate + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _) middleNonnegative)).trans_eq
        ((show determinant first second candidate + determinant third first candidate +
            determinant second third candidate = determinant first second candidate +
              determinant second third candidate + determinant third first candidate by ring1).trans
          (determinant_balance first second third candidate))
  have unit := parameters_unit positive firstNonnegative lastNonnegative bounded
  exact ⟨unit.1, unit.2, point_parameters first second third candidate positive firstNonnegative lastNonnegative⟩

/-- Three nonnegative directed side readings place the original point in the same positively oriented triangle. -/
theorem contains_of_determinants_nonnegative (first second third candidate : Basic.Canonical)
    (positive : 0 < determinant first second third)
    (firstNonnegative : 0 ≤ determinant first second candidate)
    (middleNonnegative : 0 ≤ determinant second third candidate)
    (lastNonnegative : 0 ≤ determinant third first candidate) : Contains first second third candidate := by
  have spec := parameters_spec first second third candidate positive
    firstNonnegative middleNonnegative lastNonnegative
  exact ⟨_, _, spec.1, spec.2.1, spec.2.2⟩

/-- Membership in a positively oriented original triangle is equivalent to nonnegative readings on its three sides. -/
theorem contains_iff_determinants_nonnegative (first second third candidate : Basic.Canonical)
    (positive : 0 < determinant first second third) : Contains first second third candidate ↔
    0 ≤ determinant first second candidate ∧ 0 ≤ determinant second third candidate ∧
      0 ≤ determinant third first candidate :=
  ⟨determinants_nonnegative first second third candidate positive.1,
    fun readings => contains_of_determinants_nonnegative first second third candidate positive
      readings.1 readings.2.1 readings.2.2⟩

/-- Cyclic rotation retains the signed determinant of the same original three triangle vertices. -/
theorem determinant_rotate (first second third : Basic.Canonical) :
    determinant third first second = determinant first second third := by
  unfold determinant
  ring1

/-- Subtracting the same Gaussian point from all three vertices preserves their determinant.

The original coordinate differences are unchanged. This exact scalar
identity includes degenerate triangles and needs no orientation or
nonvanishing condition.
-/
theorem determinant_sub_right (first second third center : Basic.Canonical) :
    determinant (first - center) (second - center) (third - center) = determinant first second third := by
  simp only [-eq_self, -iff_self, determinant, Basic.sub_re, Basic.sub_im]
  ring1

/-- Translating all original triangle vertices translates its point with the same two affine parameters.

Both interpolation parameters are retained exactly, with no restrictions
on their values. The two nested original affine lines therefore translate
by the same center without recomputing either parameter.
-/
theorem point_sub_right (first second third center : Basic.Canonical) (outer inner : Fraction.Rational) :
    point (first - center) (second - center) (third - center) outer inner =
      point first second third outer inner - center := by
  apply Basic.ext
  · simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  · simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1

/-- Translating all four original points preserves membership in the same filled affine triangle.

Each direction reuses the original outer and inner parameters and their
unit bounds. The point identity translates exactly, including degenerate
triangles and every boundary or vertex contact.
-/
theorem contains_sub_right_iff (first second third candidate center : Basic.Canonical) :
    Contains (first - center) (second - center) (third - center) (candidate - center) ↔
      Contains first second third candidate := by
  constructor
  · rintro ⟨outer, inner, outerUnit, innerUnit, same⟩
    rewrite [point_sub_right] at same
    refine ⟨outer, inner, outerUnit, innerUnit, ?_⟩
    calc
      _ = (point first second third outer inner - center) + center := by ring1
      _ = (candidate - center) + center := congrArg (fun value : Basic.Canonical => value + center) same
      _ = candidate := by ring1
  · rintro ⟨outer, inner, outerUnit, innerUnit, same⟩
    exact ⟨outer, inner, outerUnit, innerUnit,
      (point_sub_right first second third center outer inner).trans
        (congrArg (fun value : Basic.Canonical => value - center) same)⟩

/-- Exchanging the second and third vertices preserves membership in the same original filled triangle.

Each direction retains the outer parameter and reflects the inner unit
parameter. The same affine segment reversal supplies the exact point
identity, including degenerate triangles and boundary contacts.
-/
theorem contains_reverse_iff (first second third candidate : Basic.Canonical) :
    Contains first third second candidate ↔ Contains first second third candidate := by
  have reverse (start middle finish : Basic.Canonical)
      (member : Contains start middle finish candidate) : Contains start finish middle candidate := by
    obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := member
    have complement : 0 ≤ 1 - inner ∧ 1 - inner ≤ 1 :=
      ⟨Order.Arithmetic.sub_nonneg_direct innerUnit.2,
        (Order.Arithmetic.sub_le_sub_left_direct innerUnit.1 1).trans_eq (by ring1)⟩
    refine ⟨outer, 1 - inner, outerUnit, complement, ?_⟩
    change line start (line finish (middle - finish) (1 - inner) - start) outer = candidate
    rewrite [Segment.line_reverse middle finish inner]
    exact same
  exact ⟨reverse first third second, reverse first second third⟩

/-- Disjoint original segments exclude zero from both triangles of their swept difference parallelogram.

The first triangle retains source parameter outer and query parameter
outer times inner. The second retains source parameter outer times the
complement of inner and query parameter outer. Both pairs remain unit
parameters and reconstruct the same original segment observations.
-/
theorem difference_triangles_outside (first last queryFirst queryLast : Basic.Canonical)
    (disjoint : ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
        line first (last - first) sourceTime ≠ line queryFirst (queryLast - queryFirst) queryTime) :
    ¬Contains (first - queryFirst) (last - queryFirst) (last - queryLast) 0 ∧
      ¬Contains (first - queryFirst) (last - queryLast) (first - queryLast) 0 := by
  have product_unit {left right : Fraction.Rational}
      (leftUnit : 0 ≤ left ∧ left ≤ 1) (rightUnit : 0 ≤ right ∧ right ≤ 1) :
      0 ≤ left * right ∧ left * right ≤ 1 :=
    ⟨Order.Arithmetic.mul_nonneg_direct leftUnit.1 rightUnit.1,
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct rightUnit.2 leftUnit.1).trans_eq
        (Field.mul_one_direct left)).trans leftUnit.2⟩
  have recover {left right : Basic.Canonical} (difference : left - right = 0) : left = right := by
    calc
      _ = (left - right) + right := by ring1
      _ = right := by
        rewrite [difference]
        ring1
  constructor
  · rintro ⟨outer, inner, outerUnit, innerUnit, same⟩
    apply disjoint outer (outer * inner) outerUnit (product_unit outerUnit innerUnit)
    apply recover
    calc
      _ = point (first - queryFirst) (last - queryFirst) (last - queryLast) outer inner := by
        apply Basic.ext <;>
          simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
            Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
      _ = 0 := same
  · rintro ⟨outer, inner, outerUnit, innerUnit, same⟩
    have complement : 0 ≤ 1 - inner ∧ 1 - inner ≤ 1 :=
      ⟨Order.Arithmetic.sub_nonneg_direct innerUnit.2,
        (Order.Arithmetic.sub_le_sub_left_direct innerUnit.1 1).trans_eq (by ring1)⟩
    apply disjoint (outer * (1 - inner)) outer (product_unit outerUnit complement) outerUnit
    apply recover
    calc
      _ = point (first - queryFirst) (last - queryLast) (first - queryLast) outer inner := by
        apply Basic.ext <;>
          simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
            Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
      _ = 0 := same

/-- A directed side reading interpolates along the same original affine segment. -/
theorem determinant_line (first second source finish : Basic.Canonical) (time : Fraction.Rational) :
    determinant first second (line source (finish - source) time) =
      determinant first second source + time *
        (determinant first second finish - determinant first second source) := by
  simp only [-eq_self, -iff_self, determinant, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
    Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

/-- A retained side reading stays nonnegative along the same original unit affine segment. -/
theorem determinant_line_nonnegative (first second source finish : Basic.Canonical)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (sourceNonnegative : 0 ≤ determinant first second source)
    (finishNonnegative : 0 ≤ determinant first second finish) :
    0 ≤ determinant first second (line source (finish - source) time) :=
  (Box.coordinate_between
    ⟨sourceNonnegative, Order.Basic.le_max_left _ _⟩
    ⟨finishNonnegative, Order.Basic.le_max_right _ _⟩ unit).1.trans_eq
      (determinant_line first second source finish time).symm

/-- A closed positively oriented triangle contains every unit segment between two of its points.

The three directed side readings are nonnegative at both supplied points.
Their affine interpolation proves containment without changing either
point or the original triangle vertices.
-/
theorem contains_line (first second third source finish : Basic.Canonical)
    (positive : 0 < determinant first second third)
    (sourceInside : Contains first second third source)
    (finishInside : Contains first second third finish)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Contains first second third (line source (finish - source) time) := by
  have sourceReadings := determinants_nonnegative first second third source positive.le sourceInside
  have finishReadings := determinants_nonnegative first second third finish positive.le finishInside
  exact contains_of_determinants_nonnegative first second third _ positive
    (determinant_line_nonnegative first second source finish unit sourceReadings.1 finishReadings.1)
    (determinant_line_nonnegative second third source finish unit sourceReadings.2.1 finishReadings.2.1)
    (determinant_line_nonnegative third first source finish unit sourceReadings.2.2 finishReadings.2.2)

/-- Every point of a positive closed triangle has arbitrarily close points with three
strict side readings.

A fixed interior affine sample supplies three positive readings. Moving a
positive capped rational fraction toward it makes every side strict. The
sample's original squared distance determines the fraction, so its squared
displacement stays below the supplied positive allowance without a square root.
-/
theorem exists_strict_point_near (first second third query : Basic.Canonical)
    (positive : 0 < determinant first second third) (member : Contains first second third query)
    {allowance : Fraction.Rational} (allowancePositive : 0 < allowance) :
    ∃ nearby : Basic.Canonical, Norm.Basic.normSq (nearby - query) < allowance ∧
      0 < determinant first second nearby ∧ 0 < determinant second third nearby ∧
        0 < determinant third first nearby := by
  let sample := point first second third (1 / 2) (1 / 2)
  let cost := Norm.Basic.normSq (sample - query)
  let time := min (1 : Fraction.Rational) (allowance / (cost + 1))
  let nearby := line query (sample - query) time
  have sampleReadings := determinant_point first second third (1 / 2) (1 / 2)
  have sampleFirst : 0 < determinant first second sample :=
    (Order.Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < (1 / 2) * (1 / 2))
      positive).trans_eq sampleReadings.1.symm
  have sampleMiddle : 0 < determinant second third sample :=
    (Order.Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 1 - 1 / 2)
      positive).trans_eq sampleReadings.2.1.symm
  have sampleLast : 0 < determinant third first sample :=
    (Order.Arithmetic.mul_pos_direct
      (by decide : (0 : Fraction.Rational) < (1 / 2) * (1 - 1 / 2))
      positive).trans_eq sampleReadings.2.2.symm
  have costNonnegative : 0 ≤ cost := Norm.Basic.normSq_nonneg _
  have denominatorPositive : 0 < cost + 1 :=
    Order.Arithmetic.add_pos_of_nonneg_of_pos_direct costNonnegative (by decide)
  have timePositive : 0 < time := Order.Basic.lt_min (by decide)
    (Order.Field.div_pos_direct allowancePositive denominatorPositive)
  have timeLeOne : time ≤ 1 := Order.Basic.min_le_left _ _
  have timeSquareLe : time ^ 2 ≤ time := by
    rewrite [pow_two]
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct timeLeOne timePositive.1
    exact scaled.trans_eq (by ring1)
  have distance : Norm.Basic.normSq (nearby - query) = cost * time ^ 2 := by
    have reading := normSq_line_sub query (sample - query) time 0
    rewrite [line_zero] at reading
    have parameter : time - 0 = time := by ring1
    rewrite [parameter] at reading
    exact reading
  have paid : cost * time < allowance :=
    Order.Field.mul_min_one_div_lt costNonnegative allowancePositive
  have close : Norm.Basic.normSq (nearby - query) < allowance :=
    (distance.trans_le (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      timeSquareLe costNonnegative)).trans_lt paid
  have queryReadings := determinants_nonnegative first second third query positive.1 member
  have strict (start finish : Basic.Canonical)
      (atQuery : 0 ≤ determinant start finish query)
      (atSample : 0 < determinant start finish sample) :
      0 < determinant start finish nearby := by
    have firstNonnegative := Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.sub_nonneg_direct timeLeOne) atQuery
    have lastPositive := Order.Arithmetic.mul_pos_direct timePositive atSample
    have weighted := Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
      firstNonnegative lastPositive
    have reading : (1 - time) * determinant start finish query +
        time * determinant start finish sample =
      determinant start finish query + time *
        (determinant start finish sample - determinant start finish query) := by ring1
    exact (weighted.trans_eq reading).trans_eq
      (determinant_line start finish query sample time).symm
  exact ⟨nearby, close, strict first second queryReadings.1 sampleFirst,
    strict second third queryReadings.2.1 sampleMiddle,
    strict third first queryReadings.2.2 sampleLast⟩

/-- Two original points have strict directed side readings of the same sign.

Both positive and both negative readings are retained explicitly. Boundary
points and pairs on opposite sides are excluded from this relation.
-/
abbrev SameSide (first second source finish : Basic.Canonical) : Prop :=
  (0 < determinant first second source ∧ 0 < determinant first second finish) ∨
    (determinant first second source < 0 ∧ determinant first second finish < 0)

namespace SameSide

/-- A unit query interpolation preserves a nonzero reading on the same original directed line.

The affine scalar reading stays between the two retained endpoint readings.
Their minimum is strictly positive or their maximum is strictly negative.
-/
theorem line_ne_zero {first second source finish : Basic.Canonical}
    (side : SameSide first second source finish) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    determinant first second (line source (finish - source) time) ≠ 0 := by
  have bounds := Box.coordinate_between
    (show min (determinant first second source) (determinant first second finish) ≤
        determinant first second source ∧ determinant first second source ≤
          max (determinant first second source) (determinant first second finish) from
      ⟨Order.Basic.min_le_left _ _, Order.Basic.le_max_left _ _⟩)
    ⟨Order.Basic.min_le_right _ _, Order.Basic.le_max_right _ _⟩ unit
  rcases side with positive | negative
  · exact ((Order.Basic.lt_min positive.1 positive.2).trans_le
      (bounds.1.trans_eq (determinant_line first second source finish time).symm)).ne'
  · exact ((determinant_line first second source finish time).trans_lt
      (bounds.2.trans_lt (Order.Basic.max_lt negative.1 negative.2))).ne

/-- A same-side query chord misses every parameter of the original directed supporting line.

Only the query parameter needs a unit bound. Its nonzero side reading
excludes equality with every point of the supporting line, including all
points of the retained closed source segment.
-/
theorem disjoint {first second source finish : Basic.Canonical}
    (side : SameSide first second source finish) (sourceTime queryTime : Fraction.Rational)
    (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    line first (second - first) sourceTime ≠ line source (finish - source) queryTime := by
  intro same
  apply side.line_ne_zero queryUnit
  have zero : determinant first second (line first (second - first) sourceTime) = 0 := by
    simp only [-eq_self, -iff_self, determinant, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  exact (congrArg (determinant first second) same).symm.trans zero

end SameSide

/-- A contained point with zero first-side reading lies on that original closed side. -/
theorem firstSide_of_determinant_zero (first second third candidate : Basic.Canonical)
    (positive : 0 < determinant first second third) (member : Contains first second third candidate)
    (zero : determinant first second candidate = 0) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧ line first (second - first) time = candidate := by
  have readings := determinants_nonnegative first second third candidate positive.1 member
  have spec := parameters_spec first second third candidate positive readings.1 readings.2.1 readings.2.2
  have innerZero : (parameters (determinant first second third) (determinant first second candidate)
      (determinant third first candidate)).2 = 0 := by
    change determinant first second candidate /
      (determinant first second candidate + determinant third first candidate) = 0
    rewrite [zero, Field.zero_div_direct]
    rfl
  refine ⟨_, spec.1, ?_⟩
  have same := spec.2.2
  rewrite [innerZero] at same
  exact (congrArg (fun endpoint => line first (endpoint - first) _)
    (line_zero second (third - second))).symm.trans same

/-- A contained point with zero middle-side reading lies on that original closed side. -/
theorem middleSide_of_determinant_zero (first second third candidate : Basic.Canonical)
    (positive : 0 < determinant first second third) (member : Contains first second third candidate)
    (zero : determinant second third candidate = 0) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧ line second (third - second) time = candidate := by
  have rotatedPositive := positive.trans_eq (determinant_rotate second third first)
  have readings := determinants_nonnegative first second third candidate positive.1 member
  exact firstSide_of_determinant_zero second third first candidate rotatedPositive
    (contains_of_determinants_nonnegative second third first candidate rotatedPositive
      readings.2.1 readings.2.2 readings.1) zero

/-- Interpolating a nonnegative reading toward a negative reading reaches zero before the endpoint. -/
private theorem reading_zero {source finish : Fraction.Rational}
    (nonnegative : 0 ≤ source) (negative : finish < 0) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time < 1) ∧ source + time * (finish - source) = 0 := by
  have denominatorPositive := Order.Arithmetic.sub_pos_direct (negative.trans_le nonnegative)
  have upper := Order.Arithmetic.sub_lt_sub_left_direct negative source
  have below : source / (source - finish) < 1 :=
    (Order.Field.div_lt_iff_pos denominatorPositive).mpr
      (((show source = source - 0 by ring1).trans_lt upper).trans_eq (by ring1))
  refine ⟨source / (source - finish),
    ⟨Order.Field.div_nonneg_direct nonnegative denominatorPositive.1, below⟩, ?_⟩
  have product := Field.div_mul_cancel_of_ne source (source - finish) denominatorPositive.ne'
  calc
    _ = source - (source / (source - finish)) * (source - finish) := by ring1
    _ = source - source := congrArg (fun value => source - value) product
    _ = 0 := by ring1

/-- Two initially nonnegative readings first reach one coordinate side before a negative first endpoint. -/
private theorem first_reading_exit {firstStart secondStart firstFinish secondFinish : Fraction.Rational}
    (firstNonnegative : 0 ≤ firstStart) (secondNonnegative : 0 ≤ secondStart)
    (firstNegative : firstFinish < 0) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time < 1) ∧
      ((firstStart + time * (firstFinish - firstStart) = 0 ∧
          0 ≤ secondStart + time * (secondFinish - secondStart)) ∨
        (0 ≤ firstStart + time * (firstFinish - firstStart) ∧
          secondStart + time * (secondFinish - secondStart) = 0)) := by
  obtain ⟨firstTime, firstUnit, firstZero⟩ := reading_zero firstNonnegative firstNegative
  by_cases otherNonnegative : 0 ≤ secondStart + firstTime * (secondFinish - secondStart)
  · exact ⟨firstTime, firstUnit, .inl ⟨firstZero, otherNonnegative⟩⟩
  · have otherNegative := Order.Arithmetic.lt_of_not_ge_direct otherNonnegative
    obtain ⟨secondTime, secondUnit, secondZero⟩ := reading_zero secondNonnegative otherNegative
    have timeNonnegative := Order.Arithmetic.mul_nonneg_direct firstUnit.1 secondUnit.1
    have timeBound : firstTime * secondTime ≤ firstTime :=
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct secondUnit.2.1 firstUnit.1).trans_eq (by ring1)
    refine ⟨firstTime * secondTime, ⟨timeNonnegative, timeBound.trans_lt firstUnit.2⟩, .inr ⟨?_, ?_⟩⟩
    · have bounded := Order.Arithmetic.mul_nonneg_direct
        (Order.Arithmetic.sub_nonneg_direct secondUnit.2.1) firstNonnegative
      calc
        0 ≤ (1 - secondTime) * firstStart := bounded
        _ = (1 - secondTime) * firstStart + secondTime * 0 := by ring1
        _ = (1 - secondTime) * firstStart +
            secondTime * (firstStart + firstTime * (firstFinish - firstStart)) :=
          congrArg (fun value => (1 - secondTime) * firstStart + secondTime * value) firstZero.symm
        _ = _ := by ring1
    · exact (show secondStart + firstTime * secondTime * (secondFinish - secondStart) =
          secondStart + secondTime *
            ((secondStart + firstTime * (secondFinish - secondStart)) - secondStart) by ring1).trans secondZero

/-- Leaving a positive triangle on the closing side's inner half-plane meets one of its other two closed sides.

The original starting point may lie anywhere in the closed triangle. The
endpoint is outside but has nonnegative closing-side reading. Two scalar
zero crossings supply an explicit unit point on the first or middle side,
before that outside endpoint is reached.
-/
theorem exit_first_or_middleSide (first second third source finish : Basic.Canonical)
    (positive : 0 < determinant first second third) (member : Contains first second third source)
    (outside : ¬ Contains first second third finish) (closingNonnegative : 0 ≤ determinant third first finish) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time < 1) ∧
      ((∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line first (second - first) sideTime = line source (finish - source) time) ∨
        (∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line second (third - second) sideTime = line source (finish - source) time)) := by
  have readings := determinants_nonnegative first second third source positive.1 member
  have endpointNegative : determinant first second finish < 0 ∨ determinant second third finish < 0 := by
    by_cases firstNonnegative : 0 ≤ determinant first second finish
    · by_cases middleNonnegative : 0 ≤ determinant second third finish
      · exact False.elim (outside (contains_of_determinants_nonnegative first second third finish positive
          firstNonnegative middleNonnegative closingNonnegative))
      · exact .inr (Order.Arithmetic.lt_of_not_ge_direct middleNonnegative)
    · exact .inl (Order.Arithmetic.lt_of_not_ge_direct firstNonnegative)
  have pairExit : ∃ time : Fraction.Rational, (0 ≤ time ∧ time < 1) ∧
      ((determinant first second source + time *
          (determinant first second finish - determinant first second source) = 0 ∧
          0 ≤ determinant second third source + time *
            (determinant second third finish - determinant second third source)) ∨
        (0 ≤ determinant first second source + time *
          (determinant first second finish - determinant first second source) ∧
          determinant second third source + time *
            (determinant second third finish - determinant second third source) = 0)) := by
    rcases endpointNegative with firstNegative | middleNegative
    · exact first_reading_exit readings.1 readings.2.1 firstNegative
    · obtain ⟨time, unit, exits⟩ := first_reading_exit readings.2.1 readings.1 middleNegative
      exact ⟨time, unit, exits.elim (fun entry => .inr ⟨entry.2, entry.1⟩)
        (fun entry => .inl ⟨entry.2, entry.1⟩)⟩
  obtain ⟨time, unit, exits⟩ := pairExit
  have closing : 0 ≤ determinant third first (line source (finish - source) time) := by
    have bounded := Box.coordinate_between
      (show 0 ≤ determinant third first source ∧
          determinant third first source ≤ max (determinant third first source) (determinant third first finish) from
        ⟨readings.2.2, Order.Basic.le_max_left _ _⟩)
      ⟨closingNonnegative, Order.Basic.le_max_right _ _⟩ ⟨unit.1, unit.2.1⟩
    exact bounded.1.trans_eq (determinant_line third first source finish time).symm
  refine ⟨time, unit, ?_⟩
  rcases exits with exits | exits
  · have zero := (determinant_line first second source finish time).trans exits.1
    have middle := exits.2.trans_eq (determinant_line second third source finish time).symm
    exact .inl (firstSide_of_determinant_zero first second third _ positive
      (contains_of_determinants_nonnegative first second third _ positive
        ((show (0 : Fraction.Rational) ≤ 0 from Order.Basic.le_refl _).trans_eq zero.symm) middle closing) zero)
  · have firstBound := exits.1.trans_eq (determinant_line first second source finish time).symm
    have zero := (determinant_line second third source finish time).trans exits.2
    exact .inr (middleSide_of_determinant_zero first second third _ positive
      (contains_of_determinants_nonnegative first second third _ positive firstBound
        ((show (0 : Fraction.Rational) ≤ 0 from Order.Basic.le_refl _).trans_eq zero.symm) closing) zero)

/-- Moving an interior unit parameter toward any unit parameter stays interior before arrival. -/
private theorem interior_between {source finish time : Fraction.Rational}
    (sourceInterior : 0 < source ∧ source < 1) (finishUnit : 0 ≤ finish ∧ finish ≤ 1)
    (timeUnit : 0 ≤ time ∧ time < 1) :
    0 < source + time * (finish - source) ∧ source + time * (finish - source) < 1 := by
  have complementPositive := Order.Arithmetic.sub_pos_direct timeUnit.2
  have lower := Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Order.Arithmetic.mul_pos_direct complementPositive sourceInterior.1)
    (Order.Arithmetic.mul_nonneg_direct timeUnit.1 finishUnit.1)
  have upper := Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Order.Arithmetic.mul_pos_direct complementPositive (Order.Arithmetic.sub_pos_direct sourceInterior.2))
    (Order.Arithmetic.mul_nonneg_direct timeUnit.1 (Order.Arithmetic.sub_nonneg_direct finishUnit.2))
  exact ⟨lower.trans_eq (by ring1), Order.Arithmetic.lt_of_sub_pos_direct (upper.trans_eq (by ring1))⟩

/-- An outside endpoint on the closing half-plane supplies an interior crossing on the same original segment.

The retained triangle point has a strictly interior original segment
parameter. Moving toward the displayed outside endpoint reaches the first
or middle triangle side while keeping the resulting segment parameter
strictly interior and retaining the original side endpoints.
-/
theorem segment_exit (first second third source finish : Basic.Canonical)
    (positive : 0 < determinant first second third) {time : Fraction.Rational}
    (member : Contains first second third (line source (finish - source) time))
    (timeInterior : 0 < time ∧ time < 1) (endpointTime : Fraction.Rational)
    (endpointUnit : 0 ≤ endpointTime ∧ endpointTime ≤ 1)
    (endpointOutside : ¬ Contains first second third (line source (finish - source) endpointTime))
    (endpointNonnegative : 0 ≤ determinant third first (line source (finish - source) endpointTime)) :
    ∃ crossingTime : Fraction.Rational, (0 < crossingTime ∧ crossingTime < 1) ∧
      ((∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
          line first (second - first) edgeTime = line source (finish - source) crossingTime) ∨
        (∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
          line second (third - second) edgeTime = line source (finish - source) crossingTime)) := by
  obtain ⟨exitTime, exitUnit, exits⟩ := exit_first_or_middleSide first second third _ _ positive member
    endpointOutside endpointNonnegative
  refine ⟨time + exitTime * (endpointTime - time), interior_between timeInterior endpointUnit exitUnit, ?_⟩
  rcases exits with ⟨edgeTime, edgeUnit, same⟩ | ⟨edgeTime, edgeUnit, same⟩
  · exact .inl ⟨edgeTime, edgeUnit, same.trans (line_between source finish time endpointTime exitTime)⟩
  · exact .inr ⟨edgeTime, edgeUnit, same.trans (line_between source finish time endpointTime exitTime)⟩

/-- A positive original triangle has an injective affine reading along its closing side. -/
theorem lastSide_injective (first second third : Basic.Canonical)
    (positive : 0 < determinant first second third) : Function.Injective (line first (third - first)) := by
  have nonzero : third - first ≠ 0 := by
    intro zero
    have same := Basic.gaussian_eq_of_sub_eq_zero zero
    have areaZero : determinant first second third = 0 := by
      rewrite [same]
      unfold determinant
      ring1
    exact positive.ne' areaZero
  exact line_injective first (third - first) nonzero

/-- An interior reading of a positive triangle's closing side differs from both retained endpoint vertices. -/
theorem lastSide_ne_vertices (first second third : Basic.Canonical)
    (positive : 0 < determinant first second third) {time : Fraction.Rational}
    (interior : 0 < time ∧ time < 1) :
    line first (third - first) time ≠ first ∧ line first (third - first) time ≠ third := by
  have injective := lastSide_injective first second third positive
  exact ⟨fun same => interior.1.ne' (injective (same.trans (line_zero _ _).symm)),
    fun same => interior.2.ne (injective (same.trans (line_one _ _).symm))⟩

/-- A segment with outside endpoints and a retained triangle point meets an original first or middle side.

The point may lie anywhere in the closed positive triangle. An endpoint
in the closing side’s inner half-plane supplies an explicit exit through
one of the other two sides, at an interior segment parameter.
-/
theorem segment_meets_first_or_middleSide (first second third source finish : Basic.Canonical)
    (positive : 0 < determinant first second third)
    (sourceOutside : ¬ Contains first second third source) (finishOutside : ¬ Contains first second third finish)
    {time : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (member : Contains first second third (line source (finish - source) time)) :
    ∃ crossingTime : Fraction.Rational, (0 < crossingTime ∧ crossingTime < 1) ∧
      ((∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
          line first (second - first) edgeTime = line source (finish - source) crossingTime) ∨
        (∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
          line second (third - second) edgeTime = line source (finish - source) crossingTime)) := by
  have timeInterior : 0 < time ∧ time < 1 := by
    constructor
    · refine ⟨timeUnit.1, fun reverse => ?_⟩
      have zero := Order.Basic.le_antisymm _ _ reverse timeUnit.1
      rewrite [zero, line_zero] at member
      exact sourceOutside member
    · refine ⟨timeUnit.2, fun reverse => ?_⟩
      have one := Order.Basic.le_antisymm _ _ timeUnit.2 reverse
      rewrite [one, line_one] at member
      exact finishOutside member
  have closingNonnegative :=
    (determinants_nonnegative first second third _ positive.1 member).2.2
  have endpointNonnegative : 0 ≤ determinant third first source ∨ 0 ≤ determinant third first finish := by
    by_cases sourceNonnegative : 0 ≤ determinant third first source
    · exact .inl sourceNonnegative
    · by_cases finishNonnegative : 0 ≤ determinant third first finish
      · exact .inr finishNonnegative
      · have negative := Order.Basic.max_lt (Order.Arithmetic.lt_of_not_ge_direct sourceNonnegative)
          (Order.Arithmetic.lt_of_not_ge_direct finishNonnegative)
        have bounded := Box.coordinate_between
          (first := determinant third first source) (last := determinant third first finish)
          ⟨Order.Basic.min_le_left _ _, Order.Basic.le_max_left _ _⟩
          ⟨Order.Basic.min_le_right _ _, Order.Basic.le_max_right _ _⟩ timeUnit
        have impossible := bounded.2.trans_lt negative
        have reading := closingNonnegative.trans_eq (determinant_line third first source finish time)
        exact False.elim (impossible.2 reading)
  have exitFrom (endpointTime : Fraction.Rational) (endpointUnit : 0 ≤ endpointTime ∧ endpointTime ≤ 1)
      (endpointOutside : ¬ Contains first second third (line source (finish - source) endpointTime))
      (endpointNonnegative : 0 ≤ determinant third first (line source (finish - source) endpointTime)) :
      ∃ crossingTime : Fraction.Rational, (0 < crossingTime ∧ crossingTime < 1) ∧
        ((∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
            line first (second - first) edgeTime = line source (finish - source) crossingTime) ∨
          (∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
            line second (third - second) edgeTime = line source (finish - source) crossingTime)) := by
    exact segment_exit first second third source finish positive member timeInterior endpointTime
      endpointUnit endpointOutside endpointNonnegative
  rcases endpointNonnegative with sourceNonnegative | finishNonnegative
  · apply exitFrom 0 (by decide)
    · rewrite [line_zero]
      exact sourceOutside
    · rewrite [line_zero]
      exact sourceNonnegative
  · apply exitFrom 1 (by decide)
    · rewrite [line_one]
      exact finishOutside
    · rewrite [line_one]
      exact finishNonnegative

/-- A retained triangle point away from protected vertices forces a crossing of an original incident side.

Each segment endpoint is outside or one of the closing side’s vertices,
and at least one is outside. The retained point differs from both protected
vertices; it need not lie on their closing diagonal. Positive scalar
cancellation identifies an outside endpoint in the closing inner half-plane.
-/
theorem segment_meets_first_or_middleSide_of_endpoints (first second third source finish : Basic.Canonical)
    (positive : 0 < determinant first second third)
    (sourceAllowed : (¬ Contains first second third source) ∨ source = first ∨ source = third)
    (finishAllowed : (¬ Contains first second third finish) ∨ finish = first ∨ finish = third)
    (someOutside : (¬ Contains first second third source) ∨ ¬ Contains first second third finish)
    {time : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (member : Contains first second third (line source (finish - source) time))
    (notFirst : line source (finish - source) time ≠ first)
    (notThird : line source (finish - source) time ≠ third) :
    ∃ crossingTime : Fraction.Rational, (0 < crossingTime ∧ crossingTime < 1) ∧
      ((∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
          line first (second - first) edgeTime = line source (finish - source) crossingTime) ∨
        (∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
          line second (third - second) edgeTime = line source (finish - source) crossingTime)) := by
  have endpointDifferent (endpoint : Basic.Canonical)
      (allowed : (¬ Contains first second third endpoint) ∨ endpoint = first ∨ endpoint = third) :
      line source (finish - source) time ≠ endpoint := by
    intro same
    rcases allowed with outside | firstEq | thirdEq
    · exact outside (Eq.mp (congrArg (Contains first second third) same) member)
    · exact notFirst (same.trans firstEq)
    · exact notThird (same.trans thirdEq)
  have timeInterior : 0 < time ∧ time < 1 := by
    constructor
    · exact ⟨timeUnit.1, fun reverse => endpointDifferent source sourceAllowed (by
        rewrite [Order.Basic.le_antisymm _ _ reverse timeUnit.1, line_zero]
        rfl)⟩
    · exact ⟨timeUnit.2, fun reverse => endpointDifferent finish finishAllowed (by
        rewrite [Order.Basic.le_antisymm _ _ timeUnit.2 reverse, line_one]
        rfl)⟩
  have closingNonnegative : 0 ≤ determinant third first source +
      time * (determinant third first finish - determinant third first source) :=
    (determinants_nonnegative first second third _ positive.1 member).2.2.trans_eq
      (determinant_line third first source finish time)
  have vertexZero (endpoint : Basic.Canonical) (vertex : endpoint = first ∨ endpoint = third) :
      determinant third first endpoint = 0 := by
    rcases vertex with same | same <;> rewrite [same] <;> unfold determinant <;> ring1
  have fromSource (sourceOutside : ¬ Contains first second third source)
      (finishZero : determinant third first finish = 0) :
      ∃ crossingTime : Fraction.Rational, (0 < crossingTime ∧ crossingTime < 1) ∧
        ((∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
            line first (second - first) edgeTime = line source (finish - source) crossingTime) ∨
          (∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
            line second (third - second) edgeTime = line source (finish - source) crossingTime)) := by
    have product : (0 : Fraction.Rational) * (1 - time) ≤ determinant third first source * (1 - time) := by
      have nonnegative := closingNonnegative
      rewrite [finishZero] at nonnegative
      exact (show (0 : Fraction.Rational) * (1 - time) = 0 by ring1).trans_le
        (nonnegative.trans_eq (by ring1))
    have nonnegative := Order.Arithmetic.le_of_mul_le_mul_right_direct product
      (Order.Arithmetic.sub_pos_direct timeInterior.2)
    apply segment_exit first second third source finish positive member timeInterior 0 (by decide)
    · rewrite [line_zero]
      exact sourceOutside
    · rewrite [line_zero]
      exact nonnegative
  have fromFinish (sourceZero : determinant third first source = 0)
      (finishOutside : ¬ Contains first second third finish) :
      ∃ crossingTime : Fraction.Rational, (0 < crossingTime ∧ crossingTime < 1) ∧
        ((∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
            line first (second - first) edgeTime = line source (finish - source) crossingTime) ∨
          (∃ edgeTime : Fraction.Rational, (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
            line second (third - second) edgeTime = line source (finish - source) crossingTime)) := by
    have product : (0 : Fraction.Rational) * time ≤ determinant third first finish * time := by
      have nonnegative := closingNonnegative
      rewrite [sourceZero] at nonnegative
      exact (show (0 : Fraction.Rational) * time = 0 by ring1).trans_le
        (nonnegative.trans_eq (by ring1))
    have nonnegative := Order.Arithmetic.le_of_mul_le_mul_right_direct product timeInterior.1
    apply segment_exit first second third source finish positive member timeInterior 1 (by decide)
    · rewrite [line_one]
      exact finishOutside
    · rewrite [line_one]
      exact nonnegative
  rcases sourceAllowed with sourceOutside | sourceVertex
  · rcases finishAllowed with finishOutside | finishVertex
    · exact segment_meets_first_or_middleSide first second third source finish positive sourceOutside finishOutside
        timeUnit member
    · exact fromSource sourceOutside (vertexZero finish finishVertex)
  · rcases someOutside with sourceOutside | finishOutside
    · rcases finishAllowed with finishOutside | finishVertex
      · exact fromFinish (vertexZero source sourceVertex) finishOutside
      · exact fromSource sourceOutside (vertexZero finish finishVertex)
    · exact fromFinish (vertexZero source sourceVertex) finishOutside

/-- Symmetric queries about an original line point retain exact diagonal and side readings in the swept frame.

The diagonal readings are opposite. The other four readings retain the
original edge reading, scaled by twice each complementary line parameter
where appropriate. No unit bounds, orientation or numerical allowance
are assumed for this affine identity.
-/
theorem symmetric_difference_readings (first last queryFirst queryLast : Basic.Canonical)
    (parameter : Fraction.Rational)
    (centered : queryFirst + queryLast =
      line first (last - first) parameter + line first (last - first) parameter) :
    let a := first - queryFirst
    let b := last - queryFirst
    let c := last - queryLast
    let d := first - queryLast
    determinant a c 0 = (2 * parameter - 1) * determinant first last queryLast ∧
      determinant c a 0 = -((2 * parameter - 1) * determinant first last queryLast) ∧
      determinant c b 0 = (2 * (1 - parameter)) * determinant first last queryLast ∧
      determinant b a 0 = determinant first last queryLast ∧
      determinant a d 0 = (2 * parameter) * determinant first last queryLast ∧
      determinant d c 0 = determinant first last queryLast := by
  let center := line first (last - first) parameter
  have lastEq : queryLast = center + center - queryFirst := by
    calc
      _ = (queryFirst + queryLast) - queryFirst := by ring1
      _ = _ := congrArg (fun value => value - queryFirst) centered
  dsimp only
  rewrite [lastEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [-eq_self, -iff_self, center, determinant, line, Basic.sub_re, Basic.sub_im,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Basic.zero_re, Basic.zero_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

end Purelib.Geometry.Rational.Affine.Triangle
