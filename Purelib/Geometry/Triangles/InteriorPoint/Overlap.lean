module
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Bounds.Scale
import Purelib.Tactic.Ring

/-! Constructive strict points along a segment from a closed triangle member. -/

public section

namespace Purelib.Geometry.Triangles.InteriorPoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Move a closed original triangle member toward its original centroid.

The positive step is at most one. The computed positive barycentric weights
retain the original vertices, including when the member is on an edge or a
vertex or when the original triangle is degenerate.
-/
def towardCentroid {p a b c : Point Rational} (closed : LiesOnTriangle.Weights p a b c)
    (step : Rational) (positive : 0 < step) (upper : step ≤ 1) : InteriorPoint a b c := by
  let complement := 1 - step
  have nonnegative : 0 ≤ complement := Arithmetic.sub_nonneg_direct upper
  have partPositive : 0 < step * (1 / 3 : Rational) :=
    Arithmetic.mul_pos_direct positive (by decide)
  have weightPositive (weight : Rational) (h : 0 ≤ weight) :
      0 < complement * weight + step * (1 / 3 : Rational) :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.mul_nonneg_direct nonnegative h) partPositive
  refine ⟨⟨complement * closed.firstWeight + step * (1 / 3), weightPositive _ closed.firstNonnegative⟩,
    ⟨complement * closed.secondWeight + step * (1 / 3), weightPositive _ closed.secondNonnegative⟩,
    ⟨complement * closed.thirdWeight + step * (1 / 3), weightPositive _ closed.thirdNonnegative⟩, ?_,
    Affine.affineCombination complement p step
      (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c), ?_⟩
  · have thirds : (1 / 3 : Rational) + 1 / 3 + 1 / 3 = 1 := by decide
    calc
      _ = complement * (closed.firstWeight + closed.secondWeight + closed.thirdWeight) +
          step * ((1 / 3 : Rational) + 1 / 3 + 1 / 3) := by ring1
      _ = 1 := by rewrite [closed.normalized, thirds]; dsimp only [complement]; ring1
  · apply Eq.trans (congrArg (fun q => Affine.affineCombination complement q step
      (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c)) closed.readback.symm)
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- The computed point uses the supplied point and the original centroid exactly. -/
theorem towardCentroid_point {p a b c : Point Rational} (closed : LiesOnTriangle.Weights p a b c)
    (step : Rational) (positive : 0 < step) (upper : step ≤ 1) :
    (towardCentroid closed step positive upper).point =
      Affine.affineCombination (1 - step) p step
        (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c) := by rfl

open Purelib.Data.Rat
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

/-- The two determinant quotients of an arbitrary point in the original triangle's affine basis. -/
def affineCoordinates (point a b c : Point Rational) : Point Rational :=
  LiesOnTriangle.cornerCoordinates (displacement c a) (displacement c b)
    (displacement c point) (positionDeterminant (displacement c a) (displacement c b))

/-- The coordinates use the original corner rays, point displacement and signed determinant. -/
theorem affineCoordinates_factory (point a b c : Point Rational) :
    affineCoordinates point a b c =
      LiesOnTriangle.cornerCoordinates (displacement c a) (displacement c b)
        (displacement c point) (positionDeterminant (displacement c a) (displacement c b)) := (rfl)

/-- Nonzero signed area reconstructs an arbitrary point from its two computed coordinates.

The same signed determinant is used in both quotients, so either orientation
is admitted. The third coordinate is the remaining normalized mass.
-/
theorem affineCoordinates_readback (point a b c : Point Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0) :
    Affine.affineCombinationThree (affineCoordinates point a b c).x a
      (affineCoordinates point a b c).y b
      (1 - (affineCoordinates point a b c).x - (affineCoordinates point a b c).y) c = point := by
  let first := displacement c a
  let last := displacement c b
  let direction := displacement c point
  let area := positionDeterminant first last
  have coordinates : affineCoordinates point a b c =
      ⟨positionDeterminant direction last / area, positionDeterminant first direction / area⟩ := by
    exact LiesOnTriangle.cornerCoordinates_factory first last direction area
  have scalar (coefficients : Point Rational) :
      (affineCoordinates point a b c).x * (coefficients.x * first.x + coefficients.y * first.y) +
      (affineCoordinates point a b c).y * (coefficients.x * last.x + coefficients.y * last.y) =
        coefficients.x * direction.x + coefficients.y * direction.y := by
    have basis := Point.Determinant.linear_basis first last coefficients direction
    change area * (coefficients.x * direction.x + coefficients.y * direction.y) = _ at basis
    rewrite [coordinates]
    change (positionDeterminant direction last / area) * _ +
      (positionDeterminant first direction / area) * _ = _
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = area⁻¹ * ((coefficients.x * first.x + coefficients.y * first.y) *
          positionDeterminant direction last +
          (coefficients.x * last.x + coefficients.y * last.y) * positionDeterminant first direction) := by ring1
      _ = area⁻¹ * (area * (coefficients.x * direction.x + coefficients.y * direction.y)) :=
        congrArg (fun value : Rational => area⁻¹ * value) basis.symm
      _ = (area⁻¹ * area) * (coefficients.x * direction.x + coefficients.y * direction.y) := by ring1
      _ = _ := by rewrite [Fraction.Field.inv_mul_cancel area nonzero]; ring1
  have x := scalar ⟨1, 0⟩
  have y := scalar ⟨0, 1⟩
  apply Point.ext
  · dsimp only [Affine.affineCombinationThree, first, last, direction, displacement] at x ⊢
    calc
      _ = c.x + ((affineCoordinates point a b c).x * (a.x - c.x) +
        (affineCoordinates point a b c).y * (b.x - c.x)) := by ring1
      _ = c.x + ((affineCoordinates point a b c).x * (1 * (a.x - c.x) + 0 * (a.y - c.y)) +
        (affineCoordinates point a b c).y * (1 * (b.x - c.x) + 0 * (b.y - c.y))) := by ring1
      _ = c.x + (1 * (point.x - c.x) + 0 * (point.y - c.y)) := congrArg (fun z => c.x + z) x
      _ = c.x + (point.x - c.x) := by ring1
      _ = point.x := by ring1
  · dsimp only [Affine.affineCombinationThree, first, last, direction, displacement] at y ⊢
    calc
      _ = c.y + ((affineCoordinates point a b c).x * (a.y - c.y) +
        (affineCoordinates point a b c).y * (b.y - c.y)) := by ring1
      _ = c.y + ((affineCoordinates point a b c).x * (0 * (a.x - c.x) + 1 * (a.y - c.y)) +
        (affineCoordinates point a b c).y * (0 * (b.x - c.x) + 1 * (b.y - c.y))) := by ring1
      _ = c.y + (0 * (point.x - c.x) + 1 * (point.y - c.y)) := congrArg (fun z => c.y + z) y
      _ = c.y + (point.y - c.y) := by ring1
      _ = point.y := by ring1

/-- A positive rational step bound for one positive weight and an arbitrary target weight. -/
private def weightBudget (weight target : Rational) : Rational :=
  Bounds.AccuracyRadius.accuracyRadius (weight / (weight + Fraction.abs target + 1))

/-- The weight budget is strictly positive for a positive initial weight. -/
private theorem weightBudget_positive {weight target : Rational} (positive : 0 < weight) :
    0 < weightBudget weight target := by
  have divisor : 0 < weight + Fraction.abs target + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct positive (Arithmetic.abs_nonneg_direct target)) (by decide)
  exact Bounds.AccuracyRadius.accuracyRadius_pos (Field.div_pos_direct positive divisor)

/-- A step below the weight budget preserves the positive affine weight. -/
private theorem weightBudget_preserves {weight target step : Rational} (positive : 0 < weight)
    (stepNonnegative : 0 ≤ step) (bounded : step ≤ weightBudget weight target) :
    0 < (1 - step) * weight + step * target := by
  let coefficient := weight + Fraction.abs target
  have coefficientNonnegative : 0 ≤ coefficient :=
    Arithmetic.add_le_add_direct positive.le (Arithmetic.abs_nonneg_direct target)
  have divisorPositive : 0 < coefficient + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct coefficientNonnegative (by decide)
  let threshold := weight / (coefficient + 1)
  have thresholdPositive : 0 < threshold := Field.div_pos_direct positive divisorPositive
  have quarterLess : threshold / 4 < threshold := by
    apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 4)).mpr
    have extra := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 3) thresholdPositive
    exact (show threshold = 0 + threshold by ring1).trans_lt
      ((Arithmetic.add_lt_add_right_direct extra threshold).trans_eq (by ring1))
  have small : step < weight / (coefficient + 1) := by
    apply bounded.trans_lt
    exact (Basic.min_le_right (1 : Rational) (threshold / 4)).trans_lt quarterLess
  have bound := Bounds.Scale.coefficient_mul_lt_of_radius_lt_div_add_one
    coefficientNonnegative stepNonnegative small
  have negTarget : -Fraction.abs target ≤ target := by
    have h : -target ≤ Fraction.abs target := Basic.le_max_right _ _
    have neg := Arithmetic.neg_le_neg_direct h
    exact neg.trans_eq (by ring1)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct negTarget stepNonnegative
  have remaining : 0 < weight - coefficient * step := Arithmetic.sub_pos_direct bound
  have order : weight - coefficient * step ≤ (1 - step) * weight + step * target := by
    apply (show weight - coefficient * step = weight - step * weight + step * (-Fraction.abs target) by
      dsimp only [coefficient]; ring1).trans_le
    exact (show weight - step * weight + step * (-Fraction.abs target) =
      step * (-Fraction.abs target) + (weight - step * weight) by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct scaled (weight - step * weight)).trans_eq (by ring1))
  exact remaining.trans_le order

set_option genInjectivity false in
/-- Two strict witnesses at one point, indexed by the supplied original triangles and witnesses. -/
structure SharedPoint (p a b c d e f : Point Rational)
    (closed : LiesOnTriangle.Weights p a b c) (inside : InteriorPoint d e f) where
  /-- The positive step toward the first original centroid. -/
  step : Rational
  /-- The step is strictly positive. -/
  stepPositive : 0 < step
  /-- The step stays on the original segment. -/
  stepUpper : step ≤ 1
  /-- The first original triangle's strict witness. -/
  first : InteriorPoint a b c
  /-- The first witness reads the specified centroid interpolation. -/
  firstReading : first.point = (towardCentroid closed step stepPositive stepUpper).point
  /-- The second original triangle's strict witness. -/
  second : InteriorPoint d e f
  /-- The second witness uses the original first weight and the centroid's first coordinate. -/
  secondFirstWeight : second.firstWeight = (1 - step) * inside.firstWeight + step *
    (affineCoordinates (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c) d e f).x
  /-- The second witness uses the original second weight and the centroid's second coordinate. -/
  secondSecondWeight : second.secondWeight = (1 - step) * inside.secondWeight + step *
    (affineCoordinates (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c) d e f).y
  /-- The second witness uses the original third weight and the remaining centroid coordinate. -/
  secondThirdWeight : second.thirdWeight = (1 - step) * inside.thirdWeight + step *
    (1 - (affineCoordinates (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c) d e f).x -
      (affineCoordinates (Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c) d e f).y)
  /-- Both strict witnesses retain the same rational point. -/
  pointsEqual : first.point = second.point

/-- Construct a shared strict point from actual closed and strict original witnesses.

The second triangle's nonzero signed determinant reconstructs the first
triangle's centroid in its original affine basis. One positive rational step
is bounded against all three original second-triangle weights, retaining the
same interpolated point in both triangles and admitting either orientation.
-/
def sharedPoint {p a b c d e f : Point Rational} (closed : LiesOnTriangle.Weights p a b c)
    (inside : InteriorPoint d e f) (same : inside.point = p)
    (nonzero : positionDeterminant (displacement f d) (displacement f e) ≠ 0) :
    SharedPoint p a b c d e f closed inside := by
  let centroid := Affine.affineCombinationThree (1 / 3) a (1 / 3) b (1 / 3) c
  let coordinates := affineCoordinates centroid d e f
  let third := 1 - coordinates.x - coordinates.y
  let step := min 1 (min (weightBudget inside.firstWeight coordinates.x)
    (min (weightBudget inside.secondWeight coordinates.y) (weightBudget inside.thirdWeight third)))
  have positive : 0 < step := Basic.lt_min (by decide) (Basic.lt_min
    (weightBudget_positive inside.firstPositive) (Basic.lt_min
      (weightBudget_positive inside.secondPositive) (weightBudget_positive inside.thirdPositive)))
  have upper : step ≤ 1 := Basic.min_le_left _ _
  have firstBound : step ≤ weightBudget inside.firstWeight coordinates.x :=
    (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have secondBound : step ≤ weightBudget inside.secondWeight coordinates.y :=
    (Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
  have thirdBound : step ≤ weightBudget inside.thirdWeight third :=
    (Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))
  let first := towardCentroid closed step positive upper
  let second : InteriorPoint d e f := ⟨
    ⟨(1 - step) * inside.firstWeight + step * coordinates.x,
      weightBudget_preserves inside.firstPositive positive.le firstBound⟩,
    ⟨(1 - step) * inside.secondWeight + step * coordinates.y,
      weightBudget_preserves inside.secondPositive positive.le secondBound⟩,
    ⟨(1 - step) * inside.thirdWeight + step * third,
      weightBudget_preserves inside.thirdPositive positive.le thirdBound⟩,
    by
      calc
        _ = (1 - step) * (inside.firstWeight + inside.secondWeight + inside.thirdWeight) +
            step * (coordinates.x + coordinates.y + third) := by ring1
        _ = 1 := by rewrite [inside.normalized]; dsimp only [third]; ring1,
    Affine.affineCombination (1 - step) inside.point step centroid,
    by
      have reading := affineCoordinates_readback centroid d e f nonzero
      change Affine.affineCombinationThree coordinates.x d coordinates.y e third f = centroid at reading
      apply Eq.trans (congrArg (fun x => Affine.affineCombination (1 - step) x step centroid) inside.point_eq)
      apply Eq.trans (congrArg (fun x => Affine.affineCombination (1 - step)
        (Affine.affineCombinationThree inside.firstWeight d inside.secondWeight e inside.thirdWeight f) step x)
          reading.symm)
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1⟩
  refine ⟨step, positive, upper, first, rfl, second, rfl, rfl, rfl, ?_⟩
  change (towardCentroid closed step positive upper).point =
    Affine.affineCombination (1 - step) inside.point step centroid
  exact (towardCentroid_point closed step positive upper).trans
    (congrArg (fun x => Affine.affineCombination (1 - step) x step centroid) same.symm)

end Purelib.Geometry.Triangles.InteriorPoint
