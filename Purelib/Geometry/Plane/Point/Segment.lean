module

public import Purelib.Geometry.Triangles.InteriorPoint

public import Purelib.Geometry.Triangles.Containment

public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained rational segment interpolation

The rational interpolation parameter is strictly between zero and one. Its
cached affine point retains both original endpoints and the exact positive
displacement factors from each endpoint.
-/

public section

namespace Purelib.Geometry.Plane.Point

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open _root_.Purelib.Geometry.Plane.Point.Vector (displacement)
open Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

set_option genInjectivity false in
/-- An original segment's cached rational interpolation with fraction strictly between zero and one.

The endpoints remain indices. Geometric distinctness requires distinct
endpoints; the interpolation data also permits a degenerate segment. -/
structure SegmentPoint (first second : Point Rational) where
  /-- The rational interpolation fraction from the first endpoint. -/
  fraction : Rational
  /-- The fraction is strictly positive. -/
  positive : 0 < fraction
  /-- The fraction is strictly less than one. -/
  belowOne : fraction < 1
  /-- The cached interpolated point. -/
  point : Point Rational
  /-- The cache is the affine interpolation of the original endpoints. -/
  point_eq : point = Affine.affineCombination (1 - fraction) first fraction second

constructive_injectivity SegmentPoint

namespace SegmentPoint

variable {a b c : Point Rational}

/-- Compute an original segment's rational interpolation once from a certified interior fraction. -/
@[expose] def ofFraction (a b : Point Rational) (fraction : Rational)
    (positive : 0 < fraction) (belowOne : fraction < 1) : SegmentPoint a b :=
  ⟨fraction, positive, belowOne, Affine.affineCombination (1 - fraction) a fraction b, rfl⟩

/-- The retained complementary interpolation coefficient is strictly positive. -/
theorem complement_positive (value : SegmentPoint a b) : 0 < 1 - value.fraction :=
  (Basic.lt_iff_zero_lt_sub value.fraction 1).mp value.belowOne

/-- The retained complementary interpolation coefficient is strictly below one. -/
theorem complement_below_one (value : SegmentPoint a b) : 1 - value.fraction < 1 := by
  apply (Basic.lt_iff_zero_lt_sub (1 - value.fraction) 1).mpr
  have same : (1 : Rational) - (1 - value.fraction) = value.fraction := by ring1
  rewrite [same]
  exact value.positive

/-- Reverse the original endpoint order while adopting the same exact retained interpolation point.

The complementary fraction is retained once. The cached point is consumed
directly from the original segment request rather than interpolated again. -/
@[expose] def reverse (value : SegmentPoint a b) : SegmentPoint b a :=
  { fraction := 1 - value.fraction
    positive := value.complement_positive
    belowOne := value.complement_below_one
    point := value.point
    point_eq := value.point_eq.trans (by
      apply Point.ext <;> unfold Affine.affineCombination <;> ring1) }

/-- Endpoint reversal adopts the same original cached point literally. -/
theorem reverse_point (value : SegmentPoint a b) : value.reverse.point = value.point := rfl

/-- Endpoint reversal retains the original complementary interpolation fraction. -/
theorem reverse_fraction (value : SegmentPoint a b) : value.reverse.fraction = 1 - value.fraction := rfl

/-- The actual displacement from the first endpoint has the retained positive interpolation factor. -/
theorem first_displacement (value : SegmentPoint a b) :
    displacement a value.point = ⟨value.fraction * (displacement a b).x,
      value.fraction * (displacement a b).y⟩ := by
  rewrite [value.point_eq]
  apply Point.ext <;> unfold displacement Affine.affineCombination <;> ring1

/-- The actual displacement from the second endpoint has the retained positive complementary factor. -/
theorem second_displacement (value : SegmentPoint a b) :
    displacement b value.point = ⟨(1 - value.fraction) * (displacement b a).x,
      (1 - value.fraction) * (displacement b a).y⟩ := by
  rewrite [value.point_eq]
  apply Point.ext <;> unfold displacement Affine.affineCombination <;> ring1

/-- The child triangle on the first segment portion has the original area's positive interpolation factor. -/
theorem first_area (value : SegmentPoint a b) (c : Point Rational) :
    positionDeterminant (displacement a value.point) (displacement a c) =
      value.fraction * positionDeterminant (displacement a b) (displacement a c) := by
  rewrite [value.first_displacement]
  unfold positionDeterminant
  ring1

/-- The child triangle on the second segment portion has the original area's complementary factor. -/
theorem second_area (value : SegmentPoint a b) (c : Point Rational) :
    positionDeterminant (displacement value.point b) (displacement value.point c) =
      (1 - value.fraction) * positionDeterminant (displacement a b) (displacement a c) := by
  rewrite [value.point_eq]
  unfold displacement Affine.affineCombination positionDeterminant
  ring1

/-- Both retained child triangles have positive area when the original triangle is positive. -/
theorem oriented (value : SegmentPoint a b) (c : Point Rational)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) :
    0 < positionDeterminant (displacement a value.point) (displacement a c) ∧
      0 < positionDeterminant (displacement value.point b) (displacement value.point c) := by
  constructor
  · rewrite [value.first_area]
    exact Arithmetic.mul_pos_direct value.positive orientation
  · rewrite [value.second_area]
    exact Arithmetic.mul_pos_direct value.complement_positive orientation

open Purelib.Data.Rat
open Purelib.Geometry.Triangles (LiesOnTriangle)

/-- Membership in one of the two original edge children retains its original ordered vertices.

Child zero is the first endpoint, cached edge point and opposite vertex;
child one is the cached edge point, second endpoint and opposite vertex.
This proposition alias constructs no child chart or metric cache.
-/
abbrev ChildContains (value : SegmentPoint a b) (opposite point : Point Rational) (half : Fin 2) : Prop :=
  if half.val = 0 then LiesOnTriangle point a value.point opposite
  else LiesOnTriangle point value.point b opposite

/-- Select an original edge child from retained parent barycentric coordinates.

The two ratios use the original positive edge fraction and complement.
Both are computed once. Their equality selects child zero, including the
entire shared cut from the edge point to the opposite vertex.
-/
def childIndex (value : SegmentPoint a b) (first second : Rational) : Fin 2 :=
  let firstRatio := first / (1 - value.fraction)
  let secondRatio := second / value.fraction
  if secondRatio ≤ firstRatio then 0 else 1

/-- The exact child-index factory retains both original denominators and its ordered comparison. -/
theorem childIndex_factory (value : SegmentPoint a b) (first second : Rational) :
    value.childIndex first second =
      let firstRatio := first / (1 - value.fraction)
      let secondRatio := second / value.fraction
      if secondRatio ≤ firstRatio then 0 else 1 := by rfl

/-- A minimum second ratio gives nonnegative coordinates in the original first child. -/
private theorem first_child_contains (value : SegmentPoint a b) (opposite point : Point Rational)
    (first second third : Rational) (secondNonnegative : 0 ≤ second) (thirdNonnegative : 0 ≤ third)
    (normalized : first + second + third = 1)
    (original : Affine.affineCombinationThree first a second b third opposite = point)
    (bound : second / value.fraction ≤ first / (1 - value.fraction)) :
    LiesOnTriangle point a value.point opposite := by
  let scale := second / value.fraction
  have product : scale * (1 - value.fraction) ≤ first :=
    (Field.le_div_iff_pos value.complement_positive).mp bound
  have cancellation : scale * value.fraction = second :=
    Fraction.Field.div_mul_cancel_of_ne second value.fraction value.positive.ne'
  refine LiesOnTriangle.ofWeights point a value.point opposite
    (first - scale * (1 - value.fraction)) scale third
    (Arithmetic.sub_nonneg_direct product)
    (Field.div_nonneg_direct secondNonnegative value.positive.le) thirdNonnegative ?_ ?_
  · calc
      _ = first + scale * value.fraction + third := by ring1
      _ = 1 := by rewrite [cancellation]; exact normalized
  · rewrite [value.point_eq]
    apply Eq.trans _ original
    apply Point.ext
    · change (first - scale * (1 - value.fraction)) * a.x +
        scale * ((1 - value.fraction) * a.x + value.fraction * b.x) + third * opposite.x = _
      calc
        _ = first * a.x + (scale * value.fraction) * b.x + third * opposite.x := by ring1
        _ = _ := by rewrite [cancellation]; rfl
    · change (first - scale * (1 - value.fraction)) * a.y +
        scale * ((1 - value.fraction) * a.y + value.fraction * b.y) + third * opposite.y = _
      calc
        _ = first * a.y + (scale * value.fraction) * b.y + third * opposite.y := by ring1
        _ = _ := by rewrite [cancellation]; rfl

/-- A minimum first ratio gives nonnegative coordinates in the original second child. -/
private theorem second_child_contains (value : SegmentPoint a b) (opposite point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (thirdNonnegative : 0 ≤ third)
    (normalized : first + second + third = 1)
    (original : Affine.affineCombinationThree first a second b third opposite = point)
    (bound : first / (1 - value.fraction) ≤ second / value.fraction) :
    LiesOnTriangle point value.point b opposite := by
  let scale := first / (1 - value.fraction)
  have product : scale * value.fraction ≤ second := (Field.le_div_iff_pos value.positive).mp bound
  have cancellation : scale * (1 - value.fraction) = first :=
    Fraction.Field.div_mul_cancel_of_ne first (1 - value.fraction) value.complement_positive.ne'
  refine LiesOnTriangle.ofWeights point value.point b opposite scale (second - scale * value.fraction) third
    (Field.div_nonneg_direct firstNonnegative value.complement_positive.le)
    (Arithmetic.sub_nonneg_direct product) thirdNonnegative ?_ ?_
  · calc
      _ = scale * (1 - value.fraction) + second + third := by ring1
      _ = 1 := by rewrite [cancellation]; exact normalized
  · rewrite [value.point_eq]
    apply Eq.trans _ original
    apply Point.ext
    · change scale * ((1 - value.fraction) * a.x + value.fraction * b.x) +
        (second - scale * value.fraction) * b.x + third * opposite.x = _
      calc
        _ = (scale * (1 - value.fraction)) * a.x + second * b.x + third * opposite.x := by ring1
        _ = _ := by rewrite [cancellation]; rfl
    · change scale * ((1 - value.fraction) * a.y + value.fraction * b.y) +
        (second - scale * value.fraction) * b.y + third * opposite.y = _
      calc
        _ = (scale * (1 - value.fraction)) * a.y + second * b.y + third * opposite.y := by ring1
        _ = _ := by rewrite [cancellation]; rfl

/-- The selected actual edge child contains the point with its original parent coordinates.

The minimum ratio derives genuine child coordinates and their point
readback. Zero coordinates, original vertices and ties are retained;
only the original strict interpolation bounds are required.
-/
theorem childIndex_contains (value : SegmentPoint a b) (opposite point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Affine.affineCombinationThree first a second b third opposite = point) :
    value.ChildContains opposite point (value.childIndex first second) := by
  rewrite [childIndex_factory]
  by_cases bound : second / value.fraction ≤ first / (1 - value.fraction)
  · rewrite [ite_eq_left bound]
    exact first_child_contains value opposite point first second third secondNonnegative thirdNonnegative
      normalized original bound
  · rewrite [ite_eq_right bound]
    exact second_child_contains value opposite point first second third firstNonnegative thirdNonnegative
      normalized original ((Basic.le_total _ _).resolve_left bound)

/-- Retain the computed original half index with its exact child containment proof. -/
def locate (value : SegmentPoint a b) (opposite point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Affine.affineCombinationThree first a second b third opposite = point) :
    { half : Fin 2 // value.ChildContains opposite point half } :=
  ⟨value.childIndex first second,
    value.childIndex_contains opposite point first second third firstNonnegative secondNonnegative
      thirdNonnegative normalized original⟩

/-- The complete retained half view uses the original numerical selector and its same coefficient certificate. -/
theorem locate_factory (value : SegmentPoint a b) (opposite point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Affine.affineCombinationThree first a second b third opposite = point) :
    value.locate opposite point first second third firstNonnegative secondNonnegative thirdNonnegative
      normalized original =
      ⟨value.childIndex first second,
        value.childIndex_contains opposite point first second third firstNonnegative secondNonnegative
          thirdNonnegative normalized original⟩ := by rfl

/-- The retained containment view keeps the exact computed original half index. -/
theorem locate_index (value : SegmentPoint a b) (opposite point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Affine.affineCombinationThree first a second b third opposite = point) :
    (value.locate opposite point first second third firstNonnegative secondNonnegative thirdNonnegative
      normalized original).val = value.childIndex first second := by rfl

/-- Original closed parent-triangle membership constructively gives one of the original edge children. -/
theorem covers (value : SegmentPoint a b) (opposite point : Point Rational)
    (inside : LiesOnTriangle point a b opposite) : ∃ half, value.ChildContains opposite point half := by
  obtain ⟨first, second, third, firstNonnegative, secondNonnegative, thirdNonnegative, normalized, original⟩ := inside
  exact ⟨value.childIndex first second,
    value.childIndex_contains opposite point first second third firstNonnegative secondNonnegative
      thirdNonnegative normalized original⟩

/-- Equality of the two original ratios selects child zero, including the complete shared cut. -/
theorem childIndex_tie (value : SegmentPoint a b) (first second : Rational)
    (same : second / value.fraction = first / (1 - value.fraction)) :
    value.childIndex first second = 0 := by
  rewrite [childIndex_factory, ite_eq_left (same ▸ Basic.le_refl _)]
  rfl

/-- The original interpolated edge point selects the first child at its exact tie coordinates. -/
theorem childIndex_center (value : SegmentPoint a b) : value.childIndex (1 - value.fraction) value.fraction = 0 := by
  apply value.childIndex_tie
  have first : (1 - value.fraction) / (1 - value.fraction) = 1 :=
    Fraction.Field.mul_inv_cancel _ value.complement_positive.ne'
  have second : value.fraction / value.fraction = 1 := Fraction.Field.mul_inv_cancel _ value.positive.ne'
  exact second.trans first.symm

/-- The original first-side boundary, including its two endpoint coordinates, selects child zero. -/
theorem childIndex_first_edge (value : SegmentPoint a b) (first : Rational) (nonnegative : 0 ≤ first) :
    value.childIndex first 0 = 0 := by
  rewrite [childIndex_factory, Fraction.Field.zero_div_direct,
    ite_eq_left (Field.div_nonneg_direct nonnegative value.complement_positive.le)]
  rfl

/-- The nonopposite portion of the original second-side boundary selects child one. -/
theorem childIndex_second_edge (value : SegmentPoint a b) (second : Rational) (positive : 0 < second) :
    value.childIndex 0 second = 1 := by
  rewrite [childIndex_factory, Fraction.Field.zero_div_direct,
    ite_eq_right (Field.div_pos_direct positive value.positive).2]
  rfl

/-- All three original vertex coordinates keep the deterministic original half assignment. -/
theorem childIndex_vertices (value : SegmentPoint a b) :
    value.childIndex 1 0 = 0 ∧ value.childIndex 0 1 = 1 ∧ value.childIndex 0 0 = 0 :=
  ⟨value.childIndex_first_edge _ (by decide), value.childIndex_second_edge _ (by decide),
    value.childIndex_first_edge _ (by decide)⟩

/-- Endpoint reversal retains the actual complementary parameter in both selector denominators.

The reversed endpoint coordinates are supplied in reversed order. A tie
still belongs to that orientation's first child; no complement-index
identity is asserted on the shared cut.
-/
theorem childIndex_reverse (value : SegmentPoint a b) (first second : Rational) :
    value.reverse.childIndex second first =
      if first / (1 - value.fraction) ≤ second / value.fraction then 0 else 1 := by
  rewrite [childIndex_factory, reverse_fraction]
  have complementary : (1 : Rational) - (1 - value.fraction) = value.fraction := by ring1
  rewrite [complementary]
  rfl

/-- The two actual edge ratios compare exactly at the retained original interpolation parameter. -/
private theorem edge_ratio_le_iff (value : SegmentPoint a b) (time : Rational) :
    time / value.fraction ≤ (1 - time) / (1 - value.fraction) ↔ time ≤ value.fraction := by
  constructor
  · intro bound
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((Field.le_div_iff_pos value.complement_positive).mp bound) value.positive.le
    have left : (time / value.fraction * (1 - value.fraction)) * value.fraction =
        time * (1 - value.fraction) := by
      calc
        _ = (time / value.fraction * value.fraction) * (1 - value.fraction) := by ring1
        _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne time value.fraction value.positive.ne']; rfl
    rewrite [left] at scaled
    have translated := Arithmetic.add_le_add_direct scaled (Basic.le_refl (time * value.fraction))
    have initial : time * (1 - value.fraction) + time * value.fraction = time := by ring1
    have terminal : (1 - time) * value.fraction + time * value.fraction = value.fraction := by ring1
    rewrite [initial, terminal] at translated
    exact translated
  · intro bound
    apply Field.div_le_div_of_cross value.positive value.complement_positive
    have translated := Arithmetic.add_le_add_direct bound (Basic.le_refl (-(time * value.fraction)))
    have initial : time + -(time * value.fraction) = time * (1 - value.fraction) := by ring1
    have terminal : value.fraction + -(time * value.fraction) = (1 - time) * value.fraction := by ring1
    rewrite [initial, terminal] at translated
    exact translated

/-- Original edge barycentric coordinates select at the actual retained interpolation threshold.

The equality case belongs to child zero. The numerical identity is valid
for every rational parameter; triangle admission separately retains its
actual interval and nonnegative coefficient evidence.
-/
theorem childIndex_edge (value : SegmentPoint a b) (time : Rational) :
    value.childIndex (1 - time) time = if time ≤ value.fraction then 0 else 1 := by
  rewrite [childIndex_factory]
  by_cases bound : time ≤ value.fraction
  · rewrite [ite_eq_left bound, ite_eq_left ((edge_ratio_le_iff value time).mpr bound)]
    rfl
  · have opposite : ¬ time / value.fraction ≤ (1 - time) / (1 - value.fraction) :=
      fun ratio => bound ((edge_ratio_le_iff value time).mp ratio)
    rewrite [ite_eq_right bound, ite_eq_right opposite]
    rfl

open Purelib.Geometry.Triangles (InteriorPoint)

/-- Strict edge-child membership uses the original positive-coordinate type at its actual child vertices. -/
abbrev ChildInterior (value : SegmentPoint a b) (opposite : Point Rational) (half : Fin 2) : Type :=
  InteriorPoint (if half.val = 0 then a else value.point)
    (if half.val = 0 then value.point else b) opposite

/-- Positive first-child substitution adopts the same child point in the original parent triangle. -/
def substituteFirst (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint a value.point opposite) : InteriorPoint a b opposite where
  firstWeight := child.firstWeight + child.secondWeight * (1 - value.fraction)
  secondWeight := child.secondWeight * value.fraction
  thirdWeight := child.thirdWeight
  firstPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct child.firstPositive
    (Arithmetic.mul_pos_direct child.secondPositive value.complement_positive).le
  secondPositive := Arithmetic.mul_pos_direct child.secondPositive value.positive
  thirdPositive := child.thirdPositive
  normalized := by
    calc
      _ = child.firstWeight + child.secondWeight + child.thirdWeight := by ring1
      _ = 1 := child.normalized
  point := child.point
  point_eq := child.point_eq.trans
    ((congrArg (fun point => Affine.affineCombinationThree
      child.firstWeight a child.secondWeight point child.thirdWeight opposite) value.point_eq).trans (by
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1))

/-- The first-child parent witness keeps the exact composed coefficients and original point cache. -/
theorem substituteFirst_fields (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint a value.point opposite) :
    (value.substituteFirst opposite child).firstWeight =
      child.firstWeight + child.secondWeight * (1 - value.fraction) ∧
    (value.substituteFirst opposite child).secondWeight = child.secondWeight * value.fraction ∧
    (value.substituteFirst opposite child).thirdWeight = child.thirdWeight ∧
    (value.substituteFirst opposite child).point = child.point := ⟨rfl, rfl, rfl, rfl⟩

/-- The complete positive first-child substitution has the same actual fields and supplied valid proof data. -/
theorem substituteFirst_factory (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint a value.point opposite)
    (firstPositive : 0 < child.firstWeight + child.secondWeight * (1 - value.fraction))
    (secondPositive : 0 < child.secondWeight * value.fraction)
    (normalized : (child.firstWeight + child.secondWeight * (1 - value.fraction)) +
      child.secondWeight * value.fraction + child.thirdWeight = 1)
    (pointOriginal : child.point = Affine.affineCombinationThree
      (child.firstWeight + child.secondWeight * (1 - value.fraction)) a
      (child.secondWeight * value.fraction) b child.thirdWeight opposite) :
    value.substituteFirst opposite child =
      ⟨child.firstWeight + child.secondWeight * (1 - value.fraction),
        child.secondWeight * value.fraction, child.thirdWeight, firstPositive, secondPositive,
        child.thirdPositive, normalized, child.point, pointOriginal⟩ := by rfl

/-- Positive second-child substitution adopts the same child point in the original parent triangle. -/
def substituteSecond (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint value.point b opposite) : InteriorPoint a b opposite where
  firstWeight := child.firstWeight * (1 - value.fraction)
  secondWeight := child.firstWeight * value.fraction + child.secondWeight
  thirdWeight := child.thirdWeight
  firstPositive := Arithmetic.mul_pos_direct child.firstPositive value.complement_positive
  secondPositive := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_pos_direct child.firstPositive value.positive).le child.secondPositive
  thirdPositive := child.thirdPositive
  normalized := by
    calc
      _ = child.firstWeight + child.secondWeight + child.thirdWeight := by ring1
      _ = 1 := child.normalized
  point := child.point
  point_eq := child.point_eq.trans
    ((congrArg (fun point => Affine.affineCombinationThree
      child.firstWeight point child.secondWeight b child.thirdWeight opposite) value.point_eq).trans (by
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1))

/-- The second-child parent witness retains its exact composed coefficients and original point. -/
theorem substituteSecond_fields (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint value.point b opposite) :
    (value.substituteSecond opposite child).firstWeight = child.firstWeight * (1 - value.fraction) ∧
    (value.substituteSecond opposite child).secondWeight =
      child.firstWeight * value.fraction + child.secondWeight ∧
    (value.substituteSecond opposite child).thirdWeight = child.thirdWeight ∧
    (value.substituteSecond opposite child).point = child.point := ⟨rfl, rfl, rfl, rfl⟩

/-- The complete positive second-child substitution retains the actual fields and supplied valid proof data. -/
theorem substituteSecond_factory (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint value.point b opposite)
    (firstPositive : 0 < child.firstWeight * (1 - value.fraction))
    (secondPositive : 0 < child.firstWeight * value.fraction + child.secondWeight)
    (normalized : child.firstWeight * (1 - value.fraction) +
      (child.firstWeight * value.fraction + child.secondWeight) + child.thirdWeight = 1)
    (pointOriginal : child.point = Affine.affineCombinationThree
      (child.firstWeight * (1 - value.fraction)) a
      (child.firstWeight * value.fraction + child.secondWeight) b child.thirdWeight opposite) :
    value.substituteSecond opposite child =
      ⟨child.firstWeight * (1 - value.fraction), child.firstWeight * value.fraction + child.secondWeight,
        child.thirdWeight, firstPositive, secondPositive, child.thirdPositive,
        normalized, child.point, pointOriginal⟩ := by rfl

/-- First-child positivity makes its second parent ratio strictly smaller than the first. -/
private theorem first_strict_ratio (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint a value.point opposite) :
    (value.substituteFirst opposite child).secondWeight / value.fraction <
      (value.substituteFirst opposite child).firstWeight / (1 - value.fraction) := by
  have fields := value.substituteFirst_fields opposite child
  rewrite [fields.1, fields.2.1]
  have cancellation : (child.secondWeight * value.fraction) / value.fraction = child.secondWeight := by
    change (child.secondWeight * value.fraction) * value.fraction⁻¹ = child.secondWeight
    calc
      _ = child.secondWeight * (value.fraction * value.fraction⁻¹) := by ring1
      _ = child.secondWeight := by
        rewrite [Fraction.Field.mul_inv_cancel value.fraction value.positive.ne']
        ring1
  rewrite [cancellation]
  apply (Field.lt_div_iff_pos value.complement_positive).mpr
  have bound := Arithmetic.add_lt_add_right_direct child.firstPositive
    (child.secondWeight * (1 - value.fraction))
  rewrite [Fraction.Field.zero_add] at bound
  exact bound

/-- Second-child positivity makes its first parent ratio strictly smaller than the second. -/
private theorem second_strict_ratio (value : SegmentPoint a b) (opposite : Point Rational)
    (child : InteriorPoint value.point b opposite) :
    (value.substituteSecond opposite child).firstWeight / (1 - value.fraction) <
      (value.substituteSecond opposite child).secondWeight / value.fraction := by
  have fields := value.substituteSecond_fields opposite child
  rewrite [fields.1, fields.2.1]
  have cancellation : (child.firstWeight * (1 - value.fraction)) / (1 - value.fraction) =
      child.firstWeight := by
    change (child.firstWeight * (1 - value.fraction)) * (1 - value.fraction)⁻¹ = child.firstWeight
    calc
      _ = child.firstWeight * ((1 - value.fraction) * (1 - value.fraction)⁻¹) := by ring1
      _ = child.firstWeight := by
        rewrite [Fraction.Field.mul_inv_cancel (1 - value.fraction) value.complement_positive.ne']
        ring1
  rewrite [cancellation]
  apply (Field.lt_div_iff_pos value.positive).mpr
  have bound := Arithmetic.add_lt_add_right_direct child.secondPositive (child.firstWeight * value.fraction)
  rewrite [Fraction.Field.zero_add] at bound
  have same : child.secondWeight + child.firstWeight * value.fraction =
      child.firstWeight * value.fraction + child.secondWeight := by ring1
  rewrite [same] at bound
  exact bound

/-- Every strict edge child has an original strict parent witness with the same cached point. -/
theorem strict_child_contains (value : SegmentPoint a b) (opposite : Point Rational) (half : Fin 2)
    (child : value.ChildInterior opposite half) :
    ∃ parent : InteriorPoint a b opposite, parent.point = child.point := by
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · exact ⟨value.substituteFirst opposite child, rfl⟩
  · exact ⟨value.substituteSecond opposite child, rfl⟩

/-- Actual normalized parent coordinates of a strict edge child select that same original half.

The genuine nonzero parent determinant identifies the numeric coordinates.
Strict child coefficients exclude the equal-ratio cut, independently of
closed coverage or any half-turn or angle sum.
-/
theorem strict_child_index (value : SegmentPoint a b) (opposite : Point Rational) (half : Fin 2)
    (child : value.ChildInterior opposite half) (first second third : Rational)
    (nonzero : positionDeterminant (displacement a b) (displacement a opposite) ≠ 0)
    (normalized : first + second + third = 1)
    (coordinatesOriginal : Affine.affineCombinationThree first a second b third opposite = child.point) :
    value.childIndex first second = half := by
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · let parent := value.substituteFirst opposite child
    have actual := parent.weights_eq first second third nonzero normalized coordinatesOriginal
    rewrite [actual.1, actual.2.1]
    have bound := value.first_strict_ratio opposite child
    rewrite [childIndex_factory, ite_eq_left bound.le]
    rfl
  · let parent := value.substituteSecond opposite child
    have actual := parent.weights_eq first second third nonzero normalized coordinatesOriginal
    rewrite [actual.1, actual.2.1]
    have bound := value.second_strict_ratio opposite child
    rewrite [childIndex_factory, ite_eq_right bound.2]
    rfl

/-- Equal strict edge-child points have the same original half in a nondegenerate parent. -/
theorem strict_children_unique (value : SegmentPoint a b) (opposite : Point Rational)
    (firstHalf lastHalf : Fin 2) (first : value.ChildInterior opposite firstHalf)
    (last : value.ChildInterior opposite lastHalf)
    (nonzero : positionDeterminant (displacement a b) (displacement a opposite) ≠ 0)
    (same : first.point = last.point) : firstHalf = lastHalf := by
  obtain ⟨parent, pointOriginal⟩ := value.strict_child_contains opposite firstHalf first
  have coordinatesOriginal := parent.point_eq.symm.trans pointOriginal
  have initial := value.strict_child_index opposite firstHalf first parent.firstWeight parent.secondWeight
    parent.thirdWeight nonzero parent.normalized coordinatesOriginal
  have terminal := value.strict_child_index opposite lastHalf last parent.firstWeight parent.secondWeight
    parent.thirdWeight nonzero parent.normalized (coordinatesOriginal.trans same)
  exact initial.symm.trans terminal

end SegmentPoint

end Purelib.Geometry.Plane.Point
