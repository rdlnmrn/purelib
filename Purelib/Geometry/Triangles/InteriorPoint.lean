module

public import Purelib.Geometry.Triangles.Containment

public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained rational interior points of triangles

Positive normalized barycentric coordinates retain their original vertices
and the computed interior point. Each new oriented triangle has the original
area scaled by its opposite positive barycentric coordinate.
-/

public section

namespace Purelib.Geometry.Triangles

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

set_option genInjectivity false in
/-- One retained strictly positive rational barycentric coordinate. -/
structure PositiveWeight where
  /-- The rational barycentric coordinate. -/
  value : Rational
  /-- The coordinate is strictly positive. -/
  positive : 0 < value

constructive_injectivity PositiveWeight

set_option genInjectivity false in
/-- An original triangle's rational point with retained positive barycentric coordinates.

The normalization and point equation bind the cached point to all three
original vertices. Strict positivity excludes the edges and vertices.
-/
structure InteriorPoint (a b c : Point Rational) where
  /-- Strictly positive coefficient of the original first vertex. -/
  firstEntry : PositiveWeight
  /-- Strictly positive coefficient of the original second vertex. -/
  secondEntry : PositiveWeight
  /-- Strictly positive coefficient of the original third vertex. -/
  thirdEntry : PositiveWeight
  /-- The original three coefficients are normalized. -/
  normalized : firstEntry.value + secondEntry.value + thirdEntry.value = 1
  /-- The retained rational interior point. -/
  point : Point Rational
  /-- The cache is the affine combination of those original weighted vertices. -/
  point_eq : point = Point.Affine.affineCombinationThree firstEntry.value a
    secondEntry.value b thirdEntry.value c

constructive_injectivity InteriorPoint

namespace InteriorPoint

variable {a b c : Point Rational}

/-- The coefficient of the original first vertex. -/
abbrev firstWeight (value : InteriorPoint a b c) : Rational := value.firstEntry.value

/-- The coefficient of the original second vertex. -/
abbrev secondWeight (value : InteriorPoint a b c) : Rational := value.secondEntry.value

/-- The coefficient of the original third vertex. -/
abbrev thirdWeight (value : InteriorPoint a b c) : Rational := value.thirdEntry.value

/-- The first coefficient is strictly positive. -/
theorem firstPositive (value : InteriorPoint a b c) : 0 < value.firstWeight := value.firstEntry.positive

/-- The second coefficient is strictly positive. -/
theorem secondPositive (value : InteriorPoint a b c) : 0 < value.secondWeight := value.secondEntry.positive

/-- The third coefficient is strictly positive. -/
theorem thirdPositive (value : InteriorPoint a b c) : 0 < value.thirdWeight := value.thirdEntry.positive

/-- Construct an interior point by computing the supplied normalized affine combination once. -/
@[expose] def ofWeights (a b c : Point Rational) (first second third : Rational)
    (firstPositive : 0 < first) (secondPositive : 0 < second) (thirdPositive : 0 < third)
    (normalized : first + second + third = 1) : InteriorPoint a b c :=
  ⟨⟨first, firstPositive⟩, ⟨second, secondPositive⟩, ⟨third, thirdPositive⟩, normalized,
    Point.Affine.affineCombinationThree first a second b third c, rfl⟩

/-- Cyclically rotating the original vertices retains the same point and coefficients. -/
@[expose] def rotate (value : InteriorPoint a b c) : InteriorPoint b c a where
  firstEntry := value.secondEntry
  secondEntry := value.thirdEntry
  thirdEntry := value.firstEntry
  normalized := by
    calc
      _ = value.firstWeight + value.secondWeight + value.thirdWeight := by ring1
      _ = 1 := value.normalized
  point := value.point
  point_eq := value.point_eq.trans (by
    apply Point.ext <;> unfold Point.Affine.affineCombinationThree <;> ring1)

/-- The new triangle on the first old edge has the opposite retained barycentric area factor. -/
theorem first_area (value : InteriorPoint a b c) :
    positionDeterminant (displacement a b) (displacement a value.point) =
      value.thirdWeight * positionDeterminant (displacement a b) (displacement a c) := by
  have firstWeight : value.firstEntry.value = 1 - value.secondEntry.value - value.thirdEntry.value := by
    calc
      _ = (value.firstWeight + value.secondWeight + value.thirdWeight) -
          value.secondWeight - value.thirdWeight := by ring1
      _ = _ := by rewrite [value.normalized]; rfl
  rewrite [value.point_eq, firstWeight]
  unfold Point.Affine.affineCombinationThree displacement positionDeterminant
  ring1

/-- The new triangle on the second old edge has the first retained barycentric area factor. -/
theorem second_area (value : InteriorPoint a b c) :
    positionDeterminant (displacement b c) (displacement b value.point) =
      value.firstWeight * positionDeterminant (displacement a b) (displacement a c) := by
  have factor := value.rotate.first_area
  change positionDeterminant (displacement b c) (displacement b value.point) =
    value.firstWeight * positionDeterminant (displacement b c) (displacement b a) at factor
  have cyclic : positionDeterminant (displacement b c) (displacement b a) =
      positionDeterminant (displacement a b) (displacement a c) := by
    unfold displacement positionDeterminant
    ring1
  rewrite [cyclic] at factor
  exact factor

/-- The new triangle on the third old edge has the second retained barycentric area factor. -/
theorem third_area (value : InteriorPoint a b c) :
    positionDeterminant (displacement c a) (displacement c value.point) =
      value.secondWeight * positionDeterminant (displacement a b) (displacement a c) := by
  have factor := value.rotate.rotate.first_area
  change positionDeterminant (displacement c a) (displacement c value.point) =
    value.secondWeight * positionDeterminant (displacement c a) (displacement c b) at factor
  have cyclic : positionDeterminant (displacement c a) (displacement c b) =
      positionDeterminant (displacement a b) (displacement a c) := by
    unfold displacement positionDeterminant
    ring1
  rewrite [cyclic] at factor
  exact factor

/-- All three retained edge triangles are positively oriented when the original triangle is positive. -/
theorem oriented (value : InteriorPoint a b c)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) :
    0 < positionDeterminant (displacement a b) (displacement a value.point) ∧
      0 < positionDeterminant (displacement b c) (displacement b value.point) ∧
        0 < positionDeterminant (displacement c a) (displacement c value.point) := by
  constructor
  · rewrite [value.first_area]
    exact Arithmetic.mul_pos_direct value.thirdPositive orientation
  · constructor
    · rewrite [value.second_area]
      exact Arithmetic.mul_pos_direct value.firstPositive orientation
    · rewrite [value.third_area]
      exact Arithmetic.mul_pos_direct value.secondPositive orientation

open Purelib.Data.Rat

/-- Membership in an original numbered edge child retains its two original vertices and inserted point.

The numbering is zero for the first edge, one for the second, and two
for the third. This is an exact proposition alias for closed triangle
containment; it creates no child triangle, chart or cache.
-/
abbrev ChildContains (value : InteriorPoint a b c) (point : Point Rational) (index : Fin 3) : Prop :=
  if index.val = 0 then LiesOnTriangle point a b value.point
  else if index.val = 1 then LiesOnTriangle point b c value.point
  else LiesOnTriangle point c a value.point

/-- Select an original edge child from retained parent barycentric coordinates.

The three ratios are computed once. A minimum opposite-vertex ratio
selects that vertex's opposite child; ties prefer child zero, then child
one. The operation consumes numerical coordinates rather than extracting
witnesses from a proposition.
-/
def childIndex (value : InteriorPoint a b c) (first second third : Rational) : Fin 3 :=
  let firstRatio := first / value.firstWeight
  let secondRatio := second / value.secondWeight
  let thirdRatio := third / value.thirdWeight
  if thirdRatio ≤ firstRatio then
    if thirdRatio ≤ secondRatio then 0 else 2
  else if firstRatio ≤ secondRatio then 1 else 2

/-- The child selector computes exactly the three original ratios and ordered comparisons. -/
theorem childIndex_factory (value : InteriorPoint a b c) (first second third : Rational) :
    value.childIndex first second third =
      let firstRatio := first / value.firstWeight
      let secondRatio := second / value.secondWeight
      let thirdRatio := third / value.thirdWeight
      if thirdRatio ≤ firstRatio then
        if thirdRatio ≤ secondRatio then 0 else 2
      else if firstRatio ≤ secondRatio then 1 else 2 := by rfl

/-- A minimum third ratio gives the actual nonnegative coordinates on the original first edge child. -/
private theorem first_child_contains (value : InteriorPoint a b c) (point : Point Rational)
    (first second third : Rational) (thirdNonnegative : 0 ≤ third)
    (normalized : first + second + third = 1)
    (original : Point.Affine.affineCombinationThree first a second b third c = point)
    (firstBound : third / value.thirdWeight ≤ first / value.firstWeight)
    (secondBound : third / value.thirdWeight ≤ second / value.secondWeight) :
    LiesOnTriangle point a b value.point := by
  let scale := third / value.thirdWeight
  have firstProduct : scale * value.firstWeight ≤ first :=
    (Field.le_div_iff_pos value.firstPositive).mp firstBound
  have secondProduct : scale * value.secondWeight ≤ second :=
    (Field.le_div_iff_pos value.secondPositive).mp secondBound
  have cancellation : scale * value.thirdWeight = third :=
    Fraction.Field.div_mul_cancel_of_ne third value.thirdWeight value.thirdPositive.ne'
  refine LiesOnTriangle.ofWeights point a b value.point
    (first - scale * value.firstWeight) (second - scale * value.secondWeight) scale
    (Arithmetic.sub_nonneg_direct firstProduct) (Arithmetic.sub_nonneg_direct secondProduct)
    (Field.div_nonneg_direct thirdNonnegative value.thirdPositive.le) ?_ ?_
  · calc
      _ = first + second + scale * value.thirdWeight +
          scale * (1 - (value.firstWeight + value.secondWeight + value.thirdWeight)) := by ring1
      _ = first + second + third := by rewrite [value.normalized, cancellation]; ring1
      _ = 1 := normalized
  · rewrite [value.point_eq]
    apply Eq.trans _ original
    apply Point.ext
    · change (first - scale * value.firstWeight) * a.x +
        (second - scale * value.secondWeight) * b.x +
        scale * (value.firstWeight * a.x + value.secondWeight * b.x + value.thirdWeight * c.x) = _
      calc
        _ = first * a.x + second * b.x + (scale * value.thirdWeight) * c.x := by ring1
        _ = _ := by rewrite [cancellation]; rfl
    · change (first - scale * value.firstWeight) * a.y +
        (second - scale * value.secondWeight) * b.y +
        scale * (value.firstWeight * a.y + value.secondWeight * b.y + value.thirdWeight * c.y) = _
      calc
        _ = first * a.y + second * b.y + (scale * value.thirdWeight) * c.y := by ring1
        _ = _ := by rewrite [cancellation]; rfl

/-- The selected original child contains the point with its genuine retained parent coordinates.

Positive interior weights give nonzero denominators. The selected minimum
ratio derives all three nonnegative child weights, their normalization and
point equation, including boundary equalities and coincident minima.
-/
theorem childIndex_contains (value : InteriorPoint a b c) (point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Point.Affine.affineCombinationThree first a second b third c = point) :
    value.ChildContains point (value.childIndex first second third) := by
  have rotated : Point.Affine.affineCombinationThree second b third c first a = point := by
    apply Eq.trans _ original
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1
  have rotatedTwice : Point.Affine.affineCombinationThree third c first a second b = point := by
    apply Eq.trans _ original
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1
  have normalizedRotated : second + third + first = 1 := by
    calc
      _ = first + second + third := by ring1
      _ = 1 := normalized
  have normalizedTwice : third + first + second = 1 := by
    calc
      _ = first + second + third := by ring1
      _ = 1 := normalized
  rewrite [childIndex_factory]
  by_cases firstBound : third / value.thirdWeight ≤ first / value.firstWeight
  · rewrite [ite_eq_left firstBound]
    by_cases secondBound : third / value.thirdWeight ≤ second / value.secondWeight
    · rewrite [ite_eq_left secondBound]
      exact first_child_contains value point first second third thirdNonnegative normalized original
        firstBound secondBound
    · rewrite [ite_eq_right secondBound]
      have secondThird : second / value.secondWeight ≤ third / value.thirdWeight :=
        (Basic.le_total _ _).resolve_left secondBound
      have secondFirst := Basic.le_trans _ _ _ secondThird firstBound
      exact first_child_contains value.rotate.rotate point third first second secondNonnegative
        normalizedTwice rotatedTwice secondThird secondFirst
  · rewrite [ite_eq_right firstBound]
    have firstThird : first / value.firstWeight ≤ third / value.thirdWeight :=
      (Basic.le_total _ _).resolve_left firstBound
    by_cases secondBound : first / value.firstWeight ≤ second / value.secondWeight
    · rewrite [ite_eq_left secondBound]
      exact first_child_contains value.rotate point second third first firstNonnegative
        normalizedRotated rotated secondBound firstThird
    · rewrite [ite_eq_right secondBound]
      have secondFirst : second / value.secondWeight ≤ first / value.firstWeight :=
        (Basic.le_total _ _).resolve_left secondBound
      have secondThird := Basic.le_trans _ _ _ secondFirst firstThird
      exact first_child_contains value.rotate.rotate point third first second secondNonnegative
        normalizedTwice rotatedTwice secondThird secondFirst

/-- Retain the selected original child with its exact closed containment certificate. -/
def locate (value : InteriorPoint a b c) (point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Point.Affine.affineCombinationThree first a second b third c = point) :
    { index : Fin 3 // value.ChildContains point index } :=
  ⟨value.childIndex first second third,
    value.childIndex_contains point first second third firstNonnegative secondNonnegative
      thirdNonnegative normalized original⟩

/-- The retained child view selects exactly the same original ratio branch. -/
theorem locate_index (value : InteriorPoint a b c) (point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Point.Affine.affineCombinationThree first a second b third c = point) :
    (value.locate point first second third firstNonnegative secondNonnegative thirdNonnegative
      normalized original).val = value.childIndex first second third := by rfl

/-- Every actual original parent-triangle member lies in an original numbered child.

The proof consumes the original finite barycentric witness and constructs
a child witness without choice. Executable selection uses `locate` with
retained numerical coordinates instead of eliminating this proposition.
-/
theorem covers (value : InteriorPoint a b c) (point : Point Rational)
    (inside : LiesOnTriangle point a b c) : ∃ index, value.ChildContains point index := by
  obtain ⟨first, second, third, firstNonnegative, secondNonnegative, thirdNonnegative, normalized, original⟩ := inside
  exact ⟨value.childIndex first second third,
    value.childIndex_contains point first second third firstNonnegative secondNonnegative
      thirdNonnegative normalized original⟩

/-- A minimum third ratio selects the original first child, including both equality boundaries. -/
theorem childIndex_zero (value : InteriorPoint a b c) (first second third : Rational)
    (firstBound : third / value.thirdWeight ≤ first / value.firstWeight)
    (secondBound : third / value.thirdWeight ≤ second / value.secondWeight) :
    value.childIndex first second third = 0 := by
  rewrite [childIndex_factory, ite_eq_left firstBound, ite_eq_left secondBound]
  rfl

/-- Three equal retained ratios select child zero by the original tie convention. -/
theorem childIndex_tie (value : InteriorPoint a b c) (first second third : Rational)
    (firstOriginal : first / value.firstWeight = third / value.thirdWeight)
    (secondOriginal : second / value.secondWeight = third / value.thirdWeight) :
    value.childIndex first second third = 0 := by
  apply value.childIndex_zero
  · rewrite [firstOriginal]
    exact Basic.le_refl _
  · rewrite [secondOriginal]
    exact Basic.le_refl _

/-- The retained interior point itself selects child zero without changing its original coordinates. -/
theorem childIndex_center (value : InteriorPoint a b c) :
    value.childIndex value.firstWeight value.secondWeight value.thirdWeight = 0 := by
  have first : value.firstWeight / value.firstWeight = 1 :=
    Fraction.Field.mul_inv_cancel _ value.firstPositive.ne'
  have second : value.secondWeight / value.secondWeight = 1 :=
    Fraction.Field.mul_inv_cancel _ value.secondPositive.ne'
  have third : value.thirdWeight / value.thirdWeight = 1 :=
    Fraction.Field.mul_inv_cancel _ value.thirdPositive.ne'
  exact value.childIndex_tie _ _ _ (first.trans third.symm) (second.trans third.symm)

/-- Every retained point of the first parent edge selects child zero, including both vertices. -/
theorem childIndex_first_edge (value : InteriorPoint a b c) (first second : Rational)
    (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) :
    value.childIndex first second 0 = 0 := by
  apply value.childIndex_zero
  · rewrite [Fraction.Field.zero_div_direct]
    exact Field.div_nonneg_direct firstNonnegative value.firstPositive.le
  · rewrite [Fraction.Field.zero_div_direct]
    exact Field.div_nonneg_direct secondNonnegative value.secondPositive.le

/-- A noninitial point of the second parent edge selects its original child one. -/
theorem childIndex_second_edge (value : InteriorPoint a b c) (second third : Rational)
    (secondNonnegative : 0 ≤ second) (thirdPositive : 0 < third) :
    value.childIndex 0 second third = 1 := by
  have thirdRatio := Field.div_pos_direct thirdPositive value.thirdPositive
  have secondRatio := Field.div_nonneg_direct secondNonnegative value.secondPositive.le
  rewrite [childIndex_factory, Fraction.Field.zero_div_direct,
    ite_eq_right thirdRatio.2, ite_eq_left secondRatio]
  rfl

/-- An interior point of the third parent edge selects its original child two. -/
theorem childIndex_third_edge (value : InteriorPoint a b c) (first third : Rational)
    (firstPositive : 0 < first) (thirdPositive : 0 < third) :
    value.childIndex first 0 third = 2 := by
  have firstRatio := Field.div_pos_direct firstPositive value.firstPositive
  have thirdRatio := Field.div_pos_direct thirdPositive value.thirdPositive
  rewrite [childIndex_factory, Fraction.Field.zero_div_direct]
  by_cases bound : third / value.thirdWeight ≤ first / value.firstWeight
  · rewrite [ite_eq_left bound, ite_eq_right thirdRatio.2]
    rfl
  · rewrite [ite_eq_right bound, ite_eq_right firstRatio.2]
    rfl

/-- All three original vertex coordinates retain their exact tie-selected child indices. -/
theorem childIndex_vertices (value : InteriorPoint a b c) :
    value.childIndex 1 0 0 = 0 ∧ value.childIndex 0 1 0 = 0 ∧ value.childIndex 0 0 1 = 1 :=
  ⟨value.childIndex_first_edge _ _ (by decide) (by decide),
    value.childIndex_first_edge _ _ (by decide) (by decide),
    value.childIndex_second_edge _ _ (by decide) (by decide)⟩

/-- The complete retained containment view is the original selected branch and its same coefficient proof. -/
theorem locate_factory (value : InteriorPoint a b c) (point : Point Rational)
    (first second third : Rational) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second)
    (thirdNonnegative : 0 ≤ third) (normalized : first + second + third = 1)
    (original : Point.Affine.affineCombinationThree first a second b third c = point) :
    value.locate point first second third firstNonnegative secondNonnegative thirdNonnegative
      normalized original =
      ⟨value.childIndex first second third,
        value.childIndex_contains point first second third firstNonnegative secondNonnegative
          thirdNonnegative normalized original⟩ := by rfl

/-- Original normalized coordinates give the exact retained opposite-edge area coefficient. -/
private theorem coordinates_area (a b c point : Point Rational) (first second third : Rational)
    (normalized : first + second + third = 1)
    (coordinatesOriginal : Point.Affine.affineCombinationThree first a second b third c = point) :
    positionDeterminant (displacement a b) (displacement a point) =
      third * positionDeterminant (displacement a b) (displacement a c) := by
  have firstOriginal : first = 1 - second - third := by
    calc
      _ = (first + second + third) - second - third := by ring1
      _ = _ := by rewrite [normalized]; rfl
  rewrite [← coordinatesOriginal, firstOriginal]
  dsimp only [Point.Affine.affineCombinationThree, displacement, positionDeterminant]
  ring1

/-- Retained normalized coordinates at the same nondegenerate triangle point equal its original positive weights.

Finite determinant readbacks identify the first and third coefficients.
The two original normalization equations identify the remaining coefficient.
The supplied coordinates need no positivity hypothesis; nondegeneracy is
used only to cancel the original triangle's actual nonzero area.
-/
theorem weights_eq (value : InteriorPoint a b c) (first second third : Rational)
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (normalized : first + second + third = 1)
    (coordinatesOriginal : Point.Affine.affineCombinationThree first a second b third c = value.point) :
    first = value.firstWeight ∧ second = value.secondWeight ∧ third = value.thirdWeight := by
  have thirdReading := coordinates_area a b c value.point first second third normalized coordinatesOriginal
  have thirdOriginal : third = value.thirdWeight := Fraction.Field.mul_right_cancel_of_ne nonzero
    (thirdReading.symm.trans value.first_area)
  have rotatedNormalized : second + third + first = 1 := by
    calc
      _ = first + second + third := by ring1
      _ = 1 := normalized
  have rotatedCoordinates : Point.Affine.affineCombinationThree second b third c first a = value.point := by
    apply Eq.trans _ coordinatesOriginal
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1
  have firstReading := coordinates_area b c a value.point second third first
    rotatedNormalized rotatedCoordinates
  have cyclic : positionDeterminant (displacement b c) (displacement b a) =
      positionDeterminant (displacement a b) (displacement a c) := by
    dsimp only [displacement, positionDeterminant]
    ring1
  rewrite [cyclic] at firstReading
  have firstOriginal : first = value.firstWeight := Fraction.Field.mul_right_cancel_of_ne nonzero
    (firstReading.symm.trans value.second_area)
  have secondOriginal : second = value.secondWeight := by
    calc
      _ = (first + second + third) - first - third := by ring1
      _ = 1 - value.firstWeight - value.thirdWeight := by
        rewrite [normalized, firstOriginal, thirdOriginal]
        rfl
      _ = (value.firstWeight + value.secondWeight + value.thirdWeight) -
          value.firstWeight - value.thirdWeight := by rewrite [value.normalized]; rfl
      _ = value.secondWeight := by ring1
  exact ⟨firstOriginal, secondOriginal, thirdOriginal⟩

/-- Substitute an original positive interior point into a positive point of its first child.

The parent coefficients are computed from the same two retained positive
coefficient rows. The actual child point is adopted unchanged; its affine
point is never recomputed.
-/
def substitute (value : InteriorPoint a b c) (child : InteriorPoint a b value.point) : InteriorPoint a b c where
  firstEntry := ⟨child.firstWeight + child.thirdWeight * value.firstWeight,
    Arithmetic.add_pos_of_pos_of_nonneg_direct child.firstPositive
      (Arithmetic.mul_pos_direct child.thirdPositive value.firstPositive).le⟩
  secondEntry := ⟨child.secondWeight + child.thirdWeight * value.secondWeight,
    Arithmetic.add_pos_of_pos_of_nonneg_direct child.secondPositive
      (Arithmetic.mul_pos_direct child.thirdPositive value.secondPositive).le⟩
  thirdEntry := ⟨child.thirdWeight * value.thirdWeight,
    Arithmetic.mul_pos_direct child.thirdPositive value.thirdPositive⟩
  normalized := by
    calc
      _ = child.firstWeight + child.secondWeight + child.thirdWeight *
          (value.firstWeight + value.secondWeight + value.thirdWeight) := by ring1
      _ = child.firstWeight + child.secondWeight + child.thirdWeight := by
        rewrite [value.normalized]
        ring1
      _ = 1 := child.normalized
  point := child.point
  point_eq := child.point_eq.trans
    ((congrArg (fun point => Point.Affine.affineCombinationThree
      child.firstWeight a child.secondWeight b child.thirdWeight point) value.point_eq).trans (by
        apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1))

/-- Positive substitution retains the actual composed parent coefficients. -/
theorem substitute_weights (value : InteriorPoint a b c) (child : InteriorPoint a b value.point) :
    (value.substitute child).firstWeight = child.firstWeight + child.thirdWeight * value.firstWeight ∧
    (value.substitute child).secondWeight = child.secondWeight + child.thirdWeight * value.secondWeight ∧
    (value.substitute child).thirdWeight = child.thirdWeight * value.thirdWeight := ⟨rfl, rfl, rfl⟩

/-- Positive substitution adopts the original child point literally. -/
theorem substitute_point (value : InteriorPoint a b c) (child : InteriorPoint a b value.point) :
    (value.substitute child).point = child.point := by rfl

/-- The complete positive parent witness has the exact retained coefficients, point and supplied valid proofs. -/
theorem substitute_factory (value : InteriorPoint a b c) (child : InteriorPoint a b value.point)
    (firstPositive : 0 < child.firstWeight + child.thirdWeight * value.firstWeight)
    (secondPositive : 0 < child.secondWeight + child.thirdWeight * value.secondWeight)
    (thirdPositive : 0 < child.thirdWeight * value.thirdWeight)
    (normalized : (child.firstWeight + child.thirdWeight * value.firstWeight) +
      (child.secondWeight + child.thirdWeight * value.secondWeight) +
        child.thirdWeight * value.thirdWeight = 1)
    (pointOriginal : child.point = Point.Affine.affineCombinationThree
      (child.firstWeight + child.thirdWeight * value.firstWeight) a
      (child.secondWeight + child.thirdWeight * value.secondWeight) b
      (child.thirdWeight * value.thirdWeight) c) :
    value.substitute child =
      ⟨⟨child.firstWeight + child.thirdWeight * value.firstWeight, firstPositive⟩,
        ⟨child.secondWeight + child.thirdWeight * value.secondWeight, secondPositive⟩,
        ⟨child.thirdWeight * value.thirdWeight, thirdPositive⟩,
        normalized, child.point, pointOriginal⟩ := by rfl

/-- A strict child witness uses the same existing positive-coordinate type at the original numbered vertices. -/
abbrev ChildInterior (value : InteriorPoint a b c) (index : Fin 3) : Type :=
  InteriorPoint (if index.val = 0 then a else if index.val = 1 then b else c)
    (if index.val = 0 then b else if index.val = 1 then c else a) value.point

/-- Positive first-child coordinates give a strictly minimal original opposite-vertex ratio. -/
private theorem substitute_ratios (value : InteriorPoint a b c) (child : InteriorPoint a b value.point) :
    (value.substitute child).thirdWeight / value.thirdWeight <
      (value.substitute child).firstWeight / value.firstWeight ∧
    (value.substitute child).thirdWeight / value.thirdWeight <
      (value.substitute child).secondWeight / value.secondWeight := by
  have fields := value.substitute_weights child
  rewrite [fields.1, fields.2.1, fields.2.2]
  have cancellation : (child.thirdWeight * value.thirdWeight) / value.thirdWeight = child.thirdWeight := by
    change (child.thirdWeight * value.thirdWeight) * value.thirdWeight⁻¹ = child.thirdWeight
    calc
      _ = child.thirdWeight * (value.thirdWeight * value.thirdWeight⁻¹) := by ring1
      _ = child.thirdWeight := by
        rewrite [Fraction.Field.mul_inv_cancel value.thirdWeight value.thirdPositive.ne']
        ring1
  rewrite [cancellation]
  constructor
  · apply (Field.lt_div_iff_pos value.firstPositive).mpr
    have bound := Arithmetic.add_lt_add_right_direct child.firstPositive
      (child.thirdWeight * value.firstWeight)
    rewrite [Fraction.Field.zero_add] at bound
    exact bound
  · apply (Field.lt_div_iff_pos value.secondPositive).mpr
    have bound := Arithmetic.add_lt_add_right_direct child.secondPositive
      (child.thirdWeight * value.secondWeight)
    rewrite [Fraction.Field.zero_add] at bound
    exact bound

/-- Every strict original child lies in the original parent's strict barycentric interior.

The witness is the original positive-coordinate type with the SAME point.
Cyclic children use the original coordinate rotations, preserving their
actual numbering and point caches.
-/
theorem strict_child_contains (value : InteriorPoint a b c) (index : Fin 3)
    (child : value.ChildInterior index) : ∃ parent : InteriorPoint a b c, parent.point = child.point := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) index with
    rfl | rfl | rfl
  · exact ⟨value.substitute child, rfl⟩
  · exact ⟨(value.rotate.substitute child).rotate.rotate, rfl⟩
  · exact ⟨(value.rotate.rotate.substitute child).rotate, rfl⟩

/-- Actual normalized coordinates of a strict child select its original child in a nondegenerate parent.

The original determinant identifies the retained parent coordinates with
the positive child substitution. Strict ratio inequalities exclude all
boundary ties, which remain in the separate closed coverage contract.
-/
theorem strict_child_index (value : InteriorPoint a b c) (index : Fin 3)
    (child : value.ChildInterior index) (first second third : Rational)
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (normalized : first + second + third = 1)
    (coordinatesOriginal : Point.Affine.affineCombinationThree first a second b third c = child.point) :
    value.childIndex first second third = index := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) index with
    rfl | rfl | rfl
  · let parent := value.substitute child
    have actual := parent.weights_eq first second third nonzero normalized coordinatesOriginal
    rewrite [actual.1, actual.2.1, actual.2.2]
    have bounds := value.substitute_ratios child
    exact value.childIndex_zero _ _ _ bounds.1.le bounds.2.le
  · let parent := (value.rotate.substitute child).rotate.rotate
    have actual := parent.weights_eq first second third nonzero normalized coordinatesOriginal
    rewrite [actual.1, actual.2.1, actual.2.2]
    have bounds := value.rotate.substitute_ratios child
    change parent.firstWeight / value.firstWeight < parent.secondWeight / value.secondWeight ∧
      parent.firstWeight / value.firstWeight < parent.thirdWeight / value.thirdWeight at bounds
    rewrite [childIndex_factory, ite_eq_right bounds.2.2, ite_eq_left bounds.1.le]
    rfl
  · let parent := (value.rotate.rotate.substitute child).rotate
    have actual := parent.weights_eq first second third nonzero normalized coordinatesOriginal
    rewrite [actual.1, actual.2.1, actual.2.2]
    have bounds := value.rotate.rotate.substitute_ratios child
    change parent.secondWeight / value.secondWeight < parent.thirdWeight / value.thirdWeight ∧
      parent.secondWeight / value.secondWeight < parent.firstWeight / value.firstWeight at bounds
    rewrite [childIndex_factory]
    by_cases initial : parent.thirdWeight / value.thirdWeight ≤ parent.firstWeight / value.firstWeight
    · rewrite [ite_eq_left initial, ite_eq_right bounds.1.2]
      rfl
    · rewrite [ite_eq_right initial, ite_eq_right bounds.2.2]
      rfl

/-- Two strict children at the same point have the same original index in a nondegenerate parent.

This derives pairwise strict-interior disjointness from actual positive
coefficients and finite coordinate uniqueness, independently of coverage,
angles, turns or counts.
-/
theorem strict_children_unique (value : InteriorPoint a b c) (firstIndex lastIndex : Fin 3)
    (first : value.ChildInterior firstIndex) (last : value.ChildInterior lastIndex)
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (same : first.point = last.point) : firstIndex = lastIndex := by
  obtain ⟨parent, pointOriginal⟩ := value.strict_child_contains firstIndex first
  have coordinatesOriginal := parent.point_eq.symm.trans pointOriginal
  have initial := value.strict_child_index firstIndex first parent.firstWeight parent.secondWeight
    parent.thirdWeight nonzero parent.normalized coordinatesOriginal
  have terminal := value.strict_child_index lastIndex last parent.firstWeight parent.secondWeight
    parent.thirdWeight nonzero parent.normalized (coordinatesOriginal.trans same)
  exact initial.symm.trans terminal

/-- The original positive coordinate witness also supplies the same closed triangle membership. -/
theorem contains (value : InteriorPoint a b c) : LiesOnTriangle value.point a b c :=
  LiesOnTriangle.ofWeights value.point a b c value.firstWeight value.secondWeight value.thirdWeight
    value.firstPositive.le value.secondPositive.le value.thirdPositive.le value.normalized value.point_eq.symm

end InteriorPoint

end Purelib.Geometry.Triangles

namespace Purelib.Geometry.Triangles.InteriorPoint

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

variable {a b c : Point Rational}

/-- The two actual center-ray gates read the original opposite barycentric differences.

Both positive-coordinate owners keep their original point and vertex
caches. The actual parent determinant scales each gate; no sector or
coverage certificate is introduced.
-/
theorem first_child_gates (value sample : InteriorPoint a b c) :
    positionDeterminant (displacement value.point a) (displacement value.point sample.point) =
      (value.thirdWeight * sample.secondWeight - value.secondWeight * sample.thirdWeight) *
        positionDeterminant (displacement a b) (displacement a c) ∧
    positionDeterminant (displacement value.point sample.point) (displacement value.point b) =
      (value.thirdWeight * sample.firstWeight - value.firstWeight * sample.thirdWeight) *
        positionDeterminant (displacement a b) (displacement a c) := by
  have first (parent : InteriorPoint a b c) :
      parent.firstEntry.value = 1 - parent.secondEntry.value - parent.thirdEntry.value := by
    calc
      _ = (parent.firstWeight + parent.secondWeight + parent.thirdWeight) -
          parent.secondWeight - parent.thirdWeight := by ring1
      _ = _ := congrArg (fun scalar : Rational => scalar - parent.secondWeight - parent.thirdWeight)
        parent.normalized
  rewrite [value.point_eq, sample.point_eq]
  dsimp only [InteriorPoint.firstWeight, InteriorPoint.secondWeight, InteriorPoint.thirdWeight]
  rewrite [first value, first sample]
  constructor <;>
    dsimp only [displacement, positionDeterminant, Point.Affine.affineCombinationThree] <;>
    ring1

/-- Weak center-ray gates give closed containment in the actual original first child.

The original positive parent coordinates supply the missing third weight.
The two displayed gates derive both ratio bounds, including zero gates
and boundary ties, before the original containment construction is reused.
-/
theorem first_child_contains_of_gates (value sample : InteriorPoint a b c)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c))
    (initial : 0 ≤ positionDeterminant (displacement value.point a) (displacement value.point sample.point))
    (terminal : 0 ≤ positionDeterminant (displacement value.point sample.point) (displacement value.point b)) :
    LiesOnTriangle sample.point a b value.point := by
  have gates := value.first_child_gates sample
  have firstDifference : 0 ≤ value.thirdWeight * sample.firstWeight -
      value.firstWeight * sample.thirdWeight :=
    Arithmetic.le_of_mul_le_mul_right_direct
      ((show (0 : Rational) * positionDeterminant (displacement a b) (displacement a c) = 0 by ring1).trans_le
        (terminal.trans_eq gates.2)) orientation
  have secondDifference : 0 ≤ value.thirdWeight * sample.secondWeight -
      value.secondWeight * sample.thirdWeight :=
    Arithmetic.le_of_mul_le_mul_right_direct
      ((show (0 : Rational) * positionDeterminant (displacement a b) (displacement a c) = 0 by ring1).trans_le
        (initial.trans_eq gates.1)) orientation
  have cancellation := Fraction.Field.div_mul_cancel_of_ne sample.thirdWeight value.thirdWeight
    value.thirdPositive.ne'
  have bound (weight coordinate : Rational) (positive : 0 < weight)
      (difference : 0 ≤ value.thirdWeight * coordinate - weight * sample.thirdWeight) :
      sample.thirdWeight / value.thirdWeight ≤ coordinate / weight := by
    apply (Field.le_div_iff_pos positive).mpr
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := value.thirdWeight) _ value.thirdPositive
    have product : weight * sample.thirdWeight ≤ value.thirdWeight * coordinate :=
      (show weight * sample.thirdWeight = 0 + weight * sample.thirdWeight by ring1).trans_le
        ((Arithmetic.add_le_add_right_direct difference (weight * sample.thirdWeight)).trans_eq (by ring1))
    calc
      _ = (sample.thirdWeight / value.thirdWeight * value.thirdWeight) * weight := by ring1
      _ = sample.thirdWeight * weight := congrArg (fun scalar : Rational => scalar * weight) cancellation
      _ ≤ value.thirdWeight * coordinate := (show sample.thirdWeight * weight = weight * sample.thirdWeight by
        ring1).trans_le product
      _ = coordinate * value.thirdWeight := by ring1
  exact value.first_child_contains sample.point sample.firstWeight sample.secondWeight sample.thirdWeight
    sample.thirdPositive.le sample.normalized sample.point_eq.symm
    (bound value.firstWeight sample.firstWeight value.firstPositive firstDifference)
    (bound value.secondWeight sample.secondWeight value.secondPositive secondDifference)

/-- Strict center-ray gates construct a positive witness in the actual original first child.

The witness retains the sample point exactly. Its coefficients are the
original two residual weights and the same opposite-weight ratio; the
true parent orientation cancels only the actual gate determinant factor.
-/
theorem first_child_interior_of_gates (value sample : InteriorPoint a b c)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c))
    (initial : 0 < positionDeterminant (displacement value.point a) (displacement value.point sample.point))
    (terminal : 0 < positionDeterminant (displacement value.point sample.point) (displacement value.point b)) :
    ∃ child : InteriorPoint a b value.point,
      child.point = sample.point ∧
      child.firstWeight = sample.firstWeight - sample.thirdWeight / value.thirdWeight * value.firstWeight ∧
      child.secondWeight = sample.secondWeight - sample.thirdWeight / value.thirdWeight * value.secondWeight ∧
      child.thirdWeight = sample.thirdWeight / value.thirdWeight := by
  let scale := sample.thirdWeight / value.thirdWeight
  have cancellation : scale * value.thirdWeight = sample.thirdWeight :=
    Fraction.Field.div_mul_cancel_of_ne sample.thirdWeight value.thirdWeight value.thirdPositive.ne'
  have gates := value.first_child_gates sample
  have positive (weight coordinate gate : Rational)
      (gateOriginal : gate = (value.thirdWeight * coordinate - weight * sample.thirdWeight) *
        positionDeterminant (displacement a b) (displacement a c)) (strict : 0 < gate) :
      0 < coordinate - scale * weight := by
    have difference : 0 < value.thirdWeight * coordinate - weight * sample.thirdWeight :=
      Arithmetic.lt_of_mul_lt_mul_right_direct
        ((show (0 : Rational) * positionDeterminant (displacement a b) (displacement a c) = 0 by ring1).trans_lt
          (strict.trans_eq gateOriginal)) orientation
    apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := value.thirdWeight) _ value.thirdPositive
    calc
      0 * value.thirdWeight = 0 := by ring1
      _ < value.thirdWeight * coordinate - weight * sample.thirdWeight := difference
      _ = (coordinate - scale * weight) * value.thirdWeight := by
        calc
          _ = value.thirdWeight * coordinate - weight * (scale * value.thirdWeight) :=
            congrArg (fun scalar : Rational => value.thirdWeight * coordinate - weight * scalar) cancellation.symm
          _ = _ := by ring1
  refine ⟨⟨⟨sample.firstWeight - scale * value.firstWeight, positive _ _ _ gates.2 terminal⟩,
    ⟨sample.secondWeight - scale * value.secondWeight, positive _ _ _ gates.1 initial⟩,
    ⟨scale, Field.div_pos_direct sample.thirdPositive value.thirdPositive⟩, ?_, sample.point, ?_⟩,
      rfl, rfl, rfl, rfl⟩
  · calc
      _ = sample.firstWeight + sample.secondWeight + scale * value.thirdWeight +
          scale * (1 - (value.firstWeight + value.secondWeight + value.thirdWeight)) := by ring1
      _ = sample.firstWeight + sample.secondWeight + sample.thirdWeight := by
        rewrite [value.normalized, cancellation]
        ring1
      _ = 1 := sample.normalized
  · dsimp only
    rewrite [value.point_eq]
    apply Eq.trans sample.point_eq
    apply Point.ext
    all_goals
      dsimp only [Point.Affine.affineCombinationThree]
      calc
        _ = sample.firstWeight * _ + sample.secondWeight * _ + (scale * value.thirdWeight) * _ := by
          rewrite [cancellation]
          rfl
        _ = _ := by ring1

/-- Adopt a positive short corner-ray sample in the original positive barycentric owner.

The supplied point is retained verbatim. Its three weights and their
proofs come from the same original corner rays, area, coefficients and
finite step bound; no affine point or parent triangle is rebuilt.
-/
def ofCornerRay (base first last direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (coordinates : Point Rational)
    (original : coordinates = LiesOnTriangle.cornerCoordinates
      (displacement base first) (displacement base last) direction area)
    (time : Rational) (positive : 0 < time)
    (bounded : time ≤ LiesOnTriangle.rayBudget coordinates)
    (gates : 0 < positionDeterminant (displacement base first) direction ∧
      0 < positionDeterminant direction (displacement base last))
    (point : Point Rational)
    (pointOriginal : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩) :
    InteriorPoint first last base :=
  let checked := LiesOnTriangle.corner_ray_strict base first last direction area areaPositive
    areaOriginal coordinates original time positive bounded gates point pointOriginal
  ⟨⟨time * coordinates.x, checked.1⟩, ⟨time * coordinates.y, checked.2.1⟩,
    ⟨1 - time * coordinates.x - time * coordinates.y, checked.2.2.1⟩,
    checked.2.2.2.1, point, checked.2.2.2.2.symm⟩

/-- The complete factory keeps the original sample and the same three calculated coefficients. -/
theorem ofCornerRay_factory (base first last direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (coordinates : Point Rational)
    (original : coordinates = LiesOnTriangle.cornerCoordinates
      (displacement base first) (displacement base last) direction area)
    (time : Rational) (positive : 0 < time)
    (bounded : time ≤ LiesOnTriangle.rayBudget coordinates)
    (gates : 0 < positionDeterminant (displacement base first) direction ∧
      0 < positionDeterminant direction (displacement base last))
    (point : Point Rational)
    (pointOriginal : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩) :
    ofCornerRay base first last direction area areaPositive areaOriginal coordinates original
      time positive bounded gates point pointOriginal =
      let checked := LiesOnTriangle.corner_ray_strict base first last direction area areaPositive
        areaOriginal coordinates original time positive bounded gates point pointOriginal
      ⟨⟨time * coordinates.x, checked.1⟩, ⟨time * coordinates.y, checked.2.1⟩,
        ⟨1 - time * coordinates.x - time * coordinates.y, checked.2.2.1⟩,
        checked.2.2.2.1, point, checked.2.2.2.2.symm⟩ := by rfl

/-- The positive barycentric view retains exactly the supplied original point. -/
theorem ofCornerRay_point (base first last direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (coordinates : Point Rational)
    (original : coordinates = LiesOnTriangle.cornerCoordinates
      (displacement base first) (displacement base last) direction area)
    (time : Rational) (positive : 0 < time)
    (bounded : time ≤ LiesOnTriangle.rayBudget coordinates)
    (gates : 0 < positionDeterminant (displacement base first) direction ∧
      0 < positionDeterminant direction (displacement base last))
    (point : Point Rational)
    (pointOriginal : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩) :
    (ofCornerRay base first last direction area areaPositive areaOriginal coordinates original
      time positive bounded gates point pointOriginal).point = point := by rfl

end Purelib.Geometry.Triangles.InteriorPoint
