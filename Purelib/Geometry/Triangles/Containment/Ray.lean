module

public import Purelib.Geometry.Plane.Point.RationalMap.Affine.Ray
public import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Positive barycentric neighborhoods on the original pulled-back ray -/

namespace Purelib.Geometry.Triangles

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Plane
open Point (RationalMap)
open Point.Vector (displacement opposite transform)
open Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The two unnormalized original barycentric coordinates at a selected triangle vertex. -/
private def gateMatrix (base first last : Point Rational) : Matrix2 Rational :=
  let left := displacement base first
  let right := displacement base last
  ⟨right.y, -right.x, -left.y, left.x⟩

/-- Use each genuine original affine ray as one barycentric covector. -/
private def gateMap (base first last : Point Rational) : RationalMap :=
  let matrix := gateMatrix base first last
  RationalMap.Affine.ofMatrix matrix (opposite (transform matrix base))

/-- These same two original affine covectors are defined on the whole rational source plane. -/
private theorem gateMap_defined (base first last point : Point Rational) :
    (gateMap base first last).Defined point :=
  RationalMap.Affine.defined _ _ _

/-- The same original covectors read the two oriented determinants to the actual source point. -/
private theorem gateMap_eval (base first last point : Point Rational) :
    (gateMap base first last).eval point =
      ⟨positionDeterminant (displacement base point) (displacement base last),
        positionDeterminant (displacement base first) (displacement base point)⟩ := by
  unfold gateMap
  rw [RationalMap.Affine.eval]
  apply Point.ext <;>
    dsimp only [Point.Affine.translationPoint, transform, opposite, gateMatrix, displacement, positionDeterminant] <;>
    ring1

/-- Pull both original barycentric covectors back through the supplied actual source chart. -/
private def rayGates (mapping : RationalMap) (base first last : Point Rational) : RationalMap :=
  (gateMap base first last).compose mapping

/-- The pulled-back barycentric gates retain the original source chart's domains. -/
private theorem rayGates_defined (mapping : RationalMap) (base first last point : Point Rational)
    (defined : mapping.Defined point) : (rayGates mapping base first last).Defined point :=
  RationalMap.compose_defined _ _ _ defined (gateMap_defined _ _ _ _)

/-- The pulled-back gates read the same original triangle determinants at the actual chart value. -/
private theorem rayGates_eval (mapping : RationalMap) (base first last point : Point Rational)
    (defined : mapping.Defined point) :
    (rayGates mapping base first last).eval point =
      ⟨positionDeterminant (displacement base (mapping.eval point)) (displacement base last),
        positionDeterminant (displacement base first) (displacement base (mapping.eval point))⟩ :=
  (RationalMap.compose_eval _ _ _ defined (gateMap_defined _ _ _ _)).trans (gateMap_eval _ _ _ _)

set_option genInjectivity false in
/-- One finite right interval witnessing actual strict source triangle membership along an original affine ray.

Both original chart denominators remain defined even at the anchor. At
each positive clock up to the retained radius, the witnessed strict
barycentric point is the value of that actual chart on the same ray.
-/
public structure StrictRay (mapping : RationalMap) (anchor direction base first last : Point Rational) where
  /-- The positive rational clock interval's right endpoint. -/
  radius : Rational
  /-- The retained endpoint is strictly positive. -/
  positive : 0 < radius
  /-- Both actual original coordinate denominators are nonzero on the whole retained interval. -/
  defined : ∀ time : Rational, 0 ≤ time → time ≤ radius →
    mapping.Defined (RationalMap.Affine.rayPoint anchor direction time)
  /-- Use the same original affine ray and chart to construct a strict barycentric witness. -/
  interior : ∀ time : Rational, 0 < time → time ≤ radius →
    {sample : InteriorPoint base first last //
      sample.point = mapping.eval (RationalMap.Affine.rayPoint anchor direction time)}

namespace StrictRay

open Purelib.Geometry.Plane.Point.RationalMap.Affine

/-- Three strictly positive original area gates give an actual strict barycentric witness.

The first two gates are the two Cramer numerators of the original
triangle rays. The remaining area pays its original base weight.
-/
private def interiorOfGates (base first last point : Point Rational)
    (area : Rational) (positive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (rightGate : 0 < positionDeterminant (displacement base point) (displacement base last))
    (leftGate : 0 < positionDeterminant (displacement base first) (displacement base point))
    (remaining : 0 < area - positionDeterminant (displacement base point) (displacement base last) -
      positionDeterminant (displacement base first) (displacement base point)) :
    {sample : InteriorPoint base first last // sample.point = point} :=
  let direction := displacement base point
  let right := positionDeterminant direction (displacement base last)
  let left := positionDeterminant (displacement base first) direction
  let x := right / area
  let y := left / area
  let result := 1 - x - y
  have firstPositive : 0 < x := Field.div_pos_direct rightGate positive
  have lastPositive : 0 < y := Field.div_pos_direct leftGate positive
  have scaled : area * result = area - right - left := by
    dsimp only [result, x, y]
    calc
      _ = area - (right / area) * area - (left / area) * area := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  have rootPositive := Arithmetic.pos_of_mul_pos_right_direct (remaining.trans_eq scaled.symm) positive.le
  have origin : point = ⟨base.x + 1 * direction.x, base.y + 1 * direction.y⟩ := by
    apply Point.ext <;> dsimp only [direction, displacement] <;> ring1
  have coordinateRead : (⟨x, y⟩ : Point Rational) =
      LiesOnTriangle.cornerCoordinates (displacement base first) (displacement base last) direction area :=
    (LiesOnTriangle.cornerCoordinates_factory _ _ _ _).symm
  have combination := LiesOnTriangle.corner_ray_readback base first last direction area positive areaOriginal
    ⟨x, y⟩ coordinateRead 1 point origin
  have exactPoint : point = Point.Affine.affineCombinationThree x first y last result base := by
    change Point.Affine.affineCombinationThree (1 * x) first (1 * y) last
      (1 - 1 * x - 1 * y) base = point at combination
    rw [one_mul, one_mul] at combination
    exact combination.symm
  let witness : InteriorPoint first last base :=
    ⟨⟨x, firstPositive⟩, ⟨y, lastPositive⟩, ⟨result, rootPositive⟩,
      by dsimp only [result]; ring1, point, exactPoint⟩
  ⟨witness.rotate.rotate, rfl⟩

/-- Strictly increasing vanishing original barycentric gates produce a common finite source-chart interior interval.

The original chart starts at the selected vertex. Its two vanishing area
coordinates and the remaining positive area get separate exact quotient
radii. The original chart's two denominator domains are retained
independently of any omission in the composed coefficient tables.
-/
private def ofGateDerivatives (mapping : RationalMap) (anchor direction base first last : Point Rational)
    (defined : mapping.Defined anchor) (atVertex : mapping.eval anchor = base)
    (oriented : 0 < positionDeterminant (displacement base first) (displacement base last))
    (firstDerivative : let gate := (rayGates mapping base first last).x
      0 < (gate.derivative 0).eval (Point.environment anchor) * direction.x +
        (gate.derivative 1).eval (Point.environment anchor) * direction.y)
    (lastDerivative : let gate := (rayGates mapping base first last).y
      0 < (gate.derivative 0).eval (Point.environment anchor) * direction.x +
        (gate.derivative 1).eval (Point.environment anchor) * direction.y) :
    StrictRay mapping anchor direction base first last :=
  let gates := rayGates mapping base first last
  let area := positionDeterminant (displacement base first) (displacement base last)
  let remaining := ((RationalFunction.constant area).sub gates.x).sub gates.y
  have anchors := rayGates_defined mapping base first last anchor defined
  have rawZero : gates.eval anchor = ⟨0, 0⟩ := by
    change (rayGates mapping base first last).eval anchor = _
    rw [rayGates_eval mapping base first last anchor defined, atVertex]
    apply Point.ext <;> dsimp only [displacement, positionDeterminant] <;> ring1
  have xZero : gates.x.eval (Point.environment anchor) = 0 := congrArg Point.x rawZero
  have yZero : gates.y.eval (Point.environment anchor) = 0 := congrArg Point.y rawZero
  let firstBound := RayPositive.ofZeroDerivative gates.x anchor direction anchors.1 xZero firstDerivative
  let lastBound := RayPositive.ofZeroDerivative gates.y anchor direction anchors.2 yZero lastDerivative
  have restDefined := RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ _) anchors.1) anchors.2
  have restPositive : 0 < remaining.eval (Point.environment anchor) := by
    unfold remaining
    rw [RationalFunction.eval_sub, RationalFunction.eval_sub, RationalFunction.eval_constant, xZero, yZero]
    · exact oriented.trans_eq (by ring1)
    · exact RationalFunction.defined_constant _ _
    · exact anchors.1
    · exact RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ _) anchors.1
    · exact anchors.2
  let restBound := RayPositive.ofPositive remaining anchor direction restDefined restPositive
  let xDomain := rayDomainRadius mapping.x anchor direction defined.1
  let yDomain := rayDomainRadius mapping.y anchor direction defined.2
  let signs := min (min firstBound.radius lastBound.radius) restBound.radius
  let domains := min xDomain.val yDomain.val
  let radius := min signs domains
  have radiusPositive : 0 < radius :=
    Basic.lt_min (Basic.lt_min (Basic.lt_min firstBound.positive lastBound.positive) restBound.positive)
      (Basic.lt_min xDomain.property.1 yDomain.property.1)
  have domain (time : Rational) (nonnegative : 0 ≤ time) (inside : time ≤ radius) :
      mapping.Defined (rayPoint anchor direction time) := by
    have size := Basic.le_trans _ _ _ inside (Basic.min_le_right signs domains)
    exact ⟨xDomain.property.2.2 time nonnegative (Basic.le_trans _ _ _ size (Basic.min_le_left _ _)),
      yDomain.property.2.2 time nonnegative (Basic.le_trans _ _ _ size (Basic.min_le_right _ _))⟩
  ⟨radius, radiusPositive, domain, fun time positive inside => by
    let physical := rayPoint anchor direction time
    let point := mapping.eval physical
    have size := Basic.le_trans _ _ _ inside (Basic.min_le_left signs domains)
    have pairSize := Basic.le_trans _ _ _ size (Basic.min_le_left _ _)
    have firstSize := Basic.le_trans _ _ _ pairSize (Basic.min_le_left _ _)
    have lastSize := Basic.le_trans _ _ _ pairSize (Basic.min_le_right _ _)
    have restSize := Basic.le_trans _ _ _ size (Basic.min_le_right _ _)
    have gatesRead := rayGates_eval mapping base first last physical (domain time positive.le inside)
    have gateDomain := rayGates_defined mapping base first last physical (domain time positive.le inside)
    have rightRead : gates.x.eval (Point.environment physical) =
        positionDeterminant (displacement base point) (displacement base last) := congrArg Point.x gatesRead
    have leftRead : gates.y.eval (Point.environment physical) =
        positionDeterminant (displacement base first) (displacement base point) := congrArg Point.y gatesRead
    have rightPositive := (firstBound.original_strict time positive firstSize).trans_eq rightRead
    have leftPositive := (lastBound.original_strict time positive lastSize).trans_eq leftRead
    have restReading := restBound.original_strict time positive restSize
    have restRead : remaining.eval (Point.environment physical) =
        area - positionDeterminant (displacement base point) (displacement base last) -
          positionDeterminant (displacement base first) (displacement base point) := by
      unfold remaining
      rw [RationalFunction.eval_sub, RationalFunction.eval_sub, RationalFunction.eval_constant, rightRead, leftRead]
      · exact RationalFunction.defined_constant _ _
      · exact gateDomain.1
      · exact RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ _) gateDomain.1
      · exact gateDomain.2
    exact interiorOfGates base first last point area oriented rfl rightPositive leftPositive
      (restReading.trans_eq restRead)⟩

/-- A strictly interior differential direction gives an original finite strict triangle neighborhood.

The two gate derivatives are read through the actual chart Jacobian at
the original ray anchor. The chart's literal composition and the genuine
affine covectors give exactly the two original oriented determinants.
-/
public def ofDirection (mapping : RationalMap) (expressions : RationalMap.Expressions mapping)
    (anchor direction base first last : Point Rational)
    (defined : mapping.Defined anchor) (atVertex : mapping.eval anchor = base)
    (oriented : 0 < positionDeterminant (displacement base first) (displacement base last))
    (strict :
      let derivative := transform (Matrix2.RationalFunctions.eval (Point.environment anchor) expressions.jacobian)
        direction
      0 < positionDeterminant (displacement base first) derivative ∧
        0 < positionDeterminant derivative (displacement base last)) :
    StrictRay mapping anchor direction base first last := by
  let outer := gateMap base first last
  let outerExpressions := RationalMap.Expressions.ofMap outer
  let gates := rayGates mapping base first last
  let gateExpressions := RationalMap.Expressions.ofMap gates
  let matrix := gateMatrix base first last
  let actual := Matrix2.RationalFunctions.eval (Point.environment anchor) expressions.jacobian
  let derivative := transform actual direction
  have composed := RationalMap.Expressions.jacobian_compose outerExpressions expressions gateExpressions anchor
    defined (gateMap_defined base first last (mapping.eval anchor))
  have outerJacobian := RationalMap.Affine.jacobian matrix (opposite (transform matrix base)) rfl
    outerExpressions (mapping.eval anchor)
  rw [outerJacobian] at composed
  have evaluated := (congrArg (fun value => transform value direction) composed).trans
    (Point.Vector.transform_mul matrix actual direction)
  have horizontal := congrArg Point.x evaluated
  have vertical := congrArg Point.y evaluated
  rw [gateExpressions.jacobian_eq] at horizontal vertical
  change ((gateExpressions.first.get 0).get 0).eval (Point.environment anchor) * direction.x +
    ((gateExpressions.first.get 1).get 0).eval (Point.environment anchor) * direction.y =
    (transform matrix derivative).x at horizontal
  change ((gateExpressions.first.get 0).get 1).eval (Point.environment anchor) * direction.x +
    ((gateExpressions.first.get 1).get 1).eval (Point.environment anchor) * direction.y =
    (transform matrix derivative).y at vertical
  rw [gateExpressions.first_eq, gateExpressions.first_eq] at horizontal vertical
  have rightRead : (transform matrix derivative).x =
      positionDeterminant derivative (displacement base last) := by
    dsimp only [matrix, gateMatrix, transform, positionDeterminant]
    ring1
  have leftRead : (transform matrix derivative).y =
      positionDeterminant (displacement base first) derivative := by
    dsimp only [matrix, gateMatrix, transform, positionDeterminant]
    ring1
  exact ofGateDerivatives mapping anchor direction base first last defined atVertex oriented
    (strict.2.trans_eq (horizontal.trans rightRead).symm) (strict.1.trans_eq (vertical.trans leftRead).symm)

end StrictRay

end Purelib.Geometry.Triangles
