module
import Purelib.RationalFunctions.Multivariate.Composition

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
public import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Polynomial.Multivariate.Rational.Dense
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Differential

/-!
# Actual covered Jacobian-domain contraction grids

The retained map and Jacobian act on a supplied original tangent along
an actual contraction of their covered parameter box. Original quotient
composition and shared square-clearing caches give polynomial coordinates.
True determinant, coefficient and raw denominator bounds derive the image
floor for the same original scan-grid constructor.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Actual original map domains, Jacobian determinant squares and entry squares over one retained source box.

These bounds concern the same original retained expressions at their actual
source points. No candidate tangent turn, homotopy clearance or boundary
balance is part of this predicate.
-/
abbrev Bounds {map : RationalMap} (expressions : Expressions map) (box : Box)
    (determinantFloor upper : Rational) : Prop :=
  ∀ point : Canonical, box.Contains point →
    map.Defined (⟨point.re, point.im⟩ : Point Rational) ∧
      let actual := Matrix2.RationalFunctions.eval (environment (⟨point.re, point.im⟩ : Point Rational))
        expressions.jacobian
      determinantFloor ≤ actual.determinant ^ 2 ∧
        actual.a ^ 2 + actual.b ^ 2 + actual.c ^ 2 + actual.d ^ 2 ≤ upper

/-- The actual four positive numerical payments give the squared-clearing Jacobian image floor. -/
theorem floor_positive (denominatorFloor determinantFloor vectorFloor upper : Rational)
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (vectorPositive : 0 < vectorFloor) (upperPositive : 0 < upper) :
    0 < denominatorFloor ^ 2 * (determinantFloor * vectorFloor / upper) :=
  Arithmetic.mul_pos_direct (Arithmetic.exact_rational_sq_pos denominatorPositive.ne')
    (Field.div_pos_direct (Arithmetic.mul_pos_direct determinantPositive vectorPositive) upperPositive)

/-- The actual cleared polynomial image is the positive squared-denominator scaling of the retained Jacobian action.

The original tangent and contraction map identities and both supplied
composition coordinate certificates derive this value. The only domain
premise concerns the actual original map at the displayed contracted point;
no tangent, source-integral or scanner reading is assumed.
-/
theorem image_value {map : RationalMap} (expressions : Expressions map)
    (base first last : Canonical) (vector : Point Rational)
    (direction inner result : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource result)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates)
    (parameters : Canonical)
    (defined : map.Defined (⟨(Contraction.point base first last parameters).re,
      (Contraction.point base first last parameters).im⟩ : Point Rational)) :
    image (coordinates 0) (coordinates 1) parameters =
      Point.Vector.scale
        (source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)
        (Point.Vector.transform
          (Matrix2.RationalFunctions.eval
            (environment (⟨(Contraction.point base first last parameters).re,
              (Contraction.point base first last parameters).im⟩ : Point Rational)) expressions.jacobian) vector) := by
  cases directionOriginal
  cases innerOriginal
  cases coordinatesOriginal
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  let target : Point Rational := ⟨(Contraction.point base first last parameters).re,
    (Contraction.point base first last parameters).im⟩
  have pointReading : (Contraction.map base first last).eval input = target :=
    Contraction.eval base first last parameters
  have innerDefined := Contraction.defined base first last input
  have directionDefined : (expressions.tangent vector).Defined ((Contraction.map base first last).eval input) := by
    rewrite [pointReading]
    exact expressions.tangent_defined vector target defined
  have resultDefined := actual.defined input innerDefined directionDefined
  have reading := (actual.eval input innerDefined directionDefined).trans
    ((congrArg (expressions.tangent vector).eval pointReading).trans
      (expressions.tangent_eval vector target defined))
  have cleared : image (source.squareCoordinates 0) (source.squareCoordinates 1) parameters =
      Point.Vector.scale (source.denominator.eval (environment input) ^ 2) (result.eval input) := by
    apply Point.ext
    · exact source.squareCoordinates_zero (environment input) ⟨resultDefined.1, resultDefined.2⟩
    · exact source.squareCoordinates_one (environment input) ⟨resultDefined.1, resultDefined.2⟩
  exact cleared.trans (congrArg (Point.Vector.scale (source.denominator.eval (environment input) ^ 2)) reading)

/-- The retained base matrix acts on the same source vector along the zero radial side.

The original contraction, quotient-composition realization and clearing
source determine this reading. The supplied matrix is the actual cached
Jacobian at the defined original base point; no path or turn is supplied.
-/
theorem base_image {map : RationalMap} (expressions : Expressions map)
    (base first last : Canonical) (vector : Point Rational)
    (direction inner result : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource result)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates) (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational)) (time : Rational) :
    image (coordinates 0) (coordinates 1) ⟨0, time⟩ =
      Point.Vector.scale (source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) ^ 2)
        (Point.Vector.transform matrix vector) := by
  have domain : map.Defined (⟨(Contraction.point base first last ⟨0, time⟩).re,
      (Contraction.point base first last ⟨0, time⟩).im⟩ : Point Rational) := by
    rewrite [Contraction.initial]
    exact defined
  have retained := image_value expressions base first last vector direction inner result
    directionOriginal innerOriginal innerSource actual source coordinates coordinatesOriginal ⟨0, time⟩ domain
  rewrite [Contraction.initial, ← matrixOriginal] at retained
  exact retained

/-- Genuine covered Jacobian data derive the actual cleared polynomial image floor.

The retained tangent expression, parameter map, original composition
realization and common-denominator cache are independent supplied objects
with exact construction provenance. Positive determinant and raw denominator
floors concern those actual owners; the vector norm bound is derived from
the original Jacobian action before square-clearing is paid.
-/
theorem image_floor {map : RationalMap} (expressions : Expressions map) (box : Box)
    (base first last : Canonical) (vector : Point Rational)
    (baseInside : box.Contains base) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (direction inner result : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource result)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates)
    (denominatorFloor determinantFloor vectorFloor upper : Rational) :
    0 < denominatorFloor → 0 < determinantFloor → 0 < vectorFloor → 0 < upper →
    vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2 →
    Bounds expressions box determinantFloor upper →
    (∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) →
    ImageFloor (coordinates 0) (coordinates 1) Box.unit
      (denominatorFloor ^ 2 * (determinantFloor * vectorFloor / upper)) := by
  intro denominatorPositive determinantPositive vectorPositive upperPositive vectorLower bounds denominatorLower
  cases directionOriginal
  cases innerOriginal
  intro parameters unit
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  let point := Contraction.point base first last parameters
  let target : Point Rational := ⟨point.re, point.im⟩
  have inside := Contraction.inside box base first last baseInside firstInside lastInside parameters unit
  have supplied := bounds point inside
  have pointReading : (Contraction.map base first last).eval input = target :=
    Contraction.eval base first last parameters
  have innerDefined := Contraction.defined base first last input
  have directionDefined : (expressions.tangent vector).Defined ((Contraction.map base first last).eval input) := by
    rewrite [pointReading]
    exact expressions.tangent_defined vector target supplied.1
  have resultDefined := actual.defined input innerDefined directionDefined
  have reading := (actual.eval input innerDefined directionDefined).trans
    ((congrArg (expressions.tangent vector).eval pointReading).trans
      (expressions.tangent_eval vector target supplied.1))
  have paid := Point.Vector.transform_normSq_lower
    (Matrix2.RationalFunctions.eval (environment target) expressions.jacobian) vector
    vectorFloor determinantFloor upper vectorPositive.le vectorLower supplied.2.1 upperPositive supplied.2.2
  have retained := congrArg (fun value : Point Rational => value.x ^ 2 + value.y ^ 2) reading
  have trueNorm := paid.trans_eq retained.symm
  change determinantFloor * vectorFloor / upper ≤
    (environment result 0).eval (environment input) ^ 2 +
      (environment result 1).eval (environment input) ^ 2 at trueNorm
  have defined : source.Defined (environment input) := ⟨resultDefined.1, resultDefined.2⟩
  have cleared := source.squareCoordinates_normSq_lower (environment input) defined denominatorFloor
    (determinantFloor * vectorFloor / upper) denominatorPositive.le
    (Field.div_pos_direct (Arithmetic.mul_pos_direct determinantPositive vectorPositive) upperPositive).le
    (denominatorLower parameters unit) trueNorm
  have kept := congrArg (fun retained : VectorData (Sparse Rational 2) 2 =>
    (retained 0).eval (environment input) ^ 2 + (retained 1).eval (environment input) ^ 2) coordinatesOriginal
  exact cleared.trans_eq kept.symm

/-- Prepare the original scan grid from the same retained Jacobian contraction and exact polynomial caches.

All actual source/target map and clearing parents remain supplied. Both
Horner bounds and coordinates are captured by the original grid builder;
only genuine uniform determinant, coefficient, tangent and raw denominator
bounds are used to derive its positive floor. No scan or turn is supplied.
-/
@[expose] def prepare {map : RationalMap} (expressions : Expressions map) (box : Box)
    (base first last : Canonical) (vector : Point Rational)
    (baseInside : box.Contains base) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (direction inner result : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource result)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound)
    (denominatorFloor determinantFloor vectorFloor upper : Rational) :
    0 < denominatorFloor → 0 < determinantFloor → 0 < vectorFloor → 0 < upper →
    vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2 →
    Bounds expressions box determinantFloor upper →
    (∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) →
    {retained : Prepared Box.unit (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
      (denominatorFloor ^ 2 * (determinantFloor * vectorFloor / upper)) // CanonicalVertices retained} :=
  fun denominatorPositive determinantPositive vectorPositive upperPositive vectorLower bounds denominatorLower =>
  let positive := floor_positive denominatorFloor determinantFloor vectorFloor upper denominatorPositive
    determinantPositive vectorPositive upperPositive
  let uniform := image_floor expressions box base first last vector baseInside firstInside lastInside
    direction inner result directionOriginal innerOriginal innerSource actual source coordinates coordinatesOriginal
    denominatorFloor determinantFloor vectorFloor upper denominatorPositive determinantPositive vectorPositive
    upperPositive vectorLower bounds denominatorLower
  let prepared := ofBounds Box.unit (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq (denominatorFloor ^ 2 * (determinantFloor * vectorFloor / upper)) positive uniform
  ⟨prepared, ofBounds_vertices Box.unit (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq (denominatorFloor ^ 2 * (determinantFloor * vectorFloor / upper)) positive uniform⟩

/-- The supplied variable-vector Jacobian expression has its actual squared-clearing image reading.

Both point and vector maps remain original retained parents. Their genuine
domains and literal coefficient-construction equality derive the exact
polynomial image without any supplied tangent, turn or source relation.
-/
theorem along_image_value {map : RationalMap} (expressions : Expressions map)
    (points vectors result : RationalMap) (original : result = expressions.tangentAlong points vectors)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates) (parameters : Canonical)
    (pointsDefined : points.Defined (⟨parameters.re, parameters.im⟩ : Point Rational))
    (vectorsDefined : vectors.Defined (⟨parameters.re, parameters.im⟩ : Point Rational))
    (defined : map.Defined (points.eval ⟨parameters.re, parameters.im⟩)) :
    image (coordinates 0) (coordinates 1) parameters =
      Point.Vector.scale
        (source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)
        (Point.Vector.transform
          (Matrix2.RationalFunctions.eval
            (environment (points.eval ⟨parameters.re, parameters.im⟩)) expressions.jacobian)
          (vectors.eval ⟨parameters.re, parameters.im⟩)) := by
  cases original
  cases coordinatesOriginal
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  have resultDefined := expressions.tangentAlong_defined points vectors input pointsDefined vectorsDefined defined
  have reading := expressions.tangentAlong_eval points vectors input pointsDefined vectorsDefined defined
  have cleared : image (source.squareCoordinates 0) (source.squareCoordinates 1) parameters =
      Point.Vector.scale (source.denominator.eval (environment input) ^ 2)
        ((expressions.tangentAlong points vectors).eval input) := by
    apply Point.ext
    · exact source.squareCoordinates_zero (environment input) ⟨resultDefined.1, resultDefined.2⟩
    · exact source.squareCoordinates_one (environment input) ⟨resultDefined.1, resultDefined.2⟩
  exact cleared.trans (congrArg (Point.Vector.scale (source.denominator.eval (environment input) ^ 2)) reading)

/-- The original variable-ray Jacobian image is its genuine squared-denominator scaling of the two endpoint actions.

The same retained point map, affine ray map, tangent contraction,
clearing source and polynomial coordinates remain supplied. Actual
Jacobian actions at that same defined source point derive the complete
affine vector image; no path, scanner or integral comparison is assumed.
-/
theorem along_image_affine {map : RationalMap} (expressions : Expressions map)
    (points vectors result : RationalMap) (original : result = expressions.tangentAlong points vectors)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates)
    (left right : Point Rational) (vectorsOriginal : vectors = Contraction.rays left right)
    (parameters : Canonical) (pointsDefined : points.Defined (⟨parameters.re, parameters.im⟩ : Point Rational))
    (defined : map.Defined (points.eval ⟨parameters.re, parameters.im⟩)) (first last : Point Rational)
    (leftReading : Point.Vector.transform
      (Matrix2.RationalFunctions.eval (environment (points.eval ⟨parameters.re, parameters.im⟩)) expressions.jacobian)
      left = first)
    (rightReading : Point.Vector.transform
      (Matrix2.RationalFunctions.eval (environment (points.eval ⟨parameters.re, parameters.im⟩)) expressions.jacobian)
      right = last) :
    image (coordinates 0) (coordinates 1) parameters =
      Point.Vector.scale (source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)
        ⟨first.x + parameters.im * (last.x - first.x), first.y + parameters.im * (last.y - first.y)⟩ := by
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  let matrix := Matrix2.RationalFunctions.eval (environment (points.eval input)) expressions.jacobian
  have vectorsDefined : vectors.Defined input := by
    rewrite [vectorsOriginal]
    exact Contraction.rays_defined left right input
  have rayReading : vectors.eval input =
      ⟨(1 - parameters.im) * left.x + parameters.im * right.x,
        (1 - parameters.im) * left.y + parameters.im * right.y⟩ := by
    rewrite [vectorsOriginal]
    exact Contraction.rays_eval left right input
  have actual := along_image_value expressions points vectors result original source coordinates coordinatesOriginal
    parameters pointsDefined vectorsDefined defined
  have leftX := congrArg (fun point : Point Rational => point.x) leftReading
  have leftY := congrArg (fun point : Point Rational => point.y) leftReading
  have rightX := congrArg (fun point : Point Rational => point.x) rightReading
  have rightY := congrArg (fun point : Point Rational => point.y) rightReading
  change matrix.a * left.x + matrix.b * left.y = first.x at leftX
  change matrix.c * left.x + matrix.d * left.y = first.y at leftY
  change matrix.a * right.x + matrix.b * right.y = last.x at rightX
  change matrix.c * right.x + matrix.d * right.y = last.y at rightY
  have linear : Point.Vector.transform matrix (vectors.eval input) =
      (⟨first.x + parameters.im * (last.x - first.x),
        first.y + parameters.im * (last.y - first.y)⟩ : Point Rational) := by
    rewrite [rayReading]
    apply Point.ext
    · change matrix.a * ((1 - parameters.im) * left.x + parameters.im * right.x) +
        matrix.b * ((1 - parameters.im) * left.y + parameters.im * right.y) = _
      rewrite [← leftX, ← rightX]
      ring1
    · change matrix.c * ((1 - parameters.im) * left.x + parameters.im * right.x) +
        matrix.d * ((1 - parameters.im) * left.y + parameters.im * right.y) = _
      rewrite [← leftY, ← rightY]
      ring1
  exact actual.trans (congrArg
    (Point.Vector.scale (source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2))
    linear)

/-- Genuine shared source-point and vector readings identify two independently retained cleared Jacobian fields.

The side keeps its original constant-vector composition and clearing
source. The corner keeps its actual point/vector maps, literal Jacobian
contraction and independent clearing source. Their true domains derive
positivity of BOTH raw denominator squares. The actual ratio transports
the fields without an assumed polynomial, scan, turn or source equality.
-/
theorem endpoint_image {map : RationalMap} (expressions : Expressions map)
    (base first last : Canonical) (vector : Point Rational)
    (direction inner side : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource side)
    (sideSource : Source (environment side)) (sideCoordinates : VectorData (Sparse Rational 2) 2)
    (sideOriginal : sideCoordinates = sideSource.squareCoordinates)
    (points vectors corner : RationalMap) (cornerOriginal : corner = expressions.tangentAlong points vectors)
    (cornerSource : Source (environment corner)) (cornerCoordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : cornerCoordinates = cornerSource.squareCoordinates)
    (sideParameters cornerParameters : Canonical)
    (pointsDefined : points.Defined (⟨cornerParameters.re, cornerParameters.im⟩ : Point Rational))
    (vectorsDefined : vectors.Defined (⟨cornerParameters.re, cornerParameters.im⟩ : Point Rational))
    (pointReading : points.eval ⟨cornerParameters.re, cornerParameters.im⟩ =
      (⟨(Contraction.point base first last sideParameters).re,
        (Contraction.point base first last sideParameters).im⟩ : Point Rational))
    (vectorReading : vectors.eval ⟨cornerParameters.re, cornerParameters.im⟩ = vector)
    (defined : map.Defined (points.eval ⟨cornerParameters.re, cornerParameters.im⟩)) :
    let ratio := cornerSource.denominator.eval
        (environment (⟨cornerParameters.re, cornerParameters.im⟩ : Point Rational)) ^ 2 /
      sideSource.denominator.eval (environment (⟨sideParameters.re, sideParameters.im⟩ : Point Rational)) ^ 2
    0 < ratio ∧ image (cornerCoordinates 0) (cornerCoordinates 1) cornerParameters =
      Point.Vector.scale ratio (image (sideCoordinates 0) (sideCoordinates 1) sideParameters) := by
  cases directionOriginal
  cases innerOriginal
  cases cornerOriginal
  let sideInput : Point Rational := ⟨sideParameters.re, sideParameters.im⟩
  let cornerInput : Point Rational := ⟨cornerParameters.re, cornerParameters.im⟩
  let sourcePoint : Point Rational := ⟨(Contraction.point base first last sideParameters).re,
    (Contraction.point base first last sideParameters).im⟩
  have sourceDefined : map.Defined sourcePoint := by
    have actualDefined := defined
    rewrite [pointReading] at actualDefined
    exact actualDefined
  have innerDefined := Contraction.defined base first last sideInput
  have innerValue : (Contraction.map base first last).eval sideInput = sourcePoint :=
    Contraction.eval base first last sideParameters
  have actionDefined : (expressions.tangent vector).Defined
      ((Contraction.map base first last).eval sideInput) := by
    rewrite [innerValue]
    exact expressions.tangent_defined vector sourcePoint sourceDefined
  have sideDefined := actual.defined sideInput innerDefined actionDefined
  have cornerDefined := expressions.tangentAlong_defined points vectors cornerInput
    pointsDefined vectorsDefined defined
  have sideNonzero := (sideSource.defined_iff (environment sideInput)).mp ⟨sideDefined.1, sideDefined.2⟩
  have cornerNonzero := (cornerSource.defined_iff (environment cornerInput)).mp
    ⟨cornerDefined.1, cornerDefined.2⟩
  have sidePositive := Arithmetic.exact_rational_sq_pos sideNonzero
  have cornerPositive := Arithmetic.exact_rational_sq_pos cornerNonzero
  constructor
  · exact Field.div_pos_direct cornerPositive sidePositive
  · have sideValue := image_value expressions base first last vector (expressions.tangent vector)
      (Contraction.map base first last) side rfl rfl innerSource actual sideSource sideCoordinates sideOriginal
      sideParameters sourceDefined
    have cornerValue := along_image_value expressions points vectors (expressions.tangentAlong points vectors) rfl
      cornerSource cornerCoordinates coordinatesOriginal cornerParameters pointsDefined vectorsDefined defined
    rewrite [pointReading, vectorReading] at cornerValue
    rewrite [sideValue, Point.Vector.scale_scale,
      Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ sidePositive.ne']
    exact cornerValue

/-- Genuine retained side/corner images give the positive ratio of their actual two clearing-denominator squares.

Both original maps, composition witnesses, source caches, polynomial
coordinates and independent comparisons remain supplied. True parameter,
vector and domain readbacks derive reflected whole-path scaling; no turn,
raw count or proposed balance is an input.
-/
theorem endpoint_scaled {map : RationalMap} (expressions : Expressions map)
    (base first last : Canonical) (vector : Point Rational)
    (direction inner side : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource side)
    (sideSource : Source (environment side)) (sideCoordinates : VectorData (Sparse Rational 2) 2)
    (sideOriginal : sideCoordinates = sideSource.squareCoordinates)
    (points vectors corner : RationalMap) (cornerOriginal : corner = expressions.tangentAlong points vectors)
    (cornerSource : Source (environment corner)) (cornerCoordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : cornerCoordinates = cornerSource.squareCoordinates)
    {sideEdge cornerEdge : PolynomialEdge}
    (_sideComparison : Winding.Comparison sideEdge (1 : Rational))
    (cornerComparison : Winding.Comparison cornerEdge (1 : Rational))
    (origin : Rational) (sideParameters cornerParameters : Rational → Canonical)
    (sideValue : ∀ time, cornerComparison.interval.Contains time →
      value sideEdge (1 : Rational) (origin - time) =
        let point := image (sideCoordinates 0) (sideCoordinates 1) (sideParameters time)
        (⟨point.x, point.y⟩ : Pair Rational 1))
    (cornerValue : ∀ time, cornerComparison.interval.Contains time →
      value cornerEdge (1 : Rational) time =
        let point := image (cornerCoordinates 0) (cornerCoordinates 1) (cornerParameters time)
        (⟨point.x, point.y⟩ : Pair Rational 1))
    (pointsDefined : ∀ time, cornerComparison.interval.Contains time →
      points.Defined (⟨(cornerParameters time).re, (cornerParameters time).im⟩ : Point Rational))
    (vectorsDefined : ∀ time, cornerComparison.interval.Contains time →
      vectors.Defined (⟨(cornerParameters time).re, (cornerParameters time).im⟩ : Point Rational))
    (pointReading : ∀ time, cornerComparison.interval.Contains time →
      points.eval ⟨(cornerParameters time).re, (cornerParameters time).im⟩ =
        (⟨(Contraction.point base first last (sideParameters time)).re,
          (Contraction.point base first last (sideParameters time)).im⟩ : Point Rational))
    (vectorReading : ∀ time, cornerComparison.interval.Contains time →
      vectors.eval ⟨(cornerParameters time).re, (cornerParameters time).im⟩ = vector)
    (defined : ∀ time, cornerComparison.interval.Contains time →
      map.Defined (points.eval ⟨(cornerParameters time).re, (cornerParameters time).im⟩)) :
    let ratio := fun time => cornerSource.denominator.eval
      (environment (⟨(cornerParameters time).re, (cornerParameters time).im⟩ : Point Rational)) ^ 2 /
        sideSource.denominator.eval
          (environment (⟨(sideParameters time).re, (sideParameters time).im⟩ : Point Rational)) ^ 2
    ∀ time, cornerComparison.interval.Contains time →
      0 < ratio time ∧ value cornerEdge (1 : Rational) time =
        Pair.scale (ratio time) (value sideEdge (1 : Rational) (origin - time)) := by
  intro ratio time inside
  have retained := endpoint_image expressions base first last vector direction inner side directionOriginal
    innerOriginal innerSource actual sideSource sideCoordinates sideOriginal points vectors corner cornerOriginal
    cornerSource cornerCoordinates coordinatesOriginal (sideParameters time) (cornerParameters time)
    (pointsDefined time inside) (vectorsDefined time inside) (pointReading time inside)
    (vectorReading time inside) (defined time inside)
  refine ⟨retained.1, ?_⟩
  rewrite [sideValue time inside, cornerValue time inside]
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) retained.2

/-- Genuine source-point and tangent incidence derives both reflected scan readings at a Jacobian seam.

The side and corner keep their original rational expressions, clearing
sources, polynomial coordinates and independent comparisons. Their actual
whole-path image readbacks and genuine source domains derive the positive
ratio of both raw denominator squares. Original cover reflection then
preserves the complete signed turn, cut phases and factor-four raw index;
no path turn, winding or field equality is supplied.
-/
theorem endpoint_readings {map : RationalMap} (expressions : Expressions map)
    (base first last : Canonical) (vector : Point Rational)
    (direction inner side : RationalMap)
    (directionOriginal : direction = expressions.tangent vector)
    (innerOriginal : inner = Contraction.map base first last)
    (innerSource : Source (environment inner)) (actual : MapRealization direction inner innerSource side)
    (sideSource : Source (environment side)) (sideCoordinates : VectorData (Sparse Rational 2) 2)
    (sideOriginal : sideCoordinates = sideSource.squareCoordinates)
    (points vectors corner : RationalMap) (cornerOriginal : corner = expressions.tangentAlong points vectors)
    (cornerSource : Source (environment corner)) (cornerCoordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : cornerCoordinates = cornerSource.squareCoordinates)
    {sideEdge cornerEdge : PolynomialEdge}
    (sideComparison : Winding.Comparison sideEdge (1 : Rational))
    (cornerComparison : Winding.Comparison cornerEdge (1 : Rational)) :
    ∀ (origin : Rational) (sideParameters cornerParameters : Rational → Canonical),
    origin - cornerComparison.interval.lower = sideComparison.interval.upper →
    origin - cornerComparison.interval.upper = sideComparison.interval.lower →
    (∀ time, cornerComparison.interval.Contains time →
      value sideEdge (1 : Rational) (origin - time) =
        let point := image (sideCoordinates 0) (sideCoordinates 1) (sideParameters time)
        (⟨point.x, point.y⟩ : Pair Rational 1)) →
    (∀ time, cornerComparison.interval.Contains time →
      value cornerEdge (1 : Rational) time =
        let point := image (cornerCoordinates 0) (cornerCoordinates 1) (cornerParameters time)
        (⟨point.x, point.y⟩ : Pair Rational 1)) →
    (∀ time, cornerComparison.interval.Contains time →
      points.Defined (⟨(cornerParameters time).re, (cornerParameters time).im⟩ : Point Rational)) →
    (∀ time, cornerComparison.interval.Contains time →
      vectors.Defined (⟨(cornerParameters time).re, (cornerParameters time).im⟩ : Point Rational)) →
    (∀ time, cornerComparison.interval.Contains time →
      points.eval ⟨(cornerParameters time).re, (cornerParameters time).im⟩ =
        (⟨(Contraction.point base first last (sideParameters time)).re,
          (Contraction.point base first last (sideParameters time)).im⟩ : Point Rational)) →
    (∀ time, cornerComparison.interval.Contains time →
      vectors.eval ⟨(cornerParameters time).re, (cornerParameters time).im⟩ = vector) →
    (∀ time, cornerComparison.interval.Contains time →
      map.Defined (points.eval ⟨(cornerParameters time).re, (cornerParameters time).im⟩)) →
    cornerComparison.traversal.turn = sideComparison.traversal.turn.inverse ∧
      cornerEdge.doubledWinding = -sideEdge.doubledWinding := by
  intro origin sideParameters cornerParameters initial terminal sideValue cornerValue
    pointsDefined vectorsDefined pointReading vectorReading defined
  let ratio := fun time => cornerSource.denominator.eval
    (environment (⟨(cornerParameters time).re, (cornerParameters time).im⟩ : Point Rational)) ^ 2 /
      sideSource.denominator.eval
        (environment (⟨(sideParameters time).re, (sideParameters time).im⟩ : Point Rational)) ^ 2
  have geometric := endpoint_scaled expressions base first last vector direction inner side directionOriginal
    innerOriginal innerSource actual sideSource sideCoordinates sideOriginal points vectors corner cornerOriginal
    cornerSource cornerCoordinates coordinatesOriginal sideComparison cornerComparison origin
    sideParameters cornerParameters sideValue cornerValue pointsDefined vectorsDefined pointReading vectorReading
    defined
  exact ⟨sideComparison.turn_eq_inverse_of_reflected_scale cornerComparison origin ratio initial terminal
      (fun time inside => (geometric time inside).1) (fun time inside => (geometric time inside).2),
    sideComparison.raw_eq_neg_of_reflected_scale cornerComparison origin ratio initial terminal
      (fun time inside => (geometric time inside).1) (fun time inside => (geometric time inside).2)⟩

namespace Corner

/-- The same retained base matrix sends an actual corner-ray field to its affine endpoint images.

The original point map contracts the corner vertex to the actual source
base. Its retained ray map, Jacobian contraction and clearing source give
the affine reading using that same cached matrix, without a scanner or
proposed reference turn.
-/
theorem base_image {map : RationalMap} (expressions : Expressions map)
    (base vertex : Canonical) (left right : Point Rational) (points vectors result : RationalMap)
    (pointsOriginal : points = Contraction.map base vertex vertex)
    (vectorsOriginal : vectors = Contraction.rays left right)
    (original : result = expressions.tangentAlong points vectors)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates) (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational)) (time : Rational) :
    image (coordinates 0) (coordinates 1) ⟨0, time⟩ =
      let first := Point.Vector.transform matrix left
      let last := Point.Vector.transform matrix right
      Point.Vector.scale (source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) ^ 2)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
  have pointsDefined : points.Defined (⟨0, time⟩ : Point Rational) := by
    rewrite [pointsOriginal]
    exact Contraction.defined base vertex vertex ⟨0, time⟩
  have pointReading : points.eval (⟨0, time⟩ : Point Rational) = (⟨base.re, base.im⟩ : Point Rational) := by
    rewrite [pointsOriginal, Contraction.eval base vertex vertex (⟨0, time⟩ : Canonical), Contraction.initial]
    rfl
  have domain : map.Defined (points.eval ⟨0, time⟩) := pointReading.symm ▸ defined
  apply along_image_affine expressions points vectors result original source coordinates coordinatesOriginal
    left right vectorsOriginal ⟨0, time⟩ pointsDefined domain
    (Point.Vector.transform matrix left) (Point.Vector.transform matrix right)
  · rewrite [pointReading, ← matrixOriginal]
    rfl
  · rewrite [pointReading, ← matrixOriginal]
    rfl

/-- The actual Jacobian-domain corner strip inherits a genuine squared floor from its original two rays.

The retained source contraction follows the box segment from the original
base to the actual corner vertex. The second parameter interpolates the
same two noncollinear rays. Uniform original determinant/entry and raw
common-denominator floors, together with the original affine ray floor,
derive clearance; no identity-to-matrix interpolation or desired turn is
assumed.
-/
theorem image_floor {map : RationalMap} (expressions : Expressions map) (box : Box)
    (base vertex : Canonical) (left right : Point Rational)
    (baseInside : box.Contains base) (vertexInside : box.Contains vertex)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (points vectors result : RationalMap)
    (pointsOriginal : points = Contraction.map base vertex vertex)
    (vectorsOriginal : vectors = Contraction.rays left right)
    (resultOriginal : result = expressions.tangentAlong points vectors)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates)
    (denominatorFloor determinantFloor upper : Rational)
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (upperPositive : 0 < upper) (bounds : Bounds expressions box determinantFloor upper)
    (denominatorLower : ∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) :
    ImageFloor (coordinates 0) (coordinates 1) Box.unit
      (denominatorFloor ^ 2 * (determinantFloor * Point.Vector.affineNormSqFloor left right / upper)) := by
  cases pointsOriginal
  cases vectorsOriginal
  cases resultOriginal
  intro parameters unit
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  let point := Contraction.point base vertex vertex parameters
  let target : Point Rational := ⟨point.re, point.im⟩
  have pointReading : (Contraction.map base vertex vertex).eval input = target :=
    Contraction.eval base vertex vertex parameters
  have inside := Contraction.inside box base vertex vertex baseInside vertexInside vertexInside parameters unit
  have supplied := bounds point inside
  have defined : map.Defined ((Contraction.map base vertex vertex).eval input) := by
    rewrite [pointReading]
    exact supplied.1
  have pointsDefined := Contraction.defined base vertex vertex input
  have vectorsDefined := Contraction.rays_defined left right input
  have resultDefined := expressions.tangentAlong_defined _ _ input pointsDefined vectorsDefined defined
  have reading := expressions.tangentAlong_eval _ _ input pointsDefined vectorsDefined defined
  have rays := Contraction.rays_eval left right input
  have vectorLower : Point.Vector.affineNormSqFloor left right ≤
      ((Contraction.rays left right).eval input).x ^ 2 +
        ((Contraction.rays left right).eval input).y ^ 2 :=
    (Point.Vector.affine_normSq_lower left right parameters.im).trans_eq
      (congrArg (fun vector : Point Rational => vector.x ^ 2 + vector.y ^ 2) rays).symm
  have rayPositive := Point.Vector.affineNormSqFloor_pos left right noncollinear
  have paid := Point.Vector.transform_normSq_lower
    (Matrix2.RationalFunctions.eval (environment target) expressions.jacobian)
    ((Contraction.rays left right).eval input) (Point.Vector.affineNormSqFloor left right)
    determinantFloor upper rayPositive.le vectorLower supplied.2.1 upperPositive supplied.2.2
  rewrite [pointReading] at reading
  have actualNorm := paid.trans_eq
    (congrArg (fun vector : Point Rational => vector.x ^ 2 + vector.y ^ 2) reading).symm
  change determinantFloor * Point.Vector.affineNormSqFloor left right / upper ≤
    (environment (expressions.tangentAlong _ _) 0).eval (environment input) ^ 2 +
      (environment (expressions.tangentAlong _ _) 1).eval (environment input) ^ 2 at actualNorm
  have cleared := source.squareCoordinates_normSq_lower (environment input) ⟨resultDefined.1, resultDefined.2⟩
    denominatorFloor (determinantFloor * Point.Vector.affineNormSqFloor left right / upper)
    denominatorPositive.le
    (Field.div_pos_direct (Arithmetic.mul_pos_direct determinantPositive rayPositive) upperPositive).le
    (denominatorLower parameters unit) actualNorm
  have retained := congrArg (fun tables : VectorData (Sparse Rational 2) 2 =>
    (tables 0).eval (environment input) ^ 2 + (tables 1).eval (environment input) ^ 2) coordinatesOriginal
  exact cleared.trans_eq retained.symm

/-- Construct the original corner grid from the SAME supplied variable-vector Jacobian field and finite caches.

The original ray and source maps, literal field result, shared clearing
source and two coordinate/Horner banks remain supplied. Genuine covered
Jacobian bounds and actual raw denominator floors pay the original affine
ray floor before the original grid builder runs once.
-/
@[expose] def prepare {map : RationalMap} (expressions : Expressions map) (box : Box)
    (base vertex : Canonical) (left right : Point Rational)
    (baseInside : box.Contains base) (vertexInside : box.Contains vertex)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (points vectors result : RationalMap)
    (pointsOriginal : points = Contraction.map base vertex vertex)
    (vectorsOriginal : vectors = Contraction.rays left right)
    (resultOriginal : result = expressions.tangentAlong points vectors)
    (source : Source (environment result)) (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = source.squareCoordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound)
    (denominatorFloor determinantFloor upper : Rational) :
    0 < denominatorFloor → 0 < determinantFloor → 0 < upper →
    Bounds expressions box determinantFloor upper →
    (∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) →
    {retained : Prepared Box.unit (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
      (denominatorFloor ^ 2 * (determinantFloor * Point.Vector.affineNormSqFloor left right / upper)) //
      CanonicalVertices retained} :=
  fun denominatorPositive determinantPositive upperPositive bounds denominatorLower =>
  let rayPositive := Point.Vector.affineNormSqFloor_pos left right noncollinear
  let positive := floor_positive denominatorFloor determinantFloor (Point.Vector.affineNormSqFloor left right) upper
    denominatorPositive determinantPositive rayPositive upperPositive
  let uniform := image_floor expressions box base vertex left right baseInside vertexInside noncollinear
    points vectors result pointsOriginal vectorsOriginal resultOriginal source coordinates coordinatesOriginal
    denominatorFloor determinantFloor upper denominatorPositive determinantPositive upperPositive
    bounds denominatorLower
  let retained := ofBounds Box.unit (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq _ positive uniform
  ⟨retained, ofBounds_vertices Box.unit (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq _ positive uniform⟩

end Corner

set_option genInjectivity false in
/-- Retained shared clearing source, squared polynomial coordinates and unit-box Horner bounds for one rational map. -/
structure ClearedCache (result : RationalMap) where
  /-- Read the original shared clearing bank indexed by the retained map. -/
  source : Source (environment result)
  /-- Read the same two retained squared-clearing polynomial coordinates. -/
  coordinates : VectorData (Sparse Rational 2) 2
  /-- The retained coordinate pair comes from the same original clearing bank. -/
  coordinates_eq : coordinates = source.squareCoordinates
  /-- Read the original horizontal Horner bank without recomputing its coefficient traversal. -/
  horizontalBounds : Horner
  /-- The retained horizontal bound uses its same actual coordinate and unit-box budget. -/
  horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound
  /-- Read the original vertical Horner bank without recomputing its coefficient traversal. -/
  verticalBounds : Horner
  /-- The retained vertical bound uses its same actual coordinate and unit-box budget. -/
  vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound

set_option genInjectivity false in
/-- The original cache structure for a covered Jacobian contraction along one actual source edge.

The structure retains its actual tangent and source maps, one source-clearing
bank, the guarded composition realization, one resulting clearing bank,
the squared polynomial coordinates and their two Horner bounds. Every
construction equation refers to those same original objects. It is a view
of the existing map, realization, source and coefficient owners, rather
than a replacement path or frame certificate.
-/
structure Contraction {map : RationalMap} (expressions : Expressions map)
    (base first last : Canonical) (vector : Point Rational) where
  /-- Read the same retained original Jacobian-vector expression. -/
  direction : RationalMap
  /-- The retained direction has its actual original Jacobian-vector constructor. -/
  direction_eq : direction = expressions.tangent vector
  /-- Read the same retained original radial source-point map. -/
  points : RationalMap
  /-- The retained point map has its actual original radial source-edge constructor. -/
  points_eq : points = RationalMap.Contraction.map base first last
  /-- Read the original clearing bank indexed by the same retained source-point map. -/
  parameterSource : Source (environment points)
  /-- Read the original guarded result and its complete same-parent composition realization. -/
  composition : Σ result : RationalMap, MapRealization direction points parameterSource result
  /-- Retained clearing bank, squared polynomial coordinates and unit-box Horner bounds for the composed map. -/
  cleared : ClearedCache composition.1

namespace Contraction

variable {map : RationalMap} {expressions : Expressions map}
variable {base first last : Canonical} {vector : Point Rational}

/-- Read the original clearing bank indexed by the retained composition result. -/
abbrev source (actual : Contraction expressions base first last vector) :
    Source (environment actual.composition.1) :=
  actual.cleared.source

/-- Read the same two retained squared-clearing polynomial coordinates. -/
abbrev coordinates (actual : Contraction expressions base first last vector) :
    VectorData (Sparse Rational 2) 2 :=
  actual.cleared.coordinates

/-- Read the original horizontal Horner bank without recomputing its coefficient traversal. -/
abbrev horizontalBounds (actual : Contraction expressions base first last vector) : Horner :=
  actual.cleared.horizontalBounds

/-- Read the original vertical Horner bank without recomputing its coefficient traversal. -/
abbrev verticalBounds (actual : Contraction expressions base first last vector) : Horner :=
  actual.cleared.verticalBounds

/-- The retained direction has its actual original Jacobian-vector constructor. -/
theorem direction_original (actual : Contraction expressions base first last vector) :
    actual.direction = expressions.tangent vector :=
  actual.direction_eq

/-- The retained point map has its actual original radial source-edge constructor. -/
theorem points_original (actual : Contraction expressions base first last vector) :
    actual.points = RationalMap.Contraction.map base first last :=
  actual.points_eq

/-- The retained coordinate pair comes from the same original result clearing bank. -/
theorem coordinates_original (actual : Contraction expressions base first last vector) :
    actual.coordinates = actual.source.squareCoordinates :=
  actual.cleared.coordinates_eq

/-- The retained horizontal bound uses its same actual coordinate and unit-box budget. -/
theorem horizontal_original (actual : Contraction expressions base first last vector) :
    actual.horizontalBounds = Sparse.Bounds.bounds (actual.coordinates 0) Box.unit.normSqBound :=
  actual.cleared.horizontal_eq

/-- The retained vertical bound uses its same actual coordinate and unit-box budget. -/
theorem vertical_original (actual : Contraction expressions base first last vector) :
    actual.verticalBounds = Sparse.Bounds.bounds (actual.coordinates 1) Box.unit.normSqBound :=
  actual.cleared.vertical_eq

/-- Construct the original contraction from its retained direction, radial point map and point-clearing source.

Both maps keep their exact original constructor identities. The supplied
point-clearing source remains indexed by that same map. Only the missing
guarded composition, resulting source, squared coordinates and two
Horner banks are built; the original point map and clearing bank are
adopted without replay.
-/
@[expose] def ofPointCaches (expressions : Expressions map) (base first last : Canonical) (vector : Point Rational)
    (direction : RationalMap) (directionOriginal : direction = expressions.tangent vector)
    (points : RationalMap) (pointsOriginal : points = RationalMap.Contraction.map base first last)
    (parameterSource : Source (environment points)) : Contraction expressions base first last vector :=
  let composition := MapRealization.ofMaps direction points parameterSource
  let source := Source.ofCoordinates (environment composition.1)
  let coordinates := source.squareCoordinates
  let horizontal := Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound
  let vertical := Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound
  ⟨direction, directionOriginal, points, pointsOriginal, parameterSource, composition,
    ⟨source, coordinates, rfl, horizontal, rfl, vertical, rfl⟩⟩

/-- Construct an original contraction from its same retained Jacobian-vector expression.

The supplied direction keeps its genuine tangent constructor identity.
Only the actual edge's point map, guarded clearing, composition,
coordinate and Horner caches are computed here; a finite bank can share
one direction before constructing its independent edge tuples.
-/
@[expose] def ofDirection (expressions : Expressions map) (base first last : Canonical) (vector : Point Rational)
    (direction : RationalMap) (directionOriginal : direction = expressions.tangent vector) :
    Contraction expressions base first last vector :=
  let points := RationalMap.Contraction.map base first last
  let parameterSource := Source.ofCoordinates (environment points)
  ofPointCaches expressions base first last vector direction directionOriginal points rfl parameterSource

/-- Construct the original contraction and all of its missing clearing and coefficient caches once.

The original tangent map is computed once and passed to the same
supplied-direction branch. The source point follows the actual affine
edge radially from the retained base; both guarded compositions retain
one source bank and the resulting squared coordinates and Horner bounds.
-/
def ofMap (expressions : Expressions map) (base first last : Canonical) (vector : Point Rational) :
    Contraction expressions base first last vector :=
  ofDirection expressions base first last vector (expressions.tangent vector) rfl

/-- The constructor's private implementation reads its supplied direction field. -/
private theorem ofDirection_direction_impl (expressions : Expressions map) (base first last : Canonical)
    (vector : Point Rational) (direction : RationalMap)
    (directionOriginal : direction = expressions.tangent vector) :
    (ofDirection expressions base first last vector direction directionOriginal).direction = direction := rfl

/-- The supplied-direction constructor returns that same retained direction payload. -/
theorem ofDirection_direction (expressions : Expressions map) (base first last : Canonical)
    (vector : Point Rational) (direction : RationalMap)
    (directionOriginal : direction = expressions.tangent vector) :
    (ofDirection expressions base first last vector direction directionOriginal).direction = direction :=
  ofDirection_direction_impl expressions base first last vector direction directionOriginal

/-- The supplied-point constructor privately retains all three original map and source payloads. -/
private theorem ofPointCaches_readback_impl (expressions : Expressions map) (base first last : Canonical)
    (vector : Point Rational) (direction : RationalMap) (directionOriginal : direction = expressions.tangent vector)
    (points : RationalMap) (pointsOriginal : points = RationalMap.Contraction.map base first last)
    (parameterSource : Source (environment points)) :
    (ofPointCaches expressions base first last vector direction directionOriginal points pointsOriginal
      parameterSource).direction = direction ∧
    (ofPointCaches expressions base first last vector direction directionOriginal points pointsOriginal
      parameterSource).points = points ∧
    HEq (ofPointCaches expressions base first last vector direction directionOriginal points pointsOriginal
      parameterSource).parameterSource parameterSource := ⟨rfl, rfl, HEq.rfl⟩

/-- The supplied-point constructor retains its same actual Jacobian-vector map. -/
theorem ofPointCaches_direction (expressions : Expressions map) (base first last : Canonical)
    (vector : Point Rational) (direction : RationalMap) (directionOriginal : direction = expressions.tangent vector)
    (points : RationalMap) (pointsOriginal : points = RationalMap.Contraction.map base first last)
    (parameterSource : Source (environment points)) :
    (ofPointCaches expressions base first last vector direction directionOriginal points pointsOriginal
      parameterSource).direction = direction :=
  (ofPointCaches_readback_impl expressions base first last vector direction directionOriginal points pointsOriginal
    parameterSource).1

/-- The supplied-point constructor returns its exact same original radial point-map payload. -/
theorem ofPointCaches_points (expressions : Expressions map) (base first last : Canonical)
    (vector : Point Rational) (direction : RationalMap) (directionOriginal : direction = expressions.tangent vector)
    (points : RationalMap) (pointsOriginal : points = RationalMap.Contraction.map base first last)
    (parameterSource : Source (environment points)) :
    (ofPointCaches expressions base first last vector direction directionOriginal points pointsOriginal
      parameterSource).points = points :=
  (ofPointCaches_readback_impl expressions base first last vector direction directionOriginal points pointsOriginal
    parameterSource).2.1

/-- The supplied-point constructor keeps the same complete clearing source through its exact retained point index. -/
theorem ofPointCaches_parameterSource (expressions : Expressions map) (base first last : Canonical)
    (vector : Point Rational) (direction : RationalMap) (directionOriginal : direction = expressions.tangent vector)
    (points : RationalMap) (pointsOriginal : points = RationalMap.Contraction.map base first last)
    (parameterSource : Source (environment points)) :
    HEq (ofPointCaches expressions base first last vector direction directionOriginal points pointsOriginal
      parameterSource).parameterSource parameterSource :=
  (ofPointCaches_readback_impl expressions base first last vector direction directionOriginal points pointsOriginal
    parameterSource).2.2

/-- Actual original map definedness excludes zero in the same retained contraction clearing denominator.

The source contraction is polynomial and remains defined. The retained
Jacobian-vector expression and its genuine guarded realization transport
the original target domain to both result coordinates; their original
shared clearing certificate gives the denominator conclusion.
-/
theorem denominator_ne_zero (actual : Contraction expressions base first last vector) (parameters : Canonical)
    (defined : map.Defined (⟨(RationalMap.Contraction.point base first last parameters).re,
      (RationalMap.Contraction.point base first last parameters).im⟩ : Point Rational)) :
    actual.source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ≠ 0 := by
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  have pointsDefined : actual.points.Defined input := by
    rewrite [actual.points_original]
    exact RationalMap.Contraction.defined base first last input
  have pointReading : actual.points.eval input =
      (⟨(RationalMap.Contraction.point base first last parameters).re,
        (RationalMap.Contraction.point base first last parameters).im⟩ : Point Rational) := by
    rewrite [actual.points_original]
    exact RationalMap.Contraction.eval base first last parameters
  have directionDefined : actual.direction.Defined (actual.points.eval input) := by
    rewrite [actual.direction_original, pointReading]
    exact expressions.tangent_defined vector _ defined
  have resultDefined := actual.composition.2.defined input pointsDefined directionDefined
  exact (actual.source.defined_iff (environment input)).mp resultDefined

/-- Genuine unit lower bounds on the original tangent denominators persist through the retained contraction.

The actual point contraction has polynomial coordinates with denominator
one. Each supplied original composition realization transports its outer
nonnegative denominator lower bound; the same result clearing bank then
multiplies those two retained coordinate denominators.
-/
theorem denominator_lower (actual : Contraction expressions base first last vector) (parameters : Canonical)
    (lower : ∀ axis : Fin 2, 1 ≤ (environment actual.direction axis).denominator.eval
      (environment (actual.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) :
    1 ≤ actual.source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) := by
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  have pointLower (axis : Fin 2) : 1 ≤ (environment actual.points axis).denominator.eval (environment input) := by
    rewrite [actual.points_original, RationalMap.Contraction.denominator]
    exact Basic.le_refl _
  have firstReading := Sparse.eval_congr actual.direction.x.denominator _ _
    (fun axis => (actual.points.coordinate_eval input axis).symm)
  have secondReading := Sparse.eval_congr actual.direction.y.denominator _ _
    (fun axis => (actual.points.coordinate_eval input axis).symm)
  have firstLower := (lower 0).trans_eq firstReading.symm
  have secondLower := (lower 1).trans_eq secondReading.symm
  have first := firstLower.trans (actual.composition.2.first.denominator_lower (environment input)
    pointLower ((by decide : (0 : Rational) ≤ 1).trans firstLower))
  have second := secondLower.trans (actual.composition.2.second.denominator_lower (environment input)
    pointLower ((by decide : (0 : Rational) ≤ 1).trans secondLower))
  have product := Arithmetic.mul_le_mul_direct first second (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans first)
  rewrite [show (1 : Rational) * 1 = 1 by decide] at product
  rewrite [actual.source.denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one]
  exact product

/-- The actual retained clearing denominator gives a strictly positive square on the original map domain. -/
theorem scale_positive (actual : Contraction expressions base first last vector) (parameters : Canonical)
    (defined : map.Defined (⟨(RationalMap.Contraction.point base first last parameters).re,
      (RationalMap.Contraction.point base first last parameters).im⟩ : Point Rational)) :
    0 < actual.source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 :=
  Arithmetic.exact_rational_sq_pos (actual.denominator_ne_zero parameters defined)

/-- The terminal side is the actual original Jacobian action along the same affine source edge.

The original composition and clearing identities give the complete curve
value, including the same retained squared denominator. Only definedness
at the actual original source point is required; no endpoint-only phase,
turn, source comparison or scanner equality is assumed.
-/
theorem terminal_image (actual : Contraction expressions base first last vector) (time : Rational)
    (defined : map.Defined (⟨(Affine.line first (last - first) time).re,
      (Affine.line first (last - first) time).im⟩ : Point Rational)) :
    image (actual.coordinates 0) (actual.coordinates 1) ⟨1, time⟩ =
      Point.Vector.scale
        (actual.source.denominator.eval (environment (⟨1, time⟩ : Point Rational)) ^ 2)
        (Point.Vector.transform
          (Matrix2.RationalFunctions.eval
            (environment (⟨(Affine.line first (last - first) time).re,
              (Affine.line first (last - first) time).im⟩ : Point Rational)) expressions.jacobian) vector) := by
  have domain : map.Defined (⟨(RationalMap.Contraction.point base first last ⟨1, time⟩).re,
      (RationalMap.Contraction.point base first last ⟨1, time⟩).im⟩ : Point Rational) := by
    rewrite [RationalMap.Contraction.terminal]
    exact defined
  have retained := Jacobian.image_value expressions base first last vector
    actual.direction actual.points actual.composition.1 actual.direction_original actual.points_original
    actual.parameterSource actual.composition.2 actual.source actual.coordinates actual.coordinates_original
    ⟨1, time⟩ domain
  rewrite [RationalMap.Contraction.terminal] at retained
  exact retained

/-- Prepare the original grid from the same retained contraction tuple and its genuine quantitative bounds.

The original covered map, source-edge endpoints and tangent norm bounds
supply the Jacobian floor. The independent raw denominator bound concerns
the tuple's actual retained result bank. The existing grid constructor
consumes those same maps, realization, coordinates and Horner banks; no
factory in the contraction tuple is replayed.
-/
@[expose] def prepare (actual : Contraction expressions base first last vector) (box : Box)
    (baseInside : box.Contains base) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (denominatorFloor determinantFloor vectorFloor upper : Rational)
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (vectorPositive : 0 < vectorFloor) (upperPositive : 0 < upper)
    (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2)
    (bounds : Bounds expressions box determinantFloor upper)
    (denominatorLower : ∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ actual.source.denominator.eval
        (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) :
    {retained : Prepared Box.unit (actual.coordinates 0) (actual.coordinates 1)
      actual.horizontalBounds actual.verticalBounds
      (denominatorFloor ^ 2 * (determinantFloor * vectorFloor / upper)) // CanonicalVertices retained} :=
  Jacobian.prepare expressions box base first last vector baseInside firstInside lastInside
    actual.direction actual.points actual.composition.1 actual.direction_original actual.points_original
    actual.parameterSource actual.composition.2 actual.source actual.coordinates actual.coordinates_original
    actual.horizontalBounds actual.verticalBounds actual.horizontal_original actual.vertical_original
    denominatorFloor determinantFloor vectorFloor upper denominatorPositive determinantPositive vectorPositive
    upperPositive vectorLower bounds denominatorLower

end Contraction

set_option genInjectivity false in
/-- The actual original radial corner field retains its point, ray, Jacobian and clearing coefficient caches.

This nominal structure keeps the original source vertex and both
ordered rays as indices. Its original maps, shared clearing source,
squared coordinates and Horner banks carry their literal construction
identities; no replacement path, frame or proposed winding is stored.
-/
structure Corner {map : RationalMap} (expressions : Expressions map) (base vertex : Canonical)
    (left right : Point Rational) where
  /-- Read the same original radial contraction point map. -/
  points : RationalMap
  /-- The cached point map keeps its original constant-vertex contraction constructor. -/
  points_eq : points = RationalMap.Contraction.map base vertex vertex
  /-- Read the same retained affine interpolation of the two original ordered rays. -/
  vectors : RationalMap
  /-- The cached ray map keeps its original ordered affine interpolation constructor. -/
  vectors_eq : vectors = RationalMap.Contraction.rays left right
  /-- Read the actual retained Jacobian action along those same point and ray maps. -/
  result : RationalMap
  /-- The retained result is the original Jacobian action on those same point and ray caches. -/
  result_eq : result = expressions.tangentAlong points vectors
  /-- Retained clearing bank, squared polynomial coordinates and unit-box Horner bounds for the corner field. -/
  cleared : ClearedCache result

namespace Corner

/-- Construct the original variable-ray corner field and all genuinely missing coefficient caches once.

The source contracts the same vertex to the supplied base while the
independent parameter interpolates the two original rays. One literal
Jacobian action supplies the same retained clearing source, both squared
coordinates and their two Horner banks; no scanner or reading is built.
-/
def ofRays {map : RationalMap} (expressions : Expressions map) (base vertex : Canonical)
    (left right : Point Rational) : Corner expressions base vertex left right :=
  let points := RationalMap.Contraction.map base vertex vertex
  let vectors := RationalMap.Contraction.rays left right
  let result := expressions.tangentAlong points vectors
  let source := Source.ofCoordinates (environment result)
  let coordinates := source.squareCoordinates
  let horizontal := Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound
  let vertical := Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound
  ⟨points, rfl, vectors, rfl, result, rfl, ⟨source, coordinates, rfl, horizontal, rfl, vertical, rfl⟩⟩

variable {map : RationalMap} {expressions : Expressions map} {base vertex : Canonical}
variable {left right : Point Rational}

/-- Read the original shared clearing source indexed by the retained Jacobian action. -/
abbrev source (actual : Corner expressions base vertex left right) : Source (environment actual.result) :=
  actual.cleared.source

/-- Read the same two original squared-clearing polynomial coordinates. -/
abbrev coordinates (actual : Corner expressions base vertex left right) :
    VectorData (Sparse Rational 2) 2 :=
  actual.cleared.coordinates

/-- Read the retained horizontal Horner coefficient bank. -/
abbrev horizontalBounds (actual : Corner expressions base vertex left right) : Horner :=
  actual.cleared.horizontalBounds

/-- Read the retained vertical Horner coefficient bank. -/
abbrev verticalBounds (actual : Corner expressions base vertex left right) : Horner :=
  actual.cleared.verticalBounds

/-- The cached point map keeps its original constant-vertex contraction constructor. -/
theorem points_original (actual : Corner expressions base vertex left right) :
    actual.points = RationalMap.Contraction.map base vertex vertex :=
  actual.points_eq

/-- The cached ray map keeps its original ordered affine interpolation constructor. -/
theorem vectors_original (actual : Corner expressions base vertex left right) :
    actual.vectors = RationalMap.Contraction.rays left right :=
  actual.vectors_eq

/-- The retained result is the original Jacobian action on those same point and ray caches. -/
theorem result_original (actual : Corner expressions base vertex left right) :
    actual.result = expressions.tangentAlong actual.points actual.vectors :=
  actual.result_eq

/-- The polynomial coordinates come from the same original retained clearing source. -/
theorem coordinates_original (actual : Corner expressions base vertex left right) :
    actual.coordinates = actual.source.squareCoordinates :=
  actual.cleared.coordinates_eq

/-- The retained horizontal bound has its exact original coordinate and unit-box budget. -/
theorem horizontal_original (actual : Corner expressions base vertex left right) :
    actual.horizontalBounds = Sparse.Bounds.bounds (actual.coordinates 0) Box.unit.normSqBound :=
  actual.cleared.horizontal_eq

/-- The retained vertical bound has its exact original coordinate and unit-box budget. -/
theorem vertical_original (actual : Corner expressions base vertex left right) :
    actual.verticalBounds = Sparse.Bounds.bounds (actual.coordinates 1) Box.unit.normSqBound :=
  actual.cleared.vertical_eq

open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The true corner clearing denominator is the product of all four original Jacobian entry denominators.

Both retained parameter maps have their original polynomial-coordinate
unit denominators. Literal quotient composition and the original ray
denominator laws therefore retain every Jacobian denominator factor,
without normalizing or rebuilding the supplied result or source.
-/
theorem denominator_value (actual : Corner expressions base vertex left right) (parameters : Canonical) :
    actual.source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) =
      let point := actual.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)
      (expressions.jacobian.a.denominator.eval (environment point) *
        expressions.jacobian.b.denominator.eval (environment point)) *
      (expressions.jacobian.c.denominator.eval (environment point) *
        expressions.jacobian.d.denominator.eval (environment point)) := by
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  have unit (axis : Fin 2) : (environment actual.points axis).denominator.eval (environment input) = 1 := by
    rewrite [actual.points_original]
    exact RationalMap.Contraction.denominator base vertex vertex input axis
  have rayUnit (axis : Fin 2) : (environment actual.vectors axis).denominator.eval (environment input) = 1 := by
    rewrite [actual.vectors_original]
    exact RationalMap.Contraction.rays_denominator left right input axis
  have entry (value : RationalFunction 2) :
      (value.compose (environment actual.points)).denominator.eval (environment input) =
        value.denominator.eval (environment (actual.points.eval input)) :=
    (value.compose_denominator_of_unit_coordinates (environment actual.points) (environment input) unit).trans
      (Sparse.eval_congr value.denominator _ _ (fun axis => (actual.points.coordinate_eval input axis).symm))
  have retained := expressions.tangentAlong_denominators actual.points actual.vectors input
  have first := rayUnit 0
  have last := rayUnit 1
  rewrite [Point.environment_zero] at first
  rewrite [Point.environment_one] at last
  rewrite [actual.source.denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one,
    actual.result_original, retained.1, retained.2, first, last, Fraction.Field.mul_one_direct,
    Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct,
    entry, entry, entry, entry]
  rfl

/-- The original retained corner clearing square is strictly positive on its genuine map domain.

The point and ray maps retain their literal constructors. Their true
domains and the original Jacobian action establish the supplied source's
denominator exclusion; no scan or winding conclusion is assumed.
-/
theorem denominator_positive (actual : Corner expressions base vertex left right) (parameters : Canonical)
    (defined : map.Defined (actual.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))) :
    0 < actual.source.denominator.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  have pointsDefined : actual.points.Defined input := by
    rewrite [actual.points_original]
    exact RationalMap.Contraction.defined base vertex vertex input
  have vectorsDefined : actual.vectors.Defined input := by
    rewrite [actual.vectors_original]
    exact RationalMap.Contraction.rays_defined left right input
  have actionDefined := expressions.tangentAlong_defined actual.points actual.vectors input
    pointsDefined vectorsDefined defined
  have resultDefined : actual.result.Defined input :=
    Eq.mpr (congrArg (fun result : RationalMap => result.Defined input) actual.result_original) actionDefined
  have excluded := (actual.source.defined_iff (environment input)).mp ⟨resultDefined.1, resultDefined.2⟩
  exact Arithmetic.exact_rational_sq_pos excluded

/-- The retained corner's initial side reads the affine images of its rays under the actual base Jacobian.

The supplied matrix retains its original evaluation equation. The same
point, ray, result, clearing and coordinate caches give the entire affine
path, including its positive squared clearing coefficient.
-/
theorem initial_image (actual : Corner expressions base vertex left right) (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational)) (time : Rational) :
    image (actual.coordinates 0) (actual.coordinates 1) ⟨0, time⟩ =
      let first := Point.Vector.transform matrix left
      let last := Point.Vector.transform matrix right
      Point.Vector.scale (actual.source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) ^ 2)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ :=
  base_image expressions base vertex left right actual.points actual.vectors actual.result
    actual.points_original actual.vectors_original actual.result_original actual.source actual.coordinates
    actual.coordinates_original matrix matrixOriginal defined time

/-- The same Jacobian corner clearing preserves two original scan readings in every positive common parameter.

Both comparisons retain their paths, domains, endpoint phases and raw
normalization. The actual scalar initial-image and denominator-square
laws derive positive scaling without identifying quadratic products or
replacing either scanner. The common parameter is the one retained by
the supplied independent comparisons.
-/
theorem base_readings_of_parameter {parameter : Rational} (actual : Corner expressions base vertex left right)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    {rawEdge referenceEdge : PolynomialEdge}
    (raw : Winding.Comparison rawEdge parameter) (reference : Winding.Comparison referenceEdge parameter)
    (rawOriginal : rawEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    (intervalOriginal : reference.interval = raw.interval)
    (referenceValue : ∀ time : Rational,
      value referenceEdge parameter time =
        let first := Point.Vector.transform matrix left
        let last := Point.Vector.transform matrix right
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    raw.traversal.initial.direction = reference.traversal.initial.direction ∧
      raw.traversal.terminal.direction = reference.traversal.terminal.direction ∧
      raw.traversal.turn = reference.traversal.turn ∧
      raw.traversal.crossings = reference.traversal.crossings ∧
      rawEdge.doubledWinding = referenceEdge.doubledWinding := by
  let factor (time : Rational) :=
    actual.source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) ^ 2
  have positive (time : Rational) (_inside : reference.interval.Contains time) : 0 < factor time := by
    have pointReading : actual.points.eval (⟨0, time⟩ : Point Rational) =
        (⟨base.re, base.im⟩ : Point Rational) := by
      rewrite [actual.points_original, RationalMap.Contraction.eval base vertex vertex (⟨0, time⟩ : Canonical),
        RationalMap.Contraction.initial]
      rfl
    exact actual.denominator_positive ⟨0, time⟩ (pointReading.symm ▸ defined)
  have scaled (time : Rational) (_inside : reference.interval.Contains time) :
      value rawEdge parameter time = Pair.scale (factor time) (value referenceEdge parameter time) := by
    have parameterPoint : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
      apply Purelib.Data.Gaussian.Basic.ext
      · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
        ring1
      · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
        ring1
    have rawValue : value rawEdge parameter time =
        ⟨(image (actual.coordinates 0) (actual.coordinates 1)
          (Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time)).x,
          (image (actual.coordinates 0) (actual.coordinates 1)
            (Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time)).y⟩ := by
      rewrite [rawOriginal]
      exact congrArg (fun original : Pair Rational 1 =>
        (⟨original.re, original.im⟩ : Pair Rational parameter))
        (segment_value (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ time)
    rewrite [rawValue, parameterPoint, actual.initial_image matrix matrixOriginal defined time, referenceValue time]
    rfl
  have directions := reference.directions_eq_of_positive_scale raw intervalOriginal factor positive scaled
  exact ⟨directions.1, directions.2,
    reference.turn_eq_of_positive_scale raw intervalOriginal factor positive scaled,
    reference.crossings_eq_of_positive_scale raw intervalOriginal factor positive scaled,
    reference.raw_eq_of_positive_scale raw intervalOriginal factor positive scaled⟩

/-- Two independently scanned base paths retain their full readings under the actual corner clearing square.

The grid restriction uses the same original coordinates and the reference
path has its true whole affine base-Jacobian value. Their genuine common
interval and positive clearing coefficient preserve both endpoint directions,
the complete lifted turn, independent signed crossings and raw factor-four
normalization, without assuming any of those readings.
-/
theorem base_readings (actual : Corner expressions base vertex left right) (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    {rawEdge referenceEdge : PolynomialEdge}
    (raw : Winding.Comparison rawEdge (1 : Rational)) (reference : Winding.Comparison referenceEdge (1 : Rational))
    (rawOriginal : rawEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    (intervalOriginal : reference.interval = raw.interval)
    (referenceValue : ∀ time : Rational,
      value referenceEdge (1 : Rational) time =
        let first := Point.Vector.transform matrix left
        let last := Point.Vector.transform matrix right
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    raw.traversal.initial.direction = reference.traversal.initial.direction ∧
      raw.traversal.terminal.direction = reference.traversal.terminal.direction ∧
      raw.traversal.turn = reference.traversal.turn ∧
      raw.traversal.crossings = reference.traversal.crossings ∧
      rawEdge.doubledWinding = referenceEdge.doubledWinding := by
  exact actual.base_readings_of_parameter matrix matrixOriginal defined raw reference rawOriginal
    intervalOriginal referenceValue

end Corner

namespace Contraction

/-- Transport the complete original contraction tuple through a genuine equality of its source vectors.

Equality elimination retains every supplied map, composition, source,
coordinate and Horner payload. Only the original vector index changes;
no field constructor, scan, preparation or normalization is rerun.
-/
def castVector {map : RationalMap} {expressions : Expressions map} {base first last : Canonical}
    {vector other : Point Rational} (same : vector = other)
    (actual : Contraction expressions base first last vector) :
    Contraction expressions base first last other := by
  cases same
  exact actual

/-- Vector-index transport preserves the entire original supplied contraction value. -/
theorem castVector_heq {map : RationalMap} {expressions : Expressions map} {base first last : Canonical}
    {vector other : Point Rational} (same : vector = other)
    (actual : Contraction expressions base first last vector) : HEq (castVector same actual) actual := by
  cases same
  rfl

/-- Reflexive vector-index transport is the same complete original tuple. -/
theorem castVector_rfl {map : RationalMap} {expressions : Expressions map} {base first last : Canonical}
    {vector : Point Rational} (actual : Contraction expressions base first last vector) :
    castVector rfl actual = actual := eq_of_heq (castVector_heq rfl actual)

end Contraction

namespace Corner

open Purelib.Geometry.Rational

variable {map : RationalMap} {expressions : RationalMap.Expressions map}
  {base vertex first last : Canonical} {left right : Point Rational}

/-- The retained outgoing side and corner have the same whole radial connector up to their actual clearing ratio.

The original side ends at the corner vertex and retains its left ray.
Their literal point/ray constructors and genuine original map domain
derive the whole coordinate identity and positivity of both independent
denominator squares; no scan, floor or turn is reconstructed or assumed.
-/
theorem leaving_image (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last left) (meeting : vertex = last) (scale : Rational)
    (defined : map.Defined
      (⟨(Affine.line base (vertex - base) scale).re, (Affine.line base (vertex - base) scale).im⟩ : Point Rational)) :
    let ratio := actual.source.denominator.eval (environment (⟨scale, 0⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (environment (⟨scale, 1⟩ : Point Rational)) ^ 2
    0 < ratio ∧ image (actual.coordinates 0) (actual.coordinates 1) ⟨scale, 0⟩ =
      Point.Vector.scale ratio (image (side.coordinates 0) (side.coordinates 1) ⟨scale, 1⟩) := by
  cases meeting
  apply endpoint_image expressions base first vertex left side.direction side.points side.composition.1
    side.direction_original side.points_original side.parameterSource side.composition.2
    side.source side.coordinates side.coordinates_original actual.points actual.vectors actual.result
    actual.result_original actual.source actual.coordinates actual.coordinates_original ⟨scale, 1⟩ ⟨scale, 0⟩
  · rewrite [actual.points_original]
    exact RationalMap.Contraction.defined _ _ _ _
  · rewrite [actual.vectors_original]
    exact RationalMap.Contraction.rays_defined _ _ _
  · rewrite [actual.points_original, RationalMap.Contraction.eval, RationalMap.Contraction.point_same]
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
      (RationalMap.Contraction.point_finish base first vertex scale).symm
  · rewrite [actual.vectors_original, RationalMap.Contraction.rays_eval]
    apply Point.ext
    all_goals dsimp only; ring1
  · rewrite [actual.points_original, RationalMap.Contraction.eval, RationalMap.Contraction.point_same]
    exact defined

/-- The retained incoming side and corner have the same whole radial connector up to their actual clearing ratio.

The original side starts at the corner vertex and retains its right ray.
The genuine endpoint equality changes only its correctness-bearing index;
all supplied map, composition, source, coordinates and bounds remain the
original caches, with both positive denominator squares retained.
-/
theorem entering_image (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last right) (meeting : vertex = first) (scale : Rational)
    (defined : map.Defined
      (⟨(Affine.line base (vertex - base) scale).re, (Affine.line base (vertex - base) scale).im⟩ : Point Rational)) :
    let ratio := actual.source.denominator.eval (environment (⟨scale, 1⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (environment (⟨scale, 0⟩ : Point Rational)) ^ 2
    0 < ratio ∧ image (actual.coordinates 0) (actual.coordinates 1) ⟨scale, 1⟩ =
      Point.Vector.scale ratio (image (side.coordinates 0) (side.coordinates 1) ⟨scale, 0⟩) := by
  cases meeting
  apply endpoint_image expressions base vertex last right side.direction side.points side.composition.1
    side.direction_original side.points_original side.parameterSource side.composition.2
    side.source side.coordinates side.coordinates_original actual.points actual.vectors actual.result
    actual.result_original actual.source actual.coordinates actual.coordinates_original ⟨scale, 0⟩ ⟨scale, 1⟩
  · rewrite [actual.points_original]
    exact RationalMap.Contraction.defined _ _ _ _
  · rewrite [actual.vectors_original]
    exact RationalMap.Contraction.rays_defined _ _ _
  · rewrite [actual.points_original, RationalMap.Contraction.eval, RationalMap.Contraction.point_same]
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
      (RationalMap.Contraction.point_start base vertex last scale).symm
  · rewrite [actual.vectors_original, RationalMap.Contraction.rays_eval]
    apply Point.ext
    all_goals dsimp only; ring1
  · rewrite [actual.points_original, RationalMap.Contraction.eval, RationalMap.Contraction.point_same]
    exact defined

end Corner

/-- The retained polynomial restriction has the same two coordinates at every reading parameter. -/
private theorem segment_value_parameter (horizontal vertical : Sparse Rational 2) (first last : Canonical)
    (parameter time : Rational) :
    value (segment horizontal vertical first last) parameter time =
      let actual := image horizontal vertical (Affine.line first (last - first) time)
      (⟨actual.x, actual.y⟩ : Pair Rational parameter) := by
  have original := segment_value horizontal vertical first last time
  exact Pair.ext (congrArg (fun pair : Pair Rational 1 => pair.re) original)
    (congrArg (fun pair : Pair Rational 1 => pair.im) original)

/-- The same unit bottom restriction retains its actual radial parameter. -/
private theorem bottom_parameter (time : Rational) :
    Affine.line (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ - (⟨0, 0⟩ : Canonical)) time = ⟨time, 0⟩ := by
  apply Canonical.ext
  · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1

/-- Reflection of the actual unit top restriction retains that same radial parameter. -/
private theorem top_parameter (time : Rational) :
    Affine.line (⟨1, 1⟩ : Canonical) (⟨0, 1⟩ - (⟨1, 1⟩ : Canonical)) (1 - time) = ⟨time, 1⟩ := by
  apply Canonical.ext
  · change (1 : Rational) + ((1 - time) * (0 - 1) - 0 * (1 - 1)) = time
    ring1
  · change (1 : Rational) + ((1 - time) * (1 - 1) + 0 * (0 - 1)) = 1
    ring1

namespace Corner

variable {map : RationalMap} {expressions : RationalMap.Expressions map}
  {base vertex first last : Canonical} {left right : Point Rational}
  {parameter : Rational} {cornerEdge sideEdge : PolynomialEdge}

/-- Actual outgoing side/corner restrictions derive their reflected whole-polynomial scaling at the same parameter.

The supplied edges retain their exact original polynomial restriction
constructors. Original radial vertex incidence and the same genuine map
domain derive the positive ratio of both clearing squares. No equality of
scans, full turns or candidate boundary sums is supplied.
-/
theorem leaving_scaled (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last left) (meeting : vertex = last)
    (cornerOriginal : cornerEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (sideOriginal : sideEdge = segment (side.coordinates 0) (side.coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (time : Rational)
    (defined : map.Defined
      (⟨(Affine.line base (vertex - base) time).re, (Affine.line base (vertex - base) time).im⟩ : Point Rational)) :
    let ratio := actual.source.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (environment (⟨time, 1⟩ : Point Rational)) ^ 2
    0 < ratio ∧ value cornerEdge parameter time =
      Pair.scale ratio (value sideEdge parameter (1 - time)) := by
  have original := leaving_image actual side meeting time defined
  refine ⟨original.1, ?_⟩
  rewrite [cornerOriginal, sideOriginal, segment_value_parameter, segment_value_parameter,
    bottom_parameter, top_parameter]
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter)) original.2

/-- Actual incoming side/corner restrictions derive their reflected whole-polynomial scaling at the same parameter.

The original side starts at the corner's actual vertex. Its bottom edge
and the original corner top edge retain their polynomial owners; the
reciprocal of the two genuine clearing squares gives the reverse scaling.
The reading parameter changes no map, path, coordinate or scanner cache.
-/
theorem entering_scaled (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last right) (meeting : vertex = first)
    (cornerOriginal : cornerEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (sideOriginal : sideEdge = segment (side.coordinates 0) (side.coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (time : Rational)
    (defined : map.Defined
      (⟨(Affine.line base (vertex - base) time).re, (Affine.line base (vertex - base) time).im⟩ : Point Rational)) :
    let ratio := actual.source.denominator.eval (environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2
    0 < 1 / ratio ∧ value sideEdge parameter time =
      Pair.scale (1 / ratio) (value cornerEdge parameter (1 - time)) := by
  have original := entering_image actual side meeting time defined
  have positive := Field.div_pos_direct (by decide : (0 : Rational) < 1) original.1
  refine ⟨positive, ?_⟩
  rewrite [cornerOriginal, sideOriginal, segment_value_parameter, segment_value_parameter,
    bottom_parameter, top_parameter]
  have inverted := congrArg (Point.Vector.scale (1 /
    (actual.source.denominator.eval (environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2))) original.2
  rewrite [Point.Vector.scale_scale,
    Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ original.1.ne', Point.Vector.scale_one] at inverted
  exact (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter)) inverted).symm

section ClearedTurning

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Substitution
open Purelib.Polynomial.Dense

/-- The actual outgoing connector retains both positive clearing squares and their cross-cleared whole value.

The original polynomial edges are the supplied restrictions of the same
corner and side coordinate caches. Genuine definedness at the radial
point proves both independent factors nonzero before clearing their ratio.
-/
theorem leaving_cleared (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last left) (meeting : vertex = last)
    (cornerOriginal : cornerEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (sideOriginal : sideEdge = segment (side.coordinates 0) (side.coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (time : Rational)
    (defined : map.Defined
      (⟨(Affine.line base (vertex - base) time).re, (Affine.line base (vertex - base) time).im⟩ : Point Rational)) :
    let cornerSquare := actual.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2
    let sideSquare := side.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2
    0 < cornerSquare ∧ 0 < sideSquare ∧
      Pair.scale sideSquare (value cornerEdge parameter time) =
        Pair.scale cornerSquare (value sideEdge parameter (1 - time)) := by
  have cornerDefined : map.Defined (actual.points.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [actual.points_original, RationalMap.Contraction.eval base vertex vertex (⟨time, 0⟩ : Canonical),
      RationalMap.Contraction.point_same]
    exact defined
  have cornerPositive := actual.denominator_positive ⟨time, 0⟩ cornerDefined
  have sideDefined : map.Defined
      (⟨(RationalMap.Contraction.point base first last ⟨time, 1⟩).re,
        (RationalMap.Contraction.point base first last ⟨time, 1⟩).im⟩ : Point Rational) := by
    rewrite [RationalMap.Contraction.point_finish, ← meeting]
    exact defined
  have sidePositive := side.scale_positive ⟨time, 1⟩ sideDefined
  refine ⟨cornerPositive, sidePositive, ?_⟩
  have original := (leaving_scaled (parameter := parameter) actual side meeting
    cornerOriginal sideOriginal time defined).2
  rewrite [original, Pair.scale_scale]
  have cancel : side.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 *
      (actual.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
        side.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2) =
      actual.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
    calc
      _ = (actual.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
          side.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2) *
          side.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 := by ring1
      _ = _ := Field.div_mul_cancel_of_ne _ _ sidePositive.ne'
  rewrite [cancel]
  rfl

/-- The actual incoming connector retains both positive clearing squares with its true reflected orientation.

The original corner top and side bottom keep their own complete polynomial
parents. Clearing the genuine reciprocal ratio yields the whole reflected
identity while retaining both independently derived nonzero factors.
-/
theorem entering_cleared (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last right) (meeting : vertex = first)
    (cornerOriginal : cornerEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (sideOriginal : sideEdge = segment (side.coordinates 0) (side.coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (time : Rational)
    (defined : map.Defined
      (⟨(Affine.line base (vertex - base) time).re, (Affine.line base (vertex - base) time).im⟩ : Point Rational)) :
    let cornerSquare := actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2
    let sideSquare := side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2
    0 < cornerSquare ∧ 0 < sideSquare ∧
      Pair.scale cornerSquare (value sideEdge parameter time) =
        Pair.scale sideSquare (value cornerEdge parameter (1 - time)) := by
  have cornerDefined : map.Defined (actual.points.eval (⟨time, 1⟩ : Point Rational)) := by
    rewrite [actual.points_original, RationalMap.Contraction.eval base vertex vertex (⟨time, 1⟩ : Canonical),
      RationalMap.Contraction.point_same]
    exact defined
  have cornerPositive := actual.denominator_positive ⟨time, 1⟩ cornerDefined
  have sideDefined : map.Defined
      (⟨(RationalMap.Contraction.point base first last ⟨time, 0⟩).re,
        (RationalMap.Contraction.point base first last ⟨time, 0⟩).im⟩ : Point Rational) := by
    rewrite [RationalMap.Contraction.point_start, ← meeting]
    exact defined
  have sidePositive := side.scale_positive ⟨time, 0⟩ sideDefined
  refine ⟨cornerPositive, sidePositive, ?_⟩
  have original := (entering_scaled (parameter := parameter) actual side meeting
    cornerOriginal sideOriginal time defined).2
  rewrite [original, Pair.scale_scale]
  have ratioPositive := (entering_image actual side meeting time defined).1
  have cancel : actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 *
      (1 / (actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
        side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)) =
      side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
    apply Field.mul_right_cancel_of_ne ratioPositive.ne'
    calc
      _ = actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 *
          ((1 / (actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
            side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)) *
          (actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
            side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)) := by ring1
      _ = _ := by
        rewrite [Field.div_mul_cancel_of_ne _ _ ratioPositive.ne']
        calc
          _ = actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 := by ring1
          _ = _ := (show side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 *
          (actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
            side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) =
          actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 by
            calc
              _ = (actual.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
                  side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) *
                  side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by ring1
              _ = _ := Field.div_mul_cancel_of_ne _ _ sidePositive.ne').symm
  rewrite [cancel]
  rfl

/-- The finite dense restriction reads the original clearing square on the same radial line. -/
private theorem clearing_square_value (polynomial : Sparse Rational 2) (height time : Rational) :
    (Sparse.toDense (Sparse.mul polynomial polynomial) (fun axis : Fin 2 =>
      if axis.val = 0 then Affine.linear 0 1 else DensePolynomial.constant height)).eval time =
        polynomial.eval (Point.environment (⟨time, height⟩ : Point Rational)) ^ 2 := by
  rewrite [Sparse.toDense_eval]
  have coordinates (axis : Fin 2) :
      (if axis.val = 0 then Affine.linear 0 1 else DensePolynomial.constant height).eval time =
        Point.environment (⟨time, height⟩ : Point Rational) axis := by
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) axis
    · rewrite [ite_eq_left (by decide), Affine.linear_eval, Point.environment_zero]
      ring1
    · rewrite [ite_eq_right (by decide), DensePolynomial.eval_constant]
      change height = height
      rfl
  rewrite [Sparse.eval_congr (Sparse.mul polynomial polynomial) _ _ coordinates, Sparse.eval_mul]
  ring1

variable {map : RationalMap} {expressions : RationalMap.Expressions map}
  {base vertex first last : Canonical} {left right : Point Rational}
  {parameter : Rational} {cornerEdge sideEdge : PolynomialEdge}

/-- The actual outgoing connector has the genuine negative reflected turning coefficient.

Both retained polynomial restrictions and their supplied derivative banks
remain the parents. The actual original map domain gives both denominator
exclusions on the unit interval. Their finite square restrictions and
formal product derivatives preserve the true reversal sign and both
radial clearing terms; no scan or source equality is assumed.
-/
theorem leaving_turning (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last left) (meeting : vertex = last)
    (cornerOriginal : cornerEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (sideOriginal : sideEdge = segment (side.coordinates 0) (side.coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (cornerPartials sidePartials : VectorData (DensePolynomial Rational) 2)
    (cornerPartialsOriginal : cornerPartials = cornerEdge.derivatives)
    (sidePartialsOriginal : sidePartials = sideEdge.derivatives)
    (positive : 0 < parameter)
    (defined : ∀ point : Rational, 0 ≤ point → point ≤ 1 → map.Defined
      (⟨(Affine.line base (vertex - base) point).re, (Affine.line base (vertex - base) point).im⟩ : Point Rational))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (targetNonzero : value cornerEdge parameter time ≠ 0)
    (sourceNonzero : value sideEdge parameter (1 - time) ≠ 0) :
    turning cornerEdge cornerPartials parameter time =
      -turning sideEdge sidePartials parameter (1 - time) := by
  let cornerFactor := Sparse.toDense (Sparse.mul actual.source.denominator actual.source.denominator)
    (fun axis : Fin 2 => if axis.val = 0 then Affine.linear 0 1 else DensePolynomial.constant 0)
  let sideFactor := Sparse.toDense (Sparse.mul side.source.denominator side.source.denominator)
    (fun axis : Fin 2 => if axis.val = 0 then Affine.linear 0 1 else DensePolynomial.constant 1)
  have cornerValue (point : Rational) : cornerFactor.eval point =
      actual.source.denominator.eval (Point.environment (⟨point, 0⟩ : Point Rational)) ^ 2 :=
    clearing_square_value actual.source.denominator 0 point
  have sideValue (point : Rational) : sideFactor.eval point =
      side.source.denominator.eval (Point.environment (⟨point, 1⟩ : Point Rational)) ^ 2 :=
    clearing_square_value side.source.denominator 1 point
  have scaled (point : Rational) (pointLower : (0 : Rational) < point) (pointUpper : point < 1) :
      Pair.scale (sideFactor.eval point) (value cornerEdge parameter point) =
        Pair.scale (cornerFactor.eval point) (value sideEdge parameter (1 + -1 * point)) := by
    have original := leaving_cleared (parameter := parameter) actual side meeting
      cornerOriginal sideOriginal point (defined point pointLower.le pointUpper.le)
    rewrite [cornerValue, sideValue, show (1 : Rational) + -1 * point = 1 - point by ring1]
    exact original.2.2
  have original := leaving_cleared (parameter := parameter) actual side meeting
    cornerOriginal sideOriginal time (defined time lower upper)
  have cornerNonzero : cornerFactor.eval time ≠ 0 := by
    rewrite [cornerValue]
    exact original.1.ne'
  have sideNonzero : sideFactor.eval time ≠ 0 := by
    rewrite [sideValue]
    exact original.2.1.ne'
  have clock : (1 : Rational) + -1 * time = 1 - time := by ring1
  have sourceExcluded : value sideEdge parameter (1 + -1 * time) ≠ 0 := by
    rewrite [clock]
    exact sourceNonzero
  have coefficient := turning_affine_of_cross_scaled_values sideEdge cornerEdge
    cornerFactor sideFactor sidePartials cornerPartials
    sidePartialsOriginal cornerPartialsOriginal
    parameter positive 1 (-1) 0 1 (by decide) scaled time sourceExcluded targetNonzero
    cornerNonzero sideNonzero
  rewrite [clock] at coefficient
  exact coefficient.trans (by ring1)

/-- The actual incoming connector has the genuine negative reflected turning coefficient.

Both retained polynomial restrictions and their supplied derivative banks
remain the parents. The actual original map domain gives both denominator
exclusions on the unit interval. Their finite square restrictions and
formal product derivatives preserve the true reversal sign and both
radial clearing terms; no scan or source equality is assumed.
-/
theorem entering_turning (actual : Corner expressions base vertex left right)
    (side : Contraction expressions base first last right) (meeting : vertex = first)
    (cornerOriginal : cornerEdge = segment (actual.coordinates 0) (actual.coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (sideOriginal : sideEdge = segment (side.coordinates 0) (side.coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (cornerPartials sidePartials : VectorData (DensePolynomial Rational) 2)
    (cornerPartialsOriginal : cornerPartials = cornerEdge.derivatives)
    (sidePartialsOriginal : sidePartials = sideEdge.derivatives)
    (positive : 0 < parameter)
    (defined : ∀ point : Rational, 0 ≤ point → point ≤ 1 → map.Defined
      (⟨(Affine.line base (vertex - base) point).re, (Affine.line base (vertex - base) point).im⟩ : Point Rational))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (targetNonzero : value sideEdge parameter time ≠ 0)
    (sourceNonzero : value cornerEdge parameter (1 - time) ≠ 0) :
    turning sideEdge sidePartials parameter time =
      -turning cornerEdge cornerPartials parameter (1 - time) := by
  let cornerFactor := Sparse.toDense (Sparse.mul actual.source.denominator actual.source.denominator)
    (fun axis : Fin 2 => if axis.val = 0 then Affine.linear 0 1 else DensePolynomial.constant 1)
  let sideFactor := Sparse.toDense (Sparse.mul side.source.denominator side.source.denominator)
    (fun axis : Fin 2 => if axis.val = 0 then Affine.linear 0 1 else DensePolynomial.constant 0)
  have cornerValue (point : Rational) : cornerFactor.eval point =
      actual.source.denominator.eval (Point.environment (⟨point, 1⟩ : Point Rational)) ^ 2 :=
    clearing_square_value actual.source.denominator 1 point
  have sideValue (point : Rational) : sideFactor.eval point =
      side.source.denominator.eval (Point.environment (⟨point, 0⟩ : Point Rational)) ^ 2 :=
    clearing_square_value side.source.denominator 0 point
  have scaled (point : Rational) (pointLower : (0 : Rational) < point) (pointUpper : point < 1) :
      Pair.scale (cornerFactor.eval point) (value sideEdge parameter point) =
        Pair.scale (sideFactor.eval point) (value cornerEdge parameter (1 + -1 * point)) := by
    have original := entering_cleared (parameter := parameter) actual side meeting
      cornerOriginal sideOriginal point (defined point pointLower.le pointUpper.le)
    rewrite [cornerValue, sideValue, show (1 : Rational) + -1 * point = 1 - point by ring1]
    exact original.2.2
  have original := entering_cleared (parameter := parameter) actual side meeting
    cornerOriginal sideOriginal time (defined time lower upper)
  have cornerNonzero : cornerFactor.eval time ≠ 0 := by
    rewrite [cornerValue]
    exact original.1.ne'
  have sideNonzero : sideFactor.eval time ≠ 0 := by
    rewrite [sideValue]
    exact original.2.1.ne'
  have clock : (1 : Rational) + -1 * time = 1 - time := by ring1
  have sourceExcluded : value cornerEdge parameter (1 + -1 * time) ≠ 0 := by
    rewrite [clock]
    exact sourceNonzero
  have coefficient := turning_affine_of_cross_scaled_values cornerEdge sideEdge
    sideFactor cornerFactor cornerPartials sidePartials
    cornerPartialsOriginal sidePartialsOriginal
    parameter positive 1 (-1) 0 1 (by decide) scaled time sourceExcluded targetNonzero
    sideNonzero cornerNonzero
  rewrite [clock] at coefficient
  exact coefficient.trans (by ring1)

end ClearedTurning

end Corner

namespace Contraction

variable {map : RationalMap} {expressions : Expressions map}
variable {base first last : Canonical} {vector : Point Rational}

open Purelib.Data
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The retained target quotient velocity is the signed cut speed of the same cleared Jacobian side.

The two source-coordinate identities, the original cut derivative table,
and the actual composition jets derive the velocity. Both original curve
Differentials and the contraction's original clearing and coefficient
caches remain operands. Negative and zero cut speeds are allowed; only
the genuine map and cut denominator domains are required.
-/
theorem terminal_tangent_of_realization (actual : Contraction expressions base first last vector)
    {pathMap targetMap : RationalMap} {ordinate : Rational}
    {clearing : Source (environment pathMap)}
    (composition : MapRealization map pathMap clearing targetMap)
    (source : RationalMap.Horizontal pathMap ordinate) (target : RationalMap.Horizontal targetMap ordinate)
    (sourceDifferential : source.curve.Differential) (targetDifferential : target.curve.Differential)
    (sourceFirst : FirstDerivatives) (sourceEquations : FirstDerivatives.Equations pathMap sourceFirst)
    (targetFirst : FirstDerivatives) (targetEquations : FirstDerivatives.Equations targetMap targetFirst)
    (cut cutDerivative : RationalFunction 2) (cutOriginal : cutDerivative = cut.derivative 0)
    (firstIdentity : pathMap.x.Identity (RationalFunction.add (RationalFunction.constant first.re)
      (RationalFunction.mul cut (RationalFunction.constant (last.re - first.re)))))
    (secondIdentity : pathMap.y.Identity (RationalFunction.add (RationalFunction.constant first.im)
      (RationalFunction.mul cut (RationalFunction.constant (last.im - first.im)))))
    (rayScale : Rational)
    (rayOriginal : (⟨last.re - first.re, last.im - first.im⟩ : Point Rational) =
      Point.Vector.scale rayScale vector)
    (time : Rational) (pathDefined : pathMap.Defined (⟨time, ordinate⟩ : Point Rational))
    (cutDefined : cut.Defined (environment (⟨time, ordinate⟩ : Point Rational)))
    (mapDefined : map.Defined (pathMap.eval (⟨time, ordinate⟩ : Point Rational))) :
    let parameter := cut.eval (environment (⟨time, ordinate⟩ : Point Rational))
    let square := actual.source.denominator.eval (environment (⟨1, parameter⟩ : Point Rational)) ^ 2
    0 < square ∧
      Point.Vector.scale square
        (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
      Point.Vector.scale (cutDerivative.eval (environment (⟨time, ordinate⟩ : Point Rational)) * rayScale)
        (image (actual.coordinates 0) (actual.coordinates 1) ⟨1, parameter⟩) := by
  let input : Point Rational := ⟨time, ordinate⟩
  let parameter := cut.eval (environment input)
  have coordinate (expression : RationalFunction 2) (initial delta : Rational)
      (identity : expression.Identity (RationalFunction.add (RationalFunction.constant initial)
        (RationalFunction.mul cut (RationalFunction.constant delta))))
      (defined : expression.Defined (environment input)) :
      expression.eval (environment input) = initial + parameter * delta ∧
        (expression.derivative 0).eval (environment input) =
          cutDerivative.eval (environment input) * delta := by
    have constantDefined := RationalFunction.defined_constant (environment input) delta
    have productDefined := RationalFunction.defined_mul (environment input) cut
      (RationalFunction.constant delta) cutDefined constantDefined
    have sumDefined := RationalFunction.defined_add (environment input) (RationalFunction.constant initial)
      _ (RationalFunction.defined_constant _ _) productDefined
    constructor
    · have value := identity.eval (environment input) defined sumDefined
      rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _) productDefined,
        RationalFunction.eval_mul _ _ _,
        RationalFunction.eval_constant, RationalFunction.eval_constant] at value
      exact value
    · have value := identity.derivative_eval 0 (environment input) defined sumDefined
      rewrite [RationalFunction.derivative_eval_add _ _ _ _
          (RationalFunction.defined_constant _ _) productDefined,
        RationalFunction.derivative_eval_constant,
        RationalFunction.derivative_eval_mul _ _ _ _ cutDefined constantDefined,
        RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
        ← cutOriginal] at value
      exact value.trans (by ring1)
  have firstReading := coordinate pathMap.x first.re (last.re - first.re) firstIdentity pathDefined.1
  have secondReading := coordinate pathMap.y first.im (last.im - first.im) secondIdentity pathDefined.2
  have pointReading : pathMap.eval input =
      (⟨(Affine.line first (last - first) parameter).re,
        (Affine.line first (last - first) parameter).im⟩ : Point Rational) := by
    apply Point.ext
    · exact firstReading.1.trans (by
        dsimp only [Affine.line]
        simp only [Gaussian.Basic.add_re, Gaussian.Basic.mul_re,
          Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
          Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
        ring1)
    · exact secondReading.1.trans (by
        dsimp only [Affine.line]
        simp only [Gaussian.Basic.add_im, Gaussian.Basic.mul_im,
          Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
          Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
        ring1)
  have sourceJet := source.tangent_of_partials sourceDifferential sourceFirst sourceEquations time pathDefined
  have sourceVelocity :
      (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational) =
        Point.Vector.scale (cutDerivative.eval (environment input))
          (⟨last.re - first.re, last.im - first.im⟩ : Point Rational) := by
    apply Point.ext
    · change (sourceDifferential.tangent time).re = _
      rewrite [sourceJet, sourceEquations 0 0]
      exact firstReading.2
    · change (sourceDifferential.tangent time).im = _
      rewrite [sourceJet, sourceEquations 0 1]
      exact secondReading.2
  have targetJet := RationalMap.Horizontal.tangent_of_realization composition source target sourceDifferential
    targetDifferential expressions.first expressions.first_eq sourceFirst sourceEquations
    targetFirst targetEquations time pathDefined mapDefined
  rewrite [sourceVelocity, rayOriginal, Point.Vector.transform_scale, Point.Vector.transform_scale,
    Point.Vector.scale_scale, pointReading, ← expressions.jacobian_eq] at targetJet
  have terminalDefined : map.Defined
      (⟨(Affine.line first (last - first) parameter).re,
        (Affine.line first (last - first) parameter).im⟩ : Point Rational) := by
    rewrite [← pointReading]
    exact mapDefined
  have imageReading := actual.terminal_image parameter terminalDefined
  have contractionDefined : map.Defined
      (⟨(RationalMap.Contraction.point base first last ⟨1, parameter⟩).re,
        (RationalMap.Contraction.point base first last ⟨1, parameter⟩).im⟩ : Point Rational) := by
    rewrite [RationalMap.Contraction.terminal]
    exact terminalDefined
  have positive := actual.scale_positive ⟨1, parameter⟩ contractionDefined
  refine ⟨positive, ?_⟩
  rewrite [targetJet, imageReading, Point.Vector.scale_scale, Point.Vector.scale_scale]
  apply congrArg (fun factor => Point.Vector.scale factor _)
  ring1

end Contraction

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
