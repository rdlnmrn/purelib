module
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Coordinates
public import Purelib.Polynomial.Multivariate.Rational.Dense
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original prepared curve coefficients in a rational plane map

The same supplied preparation retains its denominator-cleared polynomial
edge and original rational curve. Its two stored coordinate tables become
sparse coordinate tables by their actual finite Horner scans. One converted
original denominator-quadrance table is shared by both rational coordinates.
No circle coefficients, curve owner or preparation are reconstructed.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)

variable {curve : RationalCurve} {start stop : Rational}

/-- Read the same original prepared curve point in its rational plane coordinates. -/
@[expose] def chartPoint (_prepared : Prepared curve start stop) (time : Rational) : Point Rational :=
  let original := curve.point time
  ⟨original.re, original.im⟩

/-- Read the genuine supplied quotient tangent in those same original plane coordinates. -/
@[expose] def chartTangent (prepared : Prepared curve start stop) (time : Rational) : Point Rational :=
  let original := prepared.differential.tangent time
  ⟨original.re, original.im⟩

/-- Convert the supplied original cleared coordinate caches and one shared original denominator into a rational map. -/
@[expose] def rationalMap (prepared : Prepared curve start stop) (coordinate : Fin 2) : RationalMap :=
  let denominator := Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)
  let first := Sparse.ofDense coordinate prepared.edge.realPart
  let second := Sparse.ofDense coordinate prepared.edge.imagPart
  ⟨⟨first, denominator⟩, ⟨second, denominator⟩⟩

/-- The first map numerator consumes the same supplied original cleared real-coordinate table. -/
theorem rationalMap_first_numerator (prepared : Prepared curve start stop) (coordinate : Fin 2) :
    (prepared.rationalMap coordinate).x.numerator = Sparse.ofDense coordinate prepared.edge.realPart := rfl

/-- The second map numerator consumes the same supplied original cleared imaginary-coordinate table. -/
theorem rationalMap_second_numerator (prepared : Prepared curve start stop) (coordinate : Fin 2) :
    (prepared.rationalMap coordinate).y.numerator = Sparse.ofDense coordinate prepared.edge.imagPart := rfl

/-- Both original map coordinate owners retain the same shared converted denominator table. -/
theorem rationalMap_shared_denominator (prepared : Prepared curve start stop) (coordinate : Fin 2) :
    (prepared.rationalMap coordinate).x.denominator = (prepared.rationalMap coordinate).y.denominator := rfl

/-- Each original converted coordinate denominator reads the same original curve denominator quadrance. -/
theorem rationalMap_denominator (prepared : Prepared curve start stop) (coordinate : Fin 2)
    (point : Point Rational) (axis : Fin 2) :
    (Point.environment (prepared.rationalMap coordinate) axis).denominator.eval (Point.environment point) =
      (curve.denominatorAt (Point.environment point coordinate)).normSq := by
  have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
  rcases cases axis with rfl | rfl
  all_goals
    change (Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)).eval (Point.environment point) = _
    rewrite [Sparse.ofDense_eval, Coordinates.eval_denominatorNormSq, Gaussian.Norm.Basic.normSq_eq_canonical]
    rfl

/-- The original curve domain supplies both denominator witnesses of its actual converted rational map. -/
theorem rationalMap_defined (prepared : Prepared curve start stop) (coordinate : Fin 2) (point : Point Rational)
    (defined : curve.denominatorAt (Point.environment point coordinate) ≠ 0) :
    (prepared.rationalMap coordinate).Defined point := by
  have positive := prepared.scale_positive (Point.environment point coordinate) defined
  have denominator : (Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)).eval
      (Point.environment point) ≠ 0 := by
    rewrite [Sparse.ofDense_eval, Coordinates.eval_denominatorNormSq, Gaussian.Norm.Basic.normSq_eq_canonical]
    exact positive.ne'
  exact ⟨denominator, denominator⟩

/-- The actual converted map reads the same original prepared curve point at the original selected coordinate.

The retained cleared edge reads the original point times its actual positive
denominator quadrance. Both original converted coordinate quotients consume
that same denominator, and its original domain witness permits cancellation.
-/
theorem rationalMap_eval (prepared : Prepared curve start stop) (coordinate : Fin 2) (point : Point Rational)
    (defined : curve.denominatorAt (Point.environment point coordinate) ≠ 0) :
    (prepared.rationalMap coordinate).eval point =
      (⟨(curve.point (Point.environment point coordinate)).re,
        (curve.point (Point.environment point coordinate)).im⟩ : Point Rational) := by
  let time := Point.environment point coordinate
  have positive := prepared.scale_positive time defined
  have source := prepared.value_eq 1 time defined
  have first := congrArg (fun value => value.re) source
  have second := congrArg (fun value => value.im) source
  change prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).re at first
  change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).im at second
  apply Point.ext
  · change (Sparse.ofDense coordinate prepared.edge.realPart).eval (Point.environment point) /
      (Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)).eval (Point.environment point) = _
    rewrite [Sparse.ofDense_eval, Sparse.ofDense_eval, Coordinates.eval_denominatorNormSq,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    change prepared.edge.realPart.eval time = (curve.point time).re * (curve.denominatorAt time).normSq
    rewrite [first]
    ring1
  · change (Sparse.ofDense coordinate prepared.edge.imagPart).eval (Point.environment point) /
      (Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)).eval (Point.environment point) = _
    rewrite [Sparse.ofDense_eval, Sparse.ofDense_eval, Coordinates.eval_denominatorNormSq,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    change prepared.edge.imagPart.eval time = (curve.point time).im * (curve.denominatorAt time).normSq
    rewrite [second]
    ring1

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Gaussian.Basic (Canonical)

set_option genInjectivity false in
/-- The retained coordinate view, guarded matrix-action quotient and formal differential of one original preparation.

The source preparation and actual rational coefficient matrix remain
indices. The coordinate equality adopts that preparation's original
cleared polynomial tables; the horizontal restriction and differential
are independent retained caches. No image preparation or scan is included.
-/
structure MatrixImage {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (matrix : Matrix (RationalFunction 2)) : Type where
  /-- The retained source-coordinate cache and its original preparation factory equation. -/
  coordinates : { value : RationalMap // value = prepared.rationalMap 0 }
  /-- The retained guarded horizontal matrix-action quotient. -/
  horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0
  /-- The independent formal differential belonging to the retained image quotient curve. -/
  differential : horizontal.curve.Differential

namespace MatrixImage

variable {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
  {matrix : Matrix (RationalFunction 2)}

/-- Adopt the three actual supplied matrix-image caches without recomputing any coordinate or differential. -/
def ofCaches (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0)
    (differential : horizontal.curve.Differential) : MatrixImage prepared matrix :=
  ⟨coordinates, horizontal, differential⟩

/-- Adoption retains the complete original coordinate, quotient and differential tuple. -/
theorem ofCaches_original (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0)
    (differential : horizontal.curve.Differential) :
    ofCaches coordinates horizontal differential =
      (⟨coordinates, horizontal, differential⟩ : MatrixImage prepared matrix) :=
  by rfl

/-- Compute only the missing original-coordinate view, guarded image quotient and its one formal differential. -/
def prepare (prepared : Prepared curve start stop) (matrix : Matrix (RationalFunction 2)) :
    MatrixImage prepared matrix :=
  let coordinates := prepared.rationalMap 0
  let horizontal := RationalMap.Horizontal.ofMap (RationalMap.matrixAction matrix coordinates) 0
  let differential := RationalCurve.Differential.ofCurve horizontal.curve
  ofCaches ⟨coordinates, rfl⟩ horizontal differential

/-- The complete factory retains each actual coordinate, quotient and differential construction exactly once. -/
theorem prepare_original (prepared : Prepared curve start stop) (matrix : Matrix (RationalFunction 2)) :
    prepare prepared matrix =
      let coordinates := prepared.rationalMap 0
      let horizontal := RationalMap.Horizontal.ofMap (RationalMap.matrixAction matrix coordinates) 0
      let differential := RationalCurve.Differential.ofCurve horizontal.curve
      (⟨⟨coordinates, rfl⟩, horizontal, differential⟩ : MatrixImage prepared matrix) := by rfl

/-- Actual source and coefficient domains admit the SAME retained guarded image quotient. -/
theorem defined (image : MatrixImage prepared matrix) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (matrixDefined : Matrix.RationalFunctions.Defined matrix (Point.environment (⟨time, 0⟩ : Point Rational))) :
    image.horizontal.curve.denominatorAt time ≠ 0 := by
  apply image.horizontal.defined time
  apply RationalMap.matrixAction_defined matrix image.coordinates.val _ matrixDefined
  exact image.coordinates.property.symm ▸ prepared.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) sourceDefined

/-- The actual retained image point is the same coefficient action on the original prepared source point. -/
theorem point (image : MatrixImage prepared matrix) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (matrixDefined : Matrix.RationalFunctions.Defined matrix (Point.environment (⟨time, 0⟩ : Point Rational))) :
    (⟨(image.horizontal.curve.point time).re, (image.horizontal.curve.point time).im⟩ : Point Rational) =
      Point.Vector.transform (Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) matrix)
        (prepared.chartPoint time) := by
  have domain : image.coordinates.val.Defined (⟨time, 0⟩ : Point Rational) :=
    image.coordinates.property.symm ▸ prepared.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  have value := image.horizontal.point time
    (RationalMap.matrixAction_defined matrix image.coordinates.val _ matrixDefined domain)
  have actual := RationalMap.matrixAction_eval matrix image.coordinates.val _ matrixDefined domain
  have original : image.coordinates.val.eval (⟨time, 0⟩ : Point Rational) = prepared.chartPoint time :=
    (congrArg (fun coordinates : RationalMap => coordinates.eval (⟨time, 0⟩ : Point Rational))
      image.coordinates.property).trans
      (prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined)
  exact (Point.ext (congrArg Canonical.re value) (congrArg Canonical.im value)).trans
    (actual.trans (congrArg (Point.Vector.transform (Matrix.RationalFunctions.eval _ matrix)) original))

end MatrixImage

/-- Retain one missing matrix-image cache and prepare its actual saved differential on the same original interval. -/
def prepareMatrixImage {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (matrix : Matrix (RationalFunction 2)) :
    (image : MatrixImage prepared matrix) × Prepared image.horizontal.curve start stop :=
  let image := MatrixImage.prepare prepared matrix
  let target := Prepared.ofDifferential image.differential start stop
  ⟨image, target⟩

/-- The prepared-image factory retains its complete image and exact original differential preparation. -/
theorem prepareMatrixImage_original {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (matrix : Matrix (RationalFunction 2)) :
    prepared.prepareMatrixImage matrix =
      let image := MatrixImage.prepare prepared matrix
      let target := Prepared.ofDifferential image.differential start stop
      (⟨image, target⟩ : (image : MatrixImage prepared matrix) × Prepared image.horizontal.curve start stop) := by rfl

/-- The prepared target adopts precisely the differential retained by its same matrix-image cache. -/
theorem prepareMatrixImage_differential {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (matrix : Matrix (RationalFunction 2)) :
    (prepared.prepareMatrixImage matrix).2.differential = (prepared.prepareMatrixImage matrix).1.differential := by rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
  {matrix : Matrix (RationalFunction 2)}

/-- Prepare an image by adopting its original coordinate, horizontal and Differential caches.

The supplied caches retain the same prepared source and matrix action.
Only the missing preparation is constructed from the saved Differential;
the coordinate map, guarded action and derivative tables are not rebuilt.
-/
def prepareMatrixImageOfCaches (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0)
    (differential : horizontal.curve.Differential) :
    (image : MatrixImage prepared matrix) × Prepared image.horizontal.curve start stop :=
  let image := MatrixImage.ofCaches coordinates horizontal differential
  let target := Prepared.ofDifferential differential start stop
  ⟨image, target⟩

/-- The complete adopter returns the original caches and the preparation of their same Differential. -/
theorem prepareMatrixImageOfCaches_original
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0)
    (differential : horizontal.curve.Differential) :
    prepareMatrixImageOfCaches coordinates horizontal differential =
      (⟨⟨coordinates, horizontal, differential⟩, Prepared.ofDifferential differential start stop⟩ :
        (image : MatrixImage prepared matrix) × Prepared image.horizontal.curve start stop) := by rfl

/-- The prepared image retains exactly the Differential adopted by its original image container. -/
theorem prepareMatrixImageOfCaches_differential
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0)
    (differential : horizontal.curve.Differential) :
    (prepareMatrixImageOfCaches coordinates horizontal differential).2.differential =
      (prepareMatrixImageOfCaches coordinates horizontal differential).1.differential := by rfl

/-- The original guarded action reads the same supplied coordinate cache through the prepared image. -/
theorem prepareMatrixImageOfCaches_action
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (horizontal : RationalMap.Horizontal (RationalMap.matrixAction matrix coordinates.val) 0)
    (differential : horizontal.curve.Differential) :
    RationalMap.matrixAction matrix
        (prepareMatrixImageOfCaches coordinates horizontal differential).1.coordinates.val =
      RationalMap.matrixAction matrix coordinates.val := by rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.RationalFunctions.Curve (RationalCurve)

set_option genInjectivity false in
/-- A retained nonlinear map image keeps the same source preparation and exact guarded composition caches.

The original Prepared remains an index. Its actual coordinate-map factory
is retained with one source clearing, the constructed original target map
and realization, and the same target Horizontal and Differential. No source
preparation or Differential is reconstructed; first banks remain separate
supplied owners.
-/
structure Composition {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (outer : RationalMap) where
  /-- The same retained source-coordinate cache and its original preparation factory equation. -/
  coordinates : { value : RationalMap // value = prepared.rationalMap 0 }
  /-- The original shared source clearing without recomputing its coefficient products. -/
  clearing : Source (Point.environment coordinates.val)
  /-- The same constructed target map and its exact retained composition realization. -/
  actual : Σ result : RationalMap, RationalMap.Composition.Realization outer coordinates.val clearing result
  /-- The same retained target Horizontal. -/
  target : RationalMap.Horizontal actual.1 0
  /-- The independent Differential belonging to the retained target quotient curve. -/
  differential : target.curve.Differential

namespace Composition

variable {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop} {outer : RationalMap}

/-- Adopt supplied original composition caches and their exact parent indices without running any factory. -/
def ofCaches (prepared : Prepared curve start stop) (outer : RationalMap)
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (clearing : Source (Point.environment coordinates.val))
    (actual : Σ result : RationalMap, RationalMap.Composition.Realization outer coordinates.val clearing result)
    (target : RationalMap.Horizontal actual.1 0) (differential : target.curve.Differential) :
    Composition prepared outer := ⟨coordinates, clearing, actual, target, differential⟩

/-- Cache adoption preserves the complete supplied coordinate, clearing, target, realization and Differential values. -/
theorem ofCaches_original (prepared : Prepared curve start stop) (outer : RationalMap)
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (clearing : Source (Point.environment coordinates.val))
    (actual : Σ result : RationalMap, RationalMap.Composition.Realization outer coordinates.val clearing result)
    (target : RationalMap.Horizontal actual.1 0) (differential : target.curve.Differential) :
    ofCaches prepared outer coordinates clearing actual target differential =
      ⟨coordinates, clearing, actual, target, differential⟩ := by
  rfl

/-- Construct only missing nonlinear target-map and quotient caches from the same original preparation.

The coordinate conversion, shared clearing, guarded composition, target
Horizontal and target Differential run once. No original preparation,
source Differential, first bank, scanner, programme or observer is rebuilt.
-/
def prepare (prepared : Prepared curve start stop) (outer : RationalMap) : Composition prepared outer :=
  let coordinates := prepared.rationalMap 0
  let clearing := Source.ofCoordinates (Point.environment coordinates)
  let actual := RationalMap.Composition.Realization.ofMaps outer coordinates clearing
  let target := RationalMap.Horizontal.ofMap actual.1 0
  let differential := RationalCurve.Differential.ofCurve target.curve
  ofCaches prepared outer ⟨coordinates, rfl⟩ clearing actual target differential

/-- The complete factory keeps all intermediate cache values and their actual defining constructors. -/
theorem prepare_original (prepared : Prepared curve start stop) (outer : RationalMap) :
    prepare prepared outer =
      (let coordinates := prepared.rationalMap 0
       let clearing := Source.ofCoordinates (Point.environment coordinates)
       let actual := RationalMap.Composition.Realization.ofMaps outer coordinates clearing
       let target := RationalMap.Horizontal.ofMap actual.1 0
       let differential := RationalCurve.Differential.ofCurve target.curve
       ofCaches prepared outer ⟨coordinates, by rfl⟩ clearing actual target differential) := by
  rfl

/-- The constructed source-coordinate cache retains the same original preparation factory. -/
theorem prepare_coordinates (prepared : Prepared curve start stop) (outer : RationalMap) :
    (prepare prepared outer).coordinates.val = prepared.rationalMap 0 := by
  rfl

/-- The original prepared-curve domain admits the same retained source-coordinate map. -/
theorem source_defined (value : Composition prepared outer) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : value.coordinates.val.Defined (⟨time, 0⟩ : Point Rational) := by
  rewrite [value.coordinates.property]
  exact prepared.rationalMap_defined 0 _ defined

/-- The retained source-coordinate cache reads the same original prepared curve point. -/
theorem source_position (value : Composition prepared outer) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    value.coordinates.val.eval (⟨time, 0⟩ : Point Rational) = prepared.chartPoint time := by
  rewrite [value.coordinates.property]
  exact prepared.rationalMap_eval 0 _ defined

/-- True source and outer domains admit the original retained composite map at the same parameter. -/
theorem result_defined (value : Composition prepared outer) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (outerDefined : outer.Defined (prepared.chartPoint time)) :
    value.actual.1.Defined (⟨time, 0⟩ : Point Rational) :=
  value.actual.2.defined _ (value.source_defined time defined)
    (Eq.mpr (congrArg outer.Defined (value.source_position time defined)) outerDefined)

/-- True source and outer domains certify the retained target quotient denominator. -/
theorem defined (value : Composition prepared outer) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0) (outerDefined : outer.Defined (prepared.chartPoint time)) :
    value.target.curve.denominatorAt time ≠ 0 :=
  value.target.defined time (value.result_defined time sourceDefined outerDefined)

/-- The original retained composite map reads the actual outer map on the same prepared source point. -/
theorem result_eval (value : Composition prepared outer) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (outerDefined : outer.Defined (prepared.chartPoint time)) :
    value.actual.1.eval (⟨time, 0⟩ : Point Rational) = outer.eval (prepared.chartPoint time) :=
  (value.actual.2.eval _ (value.source_defined time defined)
    (Eq.mpr (congrArg outer.Defined (value.source_position time defined)) outerDefined)).trans
      (congrArg outer.eval (value.source_position time defined))

end Composition

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)

/-- Casting the original curve index preserves the same prepared coordinate-map cache. -/
theorem rationalMap_cast {source target : RationalCurve} {start stop : Rational}
    (prepared : Prepared source start stop) (original : source = target) (coordinate : Fin 2) :
    (prepared.cast original).rationalMap coordinate = prepared.rationalMap coordinate := by
  cases original
  rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Plane.Turn.Path (Sample)
open Purelib.Algebra.Quadratic (Pair)

section

variable {firstCurve lastCurve : RationalCurve} {firstStart firstStop lastStart lastStop : Rational}
  (first : Prepared firstCurve firstStart firstStop) (last : Prepared lastCurve lastStart lastStop)
  {firstMatrix lastMatrix : Matrix (RationalFunction 2)}
  (firstImage : MatrixImage first firstMatrix) (lastImage : MatrixImage last lastMatrix)
  (firstBase lastBase : RationalMap) (coframe : Point Rational → Matrix Rational)
  (firstTime lastTime : Rational)
  (firstDefined : firstCurve.denominatorAt firstTime ≠ 0)
  (lastDefined : lastCurve.denominatorAt lastTime ≠ 0)
  (firstBaseDefined : firstBase.Defined (⟨firstTime, 0⟩ : Point Rational))
  (lastBaseDefined : lastBase.Defined (⟨lastTime, 0⟩ : Point Rational))
  (firstMatrixDefined : Matrix.RationalFunctions.Defined firstMatrix
    (Point.environment (⟨firstTime, 0⟩ : Point Rational)))
  (lastMatrixDefined : Matrix.RationalFunctions.Defined lastMatrix
    (Point.environment (⟨lastTime, 0⟩ : Point Rational)))
  (firstReading : firstBase.Defined (⟨firstTime, 0⟩ : Point Rational) →
    Matrix.RationalFunctions.eval (Point.environment (⟨firstTime, 0⟩ : Point Rational)) firstMatrix =
      coframe (firstBase.eval (⟨firstTime, 0⟩ : Point Rational)))
  (lastReading : lastBase.Defined (⟨lastTime, 0⟩ : Point Rational) →
    Matrix.RationalFunctions.eval (Point.environment (⟨lastTime, 0⟩ : Point Rational)) lastMatrix =
      coframe (lastBase.eval (⟨lastTime, 0⟩ : Point Rational)))
  (baseMeeting : firstBase.eval (⟨firstTime, 0⟩ : Point Rational) =
    lastBase.eval (⟨lastTime, 0⟩ : Point Rational))
  (rayFactor : Rational)
  (rayMeeting : last.chartPoint lastTime =
    ⟨rayFactor * (first.chartPoint firstTime).x, rayFactor * (first.chartPoint firstTime).y⟩)

include firstDefined lastDefined firstBaseDefined lastBaseDefined firstMatrixDefined lastMatrixDefined
  firstReading lastReading baseMeeting rayMeeting

/-- Two retained matrix images preserve their actual common-base ray relation and both quotient domains.

The original coefficient banks may be distinct. Their actual pointwise
readbacks identify the same coframe at the proved common base point;
linearity transports the original source-ray relation. No equality of
coefficient records or image points is supplied, and the base may be zero.
-/
theorem point_scale_of_base_ray :
    firstImage.horizontal.curve.denominatorAt firstTime ≠ 0 ∧
      lastImage.horizontal.curve.denominatorAt lastTime ≠ 0 ∧
      (⟨(lastImage.horizontal.curve.point lastTime).re,
        (lastImage.horizontal.curve.point lastTime).im⟩ : Point Rational) =
        ⟨rayFactor * (firstImage.horizontal.curve.point firstTime).re,
          rayFactor * (firstImage.horizontal.curve.point firstTime).im⟩ := by
  have matrixSame : Matrix.RationalFunctions.eval
      (Point.environment (⟨lastTime, 0⟩ : Point Rational)) lastMatrix =
        Matrix.RationalFunctions.eval (Point.environment (⟨firstTime, 0⟩ : Point Rational)) firstMatrix :=
    (lastReading lastBaseDefined).trans
      ((congrArg coframe baseMeeting.symm).trans (firstReading firstBaseDefined).symm)
  refine ⟨firstImage.defined firstTime firstDefined firstMatrixDefined,
    lastImage.defined lastTime lastDefined lastMatrixDefined, ?_⟩
  have firstPoint := firstImage.point firstTime firstDefined firstMatrixDefined
  have lastPoint := lastImage.point lastTime lastDefined lastMatrixDefined
  have real : (firstImage.horizontal.curve.point firstTime).re =
      (transform (Matrix.RationalFunctions.eval (Point.environment (⟨firstTime, 0⟩ : Point Rational))
        firstMatrix) (first.chartPoint firstTime)).x := congrArg Point.x firstPoint
  have imaginary : (firstImage.horizontal.curve.point firstTime).im =
      (transform (Matrix.RationalFunctions.eval (Point.environment (⟨firstTime, 0⟩ : Point Rational))
        firstMatrix) (first.chartPoint firstTime)).y := congrArg Point.y firstPoint
  apply lastPoint.trans
  rewrite [matrixSame, rayMeeting]
  apply Point.ext
  · change _ = rayFactor * (firstImage.horizontal.curve.point firstTime).re
    rewrite [real]
    dsimp only [transform]
    ring1
  · change _ = rayFactor * (firstImage.horizontal.curve.point firstTime).im
    rewrite [imaginary]
    dsimp only [transform]
    ring1

/-- Genuine positive source-ray incidence identifies the two original matrix-image sample directions.

The actual guarded quotient domains and point relation are derived from
the retained images and coefficient readbacks. Each supplied sample keeps
its own zero exclusion, clearing and normalization; no new scan or sample
is constructed, and no winding or turn is identified.
-/
theorem sample_direction_eq_of_base_ray {parameter firstTargetStart firstTargetStop lastTargetStart
    lastTargetStop : Rational}
    (firstTarget : Prepared firstImage.horizontal.curve firstTargetStart firstTargetStop)
    (lastTarget : Prepared lastImage.horizontal.curve lastTargetStart lastTargetStop)
    (firstSample : Sample firstTarget.edge parameter firstTime)
    (lastSample : Sample lastTarget.edge parameter lastTime) (positive : 0 < rayFactor) :
    lastSample.direction = firstSample.direction := by
  have read := point_scale_of_base_ray first last firstImage lastImage firstBase lastBase coframe
    firstTime lastTime firstDefined lastDefined firstBaseDefined lastBaseDefined firstMatrixDefined lastMatrixDefined
    firstReading lastReading baseMeeting rayFactor rayMeeting
  have position : lastTarget.position parameter lastTime =
      Pair.scale rayFactor (firstTarget.position parameter firstTime) :=
    Pair.ext (congrArg Point.x read.2.2) (congrArg Point.y read.2.2)
  have nonzero : firstTarget.position parameter firstTime ≠ 0 := by
    intro zero
    apply firstSample.nonzero
    rewrite [firstTarget.value_eq parameter firstTime read.1, zero]
    apply Pair.ext <;> change _ * 0 = 0 <;> exact mul_zero _
  have scaled := congrArg Direction.value (Direction.ofPair_scale rayFactor positive
    (firstTarget.position parameter firstTime) nonzero)
  apply Direction.ext
  exact (congrArg Direction.value lastSample.direction_eq).symm.trans
    ((lastTarget.normalized_sample parameter lastTime lastSample read.2.1).trans
      ((congrArg Direction.normalizedPair position).trans
        (scaled.trans ((firstTarget.normalized_sample parameter firstTime firstSample read.1).symm.trans
          (congrArg Direction.value firstSample.direction_eq)))))

end

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

end
