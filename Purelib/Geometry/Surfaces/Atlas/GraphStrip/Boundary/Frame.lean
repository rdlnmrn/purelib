module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.OrderedPreparation
public import Purelib.RationalFunctions.Curve.Turning.Frame
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! # Canonical-frame direction paths on an original graph-strip boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
open OrderedPreparation (RayOutcome)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {parameter : Rational}

/-- The actual physical position is the original chart image along a side or its fixed shared corner. -/
public def position (strip : GraphStrip) : Sum Index Index → RationalMap
  | .inl side => Boundary.image strip side
  | .inr side =>
    let corner := (Boundary.image strip side).eval ⟨1, 0⟩
    ⟨.constant corner.x, .constant corner.y⟩

/-- A side position adopts exactly the original side's rational position map. -/
public theorem position_side (strip : GraphStrip) (side : Index) :
    position strip (.inl side) = Boundary.image strip side := by
  unfold position
  rfl

/-- A corner position is the actual terminal physical point of its original incoming side. -/
public theorem position_corner (strip : GraphStrip) (side : Index) (time : Rational) :
    (position strip (.inr side)).eval ⟨time, 0⟩ = (Boundary.image strip side).eval ⟨1, 0⟩ := by
  unfold position
  apply Point.ext
  · exact RationalFunction.eval_constant _ _
  · exact RationalFunction.eval_constant _ _

/-- Each literal coefficient denominator of a fixed corner position is one. -/
public theorem position_corner_denominator (strip : GraphStrip) (side : Index) (component : Fin 2) :
    (environment (position strip (.inr side)) component).denominator = Sparse.constant 1 := by
  have axes : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases axes component with rfl | rfl <;> rfl

/-- The actual stationary corner position has zero first derivative in both physical coordinates. -/
public theorem position_corner_velocity (strip : GraphStrip) (side : Index) (time : Rational) :
    let saved := position strip (.inr side)
    (saved.x.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational)) = 0 ∧
      (saved.y.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational)) = 0 := by
  dsimp only [position]
  exact ⟨RationalFunction.derivative_eval_constant _ _ _, RationalFunction.derivative_eval_constant _ _ _⟩

/-- Every original side or corner position has its actual rational denominator domain. -/
public theorem position_defined (regular : strip.Regular) (item : Sum Index Index) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : (position strip item).Defined ⟨time, 0⟩ := by
  cases item with
  | inl side =>
    rw [position_side]
    exact Side.image_defined regular time lower upper
  | inr side =>
    unfold position
    exact ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _⟩

/-- Every position used for the frame is a genuine point in the original strip. -/
public theorem position_mem (regular : strip.Regular) (item : Sum Index Index) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : strip.Contains ((position strip item).eval ⟨time, 0⟩) := by
  cases item with
  | inl side =>
    rw [position_side]
    exact Side.image_mem regular time lower upper
  | inr side =>
    rw [position_corner]
    exact Side.image_mem regular 1 (by decide +kernel) (le_refl _)

/-- The fixed corner starts at the actual terminal physical point of the same original side. -/
public theorem sideCorner_position (strip : GraphStrip) (side : Index) :
    (position strip (.inl side)).eval ⟨1, 0⟩ = (position strip (.inr side)).eval ⟨0, 0⟩ := by
  rw [position_side, position_corner]

/-- The fixed corner ends at the actual initial physical point of the next original side. -/
public theorem cornerSide_position (bank : Bank strip) (regular : strip.Regular) (side : Index) :
    (position strip (.inr side)).eval ⟨1, 0⟩ = (position strip (.inl (next side))).eval ⟨0, 0⟩ := by
  have unit : (0 : Rational) ≤ 1 := by decide +kernel
  have raw := Boundary.join bank regular side
  have last := (bank.get side).eval regular 1 unit (le_refl _)
  have first := (bank.get (next side)).eval regular 0 (le_refl _) unit
  have equal := last.symm.trans (raw.trans first)
  rw [position_corner, position_side, Side.image_eval regular 1 unit (le_refl _),
    Side.image_eval regular 0 (le_refl _) unit]
  exact Point.ext (congrArg Canonical.re equal) (congrArg Canonical.im equal)

/-- The actual canonical frame coefficient matrix along the retained rational position path. -/
public def along (metric : Field) (density : RationalFunction 2) (position : RationalMap) :
    Matrix (RationalFunction 2) :=
  Matrix.map (fun coefficient => coefficient.compose (environment position))
    (DeterminantFactor.frameExpressions metric density)

/-- The stored matrix composes the actual original canonical coefficients with the same position map. -/
public theorem along_original (metric : Field) (density : RationalFunction 2) (position : RationalMap) :
    along metric density position = Matrix.map
      (fun coefficient => coefficient.compose (environment position))
      (DeterminantFactor.frameExpressions metric density) := by
  unfold along
  rfl

set_option genInjectivity false in
/-- The retained action of the original rational canonical frame on a saved original unit direction.

Both original curve and position are indices. The guarded matrix action
and prepared turning edge retain the same original coefficient and
differential caches.
-/
public structure Image {curve : RationalCurve} (metric : Field) (density : RationalFunction 2)
    (position : RationalMap) (source : Prepared curve 0 1) where
  /-- The same original composed frame matrix, prepared once. -/
  coefficients : Matrix (RationalFunction 2)
  /-- Each original frame coefficient uses the same physical position map. -/
  coefficients_eq : coefficients = along metric density position
  /-- The original matrix-action quotient and its retained differential. -/
  action : Prepared.MatrixImage source coefficients
  /-- Prepare the actual original matrix-action quotient for turning. -/
  direction : Prepared action.horizontal.curve 0 1
  /-- The turning preparation reuses the guarded matrix-image differential. -/
  differential_eq : direction.differential = action.differential

namespace Image

variable {metric : Field} {density : RationalFunction 2} {curve : RationalCurve}
variable {positionMap : RationalMap} {source : Prepared curve 0 1}

/-- Prepare the actual image coefficients, rational quotient, derivative cache and signed direction path once. -/
public def prepare (metric : Field) (density : RationalFunction 2)
    (position : RationalMap) (source : Prepared curve 0 1) : Image metric density position source :=
  let coefficients := along metric density position
  let action := Prepared.MatrixImage.prepare source coefficients
  ⟨coefficients, rfl, action, Prepared.ofDifferential action.differential 0 1,
    Prepared.ofDifferential_differential _ _ _⟩

/-- The framed direction retains the exact original proper unit interval. -/
public theorem proper (saved : Image metric density positionMap source) :
    saved.direction.edge.start < saved.direction.edge.stop := by
  rw [saved.direction.edge_start, saved.direction.edge_stop]
  decide +kernel

/-- Check the actual retained framed direction with the existing bounded ordered-ray classifier. -/
public def check (saved : Image metric density positionMap source) (depth : Nat) :
    RayOutcome saved.direction.edge saved.proper :=
  RayOutcome.check saved.direction.edge saved.proper depth

/-- The exact original frame-image attempt keeps its supplied finite depth. -/
public theorem check_budget (saved : Image metric density positionMap source) (depth : Nat) :
    (saved.check depth).budget = depth := by
  unfold check
  exact RayOutcome.check_budget _ _ _

/-- The retained triangular image reads the same original coefficients on their defined domains.

Matrix composition uses the actual physical position and the original
source direction. The matrix domain permits any defined vertical scale.
-/
public theorem point_of_domains (saved : Image metric density positionMap source) (time : Rational)
    (curveDefined : curve.denominatorAt time ≠ 0) (positionDefined : positionMap.Defined ⟨time, 0⟩)
    (admitted : metric.Admitted (positionMap.eval ⟨time, 0⟩))
    (densityDefined : density.Defined (environment (positionMap.eval ⟨time, 0⟩))) :
    let atPoint := positionMap.eval ⟨time, 0⟩
    let action := transform (Matrix.RationalFunctions.eval (environment atPoint)
      (DeterminantFactor.frameExpressions metric density)) (source.chartPoint time)
    saved.action.horizontal.curve.denominatorAt time ≠ 0 ∧
      saved.action.horizontal.curve.point time = ⟨action.x, action.y⟩ := by
  let point : Point Rational := ⟨time, 0⟩
  let matrix := DeterminantFactor.frameExpressions metric density
  have matrixDefined : Matrix.RationalFunctions.Defined matrix (environment (positionMap.eval point)) :=
    ⟨admitted.1.1, admitted.1.2.1, RationalFunction.defined_constant _ _, densityDefined⟩
  have composedDefined : Matrix.RationalFunctions.Defined saved.coefficients (environment point) := by
    rewrite [saved.coefficients_eq, along_original]
    exact Matrix.RationalFunctions.defined_compose matrix _ _ _
      (positionMap.coordinate_defined point positionDefined) (fun axis => (positionMap.coordinate_eval point axis).symm)
      matrixDefined
  have composedValue : Matrix.RationalFunctions.eval (environment point) saved.coefficients =
      Matrix.RationalFunctions.eval (environment (positionMap.eval point)) matrix := by
    rewrite [saved.coefficients_eq, along_original]
    exact Matrix.RationalFunctions.eval_compose matrix _ _ _
      (positionMap.coordinate_defined point positionDefined) (fun axis => (positionMap.coordinate_eval point axis).symm)
      matrixDefined
  have reading := saved.action.point time curveDefined composedDefined
  rewrite [composedValue] at reading
  exact ⟨saved.action.defined time curveDefined composedDefined,
    Purelib.Data.Gaussian.Basic.ext (congrArg Point.x reading) (congrArg Point.y reading)⟩

/-- The same guarded quotient reads the actual frame matrix at the same physical point on the original direction.

The domain evidence refers separately to the native direction, its
physical position, the metric at that position, and the original admitted
density factor.
-/
public theorem point (saved : Image metric density positionMap source)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric) (time : Rational)
    (curveDefined : curve.denominatorAt time ≠ 0) (positionDefined : positionMap.Defined ⟨time, 0⟩)
    (admitted : metric.Admitted (positionMap.eval ⟨time, 0⟩))
    (inside : strip.Contains (positionMap.eval ⟨time, 0⟩)) :
    let atPoint := positionMap.eval ⟨time, 0⟩
    let action := transform (Matrix.RationalFunctions.eval (environment atPoint)
      (DeterminantFactor.frameExpressions metric density)) (source.chartPoint time)
    saved.action.horizontal.curve.denominatorAt time ≠ 0 ∧
      saved.action.horizontal.curve.point time = ⟨action.x, action.y⟩ :=
  saved.point_of_domains time curveDefined positionDefined admitted (factor.density_defined _ admitted inside)

/-- Positive triangular frame values preserve the exact signed crossing count.

The original source and image scans retain their own guarded quotients.
The positive diagonal floors and mixed-entry ceiling pay the varying
triangular deformation, independently of the origin of the vertical scale.
-/
public theorem crossings_eq_of_domains (saved : Image metric density positionMap source)
    (sourceScan : Comparison source.edge parameter) (targetScan : Comparison saved.direction.edge parameter)
    (curveDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (positionDefined : ∀ time, 0 ≤ time → time ≤ 1 → positionMap.Defined ⟨time, 0⟩)
    (metricAdmitted : ∀ time, 0 ≤ time → time ≤ 1 → metric.Admitted (positionMap.eval ⟨time, 0⟩))
    (densityDefined : ∀ time, 0 ≤ time → time ≤ 1 → density.Defined (environment (positionMap.eval ⟨time, 0⟩)))
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ time, 0 ≤ time → time ≤ 1 →
      lowerA ≤ (metric.formAt (positionMap.eval ⟨time, 0⟩)).matrix.a ∧
      lowerD ≤ density.eval (environment (positionMap.eval ⟨time, 0⟩)) ∧
      (metric.formAt (positionMap.eval ⟨time, 0⟩)).matrix.b ^ 2 ≤ mixedSquared) :
    targetScan.traversal.crossings = sourceScan.traversal.crossings := by
  have sourceUnit := comparison_unit source sourceScan
  have targetUnit := comparison_unit saved.direction targetScan
  have initial := sourceUnit.1
  have terminal := sourceUnit.2
  have same : targetScan.interval = sourceScan.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨targetUnit.1.trans initial.symm, targetUnit.2.trans terminal.symm⟩
  have proper : sourceScan.interval.lower < sourceScan.interval.upper := by
    rw [initial, terminal]
    decide +kernel
  let physical (time : Rational) := positionMap.eval ⟨time, 0⟩
  let first (time : Rational) := (metric.formAt (physical time)).matrix.a
  let mixed (time : Rational) := (metric.formAt (physical time)).matrix.b
  let last (time : Rational) := density.eval (environment (physical time))
  let sourceScale (time : Rational) := (curve.denominatorAt time).normSq
  let imageScale (time : Rational) := (saved.action.horizontal.curve.denominatorAt time).normSq
  let ratio (time : Rational) := imageScale time / sourceScale time
  have lower {time : Rational} (inside : sourceScan.interval.Contains time) : 0 ≤ time := initial ▸ inside.1
  have upper {time : Rational} (inside : sourceScan.interval.Contains time) : time ≤ 1 := terminal ▸ inside.2
  have read (time : Rational) (inside : sourceScan.interval.Contains time) :=
    saved.point_of_domains time (curveDefined time (lower inside) (upper inside))
      (positionDefined time (lower inside) (upper inside)) (metricAdmitted time (lower inside) (upper inside))
      (densityDefined time (lower inside) (upper inside))
  have positiveSource (time : Rational) (inside : sourceScan.interval.Contains time) : 0 < sourceScale time :=
    source.scale_positive time (curveDefined time (lower inside) (upper inside))
  have positiveImage (time : Rational) (inside : sourceScan.interval.Contains time) : 0 < imageScale time :=
    saved.direction.scale_positive time (read time inside).1
  refine (sourceScan.positive_triangular_readings targetScan same proper first mixed last ratio lowerA lowerD
    mixedSquared positiveA positiveD mixedNonnegative (fun time inside => bounds time (lower inside) (upper inside))
    (fun time inside => Fraction.Order.Field.div_pos_direct (positiveImage time inside) (positiveSource time inside))
    ?_).1
  intro time inside
  have imageValue : saved.direction.position parameter time =
      (⟨first time * (source.position parameter time).re + mixed time * (source.position parameter time).im,
        last time * (source.position parameter time).im⟩ : Pair Rational parameter) := by
    have reading := (read time inside).2
    dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, DeterminantFactor.frameExpressions] at reading
    rw [RationalFunction.eval_constant, zero_mul, zero_add] at reading
    exact Pair.ext (congrArg Purelib.Data.Gaussian.Basic.re reading) (congrArg Purelib.Data.Gaussian.Basic.im reading)
  rw [saved.direction.value_eq parameter time (read time inside).1,
    source.value_eq parameter time (curveDefined time (lower inside) (upper inside)), imageValue]
  have linear : (⟨first time * (Pair.scale (sourceScale time) (source.position parameter time)).re +
      mixed time * (Pair.scale (sourceScale time) (source.position parameter time)).im,
      last time * (Pair.scale (sourceScale time) (source.position parameter time)).im⟩ : Pair Rational parameter) =
    Pair.scale (sourceScale time) ⟨first time * (source.position parameter time).re +
      mixed time * (source.position parameter time).im, last time * (source.position parameter time).im⟩ := by
    apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  rw [linear, Pair.scale_scale]
  dsimp only [ratio]
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ (positiveSource time inside).ne']

/-- An exact metric-factor image is a positive triangular image on the original boundary domain. -/
public theorem crossings_eq (saved : Image metric density positionMap source)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric)
    (sourceScan : Comparison source.edge parameter) (targetScan : Comparison saved.direction.edge parameter)
    (curveDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (positionDefined : ∀ time, 0 ≤ time → time ≤ 1 → positionMap.Defined ⟨time, 0⟩)
    (positionMem : ∀ time, 0 ≤ time → time ≤ 1 → strip.Contains (positionMap.eval ⟨time, 0⟩))
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared) :
    targetScan.traversal.crossings = sourceScan.traversal.crossings :=
  saved.crossings_eq_of_domains sourceScan targetScan curveDefined positionDefined
    (fun time lower upper => metricAdmitted _ (positionMem time lower upper))
    (fun time lower upper => factor.density_defined _ (metricAdmitted _ (positionMem time lower upper))
      (positionMem time lower upper))
    lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative
    (fun time lower upper => bounds _ (positionMem time lower upper))

end Image

/-- Each ordinal selects its own occurrence of the retained alternating word. -/
@[expose] public def occurrence (index : Fin word.length) : Sum Index Index :=
  word[index.val]'index.isLt

/-- Locate the original chronological occurrence of one indexed side or corner. -/
@[expose] public def ordinal : Sum Index Index → Fin word.length
  | .inl side => ⟨2 * side.val, by
    have bounded := side.isLt
    change 2 * side.val < 8
    omega0⟩
  | .inr side => ⟨2 * side.val + 1, by
    have bounded := side.isLt
    change 2 * side.val + 1 < 8
    omega0⟩

/-- The recovered position selects the exact same original side or corner occurrence. -/
public theorem occurrence_ordinal (item : Sum Index Index) : occurrence (ordinal item) = item := by
  have slots : ∀ side : Index, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide +kernel
  cases item with
  | inl side => rcases slots side with rfl | rfl | rfl | rfl <;> rfl
  | inr side => rcases slots side with rfl | rfl | rfl | rfl <;> rfl

/-- The original curve underlying a side tangent or a corner occurrence. -/
@[expose] public def curveAt (geometry : Boundary.Bank strip) : Sum Index Index → RationalCurve
  | .inl side => (geometry.get side).differential.tangentCurve
  | .inr side => cornerCurve geometry side

/-- Read the saved actual native preparation for the original boundary occurrence. -/
@[expose] public def nativeAt (geometry : Boundary.Bank strip)
    (sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1) :
    (item : Sum Index Index) → Prepared (curveAt geometry item) 0 1
  | .inl side => sides side
  | .inr side => corners side

attribute [local irreducible] Boundary.ofStrip Boundary.cornerCurve Boundary.image GraphStrip.forward Boundary.clock in
set_option genInjectivity false in
/-- The eight canonical-frame actions retain their exact original positions and direction preparations.

Separate indexed vectors keep every side and adjacent corner available
through the original alternating boundary word.
-/
public structure Bank (metric : Field) (density : RationalFunction 2) (geometry : Boundary.Bank strip)
    (sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1) where
  /-- Each original physical side has its own saved frame action. -/
  sides : DependentVector fun index => Image metric density (position strip (.inl index)) (sides index)
  /-- Each adjacent corner has its own saved action at the corner's original physical point. -/
  corners : DependentVector fun index => Image metric density (position strip (.inr index)) (corners index)

namespace Bank

variable {metric : Field} {density : RationalFunction 2} {geometry : Boundary.Bank strip}
  {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
  {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}

/-- Save each of the original side and corner frame actions once. -/
public def prepare (metric : Field) (density : RationalFunction 2) (geometry : Boundary.Bank strip)
    (sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1) :
    Bank metric density geometry sides corners :=
  ⟨DependentVector.ofFn fun side => Image.prepare metric density (position strip (.inl side)) (sides side),
    DependentVector.ofFn fun side => Image.prepare metric density (position strip (.inr side)) (corners side)⟩

/-- Read the retained canonical-frame action at its original alternating-word index. -/
@[expose] public def get (saved : Bank metric density geometry sides corners) :
    (item : Sum Index Index) → Image metric density (position strip item) (nativeAt geometry sides corners item)
  | .inl side => saved.sides.get side
  | .inr side => saved.corners.get side

/-- The ordered checks refer to the exact guarded edge of every retained original occurrence. -/
public abbrev Checks (saved : Bank metric density geometry sides corners) :=
  OrderedPreparation.RayChecks (fun slot => (saved.get (occurrence slot)).direction.edge)
    (fun slot => (saved.get (occurrence slot)).proper)

/-- Run the existing bounded checks once in the exact original chronological order. -/
public def check (saved : Bank metric density geometry sides corners) (depth : Nat) : saved.Checks :=
  OrderedPreparation.checkRays
    (fun slot => (saved.get (occurrence slot)).direction.edge) (fun slot => (saved.get (occurrence slot)).proper) depth

/-- Each original ordered ray attempt retains its supplied finite depth. -/
public theorem check_budget (saved : Bank metric density geometry sides corners) (depth : Nat)
    (slot : Fin word.length) : ((saved.check depth).get slot).budget = depth := by
  unfold check
  exact OrderedPreparation.checkRays_budget _ _ _ _

/-- Scan the already checked canonical-frame edges without rebuilding the action or clearance attempt. -/
public def scans (saved : Bank metric density geometry sides corners) (checks : saved.Checks)
    (accepted : ∀ slot, (checks.get slot).accepted = true) (positive : 0 < parameter)
    (item : Sum Index Index) : Comparison (saved.get item).direction.edge parameter :=
  let slot := ordinal item
  let original := (checks.get slot).scan positive (accepted slot)
  original.cast (congrArg (fun value => (saved.get value).direction.edge) (occurrence_ordinal item))

/-- Word-index adoption retains the exact comparison computed from the checked original ordinal. -/
public theorem scans_original (saved : Bank metric density geometry sides corners) (checks : saved.Checks)
    (accepted : ∀ slot, (checks.get slot).accepted = true) (positive : 0 < parameter) (item : Sum Index Index) :
    HEq (saved.scans checks accepted positive item)
      ((checks.get (ordinal item)).scan positive (accepted (ordinal item))) := by
  unfold scans
  exact Comparison.cast_original _ _

/-- Every original native direction retains its rational quotient domain throughout the unit interval. -/
private theorem source_defined (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (item : Sum Index Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (curveAt geometry item).denominatorAt time ≠ 0 := by
  cases item with
  | inl side =>
    exact (geometry.get side).differential.tangentCurve_defined time
      ((geometry.get side).defined regular time lower upper)
  | inr side =>
    exact (corner_valid geometry regular proper expressions side time).1

/-- The exact image and its domain on the original side or corner position. -/
private theorem point_of_domains (saved : Bank metric density geometry sides corners)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (item : Sum Index Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let atPoint := (position strip item).eval ⟨time, 0⟩
    let raw := (nativeAt geometry sides corners item).chartPoint time
    let actual := transform (Matrix.RationalFunctions.eval (environment atPoint)
      (DeterminantFactor.frameExpressions metric density)) raw
    (saved.get item).action.horizontal.curve.denominatorAt time ≠ 0 ∧
      (saved.get item).action.horizontal.curve.point time = ⟨actual.x, actual.y⟩ := by
  have inside := position_mem regular item time lower upper
  exact (saved.get item).point_of_domains time
    (source_defined (geometry := geometry) regular proper expressions item time lower upper)
    (position_defined regular item time lower upper) (metricAdmitted _ inside) (densityDefined _ inside)

/-- The actual triangular image retains its quotient domain at every original clock point. -/
public theorem defined_of_domains (saved : Bank metric density geometry sides corners)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (item : Sum Index Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.get item).action.horizontal.curve.denominatorAt time ≠ 0 :=
  (saved.point_of_domains metricAdmitted densityDefined regular proper expressions item time lower upper).1

/-- The original factored frame quotient retains its domain at each original clock point. -/
public theorem defined (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (item : Sum Index Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.get item).action.horizontal.curve.denominatorAt time ≠ 0 :=
  saved.defined_of_domains metricAdmitted
    (fun point inside => factor.density_defined point (metricAdmitted point inside) inside)
    regular proper expressions item time lower upper

/-- Framing the terminal and initial original directions at their common physical point preserves their join. -/
private theorem join_of_domains (saved : Bank metric density geometry sides corners)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (left right : Sum Index Index)
    (sourcePoint : (position strip left).eval ⟨1, 0⟩ = (position strip right).eval ⟨0, 0⟩)
    (sourceDirection : (curveAt geometry left).point 1 = (curveAt geometry right).point 0)
    (leftScan : Comparison (saved.get left).direction.edge parameter)
    (rightScan : Comparison (saved.get right).direction.edge parameter) :
    leftScan.traversal.terminal.direction = rightScan.traversal.initial.direction := by
  have unit : (0 : Rational) ≤ 1 := by decide +kernel
  have last := saved.point_of_domains metricAdmitted densityDefined regular proper expressions left 1 unit (le_refl _)
  have first := saved.point_of_domains metricAdmitted densityDefined regular proper expressions right 0 (le_refl _) unit
  have direction := last.2
  dsimp only [Prepared.chartPoint] at direction
  dsimp only [Prepared.chartPoint] at first
  rw [sourcePoint, sourceDirection] at direction
  exact join_scans (saved.get left).direction (saved.get right).direction leftScan rightScan last.1 first.1
    (direction.trans first.2.symm)

/-- The independent scans of a positive triangular frame retain the original closed full lift.

The same frame coefficients are evaluated at each common physical
boundary endpoint. The two diagonal floors and the mixed-entry ceiling
derive the occurrence-wise crossing equalities.
-/
public theorem triangularReadings (saved : Bank metric density geometry sides corners)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter) (positive : 0 < parameter)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared) :
    (∀ side, (scans (.inl side)).traversal.terminal.direction = (scans (.inr side)).traversal.initial.direction) ∧
    (∀ side, (scans (.inr side)).traversal.terminal.direction =
      (scans (.inl (next side))).traversal.initial.direction) ∧
    Lifted.sum positive (fun item => (scans item).traversal.turn) word = Lifted.integerTurns positive 1 := by
  have sideCorner (side : Index) :=
    saved.join_of_domains metricAdmitted densityDefined regular proper expressions (.inl side) (.inr side)
      (sideCorner_position strip side) (corner_joins geometry side).1 (scans (.inl side)) (scans (.inr side))
  have cornerSide (side : Index) :=
    saved.join_of_domains metricAdmitted densityDefined regular proper expressions (.inr side) (.inl (next side))
      (cornerSide_position geometry regular side) (corner_joins geometry side).2
      (scans (.inr side)) (scans (.inl (next side)))
  have compare (item : Sum Index Index)
      (nativeScan : Comparison (nativeAt geometry sides corners item).edge parameter) :
      (scans item).traversal.crossings = nativeScan.traversal.crossings :=
    (saved.get item).crossings_eq_of_domains nativeScan (scans item)
      (source_defined (geometry := geometry) regular proper expressions item) (position_defined regular item)
      (fun time lower upper => metricAdmitted _ (position_mem regular item time lower upper))
      (fun time lower upper => densityDefined _ (position_mem regular item time lower upper))
      lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative
      (fun time lower upper => bounds _ (position_mem regular item time lower upper))
  have crossings (item : Sum Index Index) :
      (scans item).traversal.crossings =
        (scanAt geometry sides corners sideScans cornerScans item).traversal.crossings := by
    cases item with
    | inl side => exact compare (.inl side) (sideScans side)
    | inr side => exact compare (.inr side) (cornerScans side)
  exact ⟨sideCorner, cornerSide,
    framed_turns_eq_one geometry regular proper expressions sides corners sideScans cornerScans positive scans
      sideCorner cornerSide crossings⟩

/-- The framed side finishes at the exact initial normalized ray of its framed outgoing corner. -/
public theorem sideCorner_join (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter) (side : Index) :
    (scans (.inl side)).traversal.terminal.direction = (scans (.inr side)).traversal.initial.direction :=
  saved.join_of_domains metricAdmitted (fun point inside => factor.density_defined point (metricAdmitted point inside)
    inside) regular proper expressions (.inl side) (.inr side)
    (sideCorner_position strip side) (corner_joins geometry side).1 (scans (.inl side)) (scans (.inr side))

/-- The framed corner finishes at the exact initial normalized ray of the next framed side. -/
public theorem cornerSide_join (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter) (side : Index) :
    (scans (.inr side)).traversal.terminal.direction = (scans (.inl (next side))).traversal.initial.direction :=
  saved.join_of_domains metricAdmitted (fun point inside => factor.density_defined point (metricAdmitted point inside)
    inside) regular proper expressions (.inr side) (.inl (next side))
    (cornerSide_position geometry regular side) (corner_joins geometry side).2
    (scans (.inr side)) (scans (.inl (next side)))

/-- The canonical frame preserves exactly the original signed crossing of each occurrence. -/
public theorem crossings_eq (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared) (item : Sum Index Index) :
    (scans item).traversal.crossings =
      (scanAt geometry sides corners sideScans cornerScans item).traversal.crossings := by
  have compare (item : Sum Index Index)
      (nativeScan : Comparison (nativeAt geometry sides corners item).edge parameter) :
      (scans item).traversal.crossings = nativeScan.traversal.crossings :=
    (saved.get item).crossings_eq factor metricExpressions nativeScan (scans item)
      (source_defined (geometry := geometry) regular proper expressions item) (position_defined regular item)
      (position_mem regular item) metricAdmitted lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative bounds
  cases item with
  | inl side => exact compare (.inl side) (sideScans side)
  | inr side => exact compare (.inr side) (cornerScans side)

/-- The actual joined canonical-frame boundary has full lifted turn one.

The original strips and their two scan banks remain separate. The original
metric floors pay the occurrence-wise crossing relation, while the two
exact physical endpoint joins close the actual target word.
-/
public theorem turns_eq_one (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter) (positive : 0 < parameter)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared) :
    Lifted.sum positive (fun item => (scans item).traversal.turn) word = Lifted.integerTurns positive 1 :=
  framed_turns_eq_one geometry regular proper expressions sides corners sideScans cornerScans positive scans
    (saved.sideCorner_join factor metricExpressions metricAdmitted regular proper expressions scans)
    (saved.cornerSide_join factor metricExpressions metricAdmitted regular proper expressions scans)
    (saved.crossings_eq factor metricExpressions metricAdmitted regular proper expressions sideScans cornerScans scans
      lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative bounds)

end Bank

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
