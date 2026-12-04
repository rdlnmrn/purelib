module

public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Observation
public import Purelib.Geometry.Plane.RationalForm.Green.Directed
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm.Bounds
public import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Direct rational-period Green readings in an admitted original rational chart -/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (AbsoluteBounds)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → AuxiliaryInterval
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)

variable {map : RationalMap} {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials}

/-- Read the original spatial exterior through the retained auxiliary period tags. -/
def exteriorAt (original : Curvature.Expressions connection) (grid : Quadrature)
    (point : Point Rational) : Rational :=
  AuxiliaryInterval.taggedReading grid.cells
    (fun time => (Density.periodExterior original time).eval (environment point))

/-- The exterior is the original finite weighted fold of the exact auxiliary slice values. -/
theorem exteriorAt_reading (original : Curvature.Expressions connection) (grid : Quadrature)
    (point : Point Rational) :
    exteriorAt original grid point = AuxiliaryInterval.taggedReading grid.cells
      (fun time => (Density.periodExterior original time).eval (environment point)) := (rfl)

/-- Read the signed Gaussian curvature of the original metric in the same unnormalized period units. -/
def areaAt (original : Curvature.Expressions connection) (grid : Quadrature)
    (point : Point Rational) : Rational :=
  -original.gaussian.eval (environment point) * grid.density (connection.determinant.eval (environment point))

/-- The signed Green area uses the negative of the original Gaussian observation. -/
theorem areaAt_eq (original : Curvature.Expressions connection) (grid : Quadrature) (point : Point Rational) :
    areaAt original grid point =
      -original.gaussian.eval (environment point) * grid.density (connection.determinant.eval (environment point)) :=
  (rfl)

/-- The same mesh reads the signed Green density as the opposite of the original Gaussian density.

The auxiliary weight and signed chart Jacobian stay at the original tag
in both readings. The sign follows the orientation of the connection exterior. -/
theorem signedArea_eq_neg (original : Curvature.Expressions connection) (grid : Quadrature)
    (expressions : RationalMap.Expressions map) {box : Box} (mesh : Mesh box) :
    mesh.reading (fun tag => areaAt original grid (map.eval ⟨tag.re, tag.im⟩) *
      expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) =
      -mesh.reading (fun tag =>
        (original.gaussian.eval (environment (map.eval ⟨tag.re, tag.im⟩)) *
          expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) *
        grid.density (metric.determinant.eval (environment (map.eval ⟨tag.re, tag.im⟩)))) := by
  let positive (tag : Canonical) :=
    (original.gaussian.eval (environment (map.eval ⟨tag.re, tag.im⟩)) *
      expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) *
    grid.density (metric.determinant.eval (environment (map.eval ⟨tag.re, tag.im⟩)))
  let negative (tag : Canonical) := areaAt original grid (map.eval ⟨tag.re, tag.im⟩) *
    expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
  change mesh.reading negative = -mesh.reading positive
  induction mesh with
  | leaf tag =>
      change negative tag.point * Box.Content.boxContent _ = -(positive tag.point * Box.Content.boxContent _)
      change (areaAt original grid _ * _) * _ = -(((_ * _) * _) * _)
      rw [areaAt_eq, connection.determinant_eq]
      ring1
  | vertical _ _ left right first last =>
      change left.reading negative + right.reading negative = -(left.reading positive + right.reading positive)
      rw [first, last]
      ring1
  | horizontal _ _ left right first last =>
      change left.reading negative + right.reading negative = -(left.reading positive + right.reading positive)
      rw [first, last]
      ring1

/-- The original weighted Gaussian slice folds to the same original period and Gaussian data. -/
private theorem gaussianReading_eq (original : Curvature.Expressions connection) (grid : Quadrature)
    (point : Point Rational) (admitted : metric.Admitted point) :
    AuxiliaryInterval.taggedReading grid.cells
      (fun time => (Density.periodGaussian original time).eval (environment point)) =
      -areaAt original grid point := by
  let determinant := connection.determinant.eval (environment point)
  let gaussian := original.gaussian.eval (environment point)
  let values := Curvature.Values.ofExpressions connection point admitted
  have determinantExact : values.data.form.determinant = determinant :=
    (congrArg Gram.determinant values.data.form_eq).trans (connection.determinant_eval point admitted.1).symm
  have exactSlice (time : Rational) :
      (Density.periodGaussian original time).eval (environment point) =
        gaussian * QuarterPeriod.densityKernel determinant time := by
    rw [Density.periodGaussian_eval original values.differential time values.curvature, determinantExact,
      ← original.gaussian_eval values.curvature]
  have weighted :
      AuxiliaryInterval.taggedReading grid.cells
      (fun time => (Density.periodGaussian original time).eval (environment point)) =
        AuxiliaryInterval.taggedReading grid.cells (QuarterPeriod.densityKernel determinant) * gaussian := by
    unfold AuxiliaryInterval.taggedReading
    rw [← sum_mul_right]
    apply sum_congr
    intro cell _
    change cell.signedLength * (Density.periodGaussian original cell.start).eval (environment point) = _
    rw [exactSlice]
    ring1
  rw [weighted, ← grid.density_eq_tagged]
  unfold areaAt
  ring1

/-- Integrating the same auxiliary slices pays the discrepancy between original exterior and Gaussian densities. -/
theorem exteriorAt_sub_areaAt_le (original : Curvature.Expressions connection) (grid : Quadrature)
    (point : Point Rational) {admitted : metric.Admitted point}
    (values : Curvature.Values connection point admitted) {lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1)
    (floor : lower ≤ connection.determinant.eval (environment point)) :
    Fraction.abs (exteriorAt original grid point - areaAt original grid point) ≤
      (1 / 2 : Rational) ^ grid.depth *
        ((lower / 2)⁻¹ ^ 2 * (5 + 3 * connection.determinant.eval (environment point))) *
        Fraction.abs (Density.periodExteriorDefectScale values.differential) := by
  have determinant : connection.determinant.eval (environment point) = values.data.form.determinant :=
    (connection.determinant_eval point admitted.1).trans (congrArg Gram.determinant values.data.form_eq).symm
  have error := Density.periodExterior_error original values.curvature grid positive unit (floor.trans_eq determinant)
  rw [← determinant] at error
  have sum : AuxiliaryInterval.taggedReading grid.cells (fun time =>
      (Density.periodExterior original time).eval (environment point) +
        (Density.periodGaussian original time).eval (environment point)) =
      exteriorAt original grid point +
        AuxiliaryInterval.taggedReading grid.cells
          (fun time => (Density.periodGaussian original time).eval (environment point)) := by
    simp only [exteriorAt, AuxiliaryInterval.taggedReading]
    rw [← sum_add]
    apply sum_congr
    intro cell _
    ring1
  rw [sum, gaussianReading_eq original grid point admitted] at error
  exact error

/-- Transfer the period exterior error to the original spatial chart tags and signed Jacobian.

The same retained mesh reads both original coefficients. The area content
scales the auxiliary error using the supplied pointwise source and
Jacobian bound. -/
theorem mapped_reading_sub_le (original : Curvature.Expressions connection) (grid : Quadrature)
    (expressions : RationalMap.Expressions map) {box : Box} (mesh : Mesh box)
    (admitted : ∀ tag : Canonical, box.Contains tag → metric.Admitted (map.eval ⟨tag.re, tag.im⟩))
    {lower upper magnitude : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (determinantBounds : ∀ tag : Canonical, box.Contains tag →
      lower ≤ connection.determinant.eval (environment (map.eval ⟨tag.re, tag.im⟩)) ∧
      connection.determinant.eval (environment (map.eval ⟨tag.re, tag.im⟩)) ≤ upper)
    (scale : ∀ (tag : Canonical) (inside : box.Contains tag),
      Fraction.abs (Density.periodExteriorDefectScale
        (Curvature.Values.ofExpressions connection _ (admitted tag inside)).differential) *
        Fraction.abs (expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤
          magnitude) :
    let read (source : Point Rational → Rational) (tag : Canonical) :=
      source (map.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
    Fraction.abs (mesh.reading (read (exteriorAt original grid)) - mesh.reading (read (areaAt original grid))) ≤
      Box.Content.boxContent box * ((1 / 2 : Rational) ^ grid.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * upper)) *
        magnitude) := by
  let timeFactor := (1 / 2 : Rational) ^ grid.depth
  let normFactor := (lower / 2)⁻¹ ^ 2
  have timeNonnegative : 0 ≤ timeFactor := Arithmetic.pow_nonneg_direct (by decide) grid.depth
  have normNonnegative : 0 ≤ normFactor := Arithmetic.sq_nonneg_direct _
  dsimp only
  apply mesh.reading_sub_le
  intro tag inside
  let physical := map.eval ⟨tag.re, tag.im⟩
  let jacobian := expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
  let values := Curvature.Values.ofExpressions connection physical (admitted tag inside)
  let parameter := connection.determinant.eval (environment physical)
  let defect := Fraction.abs (Density.periodExteriorDefectScale values.differential)
  have bounds := determinantBounds tag inside
  have paid := exteriorAt_sub_areaAt_le original grid physical values positive unit bounds.1
  have derivativeBound : timeFactor * (normFactor * (5 + 3 * parameter)) ≤
      timeFactor * (normFactor * (5 + 3 * upper)) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.mul_le_mul_of_nonneg_left_direct
        bounds.2 (by decide))) normNonnegative) timeNonnegative
  have upperPositive : 0 < upper := positive.trans_le (bounds.1.trans bounds.2)
  have upperNonnegative : 0 ≤ 5 + 3 * upper := by
    change (0 : Rational) + 0 ≤ 5 + 3 * upper
    exact Arithmetic.add_le_add_direct (by decide)
      (Arithmetic.mul_nonneg_direct (by decide) upperPositive.le)
  have factorNonnegative := Arithmetic.mul_nonneg_direct timeNonnegative
    (Arithmetic.mul_nonneg_direct normNonnegative upperNonnegative)
  change Fraction.abs (exteriorAt original grid physical * jacobian - areaAt original grid physical * jacobian) ≤ _
  rw [show exteriorAt original grid physical * jacobian - areaAt original grid physical * jacobian =
    (exteriorAt original grid physical - areaAt original grid physical) * jacobian by ring1, abs_mul_direct]
  calc
    _ ≤ (timeFactor * (normFactor * (5 + 3 * parameter)) * defect) * Fraction.abs jacobian :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.abs_nonneg_direct _)
    _ = timeFactor * (normFactor * (5 + 3 * parameter)) * (defect * Fraction.abs jacobian) := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_direct derivativeBound (scale tag inside)
      (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _))
      factorNonnegative

/-- Read the signed physical exterior at one original auxiliary tag through its native chart. -/
@[expose] def exteriorPullback (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (time : Rational) (tag : Canonical) : Rational :=
  (Density.periodExterior original time).eval (environment (map.eval ⟨tag.re, tag.im⟩)) *
    expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))

/-- The original period connection slice contracted with the retained rational chart partials. -/
@[expose] def pulledForms (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (time : Rational) : VectorData (RationalFunction 2) 2 :=
  RationalMap.pullbackForm expressions (RationalMap.composeForm map (Density.periodConnection original time))

/-- The original native curl is the original chart's signed exterior at the same tag. -/
theorem curlAt_eq_exteriorPullback
    (expressions : RationalMap.Expressions map) (original : Curvature.Expressions connection)
    (time : Rational) (tag : Canonical) (chartDefined : map.Defined ⟨tag.re, tag.im⟩)
    (admitted : metric.Admitted (map.eval ⟨tag.re, tag.im⟩)) :
    RationalForm.Green.curlAt (pulledForms expressions original time) tag =
      exteriorPullback expressions original time tag := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let forms := Density.periodConnection original time
  let derivatives : RationalMap.FirstDerivatives :=
    vectorOfFn fun direction => vectorOfFn fun component => (forms.get component).derivative direction
  have actual (direction component : Fin 2) :
      (derivatives.get direction).get component = (forms.get component).derivative direction := by
    dsimp only [derivatives]
    rw [vectorOfFn_apply, vectorOfFn_apply]
  have defined := Density.periodConnection_defined original time _ admitted
  have identity := RationalMap.pullbackForm_exterior_eval expressions
    (RationalMap.composeForm_original map forms) point chartDefined defined derivatives actual
  rw [exteriorPullback, Density.periodExterior_eq_forms,
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_derivative 0 _ _ (defined 1))
      (RationalFunction.defined_derivative 1 _ _ (defined 0))]
  rw [actual 0 1, actual 1 0] at identity
  exact identity

/-- The common finite direct Green error scale reads the same retained denominator bounds. -/
@[noinline] def directSliceScale (source : Box) (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (time : Rational)
    (floors : {lower : VectorData Rational 2 //
      RationalMap.DenominatorFloors source (pulledForms expressions original time) lower}) :
    Rational :=
  let pulled := pulledForms expressions original time
  let bound (index : Fin 2) := AbsoluteBounds.ofQuotient (pulled.get index) source (floors.val.get index)
    (floors.property index).1 (floors.property index).2
  RationalForm.Green.dyadicCurlScale pulled source floors.val +
    RationalForm.Green.directedTagScale source _ _ (bound 0) (bound 1)

/-- Pay the original exterior of one auxiliary slice against the exact directed native-box reading. -/
theorem uniform_exterior_sub_directed_le (source : Box)
    (expressions : RationalMap.Expressions map) (original : Curvature.Expressions connection)
    (time : Rational) (meshDepth : Nat)
    (defined : ∀ tag : Canonical, source.Contains tag → map.Defined ⟨tag.re, tag.im⟩)
    (admitted : ∀ tag : Canonical, source.Contains tag → metric.Admitted (map.eval ⟨tag.re, tag.im⟩))
    (floors : {lower : VectorData Rational 2 //
      RationalMap.DenominatorFloors source (pulledForms expressions original time) lower})
    (observed : Mesh.Observation (Mesh.uniform source meshDepth) (exteriorPullback expressions original time)) :
    let pulled := pulledForms expressions original time
    let clock := AuxiliaryInterval.dyadic RationalForm.Green.unitClock meshDepth
    Fraction.abs (observed.total - RationalForm.Green.directedReading source pulled clock) ≤
      directSliceScale source expressions original time floors * (1 / 2 : Rational) ^ meshDepth := by
  let pulled := pulledForms expressions original time
  let mesh := Mesh.uniform source meshDepth
  let curl := mesh.observe (RationalForm.Green.curlAt pulled)
  have identity := Mesh.reading_congr mesh _ _ (fun tag inside =>
    curlAt_eq_exteriorPullback expressions original time tag (defined tag inside) (admitted tag inside))
  have same := curl.total_reading.trans (identity.trans observed.total_reading.symm)
  have paid := RationalForm.Green.uniform_curl_sub_directed_le source pulled meshDepth floors.val
    (fun index => (floors.property index).1) (fun index => (floors.property index).2) curl
  dsimp only at paid ⊢
  rwa [same] at paid

/-- Fold the exact native spatial Green scales using the retained original auxiliary period intervals. -/
@[noinline] def directScale (source : Box) (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (grid : Quadrature)
    (floors : ∀ time, {lower : VectorData Rational 2 //
      RationalMap.DenominatorFloors source (pulledForms expressions original time) lower}) : Rational :=
  AuxiliaryInterval.taggedReading grid.cells
    (fun time => directSliceScale source expressions original time (floors time))

/-- The original folded direct spatial error rate is nonnegative. -/
theorem directScale_nonnegative (source : Box) (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (grid : Quadrature)
    (floors : ∀ time, {lower : VectorData Rational 2 //
      RationalMap.DenominatorFloors source (pulledForms expressions original time) lower}) :
    0 ≤ directScale source expressions original grid floors := by
  unfold directScale AuxiliaryInterval.taggedReading
  apply sum_nonnegative
  intro cell belongs
  have length := Arithmetic.sub_nonneg_direct (grid.ordered cell belongs)
  apply Arithmetic.mul_nonneg_direct length
  let time := cell.start
  let pulled := pulledForms expressions original time
  let bound (index : Fin 2) := AbsoluteBounds.ofQuotient (pulled.get index) source ((floors time).val.get index)
    ((floors time).property index).1 ((floors time).property index).2
  have area := RationalForm.Green.dyadicCurlScale_nonnegative pulled source (floors time).val
  have top := Arithmetic.mul_nonneg_direct (bound 0).property.2.1
    (Arithmetic.sq_nonneg_direct (source.xUpper - source.xLower))
  have left := Arithmetic.mul_nonneg_direct (bound 1).property.2.1
    (Arithmetic.sq_nonneg_direct (source.yUpper - source.yLower))
  have sides := Arithmetic.add_le_add_direct top left
  rw [Fraction.Field.zero_add] at sides
  have paid := Arithmetic.add_le_add_direct area sides
  rw [Fraction.Field.zero_add] at paid
  exact paid

/-- Read the original directed native connection by exactly folding its original auxiliary slices. -/
@[expose] def directedPeriod (source : Box) (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (grid : Quadrature) (clock : List AuxiliaryInterval) : Rational :=
  AuxiliaryInterval.taggedReading grid.cells (fun time =>
    RationalForm.Green.directedReading source (pulledForms expressions original time) clock)

/-- Interchange the original finite area mesh and the auxiliary period tags. -/
theorem exteriorReading_eq {source : Box} (mesh : Mesh source) (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (grid : QuarterPeriod.Quadrature) :
    AuxiliaryInterval.taggedReading grid.cells (fun time => mesh.reading (exteriorPullback expressions original time)) =
      mesh.reading (fun tag => exteriorAt original grid (map.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) := by
  rw [← Mesh.reading_taggedReading_swap]
  apply Mesh.reading_congr
  intro tag _
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let physical (cell : AuxiliaryInterval) :=
    cell.signedLength * (Density.periodExterior original cell.start).eval (environment (map.eval point))
  let jacobian := expressions.determinant.eval (environment point)
  rw [exteriorAt_reading]
  change (grid.cells.map fun cell => cell.signedLength * exteriorPullback expressions original cell.start tag).sum =
    (grid.cells.map physical).sum * jacobian
  rw [← sum_mul_right]
  apply sum_congr
  intro cell _
  change cell.signedLength * (_ * jacobian) = (cell.signedLength * _) * jacobian
  exact (Fraction.Field.mul_assoc _ _ _).symm

/-- Pay the chart's actual weighted exterior and directed native box observations on the common spatial clock.

The box and map remain the original inputs. The auxiliary period may use
an independent depth. Every evaluated coefficient retains its own
literal denominator floor and the same finite auxiliary weight.
-/
theorem uniform_period_exterior_sub_directed_le (source : Box)
    (expressions : RationalMap.Expressions map) (original : Curvature.Expressions connection)
    (grid clock : Quadrature)
    (defined : ∀ tag : Canonical, source.Contains tag → map.Defined ⟨tag.re, tag.im⟩)
    (admitted : ∀ tag : Canonical, source.Contains tag → metric.Admitted (map.eval ⟨tag.re, tag.im⟩))
    (floors : ∀ time, {lower : VectorData Rational 2 //
      RationalMap.DenominatorFloors source (pulledForms expressions original time) lower}) :
    let mesh := Mesh.uniform source clock.depth
    Fraction.abs
      (mesh.reading (fun tag => exteriorAt original grid (map.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) -
        directedPeriod source expressions original grid clock.cells) ≤
      directScale source expressions original grid floors * (1 / 2 : Rational) ^ clock.depth := by
  let mesh := Mesh.uniform source clock.depth
  let left (time : Rational) := mesh.reading (exteriorPullback expressions original time)
  let right (time : Rational) := RationalForm.Green.directedReading source
    (pulledForms expressions original time) clock.cells
  let rate (time : Rational) := directSliceScale source expressions original time (floors time)
  let scale := (1 / 2 : Rational) ^ clock.depth
  have estimate := sum_sub_le
    (fun cell : AuxiliaryInterval => cell.signedLength * left cell.start)
    (fun cell : AuxiliaryInterval => cell.signedLength * right cell.start)
    (fun cell : AuxiliaryInterval => (cell.signedLength * rate cell.start) * scale) grid.cells (by
      intro cell member
      let originalArea := mesh.observe (exteriorPullback expressions original cell.start)
      have paid := uniform_exterior_sub_directed_le source expressions original cell.start clock.depth
        defined admitted (floors cell.start) originalArea
      dsimp only at paid
      have clocks : clock.cells = AuxiliaryInterval.dyadic RationalForm.Green.unitClock clock.depth := clock.cells_eq
      rw [originalArea.total_reading, ← clocks] at paid
      change Fraction.abs (left cell.start - right cell.start) ≤ rate cell.start * scale at paid
      have weight : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (grid.ordered cell member)
      rw [show cell.signedLength * left cell.start - cell.signedLength * right cell.start =
        cell.signedLength * (left cell.start - right cell.start) by ring1,
        abs_mul_direct, abs_of_nonnegative weight]
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct paid weight).trans_eq (by ring1))
  rw [sum_mul_right] at estimate
  change Fraction.abs (AuxiliaryInterval.taggedReading grid.cells left - directedPeriod source expressions
    original grid clock.cells) ≤ _ at estimate
  rwa [exteriorReading_eq mesh expressions original grid] at estimate

/-- The Gaussian curvature density in the actual original chart orientation. -/
@[expose] def mappedCurvature (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (grid : Quadrature) (tag : Canonical) : Rational :=
  let native : Point Rational := ⟨tag.re, tag.im⟩
  let physical := map.eval native
  (original.gaussian.eval (environment physical) * expressions.determinant.eval (environment native)) *
    grid.density (metric.determinant.eval (environment physical))

/-- The original signed Gaussian sample is opposite the same spatial mesh's curvature term. -/
theorem areaReading_eq_neg (expressions : RationalMap.Expressions map)
    (original : Curvature.Expressions connection) (grid : Quadrature) {source : Box} (mesh : Mesh source) :
    mesh.reading
      (fun tag => areaAt original grid (map.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) =
      -mesh.reading (mappedCurvature expressions original grid) :=
  signedArea_eq_neg original grid expressions mesh

/-- Pay the actual unfactored chart curvature and directed connection samples on one original box.

The original Gaussian density and the native connection are kept at the
same spatial stage. The original determinant's period-grid error is
independent of the directed spatial Green error. Each term keeps its
actual original source chart, source box, metric and quotient denominators.
-/
theorem uniform_curvature_add_directed_le (source : Box)
    (expressions : RationalMap.Expressions map) (original : Curvature.Expressions connection)
    (grid clock : Quadrature)
    (defined : ∀ tag : Canonical, source.Contains tag → map.Defined ⟨tag.re, tag.im⟩)
    (admitted : ∀ tag : Canonical, source.Contains tag → metric.Admitted (map.eval ⟨tag.re, tag.im⟩))
    (floors : ∀ time, {lower : VectorData Rational 2 //
      RationalMap.DenominatorFloors source (pulledForms expressions original time) lower})
    {lower upper magnitude : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (determinantBounds : ∀ tag : Canonical, source.Contains tag →
      lower ≤ connection.determinant.eval (environment (map.eval ⟨tag.re, tag.im⟩)) ∧
      connection.determinant.eval (environment (map.eval ⟨tag.re, tag.im⟩)) ≤ upper)
    (scale : ∀ (tag : Canonical) (inside : source.Contains tag),
      Fraction.abs (Density.periodExteriorDefectScale
        (Curvature.Values.ofExpressions connection _ (admitted tag inside)).differential) *
        Fraction.abs (expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤ magnitude) :
    let mesh := Mesh.uniform source clock.depth
    Fraction.abs (mesh.reading (mappedCurvature expressions original grid) +
      directedPeriod source expressions original grid clock.cells) ≤
      Box.Content.boxContent source * ((1 / 2 : Rational) ^ grid.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * upper)) *
        magnitude) + directScale source expressions original grid floors * (1 / 2 : Rational) ^ clock.depth := by
  let mesh := Mesh.uniform source clock.depth
  let pullback (read : Point Rational → Rational) (tag : Canonical) :=
    read (map.eval ⟨tag.re, tag.im⟩) * expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
  let exterior := mesh.reading (pullback (exteriorAt original grid))
  let area := mesh.reading (mappedCurvature expressions original grid)
  let directed := directedPeriod source expressions original grid clock.cells
  have upperError := mapped_reading_sub_le original grid expressions mesh admitted positive unit determinantBounds scale
  have areaEq := areaReading_eq_neg expressions original grid mesh
  change mesh.reading (pullback (areaAt original grid)) = -area at areaEq
  change Fraction.abs (exterior - mesh.reading (pullback (areaAt original grid))) ≤ _ at upperError
  rw [areaEq] at upperError
  have nativeError := uniform_period_exterior_sub_directed_le source expressions original grid clock
    defined admitted floors
  change Fraction.abs (exterior - directed) ≤ _ at nativeError
  change Fraction.abs (area + directed) ≤ _
  rw [show area + directed = exterior - -area + -(exterior - directed) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct upperError
    ((abs_neg_direct _).trans_le nativeError))

end Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period

end
