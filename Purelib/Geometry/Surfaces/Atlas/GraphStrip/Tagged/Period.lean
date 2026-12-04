module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Request
public import Purelib.Geometry.Rational.Box.Polynomial.Variation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation.Source
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Period-weighted density observations on graph strips -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List.Rat.Linear
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityKernel)

/-- Read the original coefficient with its period density numerator at the same tag.

The determinant and coefficient are evaluated at the retained spatial
tag. The auxiliary period grid supplies the weighted kernel at its own
original tags.
-/
@[expose] public def periodDensity (grid : Quadrature)
    (determinant coefficient : Canonical → Rational) (tag : Canonical) : Rational :=
  coefficient tag * grid.density (determinant tag)

/-- Read the original period parameter at a tag's graph-chart image. -/
@[expose] public def periodParameterPullback (strip : GraphStrip) (determinant : Canonical → Rational)
    (tag : Canonical) : Rational :=
  let image := strip.forward.eval ⟨tag.re, tag.im⟩
  determinant ⟨image.x, image.y⟩

/-- Pull back the original period reading by weighting the coefficient with the actual chart Jacobian.

The period parameter uses the determinant at the same physical image.
The weighted coefficient uses the chart orientation and exact original
Jacobian.
-/
public theorem densityPullback_periodDensity (strip : GraphStrip) (expressions : RationalMap.Expressions strip.forward)
    (grid : Quadrature) (determinant coefficient : Canonical → Rational) (tag : Canonical) :
    densityPullback strip expressions (periodDensity grid determinant coefficient) tag =
      periodDensity grid (periodParameterPullback strip determinant) (densityPullback strip expressions coefficient)
        tag := by
  unfold densityPullback periodParameterPullback periodDensity
  ring1

/-- Interchange the original area mesh and auxiliary period quadrature exactly.

Each slice uses the original spatial tags and content and the same
coefficient and determinant at those tags. The period grid retains its
own canonical tags and signed weights.
-/
public theorem periodDensity_reading_eq_period_fold {box : Box} (mesh : Mesh box) (grid : Quadrature)
    (determinant coefficient : Canonical → Rational) :
    mesh.reading (periodDensity grid determinant coefficient) =
      Cell.taggedReading grid.cells (fun time =>
        mesh.reading (fun tag => coefficient tag * densityKernel (determinant tag) time)) := by
  let source (time : Rational) (tag : Canonical) := coefficient tag * densityKernel (determinant tag) time
  let original := mesh.observe (periodDensity grid determinant coefficient)
  have same (tag : Canonical) :
      periodDensity grid determinant coefficient tag =
        Cell.taggedReading grid.cells (fun time => source time tag) := by
    unfold periodDensity
    rw [grid.density_eq_tagged]
    unfold Cell.taggedReading
    let value := fun cell : Cell => cell.signedLength * densityKernel (determinant tag) cell.start
    change coefficient tag * (grid.cells.map value).sum = _
    rw [Fraction.Field.mul_comm (coefficient tag), ← sum_mul_right]
    apply sum_congr
    intro cell _
    unfold value source
    ring1
  exact original.total_reading.symm.trans
    ((original.congrSource_total same).symm.trans
      (((original.congrSource same).total_reading).trans (mesh.reading_taggedReading_swap grid.cells source)))

/-- Bound the actual period-weighted readings of a determinant and coefficient on its original admitted region.

The common positive floor pays the period's parameter slope. The
determinant and coefficient retain their separate magnitude and slope
certificates, and the resulting bound is independent of grid depth.
-/
public def periodDensityBoundsOn {region : Canonical → Prop} (grid : Quadrature)
    {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBoundsOn region determinant)
    (coefficientBounds : Box.AbsoluteBoundsOn region coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, region tag → lower ≤ determinant tag) :
    Box.AbsoluteBoundsOn region (periodDensity grid determinant coefficient) := by
  let axisFloor := min lower 1
  have axisPositive : 0 < axisFloor := Basic.lt_min positive (by decide +kernel)
  have axisUnit : axisFloor ≤ (1 : Rational) := Basic.min_le_right _ _
  have parameterFloor (tag : Canonical) (inside : region tag) : axisFloor ≤ determinant tag :=
    (Basic.min_le_left _ _).trans (determinantLower tag inside)
  let ceiling := determinantBounds.val.value
  let invFloor := (axisFloor / 2)⁻¹
  have invPositive : 0 < invFloor :=
    Field.inv_pos_direct (Field.div_pos_direct axisPositive (by decide +kernel))
  have periodBounds : Box.AbsoluteBoundsOn region (fun tag => grid.density (determinant tag)) := by
    refine ⟨⟨ceiling * invFloor, invFloor ^ 2 * determinantBounds.val.slope⟩,
      Arithmetic.mul_nonneg_direct determinantBounds.property.1 invPositive.le,
      Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) determinantBounds.property.2.1, ?_, ?_⟩
    · intro tag inside
      have parameterCeiling := (Basic.le_max_left (determinant tag) _).trans
        (determinantBounds.magnitude tag inside)
      have bound := grid.density_bounds axisPositive axisUnit (parameterFloor tag inside) parameterCeiling
      rw [Bounds.Abs.abs_of_nonnegative bound.1]
      exact bound.2
    · intro first last firstInside lastInside
      have bound := grid.density_secant axisPositive axisUnit
        (parameterFloor first firstInside) (parameterFloor last lastInside)
      exact bound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (determinantBounds.secant first last firstInside lastInside)
        (Arithmetic.sq_nonneg_direct invFloor)).trans_eq (Fraction.Field.mul_assoc _ _ _).symm)
  exact coefficientBounds.mul periodBounds

/-- Bound the actual period-weighted readings of a determinant and coefficient on the original box.

The common positive floor pays the period's parameter slope. The
determinant and coefficient retain their separate magnitude and slope
certificates, and the resulting bound is independent of grid depth.
-/
public def periodDensityBounds {box : Box} (grid : Quadrature)
    {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant)
    (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag) :
    Box.AbsoluteBounds box (periodDensity grid determinant coefficient) :=
  periodDensityBoundsOn grid determinantBounds coefficientBounds lower positive determinantLower

/-- The magnitude and slope fields are independent of the auxiliary grid. -/
public theorem periodDensityBoundsOn_grid_data {region : Canonical → Prop} (first last : Quadrature)
    {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBoundsOn region determinant)
    (coefficientBounds : Box.AbsoluteBoundsOn region coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, region tag → lower ≤ determinant tag) :
    (periodDensityBoundsOn first determinantBounds coefficientBounds lower positive determinantLower).val =
      (periodDensityBoundsOn last determinantBounds coefficientBounds lower positive determinantLower).val := by
  unfold periodDensityBoundsOn
  rw [Box.AbsoluteBoundsOn.mul_data, Box.AbsoluteBoundsOn.mul_data]

/-- The magnitude and slope fields are independent of the auxiliary grid. -/
private theorem periodDensityBounds_grid_data {box : Box} (first last : Quadrature)
    {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant)
    (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag) :
    (periodDensityBounds first determinantBounds coefficientBounds lower positive determinantLower).val =
      (periodDensityBounds last determinantBounds coefficientBounds lower positive determinantLower).val :=
  periodDensityBoundsOn_grid_data first last determinantBounds coefficientBounds lower positive determinantLower

/-- Select actual native and physical tagged readings of the same period-weighted density.

Both observations share the original auxiliary grid and coefficient
data. Each retains its own spatial tags. The existing graph-strip
comparison pays the discrepancy of the actual chart pullback and the
physical reading masked to the same strip using bounds only there.
-/
@[noinline] public def selectPeriodComparisonOnStrip {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (grid : Quadrature) {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBoundsOn (fun tag => strip.Contains ⟨tag.re, tag.im⟩) determinant)
    (coefficientBounds : Box.AbsoluteBoundsOn (fun tag => strip.Contains ⟨tag.re, tag.im⟩) coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, strip.Contains ⟨tag.re, tag.im⟩ → lower ≤ determinant tag)
    (nativeTolerance rawTarget : Rational) (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    TaggedSelection strip expressions ambient (periodDensity grid determinant coefficient) nativeTolerance rawTarget :=
  let bounds := periodDensityBoundsOn grid determinantBounds coefficientBounds lower positive determinantLower
  selectUniformComparisonOnStrip regular expressions ambient across enclosed bounds.val.slope bounds.val.value
    bounds.property.2.1 bounds.property.1 bounds.magnitude bounds.vertical
    nativeTolerance rawTarget nativePositive rawPositive

/-- Select actual native and physical tagged readings of the same period-weighted density.

Both observations share the original auxiliary grid and coefficient
data. Each retains its own spatial tags. The existing graph-strip
comparison pays the discrepancy of the actual chart pullback and the
physical reading masked to the same strip.
-/
@[noinline] public def selectPeriodComparison {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (grid : Quadrature) {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds ambient determinant)
    (coefficientBounds : Box.AbsoluteBounds ambient coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, ambient.Contains tag → lower ≤ determinant tag)
    (nativeTolerance rawTarget : Rational) (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    TaggedSelection strip expressions ambient (periodDensity grid determinant coefficient) nativeTolerance rawTarget :=
  let within := contains_in_rect across enclosed
  selectPeriodComparisonOnStrip regular expressions ambient across enclosed grid
    (Box.AbsoluteBoundsOn.restrict determinantBounds within) (Box.AbsoluteBoundsOn.restrict coefficientBounds within)
    lower positive (fun tag inside => determinantLower tag (within tag inside))
    nativeTolerance rawTarget nativePositive rawPositive

/-- Pay the auxiliary-grid discrepancy on the actual spatial mesh and point mask.

Each original active tag uses the same determinant and coefficient at
both depths. The bounds are needed only on active tags of the original
box. The common spatial content scales the original per-tag allowance.
-/
public theorem maskedPeriodDensity_reading_sub_le {box : Box} (mesh : Mesh box)
    (first last : Quadrature) (determinant coefficient : Canonical → Rational)
    (active : Canonical → Prop) [∀ tag, Decidable (active tag)] {lower upper ceiling : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1)
    (bounds : ∀ tag, box.Contains tag → active tag →
      lower ≤ determinant tag ∧ determinant tag ≤ upper ∧ Fraction.abs (coefficient tag) ≤ ceiling)
    (ceilingNonnegative : 0 ≤ ceiling) (upperNonnegative : 0 ≤ upper) :
    Fraction.abs ((mesh.reading fun tag => if active tag then periodDensity first determinant coefficient tag else 0) -
      (mesh.reading fun tag => if active tag then periodDensity last determinant coefficient tag else 0)) ≤
      Box.Content.boxContent box * (ceiling * (Quadrature.densityTimeSlope lower upper *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth))) := by
  apply mesh.reading_sub_le
  intro point inside
  by_cases selected : active point
  · rw [ite_eq_left selected, ite_eq_left selected]
    have paid := bounds point inside selected
    exact first.weighted_depth_error last positive lowerUnit paid.1 paid.2.1 paid.2.2
  · rw [ite_eq_right selected, ite_eq_right selected, show Fraction.abs (0 - 0 : Rational) = 0 by decide +kernel]
    have addNonnegative {left right : Rational} (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
        0 ≤ left + right :=
      (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
        (Arithmetic.add_le_add_direct leftNonnegative rightNonnegative)
    exact Arithmetic.mul_nonneg_direct ceilingNonnegative (Arithmetic.mul_nonneg_direct
      (Quadrature.densityTimeSlope_nonnegative upperNonnegative)
      (addNonnegative (Arithmetic.pow_nonneg_direct (by decide +kernel) _) (Arithmetic.pow_nonneg_direct
        (by decide +kernel) _)))

/-- Compare actual native readings after changing both spatial and auxiliary period depths.

The later spatial mesh pays the change in auxiliary grid. The earlier
period grid supplies the source for the spatial comparison. The two
rates retain their original depths and independently computed bounds.
-/
public theorem periodDensity_uniform_later_reading_sq_le {box : Box} (first last : Quadrature)
    {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant)
    (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    let bounds := periodDensityBounds first determinantBounds coefficientBounds lower positive determinantLower
    let content := Box.Content.boxContent box
    let radius := bounds.val.slope * (box.diagonalSq + 1)
    let auxiliary := content * (coefficientBounds.val.value * (Quadrature.densityTimeSlope (min lower 1)
      determinantBounds.val.value * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)))
    ((Mesh.uniform box later).reading (periodDensity last determinant coefficient) -
      (Mesh.uniform box earlier).reading (periodDensity first determinant coefficient)) ^ 2 ≤
      2 * (auxiliary ^ 2 + quarterRadius (4 * (radius * content) ^ 2) earlier) := by
  let bounds := periodDensityBounds first determinantBounds coefficientBounds lower positive determinantLower
  let content := Box.Content.boxContent box
  let radius := bounds.val.slope * (box.diagonalSq + 1)
  let upper := determinantBounds.val.value
  let ceiling := coefficientBounds.val.value
  let axisFloor := min lower 1
  let allowance := ceiling * (Quadrature.densityTimeSlope axisFloor upper *
    ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth))
  let start := (Mesh.uniform box earlier).reading (periodDensity first determinant coefficient)
  let middle := (Mesh.uniform box later).reading (periodDensity first determinant coefficient)
  let finish := (Mesh.uniform box later).reading (periodDensity last determinant coefficient)
  have radiusNonnegative : 0 ≤ radius := Arithmetic.mul_nonneg_direct bounds.property.2.1
    ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct box.diagonalSq_nonneg (by decide +kernel)))
  have spatial : (middle - start) ^ 2 ≤ quarterRadius (4 * (radius * content) ^ 2) earlier :=
    Mesh.uniform_later_reading_sq_le box (periodDensity first determinant coefficient)
      (bounds.val.slope ^ 2) radius (Arithmetic.sq_nonneg_direct _) radiusNonnegative
      bounds.secant_sq bounds.squaredDiagonal_paid ordered
  have auxiliaryAbsolute : Fraction.abs (finish - middle) ≤ content * allowance := by
    apply (Mesh.uniform box later).reading_sub_le
    intro point inside
    rw [Bounds.Abs.abs_sub_comm_direct]
    have axisPositive : 0 < axisFloor := Basic.lt_min positive (by decide +kernel)
    have axisUnit : axisFloor ≤ (1 : Rational) := Basic.min_le_right _ _
    have lowerBound : axisFloor ≤ determinant point :=
      (Basic.min_le_left _ _).trans (determinantLower point inside)
    have upperBound : determinant point ≤ upper :=
      (Basic.le_max_left _ _).trans (determinantBounds.magnitude point inside)
    exact first.weighted_depth_error last axisPositive axisUnit lowerBound upperBound
      (coefficientBounds.magnitude point inside)
  have auxiliarySquare := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) auxiliaryAbsolute 2
  rw [Bounds.Abs.abs_sq_direct] at auxiliarySquare
  change (finish - start) ^ 2 ≤ 2 * ((content * allowance) ^ 2 + quarterRadius (4 * (radius * content) ^ 2) earlier)
  calc
    _ = ((finish - middle) + (middle - start)) ^ 2 := by ring1
    _ ≤ 2 * ((finish - middle) ^ 2 + (middle - start) ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct auxiliarySquare spatial) (by decide +kernel)

/-- Pay the actual independently selected physical readings using their native comparison.

Both physical observations use the original strip mask and retain their
own spatial meshes and period grids. Each native-to-physical discrepancy
is paid by its retained request before the native readings are joined.
-/
public theorem TaggedSelection.maskedPhysical_sub_sq_le {strip : GraphStrip}
    {expressions : RationalMap.Expressions strip.forward} {ambient : Box}
    {firstDensity lastDensity : Canonical → Rational}
    {firstNativeTarget firstTarget lastNativeTarget lastTarget : Rational}
    (first : TaggedSelection strip expressions ambient firstDensity firstNativeTarget firstTarget)
    (last : TaggedSelection strip expressions ambient lastDensity lastNativeTarget lastTarget) {nativeError : Rational}
    (nativePaid : (last.native.total - first.native.total) ^ 2 ≤ nativeError) :
    let active := fun tag : Canonical => strip.Contains ⟨tag.re, tag.im⟩
    ((last.physical.mask active).total - (first.physical.mask active).total) ^ 2 ≤
      3 * (lastTarget + nativeError + firstTarget) := by
  let active := fun tag : Canonical => strip.Contains ⟨tag.re, tag.im⟩
  let start := (first.physical.mask active).total
  let finish := (last.physical.mask active).total
  have lastPaid : (finish - last.native.total) ^ 2 ≤ lastTarget := by
    have same : (finish - last.native.total) ^ 2 = (last.native.total - finish) ^ 2 := by ring1
    rw [same]
    exact last.raw_paid.le
  change (finish - start) ^ 2 ≤ _
  calc
    _ = ((finish - last.native.total) + (last.native.total - first.native.total) +
          (first.native.total - start)) ^ 2 := by ring1
    _ ≤ 3 * ((finish - last.native.total) ^ 2 + (last.native.total - first.native.total) ^ 2 +
          (first.native.total - start) ^ 2) := Bounds.Square.Boundary.add_sq_le_three _ _ _
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct lastPaid nativePaid) first.raw_paid.le)
      (by decide +kernel)

/-- The coupled spatial and period scale depends on the original box and source bounds alone. -/
private def uniformPeriodScale {box : Box} {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant) (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag) : Rational :=
  let bounds := periodDensityBounds (Quadrature.build 0) determinantBounds coefficientBounds lower positive
    determinantLower
  let content := Box.Content.boxContent box
  let radius := bounds.val.slope * (box.diagonalSq + 1)
  let auxiliary := content * (coefficientBounds.val.value *
    Quadrature.densityTimeSlope (min lower 1) determinantBounds.val.value)
  2 * ((auxiliary * 2) ^ 2 + 4 * (radius * content) ^ 2)

/-- The computed coupled scale is nonnegative on the original source bounds. -/
private theorem uniformPeriodScale_nonnegative {box : Box} {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant) (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag) :
    0 ≤ uniformPeriodScale determinantBounds coefficientBounds lower positive determinantLower := by
  unfold uniformPeriodScale
  apply Arithmetic.mul_nonneg_direct (by decide +kernel)
  exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)))

/-- Simultaneous depth refinement has an explicit quarter-power error scale.

Both spatial meshes and their auxiliary grids use their respective
displayed depths. The auxiliary allowance compares the actual two
grids before the spatial error is added.
-/
private theorem uniformPeriodReading_later_sq_le {box : Box} {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant) (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag) {earlier later : Nat}
    (ordered : earlier ≤ later) :
    ((Mesh.uniform box later).reading (periodDensity (Quadrature.build later) determinant coefficient) -
      (Mesh.uniform box earlier).reading (periodDensity (Quadrature.build earlier) determinant coefficient)) ^ 2 ≤
      quarterRadius (uniformPeriodScale determinantBounds coefficientBounds lower positive determinantLower)
        earlier := by
  let bounds := periodDensityBounds (Quadrature.build 0) determinantBounds coefficientBounds lower positive
    determinantLower
  let content := Box.Content.boxContent box
  let radius := bounds.val.slope * (box.diagonalSq + 1)
  let timeSlope := Quadrature.densityTimeSlope (min lower 1) determinantBounds.val.value
  let auxiliary := content * (coefficientBounds.val.value * timeSlope)
  let firstStep := (1 / 2 : Rational) ^ earlier
  let lastStep := (1 / 2 : Rational) ^ later
  have paid := periodDensity_uniform_later_reading_sq_le (Quadrature.build earlier) (Quadrature.build later)
    determinantBounds coefficientBounds lower positive determinantLower ordered
  change _ ≤ 2 * ((content * (coefficientBounds.val.value * (timeSlope *
       ((1 / 2 : Rational) ^ (Quadrature.build earlier).depth +
         (1 / 2 : Rational) ^ (Quadrature.build later).depth)))) ^ 2 +
      quarterRadius (4 * (((periodDensityBounds (Quadrature.build earlier) determinantBounds coefficientBounds lower
        positive determinantLower).val.slope * (box.diagonalSq + 1)) * content) ^ 2) earlier) at paid
  rw [Quadrature.build_depth earlier, Quadrature.build_depth later,
    periodDensityBounds_grid_data (Quadrature.build earlier) (Quadrature.build 0)] at paid
  change _ ≤ 2 * ((content * (coefficientBounds.val.value * (timeSlope * (firstStep + lastStep)))) ^ 2 +
    quarterRadius (4 * (radius * content) ^ 2) earlier) at paid
  have auxiliaryNonnegative : 0 ≤ auxiliary :=
    Arithmetic.mul_nonneg_direct (Box.Content.boxContent_nonneg box)
      (Arithmetic.mul_nonneg_direct coefficientBounds.property.1
        (Quadrature.densityTimeSlope_nonnegative determinantBounds.property.1))
  have firstNonnegative : 0 ≤ firstStep := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have lastNonnegative : 0 ≤ lastStep := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have laterStep : lastStep ≤ firstStep := by
    have powers := quarterRadius_antitone (scale := 1) (by decide +kernel) ordered
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Fraction.Field.one_mul, Fraction.Field.one_mul,
      ← Dyadic.half_pow_sq later, ← Dyadic.half_pow_sq earlier] at powers
    exact Arithmetic.le_of_sq_le_sq_direct firstNonnegative powers
  have spaced : firstStep + lastStep ≤ 2 * firstStep := by
    exact (Arithmetic.add_le_add_direct (Basic.le_refl _) laterStep).trans_eq (by ring1)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct spaced auxiliaryNonnegative
  have sumNonnegative : 0 ≤ firstStep + lastStep :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct firstNonnegative lastNonnegative)
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct auxiliaryNonnegative sumNonnegative) scaled 2
  have rate :
      2 * ((auxiliary * (2 * firstStep)) ^ 2 + quarterRadius (4 * (radius * content) ^ 2) earlier) =
        quarterRadius (uniformPeriodScale determinantBounds coefficientBounds lower positive determinantLower)
          earlier := by
    unfold uniformPeriodScale
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq]
    change 2 * ((auxiliary * (2 * firstStep)) ^ 2 + 4 * (radius * content) ^ 2 * firstStep ^ 2) =
      2 * ((auxiliary * 2) ^ 2 + 4 * (radius * content) ^ 2) * firstStep ^ 2
    ring1
  have charge :
      (content * (coefficientBounds.val.value * (timeSlope * (firstStep + lastStep)))) ^ 2 ≤
        (auxiliary * (2 * firstStep)) ^ 2 := by
    have same : content * (coefficientBounds.val.value * (timeSlope * (firstStep + lastStep))) =
        auxiliary * (firstStep + lastStep) := by unfold auxiliary; ring1
    rwa [same]
  exact paid.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct charge (Basic.le_refl (quarterRadius (4 * (radius * content) ^ 2) earlier)))
    (by decide +kernel)).trans_eq rate)

set_option genInjectivity false in
/-- An actual coupled spatial and period reading with an arbitrary positive squared error request.

The saved period grid supplies the spatial depth and the same original
source values. The payment compares the retained reading to each later
coupled choice of the original grid and spatial mesh.
-/
public structure UniformPeriodSelection (box : Box) (determinant coefficient : Canonical → Rational)
    (current : Nat) (target : Rational) where
  /-- The original auxiliary grid and selected spatial depth. -/
  grid : Quadrature
  /-- The selected depth is at least the supplied minimum. -/
  atLeast : current ≤ grid.depth
  /-- The retained observation uses both actual original sets of tags. -/
  observed : Mesh.Observation (Mesh.uniform box grid.depth) (periodDensity grid determinant coefficient)
  /-- All later coupled observations pay the same original accuracy request. -/
  later_paid : ∀ later, grid.depth ≤ later →
    ((Mesh.uniform box later).reading (periodDensity (Quadrature.build later) determinant coefficient) -
      observed.total) ^ 2 < target

/-- Select and evaluate both original grids once for a positive coupled reading request.

The finite quarter-radius search uses the source's actual bounds and the
minimum original stage. The permitted tolerance applies to the retained
reading and its later counterparts on the same box.
-/
@[noinline] public def selectUniformPeriodReading {box : Box} {determinant coefficient : Canonical → Rational}
    (determinantBounds : Box.AbsoluteBounds box determinant) (coefficientBounds : Box.AbsoluteBounds box coefficient)
    (lower : Rational) (positive : 0 < lower)
    (determinantLower : ∀ tag, box.Contains tag → lower ≤ determinant tag)
    (current : Nat) (target : Rational) (targetPositive : 0 < target) :
    UniformPeriodSelection box determinant coefficient current target := by
  let scale := uniformPeriodScale determinantBounds coefficientBounds lower positive determinantLower
  let request := Selection.build scale
    (uniformPeriodScale_nonnegative determinantBounds coefficientBounds lower positive determinantLower)
    current target targetPositive
  let grid := Quadrature.build request.stage
  let observed := (Mesh.uniform box grid.depth).observe (periodDensity grid determinant coefficient)
  have depth_eq : grid.depth = request.stage := Quadrature.build_depth request.stage
  refine ⟨grid, depth_eq.symm ▸ request.lower, observed, ?_⟩
  intro later ordered
  rw [observed.total_reading]
  change ((Mesh.uniform box later).reading (periodDensity (Quadrature.build later) determinant coefficient) -
    (Mesh.uniform box grid.depth).reading
      (periodDensity (Quadrature.build request.stage) determinant coefficient)) ^ 2 < target
  rw [depth_eq]
  exact (uniformPeriodReading_later_sq_le determinantBounds coefficientBounds lower positive determinantLower
    (depth_eq ▸ ordered)).trans_lt (request.later_accurate (Nat.le_refl request.stage))

set_option genInjectivity false in
/-- The original coupled native result with its independently sampled physical image.

The native selection owns the period grid and the common original depth.
The physical observation keeps its own spatial tags. The budget comparison
uses that actual physical observation masked to the same original strip.
-/
public structure UniformPeriodPhysicalSelection (strip : GraphStrip)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (determinant coefficient : Canonical → Rational) (current : Nat) (target rawTarget : Rational) where
  /-- The original native selection with the substituted determinant and signed coefficient. -/
  native : UniformPeriodSelection strip.box (periodParameterPullback strip determinant)
    (densityPullback strip expressions coefficient) current target
  /-- The retained physical observation uses the same period grid and stage. -/
  physical : Mesh.Observation (Mesh.uniform ambient native.grid.depth)
    (periodDensity native.grid determinant coefficient)
  /-- The actual masked physical result pays the original comparison beside the cached native reading. -/
  raw_paid : (native.observed.total - (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total) ^ 2 < rawTarget

/-- Select the original native and physical observations and pay both requested tolerances.

The exact fibre error selects a minimum spatial stage. The native coupled
selection starts at that stage and computes and consumes one common grid.
The physical observer then reads its own tags at the resulting stage.
Only actual strip tags need physical determinant or coefficient bounds.
-/
@[noinline] public def selectUniformPeriodPhysicalOnStrip {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {determinant coefficient : Canonical → Rational}
    (nativeDet : Box.AbsoluteBounds strip.box (periodParameterPullback strip determinant))
    (nativeCoeff : Box.AbsoluteBounds strip.box (densityPullback strip expressions coefficient))
    (physicalDet : Box.AbsoluteBoundsOn (fun tag => strip.Contains ⟨tag.re, tag.im⟩) determinant)
    (physicalCoeff : Box.AbsoluteBoundsOn (fun tag => strip.Contains ⟨tag.re, tag.im⟩) coefficient)
    (lower : Rational) (positive : 0 < lower)
    (nativeLower : ∀ tag, strip.box.Contains tag → lower ≤ periodParameterPullback strip determinant tag)
    (physicalLower : ∀ tag, strip.Contains ⟨tag.re, tag.im⟩ → lower ≤ determinant tag)
    (current : Nat) (target rawTarget : Rational) (targetPositive : 0 < target) (rawPositive : 0 < rawTarget) :
    UniformPeriodPhysicalSelection strip expressions ambient determinant coefficient current target rawTarget := by
  let base := periodDensityBoundsOn (Quadrature.build 0) physicalDet physicalCoeff lower positive physicalLower
  let width := strip.horizontal.width
  let rate := (width * fibreError ambient base.val.slope base.val.value 0) ^ 2
  let request := Selection.build rate (Arithmetic.sq_nonneg_direct _) current rawTarget rawPositive
  let selected := selectUniformPeriodReading nativeDet nativeCoeff lower positive nativeLower request.stage target
    targetPositive
  let native : UniformPeriodSelection strip.box (periodParameterPullback strip determinant)
      (densityPullback strip expressions coefficient) current target :=
    ⟨selected.grid, Nat.le_trans request.lower selected.atLeast, selected.observed,
      selected.later_paid⟩
  let physical := (Mesh.uniform ambient native.grid.depth).observe (periodDensity native.grid determinant coefficient)
  let bounds := periodDensityBoundsOn native.grid physicalDet physicalCoeff lower positive physicalLower
  have data_eq : bounds.val = base.val :=
    periodDensityBoundsOn_grid_data native.grid (Quadrature.build 0) physicalDet physicalCoeff lower
      positive physicalLower
  have exactNative (tag : Canonical) :
      periodDensity native.grid (periodParameterPullback strip determinant)
        (densityPullback strip expressions coefficient) tag =
          densityPullback strip expressions (periodDensity native.grid determinant coefficient) tag :=
    (densityPullback_periodDensity strip expressions native.grid determinant coefficient tag).symm
  let adopted := native.observed.congrSource exactNative
  have absolute := uniform_pullback_mask_le_onStrip regular expressions ambient across enclosed native.grid.depth
    physical bounds.val.slope bounds.val.value bounds.property.2.1 bounds.property.1 bounds.magnitude bounds.vertical
  rw [← adopted.total_reading] at absolute
  have retained : adopted.total = native.observed.total :=
    native.observed.congrSource_total exactNative
  rw [retained] at absolute
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) absolute 2
  rw [Bounds.Abs.abs_sq_direct, squaredFibreError_eq, data_eq] at square
  exact ⟨native, physical,
    square.trans_lt (request.later_accurate (later := native.grid.depth) selected.atLeast)⟩

/-- Select the original native and physical observations and pay both requested tolerances.

The exact fibre error selects a minimum spatial stage. The native coupled
selection starts at that stage and computes and consumes one common grid.
The physical observer then reads its own tags at the resulting stage.
-/
@[noinline] public def selectUniformPeriodPhysical {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {determinant coefficient : Canonical → Rational}
    (nativeDet : Box.AbsoluteBounds strip.box (periodParameterPullback strip determinant))
    (nativeCoeff : Box.AbsoluteBounds strip.box (densityPullback strip expressions coefficient))
    (physicalDet : Box.AbsoluteBounds ambient determinant) (physicalCoeff : Box.AbsoluteBounds ambient coefficient)
    (lower : Rational) (positive : 0 < lower)
    (nativeLower : ∀ tag, strip.box.Contains tag → lower ≤ periodParameterPullback strip determinant tag)
    (physicalLower : ∀ tag, ambient.Contains tag → lower ≤ determinant tag)
    (current : Nat) (target rawTarget : Rational) (targetPositive : 0 < target) (rawPositive : 0 < rawTarget) :
    UniformPeriodPhysicalSelection strip expressions ambient determinant coefficient current target rawTarget :=
  let within := contains_in_rect across enclosed
  selectUniformPeriodPhysicalOnStrip regular expressions ambient across enclosed nativeDet nativeCoeff
    (Box.AbsoluteBoundsOn.restrict physicalDet within) (Box.AbsoluteBoundsOn.restrict physicalCoeff within)
    lower positive nativeLower (fun tag inside => physicalLower tag (within tag inside))
    current target rawTarget targetPositive rawPositive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
