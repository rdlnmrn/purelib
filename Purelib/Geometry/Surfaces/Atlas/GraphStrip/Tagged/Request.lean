module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Nat.Order
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Tactic.Ring

/-! # Certified simultaneous requests for native and physical graph-strip observations -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

set_option genInjectivity false in
/-- The two exact tagged observations selected at a depth that pays both original requests.

The native observation uses the original graph-chart pullback. The
physical observation retains its own axis-aligned physical tags. The
comparison concerns the exact mask of that same physical cache.
-/
public structure TaggedSelection (strip : GraphStrip) (expressions : RationalMap.Expressions strip.forward)
    (ambient : Box) (density : Canonical → Rational) (nativeTolerance rawTarget : Rational) where
  /-- The actual joint bisection depth. -/
  depth : Nat
  /-- The retained native observations of the actual chart density. -/
  native : Mesh.Observation (Mesh.uniform strip.box depth) (densityPullback strip expressions density)
  /-- The retained independent physical observations. -/
  physical : Mesh.Observation (Mesh.uniform ambient depth) density
  /-- The selected native tree pays the supplied squared fineness tolerance. -/
  native_fine : (Mesh.uniform strip.box depth).Fine nativeTolerance
  /-- The exact raw discrepancy of the native and masked physical totals pays the squared request. -/
  raw_paid : (native.total - (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total) ^ 2 < rawTarget

/-- The squared global fibre error has exactly the original quarter-radius schedule. -/
public theorem squaredFibreError_eq (strip : GraphStrip) (ambient : Box) (slope ceiling : Rational) (depth : Nat) :
    (strip.horizontal.width * fibreError ambient slope ceiling depth) ^ 2 =
      quarterRadius ((strip.horizontal.width * fibreError ambient slope ceiling 0) ^ 2) depth := by
  have fibre : fibreError ambient slope ceiling depth =
      fibreError ambient slope ceiling 0 * (1 / 2 : Rational) ^ depth := by
    dsimp only [fibreError]
    change _ = (ambient.widthY * (slope * (ambient.widthY * 1 + ambient.widthY * 1)) +
      (ambient.widthY * 1 + ambient.widthY * 1) * ceiling) * (1 / 2 : Rational) ^ depth
    ring1
  rw [fibre, quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq]
  ring1

/-- Choose one original bisection depth paying both tagged requests and a supplied stage floor.

The native fineness and the squared physical discrepancy have explicit
quarter-power bounds. Both searches consume their positive requests and
retain the later selected depth. The density needs bounds only on the original strip.
-/
@[noinline] public def selectUniformComparisonOnStripFrom {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {density : Canonical → Rational}
    (slope ceiling : Rational) (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, strip.Contains ⟨tag.re, tag.im⟩ → Fraction.abs (density tag) ≤ ceiling)
    (variation : ∀ x y z, strip.Contains ⟨x, y⟩ → strip.Contains ⟨x, z⟩ →
      Fraction.abs (density ⟨x, y⟩ - density ⟨x, z⟩) ≤ slope * Fraction.abs (y - z))
    (minimum : Nat) (nativeTolerance rawTarget : Rational)
    (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    {selected : TaggedSelection strip expressions ambient density nativeTolerance rawTarget //
      minimum ≤ selected.depth} := by
  let rate := (strip.horizontal.width * fibreError ambient slope ceiling 0) ^ 2
  let nativeRequest := Selection.build strip.box.diagonalSq strip.box.diagonalSq_nonneg
    minimum nativeTolerance nativePositive
  let rawRequest := Selection.build rate (Arithmetic.sq_nonneg_direct _) minimum rawTarget rawPositive
  let depth := Nat.max nativeRequest.stage rawRequest.stage
  let native := (Mesh.uniform strip.box depth).observe (densityPullback strip expressions density)
  let physical := (Mesh.uniform ambient depth).observe density
  have tolerance := nativeRequest.later_accurate (later := depth) (Purelib.Data.Nat.Order.le_max_left _ _)
  have nativeFine := Mesh.Fine.mono (Mesh.uniform strip.box depth) (Mesh.uniform_fine strip.box depth) tolerance.le
  have absolute := uniform_pullback_mask_le_onStrip regular expressions ambient across enclosed depth physical
    slope ceiling slopeNonnegative ceilingNonnegative bounded variation
  rw [← native.total_reading] at absolute
  let discrepancy := native.total - (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct discrepancy) absolute 2
  rw [Bounds.Abs.abs_sq_direct, squaredFibreError_eq] at squared
  exact ⟨⟨depth, native, physical, nativeFine,
    squared.trans_lt (rawRequest.later_accurate (later := depth) (Purelib.Data.Nat.Order.le_max_right _ _))⟩,
    nativeRequest.lower.trans (Purelib.Data.Nat.Order.le_max_left _ _)⟩

/-- Select native and physical observations with bounds on the original strip. -/
@[noinline] public def selectUniformComparisonOnStrip {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {density : Canonical → Rational}
    (slope ceiling : Rational) (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, strip.Contains ⟨tag.re, tag.im⟩ → Fraction.abs (density tag) ≤ ceiling)
    (variation : ∀ x y z, strip.Contains ⟨x, y⟩ → strip.Contains ⟨x, z⟩ →
      Fraction.abs (density ⟨x, y⟩ - density ⟨x, z⟩) ≤ slope * Fraction.abs (y - z))
    (nativeTolerance rawTarget : Rational) (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    TaggedSelection strip expressions ambient density nativeTolerance rawTarget :=
  (selectUniformComparisonOnStripFrom regular expressions ambient across enclosed slope ceiling slopeNonnegative
    ceilingNonnegative bounded variation 0 nativeTolerance rawTarget nativePositive rawPositive).val

/-- Select native and physical observations using estimates on the enclosing rectangle. -/
@[noinline] public def selectUniformComparison {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {density : Canonical → Rational}
    (slope ceiling : Rational) (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, ambient.Contains tag → Fraction.abs (density tag) ≤ ceiling)
    (variation : ∀ x y z, ambient.Contains ⟨x, y⟩ → ambient.Contains ⟨x, z⟩ →
      Fraction.abs (density ⟨x, y⟩ - density ⟨x, z⟩) ≤ slope * Fraction.abs (y - z))
    (nativeTolerance rawTarget : Rational) (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    TaggedSelection strip expressions ambient density nativeTolerance rawTarget :=
  selectUniformComparisonOnStrip regular expressions ambient across enclosed slope ceiling slopeNonnegative
    ceilingNonnegative (fun tag inside => bounded tag (contains_in_rect across enclosed tag inside))
    (fun x y z first last => variation x y z (contains_in_rect across enclosed ⟨x, y⟩ first)
      (contains_in_rect across enclosed ⟨x, z⟩ last)) nativeTolerance rawTarget nativePositive rawPositive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
