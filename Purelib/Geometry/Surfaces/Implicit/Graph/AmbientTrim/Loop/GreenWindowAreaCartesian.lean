module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAmbient
-- Read both the actual ambient mask fold and its exact physical Gaussian tag.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowArea
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition.Comparison
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Exact physical Cartesian readback of the retained signed ambient area mask -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Interval (Bounds)
open Purelib.Data.List.Rat.Linear (sum_add sum_congr)
open Purelib.Data.List.Map (map_map)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow coordinate point pivotSpan signedPivot tubeBox)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (window : Bounds)

/-- The same original Gaussian value and actual ambient inequality on an original physical tag. -/
@[expose] public def maskDensity (model height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) : Rational :=
  if clipValue model tag ≤ 0 then graphGaussianPeriodSource height grid tag else 0

/-- The unchanged increasing Cartesian mesh of the whole original physical contact window. -/
@[expose] public def periodWindowCartesianMaskArea (height : Sparse Rational 2) (grid : Quadrature)
    (depth : Nat) : Rational :=
  (Mesh.uniform (tubeBox piece window (pivotSpan piece)) depth).reading (maskDensity model height grid)

/-- A reversed left tag for a forward interval contributes only its original weighted endpoint difference. -/
private def axisCorrection (forward : Bool) (span : Bounds) (depth : Nat) (read : Rational → Rational) : Rational :=
  if forward then 0 else (span.width * (1 / 2 : Rational) ^ depth) * (read span.upper - read span.lower)

/-- Both original signs undo the signed span's orientation on the same retained endpoints. -/
private theorem orientedTwice (forward : Bool) (span : Bounds) :
    orientedRange forward (orientedRange forward span) = span := by
  have equal {a b : Bounds} (first : a.lower = b.lower) (last : a.upper = b.upper) : a = b := by
    cases a
    cases b
    cases first
    cases last
    rfl
  cases forward
  · apply equal
    · exact neg_neg _
    · exact neg_neg _
  · rfl

/-- Retag the actual whole signed clock to the same increasing interval, including exact reversal endpoints. -/
private theorem orientedReading (forward : Bool) (span : Bounds) (depth : Nat) (read : Rational → Rational) :
    Cell.taggedReading (Cell.dyadic (orientedRange forward span) depth)
      (fun tag => read (orientedValue forward tag)) =
      Cell.taggedReading (Cell.dyadic span depth) read + axisCorrection forward span depth read := by
  cases forward
  · let changed := orientedRange false span
    let first := Cell.taggedReading (Cell.dyadic changed depth) (fun t => read (-t))
    let last := Cell.taggedReading (Cell.dyadic span depth) read
    let center := span.lower + span.upper
    let move (cell : Cell) : Cell := ⟨center + 1 * cell.start, center + 1 * cell.finish⟩
    have translated := Cell.dyadic_affine changed span depth center 1
      (by change center + 1 * (-span.upper) = span.lower; unfold center; ring1)
      (by change center + 1 * (-span.lower) = span.upper; unfold center; ring1)
    change (Cell.dyadic changed depth).map move = Cell.dyadic span depth at translated
    have same : Cell.taggedReading (Cell.dyadic span depth) (fun t => read (center - t)) = first := by
      unfold first Cell.taggedReading
      rw [← translated, map_map]
      apply sum_congr
      intro cell _
      have tag : center - (center + 1 * cell.start) = -cell.start := by ring1
      have weight : (center + 1 * cell.finish) - (center + 1 * cell.start) = cell.finish - cell.start := by ring1
      change ((center + 1 * cell.finish) - (center + 1 * cell.start)) *
        read (center - (center + 1 * cell.start)) = (cell.finish - cell.start) * read (-cell.start)
      rw [tag, weight]
    have reflected := Cell.taggedReading_reflect_sub_eq span depth read
    change Cell.taggedReading (Cell.dyadic span depth) (fun t => read (center - t)) - last = _ at reflected
    rw [same] at reflected
    change first = last + (span.width * (1 / 2 : Rational) ^ depth) * (read span.upper - read span.lower)
    calc
      _ = last + (first - last) := by ring1
      _ = _ := by rw [reflected]
  · change Cell.taggedReading (Cell.dyadic span depth) read = Cell.taggedReading (Cell.dyadic span depth) read + 0
    ring1

/-- The original two finite tagged readings add pointwise on their common cells. -/
private theorem tagged_add (cells : List Cell) (first last : Rational → Rational) :
    Cell.taggedReading cells (fun time => first time + last time) =
      Cell.taggedReading cells first + Cell.taggedReading cells last := by
  unfold Cell.taggedReading
  rw [← sum_add]
  exact sum_congr _ _ cells (fun _ _ => by ring1)

/-- Read the actual physical oriented pivot row at the original increasing transverse coordinate. -/
private def maskRow (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) (time : Rational) : Rational :=
  Cell.taggedReading (Cell.dyadic (pivotSpan piece) depth) (fun pivot =>
    maskDensity model height grid (fiberPoint (piece.port false).axis time pivot))

/-- The original Cartesian contact-window grid reads the same tensor-product tags along its two physical axes. -/
public theorem window_reading_eq_rows (depth : Nat) (read : Canonical → Rational) :
    (Mesh.uniform (tubeBox piece window (pivotSpan piece)) depth).reading read =
      Cell.taggedReading (Cell.dyadic (orientedRange piece.forwardClock window) depth)
        (fun time => Cell.taggedReading (Cell.dyadic (pivotSpan piece) depth)
          (fun pivot => read (fiberPoint (piece.port false).axis time pivot))) := by
  rw [uniform_reading_product]
  let across := orientedRange piece.forwardClock window
  let side := (piece.port false).axis
  have splitSide : side = (piece.port false).axis := rfl
  change productReading _ _ read =
    Cell.taggedReading (Cell.dyadic across depth) (fun time =>
      Cell.taggedReading (Cell.dyadic (pivotSpan piece) depth) (fun pivot =>
        read (fiberPoint side time pivot)))
  unfold tubeBox
  rw [← splitSide]
  cases side
  · rw [productReading_eq_rows]
    rfl
  · rw [productReading_eq_columns]
    rfl

/-- The original ambient mask uses the unchanged physical transverse and pivot row sum. -/
private theorem cartesian_eq_rows (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    periodWindowCartesianMaskArea piece window height grid depth =
      Cell.taggedReading (Cell.dyadic (orientedRange piece.forwardClock window) depth)
        (maskRow piece height grid depth) :=
  window_reading_eq_rows piece window depth (maskDensity model height grid)

/-- The exact two signed-coordinate endpoint terms between the actual ambient mask and its increasing physical mesh. -/
public def periodWindowCartesianMaskCorrection (height : Sparse Rational 2) (grid : Quadrature)
    (depth : Nat) : Rational :=
  let across := orientedRange piece.forwardClock window
  let fullPivot := pivotSpan piece
  let raw time pivot := maskDensity model height grid (fiberPoint (piece.port false).axis time pivot)
  axisCorrection piece.forwardClock across depth (maskRow piece height grid depth) +
    Cell.taggedReading (Cell.dyadic window depth) (fun time =>
      axisCorrection (!(piece.port false).rising) fullPivot depth (raw (coordinate piece time)))

/-- The true signed window mask equals the same physical Cartesian mask plus the exact reversed-tag endpoint terms.

The original polynomial and Gaussian source at each tag are unchanged.
The two coordinate reversals, where applicable, are paid separately on
the exact original endpoints. A swap only changes the finite fold order.
-/
public theorem periodWindowAmbientMask_eq_cartesian (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    periodWindowAmbientMaskArea (piece := piece) (window := window) height grid depth depth =
      periodWindowCartesianMaskArea piece window height grid depth +
        periodWindowCartesianMaskCorrection piece window height grid depth := by
  let across := orientedRange piece.forwardClock window
  let fullPivot := pivotSpan piece
  let raw time pivot := maskDensity model height grid (fiberPoint (piece.port false).axis time pivot)
  let onRow := maskRow piece height grid depth
  let inPivot time := axisCorrection (!(piece.port false).rising) fullPivot depth (raw (coordinate piece time))
  let onSigned time pivot :=
    if clipValue model (contactWindowPhysical piece time pivot) ≤ 0 then
      contactWindowGaussian (piece := piece) height grid time pivot else 0
  have atTag (time pivot : Rational) : onSigned time pivot = raw (coordinate piece time) (signedPivot piece pivot) := by
    unfold onSigned contactWindowGaussian raw maskDensity
    change (if clipValue model (contactWindowPhysical piece time pivot) ≤ 0 then
      graphGaussianPeriodSource height grid (contactWindowPhysical piece time pivot) else 0) = _
    rw [contactWindowPhysical_eq]
    rfl
  have pivotReading (time : Rational) :
      Cell.taggedReading (Cell.dyadic (contactWindowPivotSpan piece) depth) (onSigned time) =
        onRow (coordinate piece time) + inPivot time := by
    rw [Cell.taggedReading_congr _ (last := fun pivot => raw (coordinate piece time) (signedPivot piece pivot))
      (fun cell _ => atTag time cell.start)]
    exact orientedReading (!(piece.port false).rising) fullPivot depth (raw (coordinate piece time))
  have acrossReading := orientedReading piece.forwardClock across depth onRow
  rw [orientedTwice piece.forwardClock window] at acrossReading
  have original : Cell.taggedReading (Cell.dyadic window depth) (fun time => onRow (coordinate piece time)) =
      periodWindowCartesianMaskArea piece window height grid depth +
        axisCorrection piece.forwardClock across depth onRow := by
    rw [cartesian_eq_rows]
    exact acrossReading
  unfold periodWindowAmbientMaskArea
  change Cell.taggedReading (Cell.dyadic window depth) (fun time =>
    Cell.taggedReading (Cell.dyadic (contactWindowPivotSpan piece) depth) (onSigned time)) = _
  rw [Cell.taggedReading_congr _ (last := fun time => onRow (coordinate piece time) + inPivot time)
    (fun cell _ => pivotReading cell.start), tagged_add, original]
  unfold periodWindowCartesianMaskCorrection
  dsimp only [onRow, across, inPivot, fullPivot, raw]
  ring1

variable {piece window} {rootDepth : Nat} (saved : FilledWindow piece window rootDepth)

/-- The signed chart area compares to the same physical Cartesian ambient mask with three separate actual allowances. -/
public theorem periodContactWindowArea_sub_cartesian_le (clock : piece.Clock)
    (inside : window.Refines (clock.fullSpan piece)) (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    Fraction.abs (periodContactWindowArea saved height grid depth - periodWindowCartesianMaskArea piece window
        height grid depth) ≤
      (periodWindowAreaRetagAllowance saved height grid depth depth + periodWindowRibbonAllowance saved height depth) +
        Fraction.abs (periodWindowCartesianMaskCorrection piece window height grid depth) := by
  let chart := periodContactWindowArea saved height grid depth
  let native := periodWindowAmbientMaskArea (piece := piece) (window := window) height grid depth depth
  let prior := periodWindowCartesianMaskArea piece window height grid depth
  let correction := periodWindowCartesianMaskCorrection piece window height grid depth
  have same : native = prior + correction := periodWindowAmbientMask_eq_cartesian piece window height grid depth
  have area := periodContactWindowArea_sub_ambient_le saved clock inside height grid depth depth
  change Fraction.abs (chart - prior) ≤ _
  rw [show chart - prior = (chart - native) + correction by rw [same]; ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct area le_rfl)

end Purelib.Geometry.Surfaces.Implicit.Graph
