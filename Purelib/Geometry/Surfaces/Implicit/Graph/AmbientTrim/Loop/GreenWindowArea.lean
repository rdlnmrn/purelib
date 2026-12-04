module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindow
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
-- Read the original chart, its retained strip and the actual affine interval transport.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillChart
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Exact physical vertical fiber reading of the original contact window chart area -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.List.Map (map_map)
open Purelib.Data.List.Rat.Linear (sum_congr)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.RationalForm.Green (unitClock)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow windowMap windowMap_defined)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- The exact oriented physical pivot interval of the original affine fill at a horizontal clock tag. -/
@[expose] public def contactWindowFiber (time : Rational) (inside : window.Contains time) : Bounds :=
  ⟨saved.strip.lowerAt time, saved.strip.upperAt time, (saved.regular.ordered time inside).le⟩

/-- The original Gaussian density viewed along the exact positive signed coordinate chart. -/
@[expose] public def contactWindowGaussian (height : Sparse Rational 2) (grid : Quadrature)
    (time pivot : Rational) :
    Rational :=
  let physical := (windowMap piece).eval ⟨time, pivot⟩
  graphGaussianPeriodSource height grid ⟨physical.x, physical.y⟩

/-- The physical Gaussian area reads the actual lower tags of each original translated and scaled kept fiber. -/
@[expose] public def periodWindowFiberArea (height : Sparse Rational 2) (grid : Quadrature)
    (depth : Nat) : Rational :=
  ClockCell.taggedReading (ClockCell.dyadic window depth) (fun time =>
    if inside : window.Contains time then
      ClockCell.taggedReading (ClockCell.dyadic (contactWindowFiber saved time inside) depth)
        (contactWindowGaussian (piece := piece) height grid time)
    else 0)

/-- The actual unit dyadic reading transported to a positive fiber preserves both its tags and physical weights. -/
private theorem affineFiber (span : Bounds) (depth : Nat) (read : Rational → Rational) :
    ClockCell.taggedReading (ClockCell.dyadic unitClock depth)
      (fun time => span.width * read (span.lower + span.width * time)) =
        ClockCell.taggedReading (ClockCell.dyadic span depth) read := by
  let move (cell : ClockCell) : ClockCell :=
    ⟨span.lower + span.width * cell.start, span.lower + span.width * cell.finish⟩
  have affine := ClockCell.dyadic_affine unitClock span depth span.lower span.width
    (by change span.lower + span.width * 0 = span.lower; ring1)
    (by change span.lower + (span.upper - span.lower) * 1 = span.upper; ring1)
  change (ClockCell.dyadic unitClock depth).map move = _ at affine
  unfold ClockCell.taggedReading
  rw [← affine, map_map]
  apply sum_congr
  intro cell _
  unfold move
  dsimp only
  change (cell.finish - cell.start) * (span.width * read (span.lower + span.width * cell.start)) =
    ((span.lower + span.width * cell.finish) - (span.lower + span.width * cell.start)) *
      read (span.lower + span.width * cell.start)
  ring1

/-- The retained lower-anchor chart Gaussian area is exactly its original finite physical fiber reading.

The same original transverse clock weights remain in the outer fold.
Each vertical unit tag is transported to its actual affine kept interval
at that transverse tag, and the true signed Jacobian supplies its exact
physical mass. This holds at every finite depth.
-/
public theorem periodContactWindowArea_eq_fibers (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    periodContactWindowArea saved height grid depth = periodWindowFiberArea saved height grid depth := by
  let map := contactWindowMap saved
  let chart := RationalMap.Expressions.ofMap map
  let read (tag : Canonical) :=
    let native : Point Rational := ⟨tag.re, tag.im⟩
    let physical := map.eval native
    graphGaussianPeriodSource height grid ⟨physical.x, physical.y⟩ * chart.determinant.eval native.environment
  unfold periodContactWindowArea
  rw [graphMappedArea_eq]
  change (Mesh.uniform saved.strip.box depth).reading read = _
  rw [uniform_reading_product, productReading_eq_columns]
  change ClockCell.taggedReading (ClockCell.dyadic window depth)
    (fun time => ClockCell.taggedReading (ClockCell.dyadic unitClock depth) (fun value => read ⟨time, value⟩)) = _
  unfold periodWindowFiberArea
  apply ClockCell.taggedReading_congr
  intro time member
  have x := (ClockCell.dyadic_contained window depth member).1
  rw [dite_eq_left x]
  let span := contactWindowFiber saved time.start x
  calc
    _ = ClockCell.taggedReading (ClockCell.dyadic unitClock depth) (fun tag =>
        span.width * contactWindowGaussian (piece := piece) height grid time.start
          (span.lower + span.width * tag)) := by
      apply ClockCell.taggedReading_congr
      intro value present
      have y := (ClockCell.dyadic_contained unitClock depth present).1
      have valid : saved.strip.box.Contains ⟨time.start, value.start⟩ := ⟨x.1, x.2, y.1, y.2⟩
      have jacobian := contactWindow_determinant saved ⟨time.start, value.start⟩ valid
      have exactMap : map.eval ⟨time.start, value.start⟩ =
          (windowMap piece).eval ⟨time.start, span.lower + span.width * value.start⟩ := by
        let sourcePoint : Point Rational := ⟨time.start, value.start⟩
        have inside : saved.strip.horizontal.Contains sourcePoint.x := x
        change ((windowMap piece).compose saved.strip.forward).eval sourcePoint = _
        rw [RationalMap.compose_eval _ _ sourcePoint (GraphStrip.forward_defined saved.regular sourcePoint inside)
          (windowMap_defined piece _), GraphStrip.forward_eval saved.regular sourcePoint inside]
        apply congrArg ((windowMap piece).eval)
        apply Point.ext
        · rfl
        · change span.lower + value.start * span.width = span.lower + span.width * value.start
          ring1
      unfold read contactWindowGaussian
      dsimp only
      rw [exactMap, jacobian]
      change _ * span.width = span.width * _
      ring1
    _ = _ := affineFiber span depth (contactWindowGaussian (piece := piece) height grid time.start)

end Purelib.Geometry.Surfaces.Implicit.Graph
