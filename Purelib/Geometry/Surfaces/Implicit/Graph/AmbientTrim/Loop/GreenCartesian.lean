module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenBoundary
-- Match the original two nested tagged folds and their literal affine integrands.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordRetag
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Exact connection retagging between native directed and sewn Cartesian edge words -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right sum_swap)
open Purelib.Data.List.Map (map_map)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.Metric (Curvature)
open Purelib.Geometry.Plane.RationalForm.Green (unitClock)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density (periodConnection)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The same uniform tag fold commutes with a constant rational coefficient. -/
private theorem tagged_scale (cells : List ClockCell) (read : Rational → Rational) (scale : Rational) :
    ClockCell.taggedReading cells (fun time => scale * read time) = scale * ClockCell.taggedReading cells read := by
  unfold ClockCell.taggedReading
  rw [Fraction.Field.mul_comm scale, ← sum_mul_right]
  exact sum_congr _ _ cells (fun _ _ => by ring1)

/-- The same actual auxiliary and spatial tags can be summed in either order. -/
private theorem tagged_swap (outer inner : List ClockCell) (read : Rational → Rational → Rational) :
    ClockCell.taggedReading outer (fun a => ClockCell.taggedReading inner (read a)) =
      ClockCell.taggedReading inner (fun b => ClockCell.taggedReading outer (fun a => read a b)) := by
  let term (a b : ClockCell) := a.signedLength * b.signedLength * read a.start b.start
  unfold ClockCell.taggedReading
  calc
    _ = (outer.map fun a => (inner.map (term a)).sum).sum := by
      apply sum_congr
      intro a _
      rw [Fraction.Field.mul_comm a.signedLength, ← sum_mul_right]
      exact sum_congr _ _ inner (fun _ _ => by unfold term; ring1)
    _ = (inner.map fun b => (outer.map fun a => term a b).sum).sum := (sum_swap term outer inner).symm
    _ = _ := by
      apply sum_congr
      intro b _
      rw [Fraction.Field.mul_comm b.signedLength, ← sum_mul_right]
      exact sum_congr _ _ outer (fun _ _ => by unfold term; ring1)

/-- The original directed chord reads its whole normalized connection at each actual spatial tag. -/
public theorem periodChordReading_eq_tagged (height : Sparse Rational 2) (grid clock : Quadrature)
    (first last : Canonical) :
    periodChordReading height grid clock first last =
      ClockCell.taggedReading clock.cells (fun time =>
        contactConnectionAlong height grid (Affine.line first (last - first) time) (last - first)) := by
  unfold periodChordReading
  dsimp only
  rw [tagged_swap grid.cells clock.cells (fun time =>
      Box.affineCoefficient (periodConnection (Curvature.Expressions.ofConnection (polynomialConnection height)) time)
        first last),
    ← ClockCell.taggedReading_div]
  apply ClockCell.taggedReading_congr
  intro spatial _
  rw [contactConnectionAlong_eq_period]
  rfl

/-- Scaling an increasing unit-axis velocity scales the original physical connection. -/
private theorem along_axis (height : Sparse Rational 2) (grid : Quadrature) (axis : Axis)
    (tag : Canonical) (scale : Rational) :
    contactConnectionAlong height grid tag (fiberPoint axis 0 scale) =
      scale * axisConnection height grid axis tag := by
  unfold axisConnection
  rw [contactConnectionAlong_eq_period, contactConnectionAlong_eq_period]
  let original := Curvature.Expressions.ofConnection (polynomialConnection height)
  let read (time : Rational) :=
    let dir := fiberPoint axis 0 1
    value (periodConnection original time) ⟨tag.re, tag.im⟩ ⟨dir.re, dir.im⟩
  have exactScale (time : Rational) :
      let dir := fiberPoint axis 0 scale
      value (periodConnection original time) ⟨tag.re, tag.im⟩ ⟨dir.re, dir.im⟩ =
        scale * read time := by
    cases axis <;>
      dsimp only [fiberPoint, Axis.replace, value, read] <;> ring1
  let direction := fiberPoint axis 0 scale
  have saved : ClockCell.taggedReading grid.cells
      (fun time => value (periodConnection original time) ⟨tag.re, tag.im⟩ ⟨direction.re, direction.im⟩) =
      ClockCell.taggedReading grid.cells (fun time => scale * read time) :=
    ClockCell.taggedReading_congr grid.cells (fun cell _ => exactScale cell.start)
  change _ / grid.fullTurnDenominator = scale * (ClockCell.taggedReading grid.cells read / grid.fullTurnDenominator)
  rw [saved, tagged_scale]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Transport the positive ordered unit tag partition to the same exact physical interval. -/
private theorem affineTags (span : Bounds) (depth : Nat) (read : Rational → Rational) :
    ClockCell.taggedReading (ClockCell.dyadic unitClock depth)
      (fun time => span.width * read (span.lower + span.width * time)) =
        ClockCell.taggedReading (ClockCell.dyadic span depth) read := by
  let transform (cell : ClockCell) : ClockCell :=
    ⟨span.lower + span.width * cell.start, span.lower + span.width * cell.finish⟩
  have mapped := ClockCell.dyadic_affine unitClock span depth span.lower span.width (by
    change span.lower + span.width * 0 = span.lower
    ring1) (by
    change span.lower + (span.upper - span.lower) * 1 = span.upper
    ring1)
  change (ClockCell.dyadic unitClock depth).map transform = _ at mapped
  unfold ClockCell.taggedReading
  rw [← mapped, map_map]
  apply sum_congr
  intro cell _
  change (cell.finish - cell.start) * (span.width * read (span.lower + span.width * cell.start)) =
    ((span.lower + span.width * cell.finish) - (span.lower + span.width * cell.start)) *
      read (span.lower + span.width * cell.start)
  ring1

/-- A physical Cartesian edge retains its original coefficient and increasing coordinate tags. -/
@[expose] public def periodAxisReading (height : Sparse Rational 2) (grid : Quadrature) (axis : Axis)
    (fixed : Rational) (span : Bounds) (increasing : Bool) (depth : Nat) : Rational :=
  orientedValue increasing (ClockCell.taggedReading (ClockCell.dyadic span depth)
    (fun point => axisConnection height grid axis (fiberPoint axis fixed point)))

/-- Reversed left tags shift only the exact rational weighted difference of the original endpoint values. -/
public def periodAxisCorrection (height : Sparse Rational 2) (grid : Quadrature) (axis : Axis)
    (fixed : Rational) (span : Bounds) (increasing : Bool) (depth : Nat) : Rational :=
  if increasing then 0
  else
    let read (point : Rational) := axisConnection height grid axis (fiberPoint axis fixed point)
    (span.width * (1 / 2 : Rational) ^ depth) * (read span.lower - read span.upper)

attribute [local irreducible] axisConnection in
/-- The directed chord and its exact sewing-compatible Cartesian reading differ only at the two endpoint tags. -/
public theorem periodAxisChord_eq (height : Sparse Rational 2) (grid clock : Quadrature) (axis : Axis)
    (fixed : Rational) (span : Bounds) (increasing : Bool) :
    let low := fiberPoint axis fixed span.lower
    let high := fiberPoint axis fixed span.upper
    periodChordReading height grid clock (if increasing then low else high) (if increasing then high else low) =
      periodAxisReading height grid axis fixed span increasing clock.depth +
        periodAxisCorrection height grid axis fixed span increasing clock.depth := by
  let atPoint := fiberPoint axis fixed
  let read (parameter : Rational) := axisConnection height grid axis (atPoint parameter)
  let native := ClockCell.dyadic unitClock clock.depth
  let reading (time : Rational) := span.width * read (span.lower + span.width * time)
  have exactClock : clock.cells = native := clock.cells_eq
  have line (first last time : Rational) :
      Affine.line (atPoint first) (atPoint last - atPoint first) time = atPoint (first + (last - first) * time) := by
    cases axis <;> apply Basic.ext <;>
      simp only [-eq_self, atPoint, fiberPoint, Axis.replace, Affine.line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  have tangent (first last : Rational) :
      atPoint last - atPoint first = fiberPoint axis 0 (last - first) := by
    cases axis <;> apply Basic.ext <;>
      simp only [-eq_self, atPoint, fiberPoint, Axis.replace, Basic.sub_re, Basic.sub_im] <;> ring1
  have aligned (first last : Rational) :
      periodChordReading height grid clock (atPoint first) (atPoint last) =
        ClockCell.taggedReading native (fun time => (last - first) * read (first + (last - first) * time)) := by
    rw [periodChordReading_eq_tagged, exactClock]
    apply ClockCell.taggedReading_congr
    intro cell _
    rw [line, tangent, along_axis]
  have positive := affineTags span clock.depth read
  cases increasing
  · change periodChordReading height grid clock (atPoint span.upper) (atPoint span.lower) =
      -ClockCell.taggedReading (ClockCell.dyadic span clock.depth) read +
        (span.width * (1 / 2 : Rational) ^ clock.depth) * (read span.lower - read span.upper)
    have backward (time : Rational) :
        (span.lower - span.upper) * read (span.upper + (span.lower - span.upper) * time) =
          (-1) * reading (1 - time) := by
      have direction : span.lower - span.upper = -span.width := by unfold Bounds.width; ring1
      have position : span.upper + (span.lower - span.upper) * time =
          span.lower + span.width * (1 - time) := by unfold Bounds.width; ring1
      unfold reading
      rw [position, direction]
      ring1
    rw [aligned, ClockCell.taggedReading_congr native (last := fun time => (-1) * reading (1 - time))
      (fun cell _ => backward cell.start), tagged_scale]
    have reflect := ClockCell.taggedReading_reflect_sub_eq unitClock clock.depth reading
    change ClockCell.taggedReading native (fun time => reading (1 - time)) - ClockCell.taggedReading native reading =
      ((1 - 0) * (1 / 2 : Rational) ^ clock.depth) * (reading 1 - reading 0) at reflect
    have first : reading 0 = span.width * read span.lower := by
      unfold reading
      rw [show span.lower + span.width * 0 = span.lower by ring1]
    have last : reading 1 = span.width * read span.upper := by
      unfold reading
      rw [show span.lower + span.width * 1 = span.upper by unfold Bounds.width; ring1]
    change ClockCell.taggedReading native reading = ClockCell.taggedReading (ClockCell.dyadic span clock.depth) read
      at positive
    rw [positive, first, last] at reflect
    let original := ClockCell.taggedReading (ClockCell.dyadic span clock.depth) read
    let moved := ClockCell.taggedReading native (fun time => reading (1 - time))
    have folded : moved = original + ((1 - 0) * (1 / 2 : Rational) ^ clock.depth) *
        (span.width * read span.upper - span.width * read span.lower) := by
      calc
        _ = (moved - original) + original := by ring1
        _ = _ := (congrArg (fun delta : Rational => delta + original) reflect).trans (by ring1)
    change (-1) * moved = -original + (span.width * (1 / 2 : Rational) ^ clock.depth) *
      (read span.lower - read span.upper)
    rw [folded]
    ring1
  · change periodChordReading height grid clock (atPoint span.lower) (atPoint span.upper) =
      ClockCell.taggedReading (ClockCell.dyadic span clock.depth) read + 0
    rw [aligned]
    change ClockCell.taggedReading (ClockCell.dyadic unitClock clock.depth)
      (fun time => span.width * read (span.lower + span.width * time)) = _
    rw [positive]
    ring1

end Purelib.Geometry.Surfaces.Implicit.Graph
