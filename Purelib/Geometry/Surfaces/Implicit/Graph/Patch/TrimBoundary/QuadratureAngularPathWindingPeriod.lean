module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWinding
import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Bounds
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Rational allowances for the two actual wall attachments of an angular path -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading.AngularPath

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Plane.Turn.Differential (chordReading chordPivotAllowance chordReading_abs_le_of_pivot)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {finish : Rational} {last : AngularNode direction request solve finish}
variable {grid : Quadrature} {cells : List ClockCell} {reading : Reading direction request solve cells}
variable {first : AngularNode direction request solve (firstClockOf finish cells)}
variable {path : AngularPath last grid reading first} {axis : Axis} {forward ascending : Bool}

/-- The exact rational pair of the already retained affine ray. -/
private def portPair (ray : PortRay axis forward) : Pair Rational 1 :=
  ⟨ray.val.re, ray.val.im⟩

/-- Whether the actual original half-plane tests the second coordinate. -/
private def imaginary : Axis → Bool
  | .x => false
  | .y => true

/-- The two original selected coordinate signs give a positive product. -/
private theorem portProduct_pos (first last : PortRay axis forward) :
    0 < (if imaginary axis then (portPair first).im else (portPair first).re) *
      (if imaginary axis then (portPair last).im else (portPair last).re) := by
  have same (ray : PortRay axis forward) :
      (if imaginary axis then (portPair ray).im else (portPair ray).re) = axis.read ray.val := by
    cases axis <;> rfl
  rw [same first, same last]
  have source := first.property
  have target := last.property
  cases forward
  · change 0 < -(axis.read first.val) at source
    change 0 < -(axis.read last.val) at target
    exact (Arithmetic.mul_pos_direct source target).trans_eq (by ring1)
  · exact Arithmetic.mul_pos_direct source target

/-- Read the stored same-half-plane affine scan at an actual unit chord grid. -/
public def scanReading (rows : List (PortSegment axis forward)) (clock : Quadrature) : Rational :=
  (rows.map fun row => chordReading (portPair row.first) (portPair row.last) clock).sum

/-- The actual two wall connectors determine the angular reading fee at all chord depths. -/
public def FrameWord.attachmentFee (word : path.FrameWord axis forward ascending)
    (entry exit : PortRay axis forward) : Rational :=
  chordPivotAllowance (portPair entry) (portPair word.source) (imaginary axis) +
    chordPivotAllowance (portPair word.target) (portPair exit) (imaginary axis)

/-- The two actual directed-left wall contributions obey the retained joint connector fee. -/
public theorem FrameWord.attachmentTerms_abs_le (word : path.FrameWord axis forward ascending)
    (entry exit : PortRay axis forward) (clock : Quadrature) :
    Fraction.abs (chordReading ⟨entry.val.re, entry.val.im⟩ ⟨word.source.val.re, word.source.val.im⟩ clock +
      chordReading ⟨word.target.val.re, word.target.val.im⟩ ⟨exit.val.re, exit.val.im⟩ clock) ≤
      word.attachmentFee entry exit := by
  let enter := chordReading (portPair entry) (portPair word.source) clock
  let leave := chordReading (portPair word.target) (portPair exit) clock
  exact (Bounds.Abs.abs_add_le_direct enter leave).trans
    (Arithmetic.add_le_add_direct
      (chordReading_abs_le_of_pivot _ _ clock (imaginary axis) (portProduct_pos entry word.source))
      (chordReading_abs_le_of_pivot _ _ clock (imaginary axis) (portProduct_pos word.target exit)))

/-- The whole attached word differs from its original central scans by only the two exact connector fees.

The connectors use the actual wall and sample rays, including the
original adjacent terminal. The estimate is uniform in the finite
unit clock, independent of the resolution used to prepare the path.
-/
public theorem FrameWord.attachedReading_gap_le (word : path.FrameWord axis forward ascending)
    (entry exit : PortRay axis forward) (clock : Quadrature) :
    Fraction.abs (scanReading (word.attachedScans entry exit) clock - scanReading word.scans clock) ≤
      word.attachmentFee entry exit := by
  let enter := chordReading (portPair entry) (portPair word.source) clock
  let leave := chordReading (portPair word.target) (portPair exit) clock
  let middle := scanReading word.scans clock
  let read := fun row : PortSegment axis forward => chordReading (portPair row.first) (portPair row.last) clock
  have enter_read : read (PortSegment.between entry word.source) = enter := by
    unfold read enter
    rw [PortSegment.between_first, PortSegment.between_last]
  have leave_read : read (PortSegment.between word.target exit) = leave := by
    unfold read leave
    rw [PortSegment.between_first, PortSegment.between_last]
  have raw : scanReading (word.attachedScans entry exit) clock - middle = enter + leave := by
    rw [word.attachedScans_read]
    change (([PortSegment.between entry word.source] ++ (word.scans ++ [PortSegment.between word.target exit])).map
      read).sum - (word.scans.map read).sum = _
    rw [Map.map_append, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
      Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
    change (read (PortSegment.between entry word.source) + 0) +
      ((word.scans.map read).sum + (read (PortSegment.between word.target exit) + 0)) -
        (word.scans.map read).sum = _
    rw [enter_read, leave_read]
    ring1
  rw [raw]
  exact word.attachmentTerms_abs_le entry exit clock

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading.AngularPath
