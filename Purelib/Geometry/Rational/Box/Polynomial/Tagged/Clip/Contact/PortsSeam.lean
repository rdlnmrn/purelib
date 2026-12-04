module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Data.Rat.Interval.Bisection.Bracket.Intersection
import Purelib.Data.Rat.Interval.Bisection.Bracket.Variation
import Purelib.Data.Rat.Interval.Arithmetic.Width

/-! # The same original wall root for consecutive directed contact pieces -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {firstSource lastSource : Canonical → Rational}
variable {firstCell : ClipCell model firstSource} {lastCell : ClipCell model lastSource}
variable {firstDepth lastDepth : Nat}
variable (first : ContactPiece firstCell firstDepth) (last : ContactPiece lastCell lastDepth)

/-- A directed exit and entry share the same signed polynomial wall from opposite sides. -/
@[expose] public def SameWall : Prop :=
  let before := first.port true
  let after := last.port false
  before.axis = after.axis ∧ before.clock = after.clock ∧ before.rising = after.rising ∧
    before.upper ≠ after.upper

/-- The signed root brackets have one common monotonicity domain and strictly interior overlap.

One original pivot span must contain both intervals. The intersection
endpoints must avoid both original leaf corners. A coarse bracket can
reach a finer corner when the finer bracket already excludes that corner.
-/
@[expose] public def WallPlaced : Prop :=
  let before := first.port true
  let after := last.port false
  let firstSpan := axisSpan before.axis firstCell.sample.box
  let lastSpan := axisSpan after.axis lastCell.sample.box
  let lower := max before.bracket.interval.lower after.bracket.interval.lower
  let upper := min before.bracket.interval.upper after.bracket.interval.upper
  (before.bracket.interval.Refines lastSpan ∨ after.bracket.interval.Refines firstSpan) ∧
    (firstSpan.lower < lower ∧ upper < firstSpan.upper) ∧
      (lastSpan.lower < lower ∧ upper < lastSpan.upper)

set_option genInjectivity false in
/-- Two original directed endpoint occurrences with checked common wall and corner separation. -/
public structure SharedWall where
  /-- Both observations use the same original signed fiber on opposite sides. -/
  aligned : SameWall first last
  /-- The intervals have a common original secant domain and strictly interior intersection. -/
  placed : WallPlaced first last

namespace SharedWall

variable {first last} (shared : SharedWall first last)
include shared

/-- At every common parameter the two retained original fiber points are literally equal. -/
public theorem point_eq (parameter : Rational) :
    (first.port true).point parameter = (last.port false).point parameter := by
  unfold ContactPort.point
  rw [shared.aligned.1, shared.aligned.2.1]

/-- The two normalized polynomial restrictions agree at every parameter of the shared wall. -/
public theorem value_eq (parameter : Rational) :
    fiberValue model (first.port true).axis (first.port true).rising (first.port true).clock parameter =
      fiberValue model (last.port false).axis (last.port false).rising (last.port false).clock parameter := by
  unfold fiberValue
  rw [shared.aligned.2.2.1]
  exact congrArg (fun point => orientedValue (last.port false).rising (clipValue model point))
    (shared.point_eq parameter)

/-- The retained secant certificate forces the original independently computed root intervals to overlap. -/
public theorem overlaps :
    (first.port true).bracket.interval.lower ≤ (last.port false).bracket.interval.upper ∧
      (last.port false).bracket.interval.lower ≤ (first.port true).bracket.interval.upper := by
  cases shared.placed.1 with
  | inl beforeFits =>
    have opposite := (last.port false).bracket.overlaps (first.port true).bracket
      (axisSpan (last.port false).axis lastCell.sample.box) (last.port_within false) beforeFits
      (fun parameter => (shared.value_eq parameter).symm) (last.port_lt false)
    exact ⟨opposite.2, opposite.1⟩
  | inr afterFits =>
    exact (first.port true).bracket.overlaps (last.port false).bracket
      (axisSpan (first.port true).axis firstCell.sample.box) (first.port_within true) afterFits
      shared.value_eq (first.port_lt true)

/-- Intersect the two root brackets on their literal original signed polynomial wall.

The two endpoint values come from the original observations. A common
rational parameter does not require a rational root of the wall polynomial.
-/
public def bracket :
    Bracket (fiberValue model (first.port true).axis (first.port true).rising (first.port true).clock) 0 :=
  (first.port true).bracket.intersection (last.port false).bracket shared.value_eq shared.overlaps

/-- The common original enclosure is contained in both actual root brackets. -/
public theorem bracket_refines :
    shared.bracket.interval.Refines (first.port true).bracket.interval ∧
      shared.bracket.interval.Refines (last.port false).bracket.interval :=
  (first.port true).bracket.intersection_refines (last.port false).bracket shared.value_eq shared.overlaps

/-- The common enclosure separates the actual meeting point from both original leaf corners. -/
public theorem bracket_interior :
    ContactArc.StrictlyInside shared.bracket.interval (axisSpan (first.port true).axis firstCell.sample.box) ∧
      ContactArc.StrictlyInside shared.bracket.interval (axisSpan (last.port false).axis lastCell.sample.box) := by
  have ends := (first.port true).bracket.intersection_endpoints (last.port false).bracket
    shared.value_eq shared.overlaps
  unfold ContactArc.StrictlyInside bracket
  rw [ends.1, ends.2]
  exact shared.placed.2

/-- Each finite common midpoint stays in both independently computed original root bands. -/
public theorem midpoint_within (depth : Nat) :
    let refined := Bracket.latest (shared.bracket.refine depth)
    let parameter := Interval.Bisection.midpoint refined.interval
    (first.port true).bracket.interval.Contains parameter ∧ (last.port false).bracket.interval.Contains parameter := by
  let refined := Bracket.latest (shared.bracket.refine depth)
  have current := shared.bracket.refine_latest_refines depth
  have lower := current.1.trans (Interval.Bisection.lower_le_midpoint refined.interval)
  have upper := (Interval.Bisection.midpoint_le_upper refined.interval).trans current.2
  exact ⟨⟨shared.bracket_refines.1.1.trans lower, upper.trans shared.bracket_refines.1.2⟩,
    ⟨shared.bracket_refines.2.1.trans lower, upper.trans shared.bracket_refines.2.2⟩⟩

/-- The shared midpoint stays strictly inside both original physical faces. -/
public theorem midpoint_strict (depth : Nat) :
    let midpoint := Interval.Bisection.midpoint (Bracket.latest (shared.bracket.refine depth)).interval
    ((axisSpan (first.port true).axis firstCell.sample.box).lower < midpoint ∧
      midpoint < (axisSpan (first.port true).axis firstCell.sample.box).upper) ∧
    ((axisSpan (last.port false).axis lastCell.sample.box).lower < midpoint ∧
      midpoint < (axisSpan (last.port false).axis lastCell.sample.box).upper) := by
  let refined := Bracket.latest (shared.bracket.refine depth)
  have current := shared.bracket.refine_latest_refines depth
  have lower := current.1.trans (Interval.Bisection.lower_le_midpoint refined.interval)
  have upper := (Interval.Bisection.midpoint_le_upper refined.interval).trans current.2
  have interior := shared.bracket_interior
  exact ⟨⟨interior.1.1.trans_le lower, upper.trans_lt interior.1.2⟩,
    ⟨interior.2.1.trans_le lower, upper.trans_lt interior.2.2⟩⟩

/-- Both pieces admit the common bisection midpoint at every requested depth. -/
public theorem midpoint_inside (depth : Nat) :
    let refined := Bracket.latest (shared.bracket.refine depth)
    let parameter := Interval.Bisection.midpoint refined.interval
    firstCell.sample.box.Contains ((first.port true).point parameter) ∧
      lastCell.sample.box.Contains ((last.port false).point parameter) :=
  ⟨first.port_point_inside true (shared.midpoint_within depth).1,
    last.port_point_inside false (shared.midpoint_within depth).2⟩

/-- Moving each original midpoint to the common sample costs at most its own retained root-band width. -/
public theorem midpoint_move_le (depth : Nat) :
    let parameter := Interval.Bisection.midpoint (Bracket.latest (shared.bracket.refine depth)).interval
    Fraction.abs (parameter - Interval.Bisection.midpoint (first.port true).bracket.interval) ≤
        (first.port true).bracket.interval.width ∧
      Fraction.abs (parameter - Interval.Bisection.midpoint (last.port false).bracket.interval) ≤
        (last.port false).bracket.interval.width :=
  ⟨(first.port true).bracket.interval.abs_sub_le_width (shared.midpoint_within depth).1
    (first.port true).midpoint_inside,
    (last.port false).bracket.interval.abs_sub_le_width (shared.midpoint_within depth).2
      (last.port false).midpoint_inside⟩

/-- Further finite bisection halves the common original wall uncertainty at every step. -/
public theorem refinement_width (depth : Nat) :
    (Bracket.latest (shared.bracket.refine depth)).interval.width =
      (1 / 2 : Rational) ^ depth * shared.bracket.interval.width :=
  shared.bracket.refinement_width depth

end SharedWall

set_option genInjectivity false in
/-- An exact directed-wall attempt keeps the original cause if no enclosed seam was established. -/
public inductive WallOutcome
  /-- The actual endpoints have different walls, directions, or face incidences. -/
  | different (failed : ¬ SameWall first last)
  /-- Both roots are on the same oriented wall, but the finite corner check is unresolved. -/
  | unseparated (aligned : SameWall first last) (failed : ¬ WallPlaced first last)
  /-- The contact pieces certify a finite shared enclosure on their original wall. -/
  | shared (evidence : SharedWall first last)

/-- Compare the two actual coordinate axes with constructive constructor equality. -/
private instance : DecidableEq Axis
  | .x, .x => .isTrue rfl
  | .y, .y => .isTrue rfl
  | .x, .y => .isFalse (fun opposite => by cases opposite)
  | .y, .x => .isFalse (fun opposite => by cases opposite)

/-- Check the actual directed exit and entry and retain both original brackets through the result indices. -/
public def checkWall : WallOutcome first last :=
  letI : Decidable (SameWall first last) := by
    unfold SameWall
    infer_instance
  letI : Decidable (WallPlaced first last) := by
    unfold WallPlaced
    infer_instance
  if aligned : SameWall first last then
    if placed : WallPlaced first last then .shared ⟨aligned, placed⟩ else .unseparated aligned placed
  else .different aligned

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece
