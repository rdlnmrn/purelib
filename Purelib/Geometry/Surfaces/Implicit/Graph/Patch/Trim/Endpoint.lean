module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Cell
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation

/-! # Directed endpoints on the original faces of an opposing-face trim cell -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimCell.Crossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal axis : Fin 3}
variable {patch : Patch equation box normal} {heights : Bool → Bounds}
variable {tests : Tests patch trim axis heights} (crossing : Crossing tests)

/-- The remaining clock axis is the other coordinate of the parent's oriented graph base. -/
@[expose] public def clockAxis (_crossing : Crossing tests) : Fin 3 :=
  if axis = (graphAxes normal).t then (graphAxes normal).r else (graphAxes normal).t

/-- The original remaining clock is transverse to the parent graph height. -/
public theorem clockAxis_ne_normal : crossing.clockAxis ≠ normal := by
  unfold clockAxis
  split
  · exact (graphAxes_distinct normal).2.2
  · exact (graphAxes_distinct normal).2.1

/-- The original remaining clock is different from the selected trim axis. -/
public theorem clockAxis_ne_trim : crossing.clockAxis ≠ axis := by
  unfold clockAxis
  split
  · rename_i first
    rw [first]
    exact Ne.symm (graphAxes_distinct normal).1
  · rename_i second
    exact Ne.symm second

/-- Only the graph height, trim, and remaining clock coordinates occur on the original chart. -/
public theorem clockAxis_complete (coordinate : Fin 3) :
    coordinate = crossing.clockAxis ∨ coordinate = axis ∨ coordinate = normal := by
  rcases graphAxes_complete normal axis with first | last | impossible
  · have clock : crossing.clockAxis = (graphAxes normal).r := by
      unfold clockAxis
      exact ite_eq_left first
    rcases graphAxes_complete normal coordinate with along | transverse | height
    · exact .inr (.inl (along.trans first.symm))
    · exact .inl (transverse.trans clock.symm)
    · exact .inr (.inr height)
  · have clock : crossing.clockAxis = (graphAxes normal).t := by
      unfold clockAxis
      exact ite_eq_right (fun first => (graphAxes_distinct normal).1 (first.symm.trans last))
    rcases graphAxes_complete normal coordinate with along | transverse | height
    · exact .inl (along.trans clock.symm)
    · exact .inr (.inl (transverse.trans last.symm))
    · exact .inr (.inr height)
  · exact (tests.transverse impossible).elim

/-- Direction on the original remaining clock for the directed boundary of the retained side. -/
public def clockAscending : Bool := Trim.Orientation.clockAscending patch axis crossing.direction

/-- The remaining-clock component of the original oriented ambient tangent. -/
public def clockTangent (_crossing : Crossing tests) (point : Fin 3 → Rational) : Rational :=
  Trim.Orientation.clockTangent equation trim normal axis point

/-- The checked orientation is the sign of the same original ambient tangent. -/
public theorem clockTangent_signed {point : Fin 3 → Rational} (inside : box.Contains point) :
    if crossing.clockAscending then 0 < crossing.clockTangent point else crossing.clockTangent point < 0 :=
  Trim.Orientation.clockTangent_signed patch tests.secants axis tests.transverse crossing.direction inside

/-- Pick the literal original entry side from the retained directed clock. -/
public def entryUpper : Bool := !crossing.clockAscending

/-- Pick the literal original exit side from the retained directed clock. -/
public def exitUpper : Bool := crossing.clockAscending

/-- The original coordinate line on the displayed clock face, varying only the selected trim coordinate. -/
@[expose] public def faceFiber (upper : Bool) : Fiber box :=
  ⟨axis, fun coordinate => box.endpoint coordinate
      (if coordinate = crossing.clockAxis then upper else false),
    fun coordinate _ => box.endpoint_contains coordinate _⟩

/-- The retained coordinate line has the exact displayed physical clock coordinate. -/
public theorem faceFiber_clock (upper : Bool) :
    (crossing.faceFiber upper).base crossing.clockAxis = box.endpoint crossing.clockAxis upper := by
  unfold faceFiber
  exact congrArg (box.endpoint crossing.clockAxis) (ite_eq_left rfl)

/-- Take the actual original trim slice on a displayed clock face. -/
@[expose] public def faceSlice (upper : Bool) : Trim.Slice patch trim (crossing.faceFiber upper) :=
  ⟨tests.transverse, tests.secants, crossing.direction⟩

/-- A finite endpoint enclosure of the actual certified original clock face. -/
public abbrev Endpoint (upper : Bool) := Σ domain : Bounds, (crossing.faceSlice upper).TransverseBracket domain

set_option genInjectivity false in
/-- One retained local arc has its advancing original clock and both actual face brackets. -/
public structure Arc where
  /-- The two selected original clock faces of the local arc are distinct. -/
  proper : (box.axis crossing.clockAxis).lower < (box.axis crossing.clockAxis).upper
  /-- The original independently bracketed endpoints at the two physical clock faces. -/
  ports : (upper : Bool) → crossing.Endpoint upper

section

variable {crossing}

/-- Adopt a new signed enclosure of the same literal face while retaining the other original port. -/
public def Arc.setPort (arc : crossing.Arc) (upper : Bool) (selected : crossing.Endpoint upper) : crossing.Arc :=
  ⟨arc.proper, fun side => if exact : side = upper then exact.symm ▸ selected else arc.ports side⟩

/-- Readback at the selected face is exactly the new admitted original enclosure. -/
public theorem Arc.setPort_at (arc : crossing.Arc) (upper : Bool) (selected : crossing.Endpoint upper) :
    (arc.setPort upper selected).ports upper = selected := by
  unfold Arc.setPort
  dsimp only
  rw [dite_eq_left rfl]

/-- The other actual face keeps precisely its previous original observations. -/
public theorem Arc.setPort_other (arc : crossing.Arc) (upper : Bool) (selected : crossing.Endpoint upper)
    (side : Bool) (different : side ≠ upper) :
    (arc.setPort upper selected).ports side = arc.ports side := by
  unfold Arc.setPort
  dsimp only
  rw [dite_eq_right different]

end

set_option genInjectivity false in
/-- The two exact face attempts admit the original local arc or retain its actual first failed sign. -/
public inductive ArcOutcome (heightDepth : Nat)
  /-- The original remaining clock interval has no strictly positive width. -/
  | flat (unpaid : ¬ (box.axis crossing.clockAxis).lower < (box.axis crossing.clockAxis).upper)
  /-- The original lower physical clock face has an unresolved trim sign. -/
  | lower (attempt : (crossing.faceSlice false).Endpoints (box.axis axis)) (blocked : attempt.Blocked)
  /-- The lower face is retained and the upper physical clock face has an unresolved sign. -/
  | upper (before : (crossing.faceSlice false).TransverseBracket (box.axis axis))
      (attempt : (crossing.faceSlice true).Endpoints (box.axis axis)) (blocked : attempt.Blocked)
  /-- Both actual original faces and the strict clock are admitted. -/
  | ready (arc : crossing.Arc)

/-- Check the original lower, then upper, face using the same original transverse axis in each. -/
public def inspectArc (heightDepth : Nat) : crossing.ArcOutcome heightDepth :=
  if proper : (box.axis crossing.clockAxis).lower < (box.axis crossing.clockAxis).upper then
    let inAxis : (box.axis axis).Refines (box.axis axis) := ⟨Basic.le_refl _, Basic.le_refl _⟩
    match (crossing.faceSlice false).inspectEndpoints (box.axis axis) inAxis heightDepth with
    | .lower read noSign => .lower (.lower read noSign) True.intro
    | .upper read sign after unpaid => .lower (.upper read sign after unpaid) True.intro
    | .certified first =>
      match (crossing.faceSlice true).inspectEndpoints (box.axis axis) inAxis heightDepth with
      | .lower read noSign => .upper first (.lower read noSign) True.intro
      | .upper read sign after unpaid => .upper first (.upper read sign after unpaid) True.intro
      | .certified last =>
        .ready ⟨proper, fun upper => match upper with
          | false => ⟨box.axis axis, first⟩
          | true => ⟨box.axis axis, last⟩⟩
  else .flat proper

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimCell.Crossing
