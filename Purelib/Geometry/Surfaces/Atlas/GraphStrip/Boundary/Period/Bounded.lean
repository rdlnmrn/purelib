module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Period.Preparation
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.OrderedPreparation
import Purelib.Data.Vector.Dependent

/-! # Bounded clearance of the original native and canonical-frame directions -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {metric : Field} {parameter : Rational} {density : RationalFunction 2}
variable {geometry : Boundary.Bank strip}
variable {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
variable {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}

/-- The four native sides and eight canonical-frame rays retain their independent bounded attempts. -/
public abbrev DirectionChecks (saved : Bank metric density geometry sides corners) :=
  OrderedPreparation.RayChecks (fun side => (sides side).edge) (fun side => Side.direction_proper (sides side)) ×
  saved.Checks

/-- Run both original ordered clearance checkers once at the proposed depth. -/
public def checkDirections (saved : Bank metric density geometry sides corners) (depth : Nat) :
    DirectionChecks saved :=
  (OrderedPreparation.checkRays (fun side => (sides side).edge)
    (fun side => Side.direction_proper (sides side)) depth, saved.check depth)

/-- Both sets of original attempts retain the requested finite depth. -/
public theorem checkDirections_budget (saved : Bank metric density geometry sides corners) (depth : Nat) :
    (∀ side, ((saved.checkDirections depth).1.get side).budget = depth) ∧
      (∀ slot, ((saved.checkDirections depth).2.get slot).budget = depth) :=
  ⟨OrderedPreparation.checkRays_budget _ _ depth, saved.check_budget depth⟩

/-- All original attempts have positively cleared their actual polynomial edges. -/
public abbrev DirectionsAccepted {saved : Bank metric density geometry sides corners}
    (checks : DirectionChecks saved) : Prop :=
  (∀ side, (checks.1.get side).accepted = true) ∧
    (∀ slot, (checks.2.get slot).accepted = true)

/-- The unresolved positions retain every failed original ray in each ordered bank. -/
public abbrev UnresolvedDirections {saved : Bank metric density geometry sides corners}
    (checks : DirectionChecks saved) :=
  (native : List Index) ×
  { framed : List (Fin word.length) // native = OrderedPreparation.unresolvedRays checks.1 ∧
    framed = OrderedPreparation.unresolvedRays checks.2 ∧ (native ≠ [] ∨ framed ≠ []) }

/-- Resolve both attempts, retaining every unresolved position even when both banks fail. -/
public def resolveDirections {saved : Bank metric density geometry sides corners}
    (checks : DirectionChecks saved) : {_ready : Unit // DirectionsAccepted checks} ⊕ UnresolvedDirections checks :=
  match OrderedPreparation.resolveRays checks.1, OrderedPreparation.resolveRays checks.2 with
  | .inl native, .inl framed => .inl ⟨(), native.property, framed.property⟩
  | .inr native, .inl _ => .inr ⟨native.val, OrderedPreparation.unresolvedRays checks.2,
      native.property.1, rfl, .inl native.property.2⟩
  | .inl _, .inr framed => .inr ⟨OrderedPreparation.unresolvedRays checks.1, framed.val,
      rfl, framed.property.1, .inr framed.property.2⟩
  | .inr native, .inr framed => .inr ⟨native.val, framed.val,
      native.property.1, framed.property.1, .inl native.property.2⟩

/-- Build the actual comparison banks from the successful retained attempts and exact original affine corners.

The geometrically affine native corners supply their direct exact
comparisons. Each bounded side and frame attempt is used at its same
original index. Later access never rebuilds any direction scan.
-/
public def scanDirections (saved : Bank metric density geometry sides corners) (checks : DirectionChecks saved)
    (accepted : DirectionsAccepted checks) (positive : 0 < parameter) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward) :
    DirectionScans saved parameter :=
  let native := DependentVector.ofFn fun side : Index => (checks.1.get side).scan positive (accepted.1 side)
  let corners := DependentVector.ofFn fun side : Index =>
    cornerComparison (corners side) positive regular proper expressions
  let framed := DependentVector.ofFn fun slot : Fin word.length =>
    (checks.2.get slot).scan positive (accepted.2 slot)
  (native, corners, framed)


end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank
