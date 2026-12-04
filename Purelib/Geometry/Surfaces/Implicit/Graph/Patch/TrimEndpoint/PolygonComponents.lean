module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Polygon
import Purelib.Data.Fin.Check
import Purelib.Data.List.Map

/-! # Independent rational polygon preparation over every original closed trim component -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Decomposition)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts}

/-- Each kept-side loop uses its exact original orbit, with no change of loop orientation.

The surrounding polygon region checker interprets the whole oriented
family at once. This retains clockwise holes and counterclockwise outer
loops, including multiple disconnected kept components.
-/
public def keptPolygons (closed : ClosedBank attempts)
    (saved : Decomposition closed.permutation (List.ofFn fun index : Fin count => index)) :
    List (List (Point Rational)) :=
  saved.components.map fun component => closed.keptPolygon component.orbit

/-- There is one original kept polygon for each exact retained component. -/
public theorem keptPolygons_length (closed : ClosedBank attempts)
    (saved : Decomposition closed.permutation (List.ofFn fun index : Fin count => index)) :
    (closed.keptPolygons saved).length = saved.components.length := by
  unfold keptPolygons
  exact Purelib.Data.List.Map.length_map _ _

/-- The bounded polygon index reads the kept loop of the same original component orbit. -/
public theorem keptPolygons_loop (closed : ClosedBank attempts)
    (saved : Decomposition closed.permutation (List.ofFn fun index : Fin count => index))
    (index : Fin saved.components.length) :
    (closed.keptPolygons saved)[index.val]'((closed.keptPolygons_length saved).symm ▸ index.isLt) =
      closed.keptPolygon (saved.components.get index).orbit := by
  unfold keptPolygons
  exact Purelib.Data.List.Map.getElem_map _ _ _ _ _

set_option genInjectivity false in
/-- A polygon family is attempted only when its original component bases use a common projection.

A different original height axis is retained as a witnessed obstruction.
The independent polygon checker keeps its own original success or failure
on the entire family in the common planar coordinates.
-/
public inductive PolygonBankOutcome (closed : ClosedBank attempts)
    (saved : Decomposition closed.permutation (List.ofFn fun index : Fin count => index)) where
  /-- No original components were present. -/
  | empty (original : saved.components = [])
  /-- Two retained original charts would project on different physical coordinate planes. -/
  | differentProjection (first other : Fin count) (different : (bank first).normal ≠ (bank other).normal)
  /-- Every original chart uses the same projection plane and the full loop family was checked. -/
  | prepared (first : Fin count) (common : ∀ index, (bank first).normal = (bank index).normal)
      (result : Region.Preparation (closed.keptPolygons saved))

/-- Check the common original projection, then independently triangulate the original loop family. -/
public def preparePolygons (closed : ClosedBank attempts)
    (saved : Decomposition closed.permutation (List.ofFn fun index : Fin count => index)) :
    PolygonBankOutcome closed saved :=
  match original : saved.components with
  | [] => .empty original
  | first :: _ =>
    match Check.check (fun index => (bank first.start).normal = (bank index).normal) with
    | .invalid index different => .differentProjection first.start index different
    | .valid common => .prepared first.start common (Region.prepare (closed.keptPolygons saved))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
