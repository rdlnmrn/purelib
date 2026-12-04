module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.BoundaryKnots
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement

/-! # Compact convex triangulation proposals on refined spatial contours -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.BoundaryKnots.Contour

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

universe u
variable {Payload : Type u} {bank boundary : List (Corner Payload)} {contour : Contour bank boundary}

/-- The original physical start of an elementary directed side. -/
private def start (edge : Triangle contour) : Vector3 Rational := edge.first.corner.position

/-- The original physical end of an elementary directed side. -/
private def finish (edge : Triangle contour) : Vector3 Rational := edge.last.corner.position

/-- Twice the signed triangle area reading against the actual contour normal. -/
private def turn (normal a b c : Vector3 Rational) : Rational :=
  normal.dot ((Vector3.displacement a b).cross (Vector3.displacement a c))

set_option genInjectivity false in
/-- A proposed mesh triangle from the original contour.

A compact triangle uses three original elementary side starts, keeping
the complete side and knot payload at each. A fallback triangle uses
the common original contour center and one actual elementary side.
-/
public inductive MeshTriangle (contour : Contour bank boundary) where
  /-- The three ordered original boundary vertices. -/
  | compact (first second third : Triangle contour)
  /-- The shared contour center and one actual original elementary boundary side. -/
  | fan (center : Vector3 Rational) (side : Triangle contour)

/-- Read the three physical positions in their proposed orientation. -/
public def MeshTriangle.points : MeshTriangle contour → Fin 3 → Vector3 Rational
  | .compact first second third =>
    Fin.cases (start first) (Fin.cases (start second) (fun _ => start third))
  | .fan center side => Fin.cases center (Fin.cases (start side) (fun _ => finish side))

set_option genInjectivity false in
/-- The exact stage at which the compact proposal declined an original contour. -/
public inductive Refusal (contour : Contour bank boundary) where
  /-- The displayed cyclic word has fewer than three elementary sides. -/
  | short (sides : List (Triangle contour)) (missing : sides.length < 3)
  /-- Two consecutive elementary side endpoints fail to meet exactly. -/
  | openJoint (earlier later : Triangle contour)
      (different : earlier.last.corner.position ≠ later.first.corner.position)
  /-- One original elementary side start lies off the plane used by the proposal. -/
  | nonplanar (anchor normal : Vector3 Rational) (side : Triangle contour)
      (away : normal.dot (Vector3.displacement anchor side.first.corner.position) ≠ 0)
  /-- One original elementary side has an original vertex strictly on its exterior side. -/
  | exterior (normal : Vector3 Rational) (side exterior : Triangle contour)
      (negative : ¬ 0 ≤ normal.dot
        ((Vector3.displacement side.first.corner.position side.last.corner.position).cross
          (Vector3.displacement side.first.corner.position exterior.first.corner.position)))
  /-- The actual contour area normal has no positive squared length. -/
  | flat (normal : Vector3 Rational) (missing : ¬ 0 < normal.quadrance)
  /-- A complete cyclic ear scan found no positive ear leaving positive remaining area. -/
  | noEar (normal : Vector3 Rational) (area : Rational) (remaining : List (Triangle contour))
  /-- The last three vertices fail the positive oriented triangle test. -/
  | lastTurn (normal : Vector3 Rational) (first second third : Triangle contour)
      (missing : ¬ 0 < normal.dot (Vector3.cross
        (Vector3.displacement first.first.corner.position second.first.corner.position)
        (Vector3.displacement first.first.corner.position third.first.corner.position)))
  /-- The bounded ear removal run reached its end with the displayed remaining vertices. -/
  | capacity (remaining : List (Triangle contour))

set_option genInjectivity false in
/-- The compact proposal or the existing center fan of the same exact original contour. -/
public inductive Mesh (contour : Contour bank boundary) where
  /-- The proposal uses only the contour's original boundary vertices. -/
  | compact (triangles : List (MeshTriangle contour))
  /-- The retained reason and the original center fan built with one common center. -/
  | fallback (reason : Refusal contour) (triangles : List (MeshTriangle contour))

/-- Read the actual emitted triangles from either proposal branch. -/
public def Mesh.triangles : Mesh contour → List (MeshTriangle contour)
  | .compact triangles | .fallback _ triangles => triangles

/-- Check exact cyclic continuity of the original elementary sides. -/
private def openJoint (begin previous : Triangle contour) : List (Triangle contour) → Option (Refusal contour)
  | [] =>
    if different : finish previous ≠ start begin then some (.openJoint previous begin different) else none
  | current :: rest =>
    if different : finish previous ≠ start current then some (.openJoint previous current different)
    else openJoint begin current rest

/-- Exclude nonplanarity or an original elementary side which fails to support the convex contour. -/
private def checkPlane (anchor normal : Vector3 Rational) (sides : List (Triangle contour)) :
    Option (Refusal contour) :=
  match sides.findSome? fun vertex =>
      if away : normal.dot (Vector3.displacement anchor (start vertex)) ≠ 0 then
        some (.nonplanar anchor normal vertex away : Refusal contour)
      else none with
  | some stopped => some stopped
  | none => sides.findSome? fun side =>
    sides.findSome? fun vertex =>
      if supported : 0 ≤ turn normal (start side) (finish side) (start vertex) then none
      else some (.exterior normal side vertex supported)

/-- Check the first eligible positive ear in cyclic order, preserving the positive area of the remaining polygon. -/
private def findEar (normal : Vector3 Rational) (area : Rational) :
    Nat → List (Triangle contour) → Option (MeshTriangle contour × List (Triangle contour) × Rational)
  | fuel + 1, first :: middle :: last :: rest =>
    let value := turn normal (start first) (start middle) (start last)
    if 0 < value ∧ value < area then
      some (.compact first middle last, first :: last :: rest, area - value)
    else
      findEar normal area fuel (middle :: last :: (rest ++ [first]))
  | _, _ => none

/-- Remove a first eligible ear at each step using the actual boundary count as the initial bound. -/
private def clipEars (normal : Vector3 Rational) :
    Nat → Rational → List (Triangle contour) → Except (Refusal contour) (List (MeshTriangle contour))
  | _, _, [first, second, third] =>
    if positive : 0 < turn normal (start first) (start second) (start third) then
      .ok [.compact first second third]
    else .error (.lastTurn normal first second third positive)
  | fuel + 1, area, sides =>
    match findEar normal area sides.length sides with
    | none => .error (.noEar normal area sides)
    | some (triangle, rest, remainder) =>
      match clipEars normal fuel remainder rest with
      | .ok triangles => .ok (triangle :: triangles)
      | .error stopped => .error stopped
  | 0, _, sides => .error (.capacity sides)

/-- Prepare the original normal and exact convex checks before removing ears. -/
private def tryCompact (sides : List (Triangle contour)) : Except (Refusal contour) (List (MeshTriangle contour)) :=
  match sides with
  | [] => .error (.short [] (by change 0 < 3; decide +kernel))
  | [first] => .error (.short [first] (by change 1 < 3; decide +kernel))
  | [first, second] => .error (.short [first, second] (by change 2 < 3; decide +kernel))
  | first :: second :: third :: rest =>
    match openJoint first first (second :: third :: rest) with
    | some stopped => .error stopped
    | none =>
      let normal := sides.foldl (fun area side => area.add ((start side).cross (finish side))) ⟨0, 0, 0⟩
      let area := normal.quadrance
      if positive : 0 < area then
        match checkPlane (start first) normal sides with
        | some stopped => .error stopped
        | none => clipEars normal rest.length area sides
      else .error (.flat normal positive)

/-- Triangulate the exact refined boundary without adding a vertex when the convex proposal succeeds.

The cyclic ear order is deterministic, with positive ear area and positive
remaining area required at each removal. A refusal retains the reason
and reuses the same original elementary sides with one computed center.
-/
public def triangulate (contour : Contour bank boundary) : Mesh contour :=
  let sides := contour.fan
  match tryCompact sides with
  | .ok triangles => .compact triangles
  | .error stopped =>
    let center := contour.center
    .fallback stopped (sides.map fun side => .fan center side)

end Purelib.Geometry.Surfaces.Triangulation.AffineCut.BoundaryKnots.Contour
