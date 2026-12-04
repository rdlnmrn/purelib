module

import Purelib.Curves.Legendre.Paths.SafePath
import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Between
import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Homotopy.Request
import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Allocation.Comparison
import Purelib.Curves.Legendre.Paths
import Purelib.Data.Gaussian.Coordinates.Rotation
import Purelib.Data.Vector.Basic
meta import Purelib.Curves.Legendre.Paths.SafePath
meta import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Between
meta import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Homotopy.Request
meta import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Allocation.Comparison
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Data.Vector.Basic
meta import Purelib.LinearAlgebra.Gaussian.Norm

open Purelib.Data.Rat (AccuracyRequest)
/-! # Original safe-path vertices and internally selected shared charts -/

namespace TestPurelib.Curves.Legendre.Paths.SafePath

open Purelib.Curves.Legendre.Paths
open Purelib.Data.Gaussian.Coordinates

/-- Intrinsic whole-unit avoidance constructs the same original finite axis family without a supplied clearance. -/
example (size : Nat) (points : Fin (size + 1) → Gaussian)
    (axes : (index : Fin size) → AxisSegment (points index.castSucc) (points index.succ))
    (avoidsZero : ∀ index : Fin size, (axes index).Avoids 0) (avoidsOne : ∀ index : Fin size, (axes index).Avoids 1) :
    (SafePath.ofAxisSegments size points axes avoidsZero avoidsOne).FollowsAxes size points axes :=
  SafePath.ofAxisSegments_followsAxes size points axes avoidsZero avoidsOne

/-- The safety fold preserves every input axis ordinal and all original vertex readings. -/
example {size : Nat} {points : Fin (size + 1) → Gaussian}
    {axes : (index : Fin size) → AxisSegment (points index.castSucc) (points index.succ)}
    {original : SafePath (points 0) (points ⟨size, Nat.lt_succ_self size⟩)}
    (follows : original.FollowsAxes size points axes) (index : Fin (size + 1)) :
    original.vertices (Fin.cast (congrArg (fun count : Nat => count + 1) follows.stepCount).symm index) =
      points index :=
  follows.vertices index

/-- The raw geometric family retains every original unit point in its same actual safety fold. -/
example {size : Nat} {points : Fin (size + 1) → Gaussian}
    {axes : (index : Fin size) → AxisSegment (points index.castSucc) (points index.succ)}
    {original : SafePath (points 0) (points ⟨size, Nat.lt_succ_self size⟩)}
    (follows : original.FollowsAxes size points axes) (index : Fin size) (parameter : Coordinate)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) : original.Visits ((axes index).pointAt parameter) :=
  follows.visits index parameter inside

/-- The shared chart separates every original vertex from intrinsic start regularity and actual segment safety. -/
example {start finish : Gaussian} (path : SafePath start finish) (nonzero : start ≠ 0) (notOne : start ≠ 1)
    (index : Fin (path.stepCount + 1)) :
    (Rotation.rotate path.projectionSlope (path.vertices index)).re ≠ 0 ∧
      (Rotation.rotate path.projectionSlope (path.vertices index)).re ≠ 1 :=
  path.projectionSlope_separates nonzero notOne index

/-- The vertex family retains both actual original endpoint indices, including an empty path. -/
example {start finish : Gaussian} (path : SafePath start finish) :
    path.vertices 0 = start ∧ path.vertices ⟨path.stepCount, Nat.lt_succ_self path.stepCount⟩ = finish :=
  ⟨path.vertices_source, path.vertices_target⟩

/-- The original empty owner itself permits a singular point; its constructor is not a regularity certificate. -/
example : (SafePath.nil 0).vertices 0 = (0 : Gaussian) := rfl

/-- An original point on any retained head remains an actual point of the same complete safe path. -/
example {start middle finish : Gaussian} (segment : AxisSegment start middle) (safe : AxisSegment.Safe segment)
    (tail : SafePath middle finish) (parameter : Coordinate) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    (SafePath.cons segment safe tail).Visits (segment.pointAt parameter) :=
  SafePath.Visits.cons_head segment safe parameter inside rfl

section EndpointRectangle

open Purelib.Curves.Legendre.Paths.SafePath
open Connection.Rectangle

/-- Read the actual middle vertex of a checked endpoint rectangle's ordinary boundary. -/
private def middleVertex {source target : Gaussian} (rectangle : Between source target) (order : Bool) :
    Option Gaussian :=
  let path := rectangle.boundary order
  if inRange : 1 < path.stepCount + 1 then some (path.vertices ⟨1, inRange⟩) else none

/-- Check both retained boundary orders on the other diagonal in both original directions. -/
private def signedEndpointRectangle : Bool :=
  let source := gaussian 4 1
  let target := gaussian 3 2
  match Between.check source target, Between.check target source with
  | .cleared forward, .cleared backward =>
      decide (middleVertex forward true = some (gaussian 3 1) ∧
        middleVertex forward false = some (gaussian 4 2) ∧
        middleVertex backward true = some (gaussian 4 2) ∧
        middleVertex backward false = some (gaussian 3 1))
  | _, _ => false

/-- info: true -/
#guard_msgs in
#eval signedEndpointRectangle

/-- A tied coordinate retains the stationary axis at its original place in each order. -/
private def tiedEndpointRectangle : Bool :=
  let source := gaussian 3 1
  let target := gaussian 4 1
  match Between.check source target with
  | .cleared rectangle => decide (middleVertex rectangle true = some target ∧
      middleVertex rectangle false = some source)
  | .containsPole .. => false

/-- info: true -/
#guard_msgs in
#eval tiedEndpointRectangle

/-- The original endpoint hull reports containment of one pole and retains the other exclusion. -/
private def obstructedEndpointRectangle : Bool :=
  let crossesZero := Between.check (gaussian (-1) (-1)) (gaussian (1 / 2) 1)
  let crossesOne := Between.check (gaussian (1 / 2) (-1)) (gaussian 2 1)
  match crossesZero, crossesOne with
  | .containsPole _ _ (.inconclusive _) (.apart _) _,
    .containsPole _ _ (.apart _) (.inconclusive _) _ => true
  | _, _ => false

/-- info: true -/
#guard_msgs in
#eval obstructedEndpointRectangle

end EndpointRectangle

section Connection

open Purelib.Curves.Legendre.Paths.SafePath
open Connection.Rectangle
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Rat.Fraction
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft upperRight)
open Purelib.LinearAlgebra.Gaussian

/-- A short rational rectangle with positive clearance from both Legendre critical values. -/
private def comparisonBox : Box :=
  ⟨10, 101 / 10, 0, 1 / 10, by decide +kernel, by decide +kernel⟩

/-- The original whole-box clearance from the zero pole. -/
private def zeroClearance : Box.OutsideSide.Prepared comparisonBox 0 :=
  Box.OutsideSide.prepare (.left (by decide +kernel))

/-- The original whole-box clearance from the one pole. -/
private def oneClearance : Box.OutsideSide.Prepared comparisonBox 1 :=
  Box.OutsideSide.prepare (.left (by decide +kernel))

/-- The sides of the original rectangle inherit its two whole-box clearances. -/
private def sideSafety : BoundarySafety comparisonBox := boundaryAxisSafe zeroClearance oneClearance

/-- Both ordinary boundary orders have the same actual endpoints and no extra context. -/
private def boundary (order : Bool) : SafePath (lowerLeft comparisonBox) (upperRight comparisonBox) :=
  (SafePath.nil _).append
    ((boundaryPath comparisonBox order (sideSafety order false) (sideSafety order true)).append (.nil _))

/-- The finite sequence contains the two ordinary orders of the original same rectangle. -/
private def comparison : RectangularHomotopy 1 (boundary true) (boundary false) :=
  ⟨Fin.cases (boundary true) (fun _ => boundary false), rfl, rfl, fun index => by
    have unique : index = 0 := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ index.isLt) (Nat.zero_le _))
    cases unique
    exact ⟨comparisonBox, zeroClearance, oneClearance, sideSafety, .nil _, .nil _, true, rfl, rfl⟩⟩

/-- A nonzero exact vector exercises the original Euler actions on both geometries. -/
private def initial : Vec Gaussian 2 :=
  vectorOfFn (fun index => if index = 0 then ⟨1 / Cast.fromInt 10000000, 0⟩ else 0)

/-- The bounded request shared by the rectangle and midpoint runs. -/
private def accuracy : AccuracyRequest := ⟨1 / 100, by decide +kernel⟩

/-- Execute the original ordinary boundary orders at two distinct refinements. -/
private def independentComparison : Bool :=
  let selected := comparison.selectIndependentRefinement initial accuracy
  let first := selected.val
  let last := first + 1
  if last ≤ 5 then
    let horizontal := ((boundary true).prepareConnection first selected.property.1 initial).value
    let vertical := ((boundary false).prepareConnection last (Nat.succ_pos _) initial).value
    decide (Norm.vector (zipWith (· - ·) horizontal vertical) < accuracy.tolerance)
  else
    false

/-- info: true -/
#guard_msgs in
#eval independentComparison

/-- Execute the original lower side and its midpoint path at two distinct refinements. -/
private def midpointComparison : Bool :=
  let original := SafePath.cons (boundaryAxis comparisonBox true false) (sideSafety true false) (.nil _)
  let selected := original.selectMidpointRefinement initial accuracy
  let first := selected.val
  let last := first + 1
  if last ≤ 2 then
    let whole := (original.prepareConnection first selected.property.1 initial).value
    let midpoint := (original.subdivideMidpoints.prepareConnection last (Nat.succ_pos _) initial).value
    decide (Norm.vector (zipWith (· - ·) whole midpoint) < accuracy.tolerance)
  else
    false

/-- info: true -/
#guard_msgs in
#eval midpointComparison

end Connection

end TestPurelib.Curves.Legendre.Paths.SafePath
