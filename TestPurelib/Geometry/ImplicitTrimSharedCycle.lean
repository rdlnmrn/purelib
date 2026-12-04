module

import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenSharedAngular

import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenSharedConnectors
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedSeams
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.DiscoverSharedWalls
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Loop
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorPort
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform

namespace TestPurelib.Geometry.ImplicitTrimSharedCycle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)

/-- The original surface is the polynomial saddle graph. -/
private def fixtureHeight : Sparse Rational 2 := (Sparse.atom 0).mul (Sparse.atom 1)

/-- The original ambient trim cuts the graph in the same nonlinear ellipse as the two-turn fixture. -/
private def sweepAmbient : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 1
  let y : Sparse Rational 3 := Sparse.atom 2
  let curved := (Sparse.constant (1 / 8)).mul (x.add (x.mul x))
  ((y.mul y).add (y.add curved)).sub (Sparse.constant (7 / 8))

/-- The containing rectangle leaves room around the entire original ellipse. -/
private def ellipseBox : Box := ⟨-4, 4, -2, 2, by decide +kernel, by decide +kernel⟩

/-- The exact center fiber has opposite original polynomial signs at its endpoints. -/
private def crosses (model : Sparse Rational 2) (box : Box) (axis : Axis) (clock : Rational) : Bool :=
  let before := clipValue model (fiberPoint axis clock (axisSpan axis box).lower)
  let after := clipValue model (fiberPoint axis clock (axisSpan axis box).upper)
  decide ((before < 0 ∧ 0 < after) ∨ (after < 0 ∧ 0 < before))

/-- Split across the observed center fiber when exactly one pivot brackets the original level. -/
private def preferVertical (model : Sparse Rational 2) (box : Box) : Bool :=
  let leftRight := crosses model box .x (Mesh.yMidpoint box)
  let bottomTop := crosses model box .y (Mesh.xMidpoint box)
  if leftRight != bottomTop then bottomTop
  else decide (box.yUpper - box.yLower < box.xUpper - box.xLower)

/-- Refine mixed leaves whose original local arc or port placement is unresolved. -/
private def splitUnadmitted (model : Sparse Rational 2) (depth : Nat) (box : Box) : Nat → Mesh box
  | 0 => Mesh.uniform box 0
  | fuel + 1 =>
    let leaf := Mesh.uniform box 0
    let clip := (leaf.observe (fun _ => 0)).clip model
    let needsWork := clip.unresolvedCells.any fun cell =>
      match cell.inspectPiece depth with
      | .admitted piece => !decide (ContactWord.Placed ⟨cell, piece⟩)
      | _ => true
    if !needsWork then leaf
    else if preferVertical model box then
      let x := Mesh.xMidpoint box
      let inside := Mesh.xMidpoint_inside box
      .vertical x inside (splitUnadmitted model depth _ fuel) (splitUnadmitted model depth _ fuel)
    else
      let y := Mesh.yMidpoint box
      let inside := Mesh.yMidpoint_inside box
      .horizontal y inside (splitUnadmitted model depth _ fuel) (splitUnadmitted model depth _ fuel)

/-- Retain the original rectangular row cuts in their displayed order. -/
private def orderedRows (model : Sparse Rational 2) (depth fuel : Nat) (box : Box) : List Rational → Option (Mesh box)
  | [] => some (splitUnadmitted model depth box fuel)
  | cut :: rest =>
    if inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper then do
      let upper ← orderedRows model depth fuel (box.horizontalUpper cut inside) rest
      some (.horizontal cut inside (splitUnadmitted model depth (box.horizontalLower cut inside) fuel) upper)
    else none

/-- Keep the two original central contact leaves while refining surrounding columns. -/
private def refineColumns (model : Sparse Rational 2) (depth fuel : Nat) (box : Box) : Nat → Option (Mesh box)
  | 0 =>
    let locked := decide (box.xLower = 1 / 2 ∧ box.xUpper = 1)
    let rows := if box.xLower = 0 ∧ box.xUpper = 1 / 2 then
      [-3 / 2, -1, -5 / 8, -3 / 8, 0, 1 / 2, 5 / 8, 1]
      else [-3 / 2, -1, -5 / 8, -3 / 8, 0, 1 / 2, 1]
    orderedRows model depth (if locked then 0 else fuel) box rows
  | count + 1 => do
    let x := Mesh.xMidpoint box
    let inside := Mesh.xMidpoint_inside box
    let left ← refineColumns model depth fuel (box.verticalLeft x inside) count
    let right ← refineColumns model depth fuel (box.verticalRight x inside) count
    some (.vertical x inside left right)

/-- Follow unique reciprocal candidates from the same retained endpoint bank. -/
private def contourOrder {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
    {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
    {clip : ClipObservation original model} (bank : PieceBank clip depth)
    (table : List bank.Endpoints) (seed current : bank.Endpoints) (walked : List (Fin bank.rows.length)) :
    Nat → Option (List (Fin bank.rows.length))
  | 0 => none
  | remaining + 1 => do
    let [arrival] := bank.sharedEntries table current | none
    let [reciprocal] := bank.sharedExits table arrival | none
    if reciprocal.index.val != current.index.val then none
    else if arrival.index.val == seed.index.val then some (current.index :: walked).reverse
    else contourOrder bank table seed arrival (current.index :: walked) remaining

/-- Check the two actual original retained central rectangles in the enclosing contact word. -/
private def centralLeaf (box : Box) (upper : Bool) : Bool :=
  decide (box.xLower = 1 / 2 ∧ box.xUpper = 1 ∧
    box.yLower = (if upper then 1 / 2 else 0) ∧ box.yUpper = (if upper then 1 else 1 / 2))

/-- The original ellipse closes across all 74 admitted arcs in both original trim orientations. -/
private def checkedEllipse (outside : Bool) : Bool := Id.run do
  let ambient := if outside then sweepAmbient.neg else sweepAmbient
  let model := ambientTrimPolynomial fixtureHeight 0 ambient
  let .some mesh := refineColumns model 6 11 ellipseBox 4 | return false
  let grid := Quadrature.build 0
  let clip := observeAmbientTrim fixtureHeight 0 ambient (mesh.observe (graphGaussianPeriodSource fixtureHeight grid))
  let bank := clip.pieceBank 6
  let table := bank.endpoints
  let some seed := table.find? (fun endpoint => centralLeaf endpoint.piece.1.sample.box false) | return false
  let some order := contourOrder bank table seed seed [] table.length | return false
  let .checked cycle := bank.checkSharedOrder order | return false
  let indexed := List.ofFn (fun position : Fin order.length => position)
  let central := indexed.any fun position =>
    let first := cycle.arc position
    let last := cycle.arc (cyclicSucc cycle.nonempty position)
    centralLeaf first.1.sample.box outside && centralLeaf last.1.sample.box (!outside)
  let period := Quadrature.build 0
  let joint := indexed.any fun position =>
    let first := cycle.arc position
    let last := cycle.arc (cyclicSucc cycle.nonempty position)
    let exit := first.2.port true
    let entry := last.2.port false
    let parameter := cycle.parameter position 2
    have _same := cycle.seam_point_eq position 2
    let seam := cycle.seam position
    let within := cycle.parameter_in_brackets position 2
    have _paid := periodPortConnectors_abs_le exit entry fixtureHeight period period
      seam.aligned.1 seam.aligned.2.1 parameter within.1 within.2
    decide (exit.clock = 1 / 2 ∧ exit.bracket.interval ≠ entry.bracket.interval ∧
      (cycle.seam position).bracket.interval.lower = 263 / 512 ∧
      exit.point parameter = entry.point parameter)
  let originalArcs := cycle.word
  let readable := originalArcs.all fun arc => (readContactArc fixtureHeight period arc.2 0 2).result.isSome
  let originalWalk := (bank.discover seed.index).2
  let .unmatched .. := originalWalk | return false
  let refused := match bank.checkSharedOrder [seed.index] with
    | .unresolved .. => true
    | _ => false
  let filling := ContactLoop.prepareSharedFilling cycle 0 2
  let .interiorExposed green _ _ := filling.requestGreen period 0 8 (by decide +kernel) | return false
  let .paid _ _ _ greenPaid := ContactLoop.checkSharedGreen cycle green 0 8 (1 / 4) | return false
  let .connectorUnresolved .. := ContactLoop.checkSharedGreen cycle green 0 8 0 | return false
  let .ready region := cycle.preparePolygon 0 outside | return false
  let winding := region.checkWinding
  let .valid accepted := winding.result | return false
  have _signed := winding.exteriorWinding accepted
  have _polygonSeam (position : Fin order.length) := cycle.exit_eq_next_entry position 0
  let .paid words same _ _ _ angularPaid :=
    ContactLoop.checkSharedAngularOfGeometry green winding accepted period 3 1 |
    return false
  let .retagUnresolved .. := ContactLoop.checkSharedAngularOfGeometry green winding accepted period 2 1 |
    return false
  let .periodUnresolved .. := ContactLoop.checkSharedAngularOfGeometry green winding accepted period 3 (1 / 4) |
    return false
  have _paidTotal := ContactLoop.sharedEulerReading_sub_euler_le (region := region) green 8 (1 / 4) 3 1
    greenPaid angularPaid
  have _originalTangent := ContactLoop.sharedOriginalTangent_exterior green winding accepted words same
  have _sharedHalfPlane (position : Fin order.length) := cycle.cornerHalfPlane position 0
  let directedTurn := decide (ContactLoop.sharedFrameWinding words = (if outside then -1 else 1))
  let euler := decide (region.triangles.mesh.triangulation.eulerCharacteristic = (if outside then 0 else 1))
  return decide (bank.rows.length = 74 ∧ table.length = 74 ∧ originalArcs.length = 74) &&
    central && joint && readable && refused && euler && directedTurn

/-- Check the original shared ellipse, its complement, and both signed Green and polygon readings. -/
public def run : IO Unit := do
  unless checkedEllipse false do
    throw (IO.userError "The shared ellipse lost an original arc, Green payment, or interior polygon check.")
  unless checkedEllipse true do
    throw (IO.userError "The shared ellipse complement lost an original arc, Green payment, or exterior polygon check.")

end TestPurelib.Geometry.ImplicitTrimSharedCycle
