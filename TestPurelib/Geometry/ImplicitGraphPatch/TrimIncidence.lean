module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Word
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Word

namespace TestPurelib.Geometry.ImplicitGraphPatch.TrimIncidence

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Polynomial.Multivariate (Sparse)

/-- The graph uses the original positive height of the curved parabola `z² = x`. -/
private def equation : Sparse Rational 3 :=
  let z : Sparse Rational 3 := Sparse.atom 2
  (z.mul z).sub (Sparse.atom 0)

/-- At the common y-face the original transverse location is an irrational root of `x² = 1/2`. -/
private def trim : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  ((x.mul x).add ((Sparse.constant (1 / 64)).mul (Sparse.atom 1))).sub (Sparse.constant (1 / 2))

/-- Only the original remaining coordinate interval changes between the two charts. -/
private def wholeBox (clock : Bounds) : Box :=
  let x : Bounds := ⟨1 / 2, 3 / 4, by decide +kernel⟩
  let z : Bounds := ⟨1 / 2, 3 / 2, by decide +kernel⟩
  ⟨fun axis => if axis = 0 then x else if axis = 1 then clock else z⟩

/-- The two original height bands keep their literal graph roots at both trim faces. -/
private def heightBands (upper : Bool) : Bounds :=
  if upper then ⟨27 / 32, 7 / 8, by decide +kernel⟩ else ⟨11 / 16, 3 / 4, by decide +kernel⟩

/-- Inspect the actual chart and trim before keeping an independently refined selected endpoint. -/
private def chart (surface : Sparse Rational 3) (clock : Bounds) (upper : Bool) (depth : Nat) :
    Option (Patch.Trim.ChartArc surface trim) := do
  let box := wholeBox clock
  let .certified patch _ := Patch.inspect surface box 2 | none
  have within (side : Bool) : (heightBands side).Refines (box.axis 2) := by
    change (heightBands side).Refines ⟨1 / 2, 3 / 2, by decide +kernel⟩
    cases side <;> decide +kernel
  let tests := Patch.TrimCell.Tests.ofHeights patch trim 0 (by decide +kernel) heightBands within
  let .crossed crossing := tests.check | none
  let .ready arc := crossing.inspectArc 4 | none
  let original := arc.ports upper
  have _orientation := crossing.clockTangent_signed original.2.first.point_inside
  let .finished span _ saved := original.2.refine 4 depth | none
  return Patch.Trim.ChartArc.ofCrossing (arc.setPort upper ⟨span, saved⟩)

/-- The checked same-face incidence works in each original surface polarity. -/
private def joinedFace (reverse : Bool) : Bool := Id.run do
  let surface := if reverse then (Sparse.constant (-1)).mul equation else equation
  let some left := chart surface ⟨-1, 0, by decide +kernel⟩ true 3 | return false
  let some right := chart surface ⟨0, 1, by decide +kernel⟩ false 4 | return false
  let bank : Fin 2 → Patch.Trim.ChartArc surface trim := Fin.cases left (fun _ => right)
  let direction : Fin 2 → Fin 2 := fun slot => if reverse then Fin.cases 1 (fun _ => 0) slot else slot
  let attempts := Patch.Trim.ChartArc.inspectFaces bank
  let .paired mate holds _ _ := Patch.Trim.ChartArc.checkMate attempts (direction 0) | return false
  let fromMate := Patch.Trim.ChartArc.readJoin attempts (direction 0) mate holds
  let .ready _ _ joined _ := Patch.Trim.ChartArc.checkWordFromFaces bank direction attempts | return false
  let common := joined.get 0
  let before := (bank (direction 0)).exit
  let after := (bank (direction 1)).entry
  have _gap := common.trim_gap_le before.bracket.first after.bracket.first
  have _normal := common.normal_gap_le before.bracket.last after.bracket.last
  let opposite : Fin 2 → Fin 2 := fun slot => direction (Fin.cases 1 (fun _ => 0) slot)
  let .unresolved wrong _ _ := Patch.Trim.ChartArc.checkWordFromFaces bank opposite attempts | return false
  let .differentKey _ := wrong.get (0 : Fin 1) | return false
  let duplicate : Fin 3 → Patch.Trim.ChartArc surface trim :=
    Fin.cases (bank (direction 0)) (fun _ => bank (direction 1))
  let .ambiguous .. := Patch.Trim.ChartArc.checkMate (Patch.Trim.ChartArc.inspectFaces duplicate) 0 |
    return false
  return decide (mate = direction 1 ∧ before.span.lower ≠ after.span.lower ∧
    common.span.lower = 45 / 64 ∧ common.span.upper = 23 / 32 ∧
    fromMate.span.lower = common.span.lower ∧ fromMate.span.upper = common.span.upper)

#guard joinedFace false
#guard joinedFace true

/-- The two adjacent original walls keep their physical keys when the surface orientation reverses. -/
private def orientedCorner (reverse : Bool) : Bool := Id.run do
  let surface := if reverse then (Sparse.constant (-1)).mul equation else equation
  let cutter : Sparse Rational 3 :=
    ((Sparse.atom 2).add (Sparse.atom 1)).sub (Sparse.constant (3 / 4))
  let box := wholeBox ⟨0, 1 / 4, by decide +kernel⟩
  let .certified patch _ := Patch.inspect surface box 2 | return false
  let .observed _ _ observed := (Patch.Trim.Boundary.inspect patch cutter 12).2 | return false
  let .crossed corner := observed.inspectAdjacent | return false
  let .finished _ _ last := corner.last.bracket.refine 12 4 | return false
  let .oriented directed := corner.inspectDirection corner.first.bracket last | return false
  let arc := Patch.Trim.ChartArc.ofAdjacent directed
  let lowerWall : Fin 3 × Rational := (1, 0)
  let leftWall : Fin 3 × Rational := (0, 1 / 2)
  return decide (arc.entry.enters = true ∧ arc.exit.enters = false ∧
    arc.entry.key = (if reverse then leftWall else lowerWall) ∧
    arc.exit.key = (if reverse then lowerWall else leftWall))

#guard orientedCorner false
#guard orientedCorner true

end TestPurelib.Geometry.ImplicitGraphPatch.TrimIncidence
