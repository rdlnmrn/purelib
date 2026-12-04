module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedSeams
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonCorner
public import Purelib.Geometry.Rational.Polygon.Vertical.Winding.Source
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Sign.Pair.Cut
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
import Purelib.Topology.BranchedCover.Double.Attachment
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.Ring

/-! # The optional original rectangular exterior of a shared trim -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Polynomial.Dense.Gaussian.Path.Segment (coordinate_real coordinate_imaginary)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)
open Purelib.Topology.Chain.PathBoundary

variable (root : Box)

/-- Every original position of the four directed sides is covered exactly. -/
private theorem allFour {predicate : Fin 4 → Prop} (first : predicate 0) (second : predicate 1)
    (third : predicate 2) (last : predicate 3) (index : Fin 4) : predicate index := by
  refine Fin.cases first (fun one => ?_) index
  refine Fin.cases second (fun two => ?_) one
  refine Fin.cases third (fun three => ?_) two
  exact Fin.cases last (fun empty => Fin.elim0 empty) three

/-- Follow the positive Cartesian rectangle from its lower horizontal edge. -/
private def axisRay (index : Fin 4) : Pair Rational 1 :=
  match index.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- The original four-entry circuit has at least one directed edge. -/
private theorem fourPositive : 0 < (4 : Nat) := by decide +kernel

/-- The rectangular exterior pairs each side with the next in its own component. -/
private def nextSide : Fin 4 → Fin 4 := cyclicSucc fourPositive

/-- Every cardinal direction of the exact reference circuit is nonzero. -/
private theorem axisRay_nonzero (index : Fin 4) : axisRay index ≠ 0 := by
  apply allFour (predicate := fun slot => axisRay slot ≠ 0) <;> decide +kernel

/-- The genuine consecutive cardinal sides of this positive circuit do not reverse. -/
private theorem axisRay_nonopposite (index : Fin 4) :
    (Direction.ofPair (axisRay index) (axisRay_nonzero index)).opposite ≠
      Direction.ofPair (axisRay (nextSide index)) (axisRay_nonzero (nextSide index)) := by
  apply allFour (predicate := fun slot => (Direction.ofPair (axisRay slot) (axisRay_nonzero slot)).opposite ≠
    Direction.ofPair (axisRay (nextSide slot)) (axisRay_nonzero (nextSide slot))) <;> decide +kernel

/-- The actual unit side pairs each have a whole exact affine scan. -/
private def axisScan (index : Fin 4) :
    Comparison (Comparison.raySegment (axisRay index) (axisRay (nextSide index))) 1 :=
  Comparison.ofNonoppositeRays ContactLoop.unitPositive _ _ (axisRay_nonzero index) (axisRay_nonzero (nextSide index))
    (axisRay_nonopposite index)

/-- The two actual affine polynomial coordinates retain their original endpoint interpolation. -/
private theorem rayCoordinates (first last : Pair Rational 1) (time : Rational) :
    let edge := Comparison.raySegment first last
    edge.realPart.eval time = first.re + time * (last.re - first.re) ∧
      edge.imagPart.eval time = first.im + time * (last.im - first.im) := by
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  exact ⟨coordinate_real start finish time, coordinate_imaginary start finish time⟩

/-- Each unit ray segment remains in its own original closed coordinate quadrant. -/
private theorem axisScan_quadrant (index : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let edge := Comparison.raySegment (axisRay index) (axisRay (nextSide index))
    Quadrant.Contains index ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ := by
  have nonnegative := Arithmetic.sub_nonneg_direct upper
  apply allFour (predicate := fun slot =>
    let edge := Comparison.raySegment (axisRay slot) (axisRay (nextSide slot))
    Quadrant.Contains slot ⟨edge.realPart.eval time, edge.imagPart.eval time⟩)
  all_goals
    dsimp only
    rw [(rayCoordinates _ _ time).1, (rayCoordinates _ _ time).2]
  · change 0 ≤ 1 + time * (0 - 1) ∧ 0 ≤ 0 + time * (1 - 0)
    exact ⟨nonnegative.trans_eq (by ring1), lower.trans_eq (by ring1)⟩
  · change 0 ≤ 1 + time * (0 - 1) ∧ 0 ≤ -(0 + time * (-1 - 0))
    exact ⟨nonnegative.trans_eq (by ring1), lower.trans_eq (by ring1)⟩
  · change 0 ≤ -(-1 + time * (0 - -1)) ∧ 0 ≤ -(0 + time * (-1 - 0))
    exact ⟨nonnegative.trans_eq (by ring1), lower.trans_eq (by ring1)⟩
  · change 0 ≤ -(-1 + time * (0 - -1)) ∧ 0 ≤ 0 + time * (1 - 0)
    exact ⟨nonnegative.trans_eq (by ring1), lower.trans_eq (by ring1)⟩

/-- A whole unit affine scan in a closed quadrant reads the cut from its actual endpoint signs. -/
private theorem unitQuadrantCrossings (index : Quadrant) (first last : Pair Rational 1)
    (scan : Comparison (Comparison.raySegment first last) 1)
    (placed : ∀ time, 0 ≤ time → time ≤ 1 →
      let edge := Comparison.raySegment first last
      Quadrant.Contains index ⟨edge.realPart.eval time, edge.imagPart.eval time⟩) :
    scan.traversal.crossings = if index.val = 3 then
      Cut.lowerIndicator (Sign.ofCoordinate first.im) - Cut.lowerIndicator (Sign.ofCoordinate last.im)
      else 0 := by
  let edge := Comparison.raySegment first last
  have clock := Comparison.raySegment_unit first last
  have initial : scan.interval.lower = 0 := scan.start_eq.trans clock.1
  have terminal : scan.interval.upper = 1 := scan.stop_eq.trans clock.2
  have located (time : Rational) (inside : scan.interval.Contains time) :
      Quadrant.Contains index ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ := by
    have lower : scan.interval.lower ≤ time := inside.1
    have upper : time ≤ scan.interval.upper := inside.2
    rw [initial] at lower
    rw [terminal] at upper
    exact placed time lower upper
  have retained := scan.quadrant_crossings index located
  rw [clock.1, clock.2] at retained
  have start : edge.imagPart.eval 0 = first.im := (rayCoordinates first last 0).2.trans (by ring1)
  have finish : edge.imagPart.eval 1 = last.im := (rayCoordinates first last 1).2.trans (by ring1)
  rw [start, finish] at retained
  exact retained

/-- Only the final southeast quadrant reaches the included positive-real cut from below. -/
private theorem axisScan_crossings (index : Fin 4) :
    (axisScan index).traversal.crossings = if index.val = 3 then 1 else 0 := by
  have retained := unitQuadrantCrossings index (axisRay index) (axisRay (nextSide index)) (axisScan index)
    (axisScan_quadrant index)
  refine retained.trans ?_
  apply allFour (predicate := fun slot =>
    (if slot.val = 3 then
      Cut.lowerIndicator (Sign.ofCoordinate (axisRay slot).im) -
        Cut.lowerIndicator (Sign.ofCoordinate (axisRay (nextSide slot)).im)
      else 0) = (if slot.val = 3 then 1 else 0)) <;> decide +kernel

/-- The four genuine closed unit ray scans add to one full positive lifted turn. -/
private theorem axisScan_total :
    Lifted.sum ContactLoop.unitPositive (fun index => (axisScan index).traversal.turn)
      (List.ofFn fun index : Fin 4 => index) = Lifted.integerTurns ContactLoop.unitPositive 1 := by
  let pieces := List.ofFn fun index : Fin 4 => index
  let first := fun index => (axisScan index).traversal.initial.direction
  let last := fun index => (axisScan index).traversal.terminal.direction
  have joins (index : Fin 4) : last index = first (nextSide index) := by
    let next := nextSide index
    have ended := Comparison.raySegment_directions (axisRay index) (axisRay next) (axisRay_nonzero index)
      (axisRay_nonzero next) (axisScan index)
    have began := Comparison.raySegment_directions (axisRay next) (axisRay (nextSide next))
      (axisRay_nonzero next) (axisRay_nonzero (nextSide next)) (axisScan next)
    exact ended.2.trans began.1.symm
  have opened := pathEndpoints_ofFn first last (fun index : Fin 4 => index) (fun index : Fin 3 =>
    (joins index.castSucc).trans (congrArg first (cyclicSucc_castSucc fourPositive index)))
  have closed := opened.castFinish ((joins (Fin.last 3)).trans (congrArg first (cyclicSucc_last fourPositive)))
  have original := Comparison.sum_initial_compose_turn axisScan ContactLoop.unitPositive pieces closed
  have equal := Lifted.compose_left_cancel _ _ _ original
  have table : (pieces.map fun index => (axisScan index).traversal.crossings) =
      List.ofFn (fun index : Fin 4 => if index.val = 3 then (1 : Int) else 0) :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin 4 => index)
      (transform := fun index => (axisScan index).traversal.crossings)).trans
      (OfFn.Basic.ofFn_congr axisScan_crossings)
  rw [table] at equal
  exact equal

/-- Give the actual positive width or height of the corresponding directed side. -/
private def sideWidth (index : Fin 4) : Rational :=
  if index.val % 2 = 0 then root.xUpper - root.xLower else root.yUpper - root.yLower

/-- Every exact physical side width is positive on the actual root rectangle. -/
private theorem sideWidth_pos (proper : root.Proper) (index : Fin 4) : 0 < sideWidth root index := by
  unfold sideWidth
  by_cases horizontal : index.val % 2 = 0
  · rw [ite_eq_left horizontal]
    exact Arithmetic.sub_pos_direct proper.1
  · rw [ite_eq_right horizontal]
    exact Arithmetic.sub_pos_direct proper.2

/-- Retain each original rectangle side's directed physical velocity. -/
private def rectangleVelocity (index : Fin 4) : Pair Rational 1 :=
  Pair.scale (sideWidth root index) (axisRay index)

/-- The actual source edges retain the four directed cardinal velocities with their physical widths. -/
private theorem rectangleVelocities :
    ∀ component : Nat, (edges [exteriorRectangle root] component).map Edge.velocity =
      List.ofFn (rectangleVelocity root) := by
  intro component
  let read := fun (pair : Point Rational × Point Rational) =>
    (⟨pair.2.x - pair.1.x, pair.2.y - pair.1.y⟩ : Pair Rational 1)
  have original := congrArg (List.map read) (edges_single_endpoints (exteriorRectangle root) component)
  rw [Map.map_map] at original
  refine original.trans ?_
  let width := root.xUpper - root.xLower
  let height := root.yUpper - root.yLower
  change ([⟨width, root.yLower - root.yLower⟩, ⟨root.xUpper - root.xUpper, height⟩,
    ⟨root.xLower - root.xUpper, root.yUpper - root.yUpper⟩, ⟨root.xLower - root.xLower, root.yLower - root.yUpper⟩] :
      List (Pair Rational 1)) =
    [⟨width * 1, width * 0⟩, ⟨height * 0, height * 1⟩, ⟨width * -1, width * 0⟩, ⟨height * 0, height * -1⟩]
  have east : (⟨width, root.yLower - root.yLower⟩ : Pair Rational 1) = ⟨width * 1, width * 0⟩ :=
    Pair.ext (by ring1) (by ring1)
  have north : (⟨root.xUpper - root.xUpper, height⟩ : Pair Rational 1) = ⟨height * 0, height * 1⟩ :=
    Pair.ext (by ring1) (by ring1)
  have west : (⟨root.xLower - root.xUpper, root.yUpper - root.yUpper⟩ : Pair Rational 1) =
      ⟨width * -1, width * 0⟩ :=
    Pair.ext (by dsimp [width]; ring1) (by ring1)
  have south : (⟨root.xLower - root.xLower, root.yLower - root.yUpper⟩ : Pair Rational 1) =
      ⟨height * 0, height * -1⟩ :=
    Pair.ext (by ring1) (by dsimp [height]; ring1)
  rw [east, north, west, south]

/-- The original root corners use the actual independently scaled consecutive sides. -/
private theorem rectangleCornerVelocities (component : Nat) :
    (Edge.transitions (edges [exteriorRectangle root] component)).map (fun pair => (pair.1.velocity, pair.2.velocity)) =
      List.ofFn (fun index : Fin 4 => (rectangleVelocity root index, rectangleVelocity root (nextSide index))) := by
  rw [Edge.transitions_map, rectangleVelocities]
  rfl

/-- Every corner of a proper positive root rectangle has its exact original physical ray scan. -/
public theorem exteriorRectangle_reference (proper : root.Proper) (component : Nat) (pair : Edge × Edge)
    (member : pair ∈ Edge.transitions (edges [exteriorRectangle root] component)) :
    ∃ (first : pair.1.velocity ≠ 0) (last : pair.2.velocity ≠ 0),
      (Direction.ofPair pair.1.velocity first).opposite ≠ Direction.ofPair pair.2.velocity last ∧
        ∃ scan : Comparison (Comparison.raySegment pair.1.velocity pair.2.velocity) 1,
          scan.traversal.turn = ContactLoop.affineCornerTurn (pair.1.velocity, pair.2.velocity) := by
  let label := fun (corner : Edge × Edge) => (corner.1.velocity, corner.2.velocity)
  have retained : label pair ∈ (Edge.transitions (edges [exteriorRectangle root] component)).map label :=
    Map.mem_map.mpr ⟨pair, member, rfl⟩
  rw [rectangleCornerVelocities] at retained
  obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp retained
  let next := nextSide index
  let first := axisRay index
  let last := axisRay next
  let left := sideWidth root index
  let right := sideWidth root next
  have leftPos := sideWidth_pos root proper index
  have rightPos := sideWidth_pos root proper next
  have firstNonzero := axisRay_nonzero index
  have lastNonzero := axisRay_nonzero next
  have leftNonzero := Direction.scale_nonzero left leftPos first firstNonzero
  have rightNonzero := Direction.scale_nonzero right rightPos last lastNonzero
  have nonopposite :
      (Direction.ofPair (Pair.scale left first) leftNonzero).opposite ≠
        Direction.ofPair (Pair.scale right last) rightNonzero := by
    rw [Direction.ofPair_scale left leftPos, Direction.ofPair_scale right rightPos]
    exact axisRay_nonopposite index
  let scan := Comparison.ofNonoppositeRays ContactLoop.unitPositive _ _ leftNonzero rightNonzero nonopposite
  have signed := (ContactLoop.affineCornerTurn_eq leftNonzero rightNonzero nonopposite scan).symm
  change (Pair.scale left first, Pair.scale right last) = (pair.1.velocity, pair.2.velocity) at same
  let references := fun rays : Pair Rational 1 × Pair Rational 1 =>
    ∃ (first : rays.1 ≠ 0) (last : rays.2 ≠ 0),
      (Direction.ofPair rays.1 first).opposite ≠ Direction.ofPair rays.2 last ∧
        ∃ scan : Comparison (Comparison.raySegment rays.1 rays.2) 1,
          scan.traversal.turn = ContactLoop.affineCornerTurn rays
  have witness : references (Pair.scale left first, Pair.scale right last) :=
    ⟨leftNonzero, rightNonzero, nonopposite, scan, signed⟩
  exact (congrArg references same).mp witness

/-- The actual positive rectangular exterior supplies one whole lifted turn. -/
public theorem exteriorRectangle_turn (proper : root.Proper) (component : Nat) :
    Lifted.sum ContactLoop.unitPositive (fun (pair : Edge × Edge) =>
      ContactLoop.affineCornerTurn (pair.1.velocity, pair.2.velocity))
      (Edge.transitions (edges [exteriorRectangle root] component)) =
        Lifted.integerTurns ContactLoop.unitPositive 1 := by
  let corners := Edge.transitions (edges [exteriorRectangle root] component)
  let read := ContactLoop.affineCornerTurn
  let labels := fun (pair : Edge × Edge) => (pair.1.velocity, pair.2.velocity)
  let physical := fun index : Fin 4 => (rectangleVelocity root index, rectangleVelocity root (nextSide index))
  let indices := List.ofFn fun index : Fin 4 => index
  have original := (Lifted.sum_map ContactLoop.unitPositive read labels corners).symm
  rw [rectangleCornerVelocities] at original
  have materialized : indices.map physical = List.ofFn physical := OfFn.Basic.map_ofFn
  rw [← materialized, Lifted.sum_map] at original
  have fixedTurn (index : Fin 4) : read (physical index) = (axisScan index).traversal.turn := by
    let next := nextSide index
    let first := axisRay index
    let last := axisRay next
    let left := sideWidth root index
    let right := sideWidth root next
    have leftPos := sideWidth_pos root proper index
    have rightPos := sideWidth_pos root proper next
    have firstNonzero := axisRay_nonzero index
    have lastNonzero := axisRay_nonzero next
    have leftNonzero := Direction.scale_nonzero left leftPos first firstNonzero
    have rightNonzero := Direction.scale_nonzero right rightPos last lastNonzero
    have nonopposite :
        (Direction.ofPair (Pair.scale left first) leftNonzero).opposite ≠
          Direction.ofPair (Pair.scale right last) rightNonzero := by
      rw [Direction.ofPair_scale left leftPos, Direction.ofPair_scale right rightPos]
      exact axisRay_nonopposite index
    let scan := Comparison.ofNonoppositeRays ContactLoop.unitPositive _ _ leftNonzero rightNonzero nonopposite
    exact (ContactLoop.affineCornerTurn_eq leftNonzero rightNonzero nonopposite scan).trans
      (Comparison.raySegment_turn_scale first last firstNonzero lastNonzero (axisRay_nonopposite index)
        left right leftPos rightPos (axisScan index) scan)
  have fixed := Lifted.sum_congr ContactLoop.unitPositive indices (fun index => read (physical index))
    (fun index => (axisScan index).traversal.turn) (fun index _ => fixedTurn index)
  exact original.trans (fixed.trans axisScan_total)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle
