module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Frame
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Observation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Interior.Fan
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Exterior
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Tactic.Ring
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
-- Adopt the native strip's original position quotient and directed side bank.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic

/-! # Original cell turns from the same retained sewn side scans -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  (jets : EdgeJetBank layout)

variable (cell : layout.CellOccurrence)

/-- The four native sides of the same original cell use its restricted original strip. -/
private def cellBoundary : Boundary.Bank ((layout.banks cell.1).stripAt cell.2) :=
  Boundary.ofStrip ((layout.banks cell.1).stripAt cell.2)

/-- Equal original position expressions have equal retained formal tangent expressions. -/
private theorem tangentCurve_eq {first last : RationalCurve} (same : first = last)
    (left : first.Differential) (right : last.Differential) : left.tangentCurve = right.tangentCurve := by
  subst last
  cases left with
  | mk firstNumerator firstNum firstDenominator firstDen =>
    cases right with
    | mk lastNumerator lastNum lastDenominator lastDen =>
      cases firstNum
      cases firstDen
      cases lastNum
      cases lastDen
      rfl

attribute [local irreducible] GraphStrip.forward Boundary.clock Boundary.image in
/-- The actual original side scan uses exactly the polynomial edge of the native cell side. -/
private theorem cellSideScan_edge (side : Boundary.Index) :
    (jets.atCorner (layout.cellSide cell.1 cell.2 side)).tangentSource.edge =
      ((cellBoundary cell).get side).direction.edge := by
  let jet := jets.atCorner (layout.cellSide cell.1 cell.2 side)
  let native := (cellBoundary cell).get side
  let strip := (layout.banks cell.1).stripAt cell.2
  have packed : native = Boundary.Side.ofStrip strip side := Purelib.Data.Vector.DependentVector.ofFn_get _ _
  have nativeCurve : native.curve = (RationalMap.Horizontal.ofMap (Boundary.image strip side) 0).curve :=
    congrArg Boundary.Side.curve packed
  have curve : jet.curve = native.curve := jet.curve_eq.trans
    ((congrArg (fun map => (RationalMap.Horizontal.ofMap map 0).curve)
      (layout.edgeMap_eq_cellSide cell.1 cell.2 side)).trans nativeCurve.symm)
  have tangent := tangentCurve_eq curve jet.first native.differential
  change jet.tangentSource.edge = native.direction.edge
  rw [jet.tangentSource.edge_eq, native.direction.edge_eq, tangent]

/-- Adopt the same original scan at an exactly equal polynomial edge. -/
private def adoptScan {first last : PolynomialEdge} (same : first = last) (scan : Comparison first 1) :
    Comparison last 1 :=
  Eq.ndrec (motive := fun edge => Comparison edge 1) scan same

/-- Adoption preserves the lifted turn of the complete retained scan. -/
private theorem adoptScan_turn {first last : PolynomialEdge} (same : first = last) (scan : Comparison first 1) :
    (adoptScan same scan).traversal.turn = scan.traversal.turn := by
  cases same
  rfl

/-- The four actual corner scans of one cell are canonical affine joins of its original tangent endpoints. -/
public def cellCornerScan (cell : layout.CellOccurrence) (side : Boundary.Index) :
    Comparison (Boundary.cornerDirection (Boundary.ofStrip ((layout.banks cell.1).stripAt cell.2)) side).edge 1 :=
  let native := cellBoundary cell
  let strip := (layout.banks cell.1).stripAt cell.2
  let expressions := RationalMap.Expressions.ofMap strip.forward
  let regular := (layout.banks cell.1).regularAt (layout.regular cell.1) cell.2
  let proper := (layout.banks cell.1).interval_proper ((layout.banks cell.1).intervals[cell.2.val]'cell.2.isLt)
    (List.getElem_mem cell.2.isLt)
  Boundary.cornerComparison (Boundary.cornerDirection native side) (by decide +kernel) regular proper expressions

/-- Group the exact strip word by its actual directed sides and following corners. -/
private theorem stripTurn_of_adoptedScans {strip : GraphStrip} {CornerIndex : Type}
    (native : Boundary.Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (sideDirections : ∀ index, TurnPrepared (native.get index).differential.tangentCurve 0 1)
    (cornerDirections : ∀ index, TurnPrepared (Boundary.cornerCurve native index) 0 1)
    (sourceEdges : CornerIndex → PolynomialEdge)
    (sources : ∀ corner, Comparison (sourceEdges corner) 1)
    (atSide : Boundary.Index → CornerIndex)
    (same : ∀ index, sourceEdges (atSide index) = (sideDirections index).edge)
    (cornerScans : ∀ index, Comparison (cornerDirections index).edge 1) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.compose (Lifted.sum positive (fun corner => (sources corner).traversal.turn) (List.ofFn atSide))
      (Lifted.sum positive (fun side => (cornerScans side).traversal.turn)
        (List.ofFn fun side : Boundary.Index => side)) = Lifted.fullTurn positive := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let sideScans (index : Boundary.Index) : Comparison (sideDirections index).edge 1 :=
    adoptScan (same index) (sources (atSide index))
  let scans := Boundary.scanAt native sideDirections cornerDirections sideScans cornerScans
  let read := fun item => (scans item).traversal.turn
  let order := List.ofFn fun side : Boundary.Index => side
  have turn (index : Boundary.Index) : (sideScans index).traversal.turn =
      (sources (atSide index)).traversal.turn :=
    adoptScan_turn (same index) (sources (atSide index))
  have whole := Boundary.turns_eq_one native regular proper expressions sideDirections cornerDirections sideScans
    cornerScans positive
  change Lifted.sum positive read Boundary.word = _ at whole
  have ordered : Boundary.word = order.flatMap (fun side => [.inl side, .inr side]) := rfl
  rw [ordered, Lifted.sum_flatMap] at whole
  have combined : Lifted.sum positive (fun side => Lifted.sum positive read [.inl side, .inr side]) order =
      Lifted.compose (Lifted.sum positive (fun corner => (sources corner).traversal.turn) (List.ofFn atSide))
        (Lifted.sum positive (fun side => (cornerScans side).traversal.turn) order) := by
    let smooth (side : Boundary.Index) := (sources (atSide side)).traversal.turn
    let corner (side : Boundary.Index) := (cornerScans side).traversal.turn
    have paired := Lifted.sum_congr positive order
      (fun side => Lifted.sum positive read [.inl side, .inr side])
      (fun side => Lifted.compose (smooth side) (corner side)) (by
        intro side _
        change Lifted.compose (read (.inl side)) (Lifted.sum positive read [.inr side]) = _
        rw [Lifted.sum_singleton]
        change Lifted.compose (sideScans side).traversal.turn (corner side) = _
        rw [turn])
    refine paired.trans ((Lifted.sum_compose positive smooth corner order).trans ?_)
    have source : order.map atSide = List.ofFn atSide := OfFn.Basic.map_ofFn
    rw [← Lifted.sum_map positive (fun index => (sources index).traversal.turn), source]
  exact combined.symm.trans whole

/-- The retained side scans and the same original cell's corners make one full positive turn.

Each side uses its already retained scan. Equality of the same rational
map, formal tangent and cleared polynomial places the original side scan
on the native strip word.
-/
public theorem nativeCell_turns
    (sides : ∀ corner, Comparison (jets.atCorner corner).tangentSource.edge 1) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.compose (Lifted.sum positive (fun corner => (sides corner).traversal.turn)
      (List.ofFn (layout.cellSide cell.1 cell.2)))
      (Lifted.sum positive (fun side => (cellCornerScan cell side).traversal.turn)
        (List.ofFn fun side : Boundary.Index => side)) = Lifted.fullTurn positive := by
  let strip := (layout.banks cell.1).stripAt cell.2
  let native := cellBoundary cell
  let expressions := RationalMap.Expressions.ofMap strip.forward
  let regular := (layout.banks cell.1).regularAt (layout.regular cell.1) cell.2
  let proper := (layout.banks cell.1).interval_proper ((layout.banks cell.1).intervals[cell.2.val]'cell.2.isLt)
    (List.getElem_mem cell.2.isLt)
  have result := stripTurn_of_adoptedScans native regular proper expressions
    (fun side => (native.get side).direction) (Boundary.cornerDirection native)
    (fun corner => (jets.atCorner corner).tangentSource.edge) sides (layout.cellSide cell.1 cell.2)
    (cellSideScan_edge jets cell) (cellCornerScan cell)
  exact result

/-- The native cell's corner scan takes the signed complement of the same physical enclosing sector. -/
public theorem nativeCell_corner
    (index : Boundary.Index) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    let before := layout.cellSide cell.1 cell.2 index
    let after := layout.cellSide cell.1 cell.2 (Boundary.next index)
    let outgoing := jets.outgoingDirection jets.outgoingVelocity_ne after
    let backwards := jets.backwardsDirection jets.backwardsVelocity_ne before.next
    0 < Direction.cross outgoing backwards ∧
      (cellCornerScan cell index).traversal.turn = Lifted.compose (Lifted.halfTurn positive)
        (Lifted.positiveTurn positive (Direction.multiply positive outgoing.conjugate backwards)).inverse := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let strip := (layout.banks cell.1).stripAt cell.2
  let native := cellBoundary cell
  let expressions := RationalMap.Expressions.ofMap strip.forward
  let regular := (layout.banks cell.1).regularAt (layout.regular cell.1) cell.2
  let proper := (layout.banks cell.1).interval_proper ((layout.banks cell.1).intervals[cell.2.val]'cell.2.isLt)
    (List.getElem_mem cell.2.isLt)
  let before := layout.cellSide cell.1 cell.2 index
  let after := layout.cellSide cell.1 cell.2 (Boundary.next index)
  let outgoing := jets.outgoingDirection jets.outgoingVelocity_ne after
  let backwards := jets.backwardsDirection jets.backwardsVelocity_ne before.next
  let first := (native.get index).differential.tangent 1
  let last := (native.get (Boundary.next index)).differential.tangent 0
  let firstPair : Pair Rational 1 := ⟨first.re, first.im⟩
  let lastPair : Pair Rational 1 := ⟨last.re, last.im⟩
  let direction := Boundary.cornerDirection native index
  let scan : Comparison direction.edge 1 := cellCornerScan cell index
  have firstOriginal := EdgeJet.tangent_eq_cellSide layout cell.1 cell.2 index (jets.atCorner before)
    (native.get index) 1 (by decide +kernel) (by decide +kernel)
  have lastOriginal := EdgeJet.tangent_eq_cellSide layout cell.1 cell.2 (Boundary.next index) (jets.atCorner after)
    (native.get (Boundary.next index)) 0 (by decide +kernel) (by decide +kernel)
  have reverse : -firstPair = jets.backwardsVelocity before.next := by
    unfold backwardsVelocity
    rw [Corner.previous_next]
    exact Pair.ext ((congrArg (fun value : Canonical => -value.re) firstOriginal).symm)
      ((congrArg (fun value : Canonical => -value.im) firstOriginal).symm)
  have forward : lastPair = jets.outgoingVelocity after :=
    (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) lastOriginal).symm
  have firstNonzero : firstPair ≠ 0 := by
    intro zero
    have negated : -firstPair = 0 := by
      rw [zero]
      apply Pair.ext <;> change -(0 : Rational) = 0 <;> ring1
    exact jets.backwardsVelocity_ne before.next (reverse.symm.trans negated)
  have lastNonzero : lastPair ≠ 0 := fun zero => jets.outgoingVelocity_ne after (forward.symm.trans zero)
  have real := Line.segment_edge_real first last direction
  have imaginary := Line.segment_edge_imaginary first last direction
  have ends := Comparison.directions_of_affine firstPair lastPair firstNonzero lastNonzero real imaginary
    direction.edge_start direction.edge_stop scan
  have start : scan.traversal.initial.direction.opposite = backwards := by
    apply Direction.ext
    exact (congrArg (fun item : Direction 1 => item.opposite.value) ends.1).trans
      ((congrArg Direction.value (Direction.ofPair_neg firstPair firstNonzero)).symm.trans
        (congrArg Direction.normalizedPair reverse))
  have finish : scan.traversal.terminal.direction = outgoing := by
    apply Direction.ext
    exact (congrArg Direction.value ends.2).trans (congrArg Direction.normalizedPair forward)
  have determinant : 0 < Direction.cross scan.traversal.initial.direction scan.traversal.terminal.direction := by
    rw [ends.1, ends.2, Direction.cross_ofPair]
    exact Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Field.inv_pos_direct (Pair.l1Norm_pos _ firstNonzero))
        (Field.inv_pos_direct (Pair.l1Norm_pos _ lastNonzero)))
      (Boundary.corner_det_pos native regular proper expressions index)
  have properSector : 0 < Direction.cross outgoing backwards := by
    rw [← finish, ← start, Direction.cross_opposite_right, Direction.cross_reverse]
    exact determinant.trans_eq (by ring1)
  let opening := Direction.multiply positive outgoing.conjugate backwards
  have product : Direction.multiply positive scan.traversal.terminal.direction opening =
      scan.traversal.initial.direction.opposite := by
    rw [finish, start]
    dsimp only [opening]
    rw [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply]
  have distinct : opening ≠ Direction.one := by
    intro equal
    rw [equal, Direction.multiply_one, finish, start] at product
    have contradictory := properSector
    rw [product] at contradictory
    have zero : Direction.cross backwards backwards = 0 := by unfold Direction.cross; ring1
    exact (contradictory.trans_eq zero).false
  exact ⟨properSector, Comparison.turn_of_affine_opening first last real imaginary
    direction.edge_start direction.edge_stop scan opening product distinct⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank
