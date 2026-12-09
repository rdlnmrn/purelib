module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Corner
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Bijection.Orbit
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega

/-! # Winding scans of the actual framed exterior components -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Chain
open PathBoundary (PathEndpoints)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data.Fin.Bijection (Component Orbit)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted} {metric : Field} {partials : Field.Expressions metric}

/-- The exact side direction or following corner in the common rational Euclidean scale. -/
@[expose] public def calibratedSource (saved : BoundaryJets prepared accepted) (metric : Field) (grid : Quadrature) :
    Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length) →
      (curve : RationalCurve) × DirectionPreparation curve 0 1
  | .inl index =>
    let density := calibratedDensity metric grid (grid.read 1)
    let image := (saved.edges.get index).frame metric density
    ⟨image.action.horizontal.curve, image.direction⟩
  | .inr index =>
    ⟨saved.calibratedCorner metric grid index, saved.calibratedCornerSource metric grid index⟩

/-- Both branches use defined original curves on their closed unit clocks. -/
public theorem calibratedSource_defined (saved : BoundaryJets prepared accepted)
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.calibratedSource metric grid item).1.denominatorAt time ≠ 0 := by
  cases item with
  | inl index =>
    let original := layout.incidence.property.boundaryCorner index
    let jet := saved.edges.get index
    let point := (layout.edgeMap original).eval ⟨time, 0⟩
    let density := calibratedDensity metric grid (grid.read 1)
    let image := jet.frame metric density
    have metricDomain := admitted index time lower upper
    have densityDomain := (calibratedDensity_readings connection grid (grid.read 1) point metricDomain 0).1
    have originalDomain := jet.first.tangentCurve_defined time (jet.defined time lower upper)
    exact (image.point_of_domains time originalDomain (layout.edgeMap_defined original time lower upper)
      metricDomain densityDomain).1
  | inr index =>
    change (Line.segment _ _).denominatorAt time ≠ 0
    exact Line.segment_defined _ _ _

/-- The original component's side and following corner remain consecutive in the source word. -/
@[expose] public def calibratedComponentWord (saved : BoundaryJets prepared accepted)
    (component : Component saved.boundary.traversal) :
    List (Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :=
  component.nodes.flatMap fun index => [.inl index, .inr index]

variable {saved : BoundaryJets prepared accepted} {grid : Quadrature}

-- Comparing retained scan directions needs the original unit endpoints and the genuine curve domains.
/-- Equal coframe endpoint positions identify the corresponding retained scan directions. -/
private theorem scan_join {first last : RationalCurve}
    (source : DirectionPreparation first 0 1) (target : DirectionPreparation last 0 1)
    (before : Comparison source.edge 1) (after : Comparison target.edge 1)
    (beforeDefined : first.denominatorAt 1 ≠ 0) (afterDefined : last.denominatorAt 0 ≠ 0)
    (same : source.position 1 1 = target.position 1 0) :
    before.traversal.terminal.direction = after.traversal.initial.direction := by
  have terminal := (Boundary.comparison_unit source before).2
  have initial := (Boundary.comparison_unit target after).1
  have original : first.point before.interval.upper = last.point after.interval.lower := by
    rw [terminal, initial]
    exact Purelib.Data.Gaussian.Basic.ext
      (congrArg (fun direction : Pair Rational 1 => direction.re) same)
      (congrArg (fun direction : Pair Rational 1 => direction.im) same)
  exact source.sample_direction_eq_of_point_eq target 1 _ _ before.traversal.terminal after.traversal.initial
    (terminal.symm ▸ beforeDefined) (initial.symm ▸ afterDefined) original

/-- Actual calibrated scan directions join through each retained side and following corner. -/
public theorem calibratedScan_joins (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (index : Fin layout.triangulation.boundary.length) :
    (scans (.inl index)).traversal.terminal.direction = (scans (.inr index)).traversal.initial.direction ∧
    (scans (.inr index)).traversal.terminal.direction =
      (scans (.inl (saved.boundary.traversal.forward index))).traversal.initial.direction := by
  let next := saved.boundary.traversal.forward index
  have physical := (saved.edges.get index).point_eq_map 1 (by decide +kernel) (by decide +kernel)
  change saved.cornerPoint index = _ at physical
  have original : metric.Admitted (saved.cornerPoint index) :=
    physical.symm ▸ admitted index 1 (by decide +kernel) (by decide +kernel)
  have joins := saved.calibratedSideCorner_joins connection grid index original
  have defined (item) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    saved.calibratedSource_defined connection grid admitted item time lower upper
  constructor
  · exact scan_join _ _ (scans (.inl index)) (scans (.inr index))
      (defined (.inl index) 1 (by decide +kernel) (by decide +kernel))
      (defined (.inr index) 0 (by decide +kernel) (by decide +kernel)) joins.1
  · exact scan_join _ _ (scans (.inr index)) (scans (.inl next))
      (defined (.inr index) 1 (by decide +kernel) (by decide +kernel))
      (defined (.inl next) 0 (by decide +kernel) (by decide +kernel)) joins.2

/-- The retained orbit rows give a closed chronological path of original component slots. -/
private theorem componentSlotPath (component : Component saved.boundary.traversal) :
    PathEndpoints id saved.boundary.traversal.forward component.nodes component.start component.start := by
  let orbit := component.orbit
  let steps := orbit.length - 1
  have positive := orbit.positive
  have length : steps + 1 = orbit.length := by
    dsimp only [steps]
    omega0
  let row (index : Fin (steps + 1)) := orbit.node (Fin.cast length index)
  have rows : List.ofFn row = List.ofFn orbit.node :=
    OfFn.Basic.ofFn_congr_size length row orbit.node (fun _ _ equal => congrArg orbit.node (Fin.ext equal))
  have original : List.ofFn orbit.node = component.nodes :=
    (OfFn.Basic.ofFn_congr orbit.node_eq).trans orbit.nodes_eq.symm
  have adjacent (index : Fin steps) : saved.boundary.traversal.forward (row index.castSucc) = row index.succ := by
    let earlier := Fin.cast length index.castSucc
    let later := Fin.cast length index.succ
    have following : earlier.val + 1 < orbit.length := later.isLt
    have next : orbit.nextIndex earlier = later := by
      unfold Orbit.nextIndex
      rw [dite_eq_left following]
      rfl
    exact (orbit.node_nextIndex earlier).symm.trans (congrArg orbit.node next)
  have start : row 0 = component.start := orbit.node_zero
  have finish : saved.boundary.traversal.forward (row (Fin.last steps)) = component.start := by
    let last := Fin.cast length (Fin.last steps)
    have final : ¬ last.val + 1 < orbit.length := by
      change ¬ steps + 1 < orbit.length
      rw [length]
      exact Nat.lt_irrefl _
    have next : orbit.nextIndex last = ⟨0, orbit.positive⟩ := by
      unfold Orbit.nextIndex
      rw [dite_eq_right final]
    exact ((orbit.node_nextIndex last).symm.trans (congrArg orbit.node next)).trans orbit.node_zero
  have path := PathBoundary.pathEndpoints_ofFn id saved.boundary.traversal.forward row adjacent
  rw [rows, original] at path
  exact (path.castStart start).castFinish finish

/-- Expand the original slot path by its two actual retained calibrated observations. -/
private theorem calibratedPath_of_slots (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    {slots : List (Fin layout.triangulation.boundary.length)}
    {first last : Fin layout.triangulation.boundary.length}
    (path : PathEndpoints id saved.boundary.traversal.forward slots first last) :
    PathEndpoints (fun item => (scans item).traversal.initial.direction)
      (fun item => (scans item).traversal.terminal.direction)
      (slots.flatMap fun index => [.inl index, .inr index])
      (scans (.inl first)).traversal.initial.direction (scans (.inl last)).traversal.initial.direction := by
  induction path with
  | nil index => exact .nil _
  | @cons slot tail finish rest retained =>
      let initial := fun item => (scans item).traversal.initial.direction
      let terminal := fun item => (scans item).traversal.terminal.direction
      let next := saved.boundary.traversal.forward slot
      have joins := calibratedScan_joins connection admitted scans slot
      have throughCorner : PathEndpoints initial terminal [.inr slot] (initial (.inr slot)) (initial (.inl next)) :=
        .cons ((PathEndpoints.nil _).castStart joins.2.symm)
      have throughSlot : PathEndpoints initial terminal [.inl slot, .inr slot]
          (initial (.inl slot)) (initial (.inl next)) :=
        .cons (throughCorner.castStart joins.1.symm)
      exact throughSlot.append retained

/-- The chronological calibrated component starts and closes on the original first side.

Every side and its following corner keep their actual retained order.
The source directions agree at the original cyclic successor, including
the final corner's return to the component's starting side.
-/
public theorem calibratedComponent_path (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (component : Component saved.boundary.traversal) :
    PathEndpoints (fun item => (scans item).traversal.initial.direction)
      (fun item => (scans item).traversal.terminal.direction)
      (saved.calibratedComponentWord component)
      (scans (.inl component.start)).traversal.initial.direction
      (scans (.inl component.start)).traversal.initial.direction :=
  calibratedPath_of_slots connection admitted scans (componentSlotPath component)

/-- Index the same chronological calibrated scans by the actual listed bounded positions. -/
public theorem calibratedComponent_indexedPath (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (component : Component saved.boundary.traversal) :
    let word := saved.calibratedComponentWord component
    PathEndpoints (fun index : Fin word.length => (scans (word.get index)).traversal.initial.direction)
      (fun index : Fin word.length => (scans (word.get index)).traversal.terminal.direction)
      (List.ofFn fun index : Fin word.length => index)
      (scans (.inl component.start)).traversal.initial.direction
      (scans (.inl component.start)).traversal.initial.direction :=
  (calibratedComponent_path connection admitted scans component).indexed

/-- A joined side and corner scan word has the signed lift of its original component count.

The original component order remains the observation word. Rearranging
the endpoint inventory is used only to cancel the same directions at the
true occurrences of the component's own successor permutation.
-/
public theorem component_lift_of_joins
    {edges : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length) →
      PolynomialEdge}
    (scans : ∀ item, Comparison (edges item) 1)
    (joins : ∀ index, (scans (.inl index)).traversal.terminal.direction =
        (scans (.inr index)).traversal.initial.direction ∧
      (scans (.inr index)).traversal.terminal.direction =
        (scans (.inl (saved.boundary.traversal.forward index))).traversal.initial.direction)
    (component : Component saved.boundary.traversal) :
    let items := saved.calibratedComponentWord component
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun item => (scans item).traversal.turn) items =
      Lifted.integerTurns positive ((items.map fun item => (scans item).traversal.crossings).foldl Int.add 0) := by
  let items := saved.calibratedComponentWord component
  let initial := fun item => (scans item).traversal.initial.direction
  let terminal := fun item => (scans item).traversal.terminal.direction
  let next := saved.boundary.traversal.forward
  let slots := component.nodes
  have initialGroup : (items.map initial).Perm (slots.map (fun index => initial (.inl index)) ++
      slots.map (fun index => initial (.inr index))) := by
    have grouped := Permutation.map initial (Permutation.interleave_maps Sum.inl Sum.inr slots)
    rw [Map.map_append, Map.map_map, Map.map_map] at grouped
    exact grouped.symm
  have terminalGroup : (items.map terminal).Perm (slots.map (fun index => terminal (.inl index)) ++
      slots.map (fun index => terminal (.inr index))) := by
    have grouped := Permutation.map terminal (Permutation.interleave_maps Sum.inl Sum.inr slots)
    rw [Map.map_append, Map.map_map, Map.map_map] at grouped
    exact grouped.symm
  have atSide : slots.map (fun index => terminal (.inl index)) = slots.map (fun index => initial (.inr index)) :=
    Map.map_congr_left (fun index _ => (joins index).1)
  have atCorner : slots.map (fun index => terminal (.inr index)) =
      (slots.map next).map (fun index => initial (.inl index)) := by
    rw [Map.map_map]
    exact Map.map_congr_left (fun index _ => (joins index).2)
  have nextPermutation : (slots.map next).Perm slots := by
    have original := saved.boundary.component_successor_permutation component
    have forward := Map.map_congr_left (fun index (_ : index ∈ slots) => saved.boundary.traversal_forward index)
    unfold next
    rw [forward]
    exact original
  have endpointOrder : (items.map initial).Perm (items.map terminal) := by
    let sides := slots.map (fun index => initial (.inl index))
    let corners := slots.map (fun index => initial (.inr index))
    have swapped := Permutation.append_swap sides corners []
    rw [Append.append_nil, Append.append_nil] at swapped
    have terminalOrder : (corners ++ sides).Perm (slots.map (fun index => terminal (.inl index)) ++
        slots.map (fun index => terminal (.inr index))) := by
      rw [atSide, atCorner]
      exact Permutation.append_left _ (Permutation.map (fun index => initial (.inl index)) nextPermutation).symm
    exact initialGroup.trans (swapped.trans (terminalOrder.trans terminalGroup.symm))
  exact Comparison.sum_turns_of_endpoints scans (by decide +kernel) items endpointOrder

/-- The actual framed side and corner scans give the original component's complete signed crossing lift.

The original component order remains the observation word. Rearranging
the endpoint inventory is used only to cancel the same directions at the
true occurrences of the component's own successor permutation.
-/
public theorem calibratedComponent_lift (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (component : Component saved.boundary.traversal) :
    let items := saved.calibratedComponentWord component
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun item => (scans item).traversal.turn) items =
      Lifted.integerTurns positive ((items.map fun item => (scans item).traversal.crossings).foldl Int.add 0) :=
  component_lift_of_joins (saved := saved) scans (calibratedScan_joins connection admitted scans) component

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets
