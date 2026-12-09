module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeSourceSewing

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Data.List.Flatten
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Topology.Surface.Triangulation.Boundary
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Data.List.Permutation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.PhysicalSources.ComponentSources

open Traces.Sources.Chords
open Purelib.Data.List
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Normalized
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Topology.Chain
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling (BoundaryCache)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic

/-- The genuine cell-count equation transports only the original bounded cell index. -/
@[expose] public def cell (index : Fin 4) : Fin Quadrilateral.disk.boundary.length :=
  Fin.cast Quadrilateral.cell_counts.1.symm index

/-- The actual boundary-cell order starts at the same source side as the saved physical word. -/
@[expose] public def order : List (Fin Quadrilateral.disk.boundary.length) := ([2, 3, 0, 1] : List (Fin 4)).map cell

/-- The checked order retains every original boundary cell exactly once. -/
public theorem order_original : List.Perm order
    (List.ofFn fun cell : Fin Quadrilateral.disk.boundary.length => cell) := by
  have actual : List.Perm ([2, 3, 0, 1] : List (Fin 4)) (List.ofFn fun index : Fin 4 => index) :=
    Permutation.append_swap [2, 3] [0, 1] []
  have mapped := Permutation.map cell actual
  have carrier : (List.ofFn fun index : Fin 4 => index).map cell =
      List.ofFn (fun index : Fin Quadrilateral.disk.boundary.length => index) :=
    OfFn.Basic.map_ofFn.trans (OfFn.Basic.ofFn_cast Quadrilateral.cell_counts.1.symm (fun index => index))
  rewrite [carrier] at mapped
  exact mapped

/-- Construct the genuine nonempty boundary inventory once from its original topology and checked cell order. -/
@[expose] public def boundary := BoundaryComponents.ofOrder Quadrilateral.surface order order_original

/-- This actual two-face surface has one nonempty original boundary component. -/
public theorem boundary_count : boundary.decomposition.components.length = 1 := by
  rewrite [boundary, BoundaryComponents.ofOrder_original]
  decide

/-- Read the same original stored component at its genuine bounded coordinate. -/
@[expose] public def component := boundary.component ⟨0, by rewrite [boundary_count]; decide⟩

/-- The same retained first-return table has four original cell occurrences. -/
private theorem component_lengths :
    boundary.decomposition.components.map (fun actual => actual.orbit.length) = [4] := by
  rewrite [boundary, BoundaryComponents.ofOrder_original]
  decide

/-- The true component starts at the same side-zero cell selected by the original checked order. -/
private theorem component_starts : boundary.decomposition.components.map (fun actual => actual.start) = [cell 2] := by
  rewrite [boundary, BoundaryComponents.ofOrder_original]
  decide

/-- The complete stored node table preserves the original cyclic cell order. -/
private theorem component_nodes :
    boundary.decomposition.components.map (fun actual => actual.orbit.nodes) = [order] := by
  rewrite [boundary, BoundaryComponents.ofOrder_original]
  decide

/-- A scalar mapped-list read retains the same bounded component's actual four-node period. -/
private theorem component_length : component.orbit.length = 4 := by
  have mappedBound : 0 < (boundary.decomposition.components.map (fun actual => actual.orbit.length)).length := by
    rewrite [component_lengths]
    decide
  exact (Map.getElem_map (fun actual => actual.orbit.length) boundary.decomposition.components 0
    (by rewrite [boundary_count]; decide) mappedBound).symm.trans
      (List.getElem_of_eq (i := 0) component_lengths mappedBound)

/-- A scalar mapped-list read retains the same original component start without rewriting its dependent owner. -/
private theorem component_start : component.start = cell 2 := by
  have mappedBound : 0 < (boundary.decomposition.components.map (fun actual => actual.start)).length := by
    rewrite [component_starts]
    decide
  exact (Map.getElem_map (fun actual => actual.start) boundary.decomposition.components 0
    (by rewrite [boundary_count]; decide) mappedBound).symm.trans
      (List.getElem_of_eq (i := 0) component_starts mappedBound)

/-- The original zero cut reads that same retained component base. -/
@[expose] public def cut : Fin component.orbit.length := ⟨0, component.orbit.positive⟩

/-- The original included cut is precisely the retained outgoing cell of physical side zero. -/
public theorem cut_node : component.orbit.node cut = cell 2 :=
  component.orbit.node_zero.trans component_start

/-- The same original cached traversal advances each genuine boundary cell once. -/
private theorem forward (index : Fin 4) :
    boundary.traversal.forward (cell index) = cell (Anchors.Sewing.following index) := by
  rewrite [boundary, BoundaryComponents.ofOrder_traversal]
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
    (fun index => Fin.elim0 index) index) index) index) index
  all_goals decide

/-- The retained inverse reads the actual preceding original boundary cell. -/
private theorem backward (index : Fin 4) :
    boundary.traversal.backward (cell (Anchors.Sewing.following index)) = cell index :=
  (congrArg boundary.traversal.backward (forward index)).symm.trans
    (boundary.traversal.backward_forward (cell index))

/-- Read the same retained cyclic target word without constructing another orbit. -/
@[expose] public def after := component.orbit.nodesAfter cut

/-- Its genuine original length is the retained four-node period. -/
private theorem after_length : after.length = 4 := (component.orbit.nodesAfter_length cut).trans component_length

/-- The first actual target is the true successor of the retained cut cell. -/
private theorem target_zero : after[0]'(by rewrite [after_length]; decide) = cell 3 :=
  (component.orbit.nodesAfter_first cut).trans
    ((component.orbit.node_nextIndex cut).trans ((congrArg boundary.traversal.forward cut_node).trans (forward 2)))

/-- The second actual target follows the same original forward table. -/
private theorem target_one : after[1]'(by rewrite [after_length]; decide) = cell 0 :=
  (component.orbit.nodesAfter_step cut ⟨0, by rewrite [component_length]; decide⟩
    (by change (1 : Nat) < component.orbit.length; exact component_length.symm ▸ (by decide : 1 < 4))).trans
      ((congrArg boundary.traversal.forward target_zero).trans (forward 3))

/-- The third actual target follows the same original forward table. -/
private theorem target_two : after[2]'(by rewrite [after_length]; decide) = cell 1 :=
  (component.orbit.nodesAfter_step cut ⟨1, by rewrite [component_length]; decide⟩
    (by change (2 : Nat) < component.orbit.length; exact component_length.symm ▸ (by decide : 2 < 4))).trans
      ((congrArg boundary.traversal.forward target_one).trans (forward 0))

/-- The final actual target is the original cut, as required by the stored closing incidence. -/
private theorem target_three : after[3]'(by rewrite [after_length]; decide) = cell 2 :=
  (component.orbit.nodesAfter_step cut ⟨2, by rewrite [component_length]; decide⟩
    (by change (3 : Nat) < component.orbit.length; exact component_length.symm ▸ (by decide : 3 < 4))).trans
      ((congrArg boundary.traversal.forward target_two).trans (forward 1))

/-- The exact inverse-indexed original orbit order matches the retained physical side-word order. -/
public theorem source_order : after.map boundary.traversal.backward = order := by
  have original := OfFn.Basic.ofFn_map_cast after after_length.symm boundary.traversal.backward
  have same : List.ofFn (fun index : Fin 4 =>
      boundary.traversal.backward (after[(Fin.cast after_length.symm index).val]'
        (Fin.cast after_length.symm index).isLt)) =
        List.ofFn (fun index : Fin 4 => cell
          (if index.val = 0 then 2 else if index.val = 1 then 3 else if index.val = 2 then 0 else 1)) :=
    OfFn.Basic.ofFn_congr (fun index => by
      refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
        (fun index => Fin.elim0 index) index) index) index) index
      · exact (congrArg boundary.traversal.backward target_zero).trans (backward 2)
      · exact (congrArg boundary.traversal.backward target_one).trans (backward 3)
      · exact (congrArg boundary.traversal.backward target_two).trans (backward 0)
      · exact (congrArg boundary.traversal.backward target_three).trans (backward 1))
  exact original.symm.trans same

/-- Original cell order and physical side order differ by the retained two-step cyclic permutation. -/
private def cellSide (cell : Fin Quadrilateral.disk.boundary.length) : Fin 4 :=
  if cell.val = 0 then 2 else if cell.val = 1 then 3 else if cell.val = 2 then 0 else 1

/-- Every actual boundary successor meets the next retained physical side. -/
private theorem side_successor (index : Fin 4) :
    cellSide (Quadrilateral.surface.nextBoundary (cell index)) = Anchors.Sewing.following (cellSide (cell index)) := by
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
    (fun index => Fin.elim0 index) index) index) index) index
  all_goals decide

/-- Exact count transport recovers every original cell from its same four-entry view. -/
private theorem cell_view (original : Fin Quadrilateral.disk.boundary.length) :
    cell (Fin.cast Quadrilateral.cell_counts.1 original) = original := Fin.ext rfl

/-- The genuine successor law applies to each original bounded cell, without replacing its owner. -/
private theorem cell_successor (original : Fin Quadrilateral.disk.boundary.length) :
    cellSide (Quadrilateral.surface.nextBoundary original) = Anchors.Sewing.following (cellSide original) :=
  Eq.ndrec (motive := fun current => cellSide (Quadrilateral.surface.nextBoundary current) =
    Anchors.Sewing.following (cellSide current)) (side_successor (Fin.cast Quadrilateral.cell_counts.1 original))
      (cell_view original)

/-- Store only missing boundary-cell views of the same original physical side initial rays. -/
public def rays : VectorData (Direction (1 : Rational)) Quadrilateral.disk.boundary.length :=
  vectorOfFn fun original => Period.initial (false, cellSide original)

/-- Each ray view reads the same retained original normalized scanner endpoint. -/
private theorem ray_original (original : Fin Quadrilateral.disk.boundary.length) :
    rays original = Period.initial (false, cellSide original) := vectorOfFn_apply _ original

/-- One original boundary row retains precisely its same physical side and following corner occurrence. -/
private def rowWord (side : Fin 4) : List (Bool × Fin 4) := [(false, side), (true, side)]

/-- Those actual independent segment products meet at the true next side ray. -/
private theorem rowPath (side : Fin 4) : PathBoundary.PathEndpoints Period.initial
    (fun item => (Period.segment item).product) (rowWord side)
    (Period.initial (false, side)) (Period.initial (false, Anchors.Sewing.following side)) := by
  refine .cons (PathBoundary.PathEndpoints.castStart (Period.meets (false, side)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (Period.meets (true, side)).symm ?_)
  exact .nil (Period.initial (false, Anchors.Sewing.following side))

/-- The exact original two-segment realization family preserves its supplied positive parameter and signed turns. -/
private def Row (side : Fin 4) : Type := CoordinateRealization (by decide : (0 : Rational) < 1)
  Period.turns (Period.initial (false, side)) (rowWord side)

/-- Construct only the missing row spines from the same retained segment pointers and true incidence. -/
private def rowBuild (side : Fin 4) : Row side := CoordinateRealization.ofSegments
  (by decide) Period.turns Period.initial Period.segment (rowWord side) (rowPath side)

/-- Materialize every missing row spine once outside the orbit-path callbacks. -/
private def rowOriginals : DependentVector Row := .ofFn rowBuild

/-- Every bounded row read retains its complete original supplied-segment constructor. -/
private theorem row_original (side : Fin 4) : rowOriginals.get side = rowBuild side :=
  DependentVector.ofFn_get rowBuild side

/-- The actual two-segment row has the retained next original side endpoint. -/
private theorem row_terminal (side : Fin 4) :
    (rowOriginals.get side).terminal = Period.initial (false, Anchors.Sewing.following side) :=
  (congrArg (fun actual : Row side => actual.terminal) (row_original side)).trans
    (CoordinateRealization.ofSegments_terminal (by decide) Period.turns Period.initial Period.segment
      (rowWord side) (rowPath side))

/-- Each cached row retains exactly the same two original normalized endpoint products in order. -/
private theorem row_points (side : Fin 4) : (rowOriginals.get side).points =
    (rowWord side).map (fun item => Polygon.Turning.point (Period.segment item).product) :=
  (congrArg (fun actual : Row side => actual.points) (row_original side)).trans
    (CoordinateRealization.ofSegments_points (by decide) Period.turns Period.initial Period.segment
      (rowWord side) (rowPath side))

/-- Wrap each already retained row once as its actual boundary-cell coordinate step. -/
private def row (original : Fin Quadrilateral.disk.boundary.length) :
    Refinement.Step (positive := (by decide : (0 : Rational) < 1)) (fun original => rays original)
      original (Quadrilateral.surface.nextBoundary original) :=
  let actual := rowOriginals.get (cellSide original)
  let vertices := actual.points
  let retained : Refinement (by decide : (0 : Rational) < 1)
      (Period.initial (false, cellSide original)) actual.terminal vertices := .forward actual vertices rfl
  let last := (row_terminal (cellSide original)).trans
    ((congrArg (fun side => Period.initial (false, side)) (cell_successor original)).symm.trans
      (ray_original (Quadrilateral.surface.nextBoundary original)).symm)
  ⟨vertices, retained.cast (ray_original original).symm last⟩

/-- Store the genuine original boundary steps once beside their same independent scans. -/
private def rows : DependentVector fun original =>
    Refinement.Step (positive := (by decide : (0 : Rational) < 1)) (fun original => rays original)
      original (Quadrilateral.surface.nextBoundary original) := .ofFn row

/-- A bounded boundary-row read retains its same cached two-segment point word. -/
private theorem rows_points (original : Fin Quadrilateral.disk.boundary.length) :
    (rows.get original).1 = (rowOriginals.get (cellSide original)).points :=
  (congrArg (fun actual : Refinement.Step (positive := (by decide : (0 : Rational) < 1))
      (fun original => rays original) original (Quadrilateral.surface.nextBoundary original) => actual.1)
    (DependentVector.ofFn_get row original)).trans rfl

/-- Build only the missing actual orbit metadata from those same retained original boundary steps. -/
public def path := BoundaryCache.componentPath (by decide : (0 : Rational) < 1) rays boundary component cut rows

/-- The actual stored cell order expands to exactly the already retained physical eight-occurrence word. -/
private theorem row_words : order.flatMap (fun original => rowWord (cellSide original)) = Connectors.word := rfl

/-- The supplied physical8 whole realization retains its exact original ordered normalized product word. -/
private theorem whole_points : Period.original.points =
    Connectors.word.map (fun item => Polygon.Turning.point (Period.segment item).product) :=
  CoordinateRealization.ofSegments_points (by decide) Period.turns Period.initial Period.segment
    Connectors.word Period.path

/-- The genuine nonempty boundary orbit has exactly the original physical8 point word in its true order.

This is an exact occurrence and coordinate readback, prior to any winding,
source, Euler or curvature interpretation. Every row retains the same
original independently scanned segment payloads.
-/
public theorem points_match : Period.original.points = (path.readSteps (fun actual => actual.1)).flatten := by
  have read := BoundaryCache.componentPath_points (by decide : (0 : Rational) < 1)
    rays boundary component cut rows
  have arranged := read.trans
    ((Map.map_map (fun original => (rows.get original).1) boundary.traversal.backward after).symm.trans
      (congrArg (List.map (fun original => (rows.get original).1)) source_order))
  have rowRead := Map.map_congr_left (fun original _member =>
    (rows_points original).trans (row_points (cellSide original))) (values := order)
  have entries := (congrArg List.flatten arranged).trans (congrArg List.flatten rowRead)
  have flattened := (congrArg List.flatten (Map.map_map
      (List.map (fun item => Polygon.Turning.point (Period.segment item).product))
      (fun original => rowWord (cellSide original)) order)).symm.trans
    ((Flatten.map_flatten (fun item => Polygon.Turning.point (Period.segment item).product)
      (order.map (fun original => rowWord (cellSide original)))).symm.trans
      (congrArg (List.map (fun item => Polygon.Turning.point (Period.segment item).product))
        (Flatten.flatMap_eq order (fun original => rowWord (cellSide original))).symm))
  exact whole_points.trans ((congrArg
    (List.map (fun item => Polygon.Turning.point (Period.segment item).product))
    row_words).symm.trans (flattened.symm.trans entries.symm))

/-- The same true orbit base ray is exactly the saved original physical8 initial direction. -/
private theorem base_ray : rays (component.orbit.node cut) = Period.initial (false, 0) :=
  (congrArg (fun original => rays original) cut_node).trans (ray_original (cell 2))

/-- Materialize only the missing displayed point cache of the same already retained physical realization. -/
private def points : List Canonical := Period.original.points

/-- Adopt the same original physical8 realization and that single retained point cache. -/
private def forwardPath : Refinement (by decide : (0 : Rational) < 1)
    (Period.initial (false, 0)) Period.original.terminal points := .forward Period.original points rfl

/-- This supplied-points adopter is the exact original realization refinement constructor. -/
private theorem forwardPath_original : forwardPath = Refinement.ofOriginal Period.original := rfl

/-- Genuine geometric closure retains the original physical ray, with no winding or count premise. -/
private def closedPath : Refinement (by decide : (0 : Rational) < 1)
    (Period.initial (false, 0)) (Period.initial (false, 0)) points := forwardPath.cast rfl Period.closed

/-- The original whole refinement is transported only to the true original boundary-cell base indices. -/
public def whole : Refinement.Step (positive := (by decide : (0 : Rational) < 1)) (fun original => rays original)
    (component.orbit.node cut) (component.orbit.node cut) :=
  ⟨points, closedPath.cast base_ray.symm base_ray.symm⟩

/-- Adopt the same complete whole refinement only after deriving its actual ordered boundary-row point identity. -/
public def cached := BoundaryCache.componentOfRefinement (by decide : (0 : Rational) < 1)
  rays boundary component cut path whole points_match

/-- The actual component cache retains the complete supplied orbit path and the same original physical8 whole owner. -/
public theorem cached_original : cached = ⟨path, whole⟩ :=
  BoundaryCache.componentOfRefinement_original (by decide : (0 : Rational) < 1)
    rays boundary component cut path whole points_match

/-- Endpoint-index transport preserves the original physical8 independent cuts and included-cut normalization. -/
private theorem whole_crossings : whole.2.crossings = Period.original.chain.crossings :=
  (Refinement.crossings_cast base_ray.symm base_ray.symm closedPath).trans
    ((Refinement.crossings_cast rfl Period.closed forwardPath).trans (by rfl))

/-- The boundary cache reads those same original physical8 independent crossings. -/
private theorem cached_crossings : cached.2.2.crossings = Period.original.chain.crossings :=
  (congrArg (fun current : BoundaryCache.ComponentCache (by decide : (0 : Rational) < 1)
    rays boundary component cut => current.2.2.crossings) cached_original).trans whole_crossings

/-- One genuine boundary component has the independently constructed original surface Euler coefficient. -/
public theorem cached_euler : cached.2.2.crossings = Quadrilateral.disk.eulerCharacteristic :=
  cached_crossings.trans Period.euler_count

/-- Retain the same actual original fourteen-table source observation and its original complete source spine. -/
private def forwardActual : RefinementSources.Original false Period.original :=
  RefinementSources.Original.forward Period.sourceSpine ⟨8, by decide⟩ Period.observation

/-- The supplied forward leaf keeps the same source/cache owner and both original complete endpoint observations. -/
private def forwardSources : RefinementSources Anchors.canonical Anchors.canonicalFolds false forwardPath
    Period.anchor Period.terminalAnchor :=
  RefinementSources.ofForward Period.original points rfl Period.anchor Period.terminalAnchor forwardActual

/-- Geometric closure transports the same original source tree onto its single already retained complete anchor. -/
private def closedSources : RefinementSources Anchors.canonical Anchors.canonicalFolds false closedPath
    Period.anchor Period.anchor := RefinementSources.close forwardPath Period.closed Period.anchor forwardSources

/-- The component base retains the same complete physical8 anchor through its true phase equation. -/
private def anchor := Period.anchor.cast base_ray.symm

/-- Adopt the two exact original endpoint views while retaining every original source-table and observation payload. -/
private def wholeSources :
    RefinementSources Anchors.canonical Anchors.canonicalFolds false whole.2 anchor anchor :=
  RefinementSources.castOfAnchors base_ray.symm base_ray.symm closedPath anchor anchor rfl rfl closedSources

/-- Complete only the missing signed-source controller on the same original retained whole observation. -/
private def wholeObserved : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false) whole.2 wholeSources :=
  RefinementSources.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original whole.2 wholeSources

/-- The new component controller returns the very same saved complete fourteen-table output. -/
private theorem wholeObserved_output : wholeObserved.output = Period.observation.summary.folds.1 := by
  have views := RefinementSources.Observation.prepare_castOfAnchors_output
    base_ray.symm base_ray.symm closedPath anchor anchor rfl rfl closedSources
    Anchors.canonicalOutput_original rfl Anchors.canonicalHeads Anchors.canonicalHead_original
  have closed := RefinementSources.Observation.prepare_close_output forwardPath Period.closed Period.anchor
    forwardSources Anchors.canonicalOutput_original rfl Anchors.canonicalHeads Anchors.canonicalHead_original
  have original := RefinementSources.Observation.prepare_forward_output Period.original points rfl
    Period.anchor Period.terminalAnchor forwardActual Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original
  have retained : forwardActual.folds = Period.observation.summary.folds := by
    rewrite [forwardActual, RefinementSources.Original.forward_original]
    rfl
  exact views.trans (closed.trans (original.trans (congrArg Prod.fst retained)))

/-- The exact existing component source family adopts all three retained original payloads directly. -/
public def observedPair : BoundaryCache.ComponentSourceObservation (by decide : (0 : Rational) < 1)
    component cut ⟨path, whole⟩ Anchors.canonical Anchors.canonicalFolds := ⟨anchor, wholeSources, wholeObserved⟩

/-- Transport that same complete source/anchor/controller tuple through the named original component cache equation. -/
@[expose] public def observed : BoundaryCache.ComponentSourceObservation (by decide : (0 : Rational) < 1)
    component cut cached Anchors.canonical Anchors.canonicalFolds :=
  BoundaryCache.ComponentSourceObservation.cast cached_original.symm observedPair

/-- The genuine nonempty component retains the original physical8 radial whole fold literally. -/
public theorem observed_output : observed.observation.output = Period.observation.summary.folds.1 :=
  (BoundaryCache.ComponentSourceObservation.cast_output cached_original.symm observedPair).trans wholeObserved_output

/-- The same original physical programme fold has the genuine retained boundary-component source meaning. -/
@[expose]
public def physical_meaning : NamedEquivalent Normalized.Output.physicalOutput.name observed.observation.output.name :=
  Eq.ndrec (motive := fun output : CoherentNamed =>
    NamedEquivalent Normalized.Output.physicalOutput.name output.name)
    (Normalized.Output.wholeComparison.onOutputs Normalized.Output.physicalOutput Period.observation.summary.folds.1
      Normalized.Output.wholeComparison_original.1 Normalized.Output.wholeComparison_original.2)
    observed_output.symm

/-- The original component's source keeps the full actual frame-form fold and both independently derived inventories. -/
private def frame_meaning : NamedEquivalent observed.observation.output.name
    (CoherentNamed.add angularOutput
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (Relative.SourceSewing.sourceCount : Canonical))
        Anchors.canonicalFolds.1)).name := physical_meaning.symm.trans Relative.SourceSewing.source_meaning

/-- Source-frame and extending-frame counts remain distinct until their actual component scanner correspondence. -/
private theorem scanner_balance : Relative.SourceSewing.sourceCount + Anchors.Sewing.signedCount =
    cached.2.2.crossings := Relative.SourceSewing.scanner_balance.trans cached_crossings.symm

/-- The independently retained closed component and same shared anchor derive its actual Euler-period source reading. -/
@[expose] public def euler_reading : NamedEquivalent observed.observation.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (Quadrilateral.disk.eulerCharacteristic : Canonical))
      Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent observed.observation.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
    (BoundaryCache.componentSourceReading (by decide : (0 : Rational) < 1) component cut cached observed) cached_euler

/-- The independently retained physical and source-frame initial scans meet at their actual physical point. -/
public theorem initial_phase : Period.initial (false, 0) =
    (Relative.Scans.lineScans.get 0).traversal.initial.direction := by
  have physicalTime := congrArg Interval.Bounds.lower (Normalized.side_interval 0)
  have relativeTime := congrArg Interval.Bounds.lower (Relative.Scans.line_scan_interval 0)
  apply (PhysicalSources.Side.prepared 0).sample_direction_eq_of_point_eq
    (Relative.Scans.linePreparations.get 0) 1 _ _
    (Normalized.sides.get 0).traversal.initial (Relative.Scans.lineScans.get 0).traversal.initial
    (Line.segment_defined _ _ _) (by
      intro zero
      exact (by decide : (1 : Canonical) ≠ 0)
        ((Relative.Scans.line_denominator 0 _).symm.trans zero))
  rewrite [physicalTime, relativeTime]
  have physical := (Line.segment_endpoints
    (PhysicalSources.Side.endpoints.get 0).1 (PhysicalSources.Side.endpoints.get 0).2).1
  have relative := (congrArg (fun curve : RationalCurve => curve.point 0)
    (Relative.Scans.line_curve_original 0)).trans
      (Line.segment_endpoints (Relative.Scans.starts.get 0) (Relative.Scans.finishes.get 0)).1
  exact physical.trans ((congrArg Prod.fst (Normalized.side_points 0)).trans relative.symm)

/-- Complete only the missing controller on the same retained canonical heads and whole period folds. -/
@[expose] public def periodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  Anchors.canonical.programs Anchors.canonicalHeads Anchors.canonicalHead_original [0, 1, 2, 3]
  Anchors.canonicalFolds.1 Anchors.canonicalFolds.2 Anchors.canonicalOutput_original rfl

/-- The original normalization controller consumes a supplied complete endpoint tuple and its own saved raw folds. -/
public def endpointCompared {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds phase) :=
  Endpoint.equivalent actual.initial.quadrant actual.initial.time actual.raw Anchors.canonicalFolds actual.fold
    actual.fold_eq
    (Endpoint.folds_equivalent Anchors.canonical actual.initial.quadrant actual.initial.program
      Anchors.canonicalHeads actual.head Anchors.canonicalHead_original actual.head_eq actual.raw
      actual.raw_output actual.raw_geometric) periodCompared

/-- Retain the physical anchor's completed own output-to-geometry controller once. -/
public def physicalAnchorCompared := endpointCompared Period.anchor

/-- Retain the independently completed source-frame anchor's own controller once. -/
@[expose] public def relativeAnchorCompared := endpointCompared (Relative.Scans.firstAnchors.get 0)

/-- Two genuine independent anchor banks compare through their shared primitive and actual scanner-point incidence. -/
@[expose] public def independentAnchors : NamedEquivalent Period.anchor.fold.1.name
    (Relative.Scans.firstAnchors.get 0).fold.1.name :=
  Endpoint.Observation.equivalent_ofComparisons Anchors.canonical Anchors.canonicalPeriod rfl
    Anchors.canonicalFolds rfl (Period.initial (false, 0))
    (Relative.Scans.lineScans.get 0).traversal.initial.direction initial_phase
    Period.anchor (Relative.Scans.firstAnchors.get 0) physicalAnchorCompared relativeAnchorCompared

/-- Every genuine component index is the retained first component of this connected boundary inventory. -/
public theorem index_zero (index : Fin boundary.decomposition.components.length) :
    index = ⟨0, by rewrite [boundary_count]; decide⟩ := by
  apply Fin.ext
  change index.val = 0
  have bound : index.val < 1 :=
    Eq.ndrec (motive := fun length : Nat => index.val < length) index.isLt boundary_count
  omega0

/-- A component-index view retains the same complete original physical8 coordinate cache. -/
private def cacheAt (index : Fin boundary.decomposition.components.length) :
    BoundaryCache.ComponentCache (by decide : (0 : Rational) < 1) rays boundary
      (boundary.component index) ⟨0, (boundary.component index).orbit.positive⟩ := by
  cases index_zero index
  exact cached

/-- The original dependent component bank retains the already completed nonempty physical coordinate cache. -/
private def componentBank : BoundaryCache.Components (by decide : (0 : Rational) < 1) rays boundary :=
  DependentVector.ofFn cacheAt

/-- The same original source tuple follows only its genuine bounded component index. -/
private def observedAt (index : Fin boundary.decomposition.components.length) :
    BoundaryCache.ComponentSourceObservation (by decide : (0 : Rational) < 1)
      (boundary.component index) ⟨0, (boundary.component index).orbit.positive⟩ (cacheAt index)
      Anchors.canonical Anchors.canonicalFolds := by
  cases index_zero index
  exact observed

/-- The complete original source bank adopts the same physical8 tables, both folds and shared complete anchor. -/
private def sourceBank : BoundaryCache.ComponentSources (by decide : (0 : Rational) < 1)
    componentBank Anchors.canonical Anchors.canonicalFolds := DependentVector.ofFn fun index =>
  BoundaryCache.ComponentSourceObservation.cast (DependentVector.ofFn_get cacheAt index).symm (observedAt index)

/-- The actual finite component occurrence word contains its one retained original component. -/
@[expose] public def componentWord := List.ofFn fun index : Fin boundary.decomposition.components.length => index

/-- The original finite carrier and checked topology derive the complete nonempty occurrence word. -/
public theorem componentWord_singleton : componentWord = [⟨0, by rewrite [boundary_count]; decide⟩] := by
  have actual : (List.ofFn fun index : Fin 1 => index).map (Fin.cast boundary_count.symm) = componentWord :=
    OfFn.Basic.map_ofFn.trans (OfFn.Basic.ofFn_cast boundary_count.symm (fun index => index))
  exact actual.symm.trans rfl

/-- Fold the same saved component output word once without rebuilding any source or completed observation. -/
private def bankOutput := Sum.sumList (componentWord.map fun index => (sourceBank.get index).observation.output)

/-- Reading the retained component bank preserves the same physical8 whole source fold exactly. -/
private theorem bank_head :
    (sourceBank.get ⟨0, by rewrite [boundary_count]; decide⟩).observation.output = observed.observation.output := by
  dsimp only [sourceBank]
  rewrite [DependentVector.ofFn_get]
  apply (BoundaryCache.ComponentSourceObservation.cast_output _ _).trans
  rfl

/-- The genuine nonempty component fold compares to its same saved physical8 source observation. -/
private def bankMeaning : NamedEquivalent bankOutput.name observed.observation.output.name := by
  have word : bankOutput = Sum.sumList
      [(sourceBank.get ⟨0, by rewrite [boundary_count]; decide⟩).observation.output] :=
    congrArg (fun word : List (Fin boundary.decomposition.components.length) =>
      Sum.sumList (word.map fun index : Fin boundary.decomposition.components.length =>
        (sourceBank.get index).observation.output)) componentWord_singleton
  have singleton : Sum.sumList [(sourceBank.get ⟨0, by rewrite [boundary_count]; decide⟩).observation.output] =
      CoherentNamed.add (sourceBank.get ⟨0, by rewrite [boundary_count]; decide⟩).observation.output
        (CoherentNamed.Coherence.exact 0) := rfl
  have output : bankOutput = CoherentNamed.add observed.observation.output (CoherentNamed.Coherence.exact 0) :=
    word.trans (singleton.trans
      (congrArg (fun head => CoherentNamed.add head (CoherentNamed.Coherence.exact 0)) bank_head))
  exact Eq.ndrec (motive := fun output : CoherentNamed =>
    NamedEquivalent output.name observed.observation.output.name)
    (Add.coherentAdd_zero_right observed.observation.output) output.symm

/-- The actual nonempty boundary-source bank keeps the full original frame-form correction. -/
private def bank_frame_meaning := bankMeaning.trans frame_meaning

/-- The same actual source-bank fold has its independently constructed original surface Euler reading. -/
private def bank_euler_reading := bankMeaning.trans euler_reading

end Jacobian.Boundary.PhysicalSources.ComponentSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
