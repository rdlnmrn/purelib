module

import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary
public import Purelib.Geometry.Triangles.Metric.Sector.Period.Affine.Complement
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.CalibratedWinding
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original interior sectors and finite exterior readings at parameter-triangle vertices -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement opposite scale)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodObservation PeriodSources cornerAdmitted)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {metric : Field} {metricDepth periodDepth nativeDepth : Nat}

/-- The selected original transition retains the complete edges at the prescribed triangle vertex. -/
private theorem sourceVertex_edges (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (vertex : Fin 3) :
    let transition := region.triangles.sourceTransitions.get (triangle.sourceVertex region vertex).val
    transition.1.edge = triangle.boundaryEdge (Corner.previousPosition vertex) ∧
      transition.2.edge = triangle.boundaryEdge vertex := by
  let selected := triangle.sourceVertex region vertex
  let positions := triangle.sourceEdgePositions region selected.val
  have first : positions.val.1 = Corner.previousPosition vertex := Fin.ext
    ((congrArg Edge.position positions.property.1).symm.trans selected.property.1.1)
  have last : positions.val.2 = vertex := Fin.ext
    ((congrArg Edge.position positions.property.2).symm.trans selected.property.1.2)
  exact ⟨positions.property.1.trans (congrArg triangle.boundaryEdge first),
    positions.property.2.trans (congrArg triangle.boundaryEdge last)⟩

/-- Two noncollinear consecutive affine edges can meet only at their actual shared vertex. -/
private theorem incomingParameter_eq_one (previous vertex next : Point Rational)
    (first last : Rational)
    (oriented : 0 < positionDeterminant (displacement previous vertex) (displacement vertex next))
    (meet : (⟨previous.x + first * (displacement previous vertex).x,
        previous.y + first * (displacement previous vertex).y⟩ : Point Rational) =
      ⟨vertex.x + last * (displacement vertex next).x, vertex.y + last * (displacement vertex next).y⟩) :
    first = 1 := by
  let firstRay := displacement previous vertex
  let lastRay := displacement vertex next
  have sameX : previous.x + first * firstRay.x = vertex.x + last * lastRay.x := congrArg Point.x meet
  have sameY : previous.y + first * firstRay.y = vertex.y + last * lastRay.y := congrArg Point.y meet
  have zeroProduct : (first - 1) * positionDeterminant firstRay lastRay = 0 := by
    calc
      _ = ((previous.x + first * firstRay.x) - (vertex.x + last * lastRay.x)) * lastRay.y -
          lastRay.x * ((previous.y + first * firstRay.y) - (vertex.y + last * lastRay.y)) := by
        dsimp only [firstRay, lastRay, displacement, positionDeterminant]
        ring1
      _ = 0 := by rewrite [sameX, sameY]; ring1
  have shifted := ExplicitField.eq_zero_of_mul_eq_zero_right oriented.ne' zeroProduct
  calc
    first = (first - 1) + 1 := by ring1
    _ = 1 := shifted ▸ (by decide +kernel : (0 : Rational) + 1 = 1)

/-- The true vertex slot keeps the exact original vertex and its two positively oriented motion rays.

The matched subdivided edge endpoints meet at the only intersection of the
two original consecutive edges. The actual two retained interval widths
scale their original displacements positively.
-/
theorem vertexCornerGeometry (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (vertex : Fin 3) :
    let slot := triangle.vertexCornerSlot region vertex
    sources.jets.cornerPoint slot = triangle.vertex vertex ∧
      0 < positionDeterminant (sources.jets.incomingRay slot) (sources.jets.outgoingRay slot) := by
  let selected := triangle.sourceVertex region vertex
  let actual := triangle.vertexCornerSlot region vertex
  let transition := region.triangles.sourceTransitions.get selected.val
  let previous := triangle.vertex (Corner.previousPosition vertex)
  let point := triangle.vertex vertex
  let next := triangle.vertex (Corner.nextPosition vertex)
  let firstRay := displacement previous point
  let lastRay := displacement point next
  let firstWidth := transition.1.clock.upper - transition.1.clock.lower
  let lastWidth := transition.2.clock.upper - transition.2.clock.lower
  have read := sources.sourceCornerGeometry selected.val
  have labels := triangle.sourceVertex_edges region vertex
  have firstEdge : transition.1.edge = triangle.boundaryEdge (Corner.previousPosition vertex) := labels.1
  have lastEdge : transition.2.edge = triangle.boundaryEdge vertex := labels.2
  have firstStart : transition.1.edge.start = previous := congrArg Edge.start firstEdge
  have firstFinish : transition.1.edge.finish = point :=
    (congrArg Edge.finish firstEdge).trans (congrArg triangle.vertex (Corner.next_previous_position vertex))
  have lastStart : transition.2.edge.start = point := congrArg Edge.start lastEdge
  have lastFinish : transition.2.edge.finish = next := congrArg Edge.finish lastEdge
  have incoming :
      Chain.point transition.1.endpoints.2 =
        ⟨previous.x + transition.1.clock.upper * firstRay.x, previous.y + transition.1.clock.upper * firstRay.y⟩ := by
    rewrite [transition.1.endpoint_points.2, transition.1.edge.point_readback, firstStart, firstFinish]
    rfl
  have outgoing :
      Chain.point transition.2.endpoints.1 =
        ⟨point.x + transition.2.clock.lower * lastRay.x, point.y + transition.2.clock.lower * lastRay.y⟩ := by
    rewrite [transition.2.endpoint_points.1, transition.2.edge.point_readback, lastStart, lastFinish]
    rfl
  have positive : 0 < positionDeterminant firstRay lastRay := triangle.vertexMotion_positive vertex
  have meet := incoming.symm.trans ((congrArg Chain.point read.2.1).trans outgoing)
  have terminal := incomingParameter_eq_one previous point next _ _ positive meet
  have base : sources.jets.cornerPoint actual = point := by
    have readback : sources.jets.cornerPoint actual = Chain.point transition.1.endpoints.2 := read.1
    rewrite [readback, incoming, terminal]
    apply Point.ext <;> dsimp only [firstRay, displacement] <;> ring1
  have firstExact : sources.jets.incomingRay actual = scale firstWidth firstRay := by
    have readback : sources.jets.incomingRay actual = transition.1.ray := read.2.2.1
    rewrite [readback, transition.1.ray_eq_scale, firstStart, firstFinish]
    rfl
  have lastExact : sources.jets.outgoingRay actual = scale lastWidth lastRay := by
    have readback : sources.jets.outgoingRay actual = transition.2.ray := read.2.2.2
    rewrite [readback, transition.2.ray_eq_scale, lastStart, lastFinish]
    rfl
  change _ ∧ 0 < positionDeterminant (sources.jets.incomingRay actual) (sources.jets.outgoingRay actual)
  refine ⟨base, ?_⟩
  rewrite [firstExact, lastExact]
  have determinant : positionDeterminant (scale firstWidth firstRay) (scale lastWidth lastRay) =
      firstWidth * lastWidth * positionDeterminant firstRay lastRay := by
    dsimp only [positionDeterminant, scale]
    ring1
  exact (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
    (Arithmetic.sub_pos_direct transition.1.clock.ordered) (Arithmetic.sub_pos_direct transition.2.clock.ordered))
    positive).trans_eq determinant.symm

/-- The actual retained corner admission is an admission at the original triangle vertex. -/
theorem vertexCornerAdmitted (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (vertex : Fin 3) :
    metric.Admitted (triangle.vertex vertex) :=
  (triangle.vertexCornerGeometry region sources vertex).1 ▸
    cornerAdmitted sources.jets sources.admission (triangle.vertexCornerSlot region vertex)

/-- The original interior sector uses the exact retained outgoing and backwards incoming ray lengths. -/
def vertexSector (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (vertex : Fin 3) :
    Sector (metric.formAt (triangle.vertex vertex)) := by
  let slot := triangle.vertexCornerSlot region vertex
  let incoming := sources.jets.incomingRay slot
  let outgoing := sources.jets.outgoingRay slot
  have oriented : 0 < positionDeterminant outgoing (opposite incoming) :=
    (triangle.vertexCornerGeometry region sources vertex).2.trans_eq (by
      dsimp only [positionDeterminant, opposite]
      ring1)
  exact Sector.ofCorner (Metric.Corner.ofRays (metric.formAt (triangle.vertex vertex))
    (triangle.vertex vertex) outgoing (opposite incoming) oriented)

/-- The native sector keeps the actual original base and two exact original ray lengths. -/
theorem vertexSector_original (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (vertex : Fin 3) :
    let slot := triangle.vertexCornerSlot region vertex
    let sector := triangle.vertexSector region sources vertex
    sector.base = triangle.vertex vertex ∧ sector.corner.left = sources.jets.outgoingRay slot ∧
      sector.corner.right = opposite (sources.jets.incomingRay slot) := by
  unfold vertexSector
  dsimp only [Sector.ofCorner, Sector.corner]
  exact ⟨rfl, (Metric.Corner.ofRays_fields _ _ _ _ _).1, (Metric.Corner.ofRays_fields _ _ _ _ _).2.1⟩

/-- The grouped original corner reads the affine exterior at its original admitted vertex Gram form. -/
theorem cornerAtVertex_eq_affine (triangle : Triangle) (region : Region triangle.boundaryLoop)
    {sources : PeriodSources region metric metricDepth} (observed : PeriodObservation sources periodDepth nativeDepth)
    (vertex : Fin 3) :
    let slot := triangle.vertexCornerSlot region vertex
    triangle.cornerAtVertex region observed vertex =
      (metric.formAt (triangle.vertex vertex)).affineCornerReading observed.grid observed.clock
        (sources.jets.incomingRay slot) (sources.jets.outgoingRay slot) := by
  dsimp only
  rw [triangle.cornerAtVertex_readback, observed.cornerAtInTurns_eq_affine,
    (triangle.vertexCornerGeometry region sources vertex).1]

/-- Elect the period floor of the two complementary original turns at a triangle vertex. -/
def vertexSectorPeriodDepth (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (vertex : Fin 3)
    (canonical : Source 1) (domain : Interval.Bounds) (radius : Rational) : Nat :=
  let slot := triangle.vertexCornerSlot region vertex
  Sector.complementaryPeriodDepth (metric.formAt (triangle.vertex vertex))
    (sources.jets.incomingRay slot) (sources.jets.outgoingRay slot)
    (triangle.vertexCornerGeometry region sources vertex).2 canonical domain radius

/-- Pay the grouped measured corner against the actual interior sector on any sufficient shared clock.

The source-clock geometry certifies the same original point and both
original rays. The selected period grid and observed clock keep the exact
normalization of the measured exterior contribution.
-/
@[noinline] def vertexSectorClockCutoff (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (vertex : Fin 3)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1) (covered : domain.Contains (metric.formAt (triangle.vertex vertex)).determinant)
    (radius : Rational) (radiusPositive : 0 < radius) (grid : Quadrature)
    (finerGrid : triangle.vertexSectorPeriodDepth region sources vertex canonical domain radius ≤ grid.depth) :
    {depth : Nat // ∀ {periodDepth nativeDepth : Nat}
      (observed : PeriodObservation sources periodDepth nativeDepth), observed.grid = grid →
      depth ≤ observed.clock.depth →
        Fraction.abs ((1 / 2 - (readBoundary (triangle := triangle) observed).corner vertex) -
          (triangle.vertexSector region sources vertex).affineReading grid observed.clock) ≤ radius} := by
  let slot := triangle.vertexCornerSlot region vertex
  let form := metric.formAt (triangle.vertex vertex)
  let incoming := sources.jets.incomingRay slot
  let outgoing := sources.jets.outgoingRay slot
  let cutoff := Sector.complementaryClockCutoff form (triangle.vertexCornerAdmitted region sources vertex).2
    incoming outgoing (triangle.vertexCornerGeometry region sources vertex).2
    canonical domain domainPositive unit covered radius radiusPositive grid finerGrid
  refine ⟨cutoff.val, ?_⟩
  intro periodDepth nativeDepth observed original finer
  have raw := triangle.vertexSector_original region sources vertex
  rw [readBoundary_corner, triangle.cornerAtVertex_eq_affine, original]
  change Fraction.abs ((1 / 2 - form.affineCornerReading grid observed.clock incoming outgoing) -
    form.affineCornerReading grid observed.clock (triangle.vertexSector region sources vertex).corner.left
      (triangle.vertexSector region sources vertex).corner.right) ≤ radius
  rw [raw.2.1, raw.2.2]
  exact cutoff.property observed.clock finer

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
