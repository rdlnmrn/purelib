module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Transition
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.FirstOrder
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Multivariate.Composition
public import Purelib.Data.Gaussian.Cast
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
public import Purelib.Data.Vector.Dependent
import Purelib.Topology.Surface.Triangulation.Link

/-! # Original paired chart transitions and compatible metric checks on mesh seams -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Surfaces.Atlas (Transition)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}

variable (mesh : Mesh original charts vertices faces)

/-- Select the original chart of the indicated orientation of the same internal edge. -/
@[expose] public def seamChart (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool) : Fin rootFaces :=
  mesh.source (mesh.surface.incidence.corner (.interior edge reverse)).face

/-- The actual supplied overlap map on the two original charts of this internal edge. -/
public abbrev SeamChange (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool := false) :=
  {map : RationalMap // charts.Overlap (mesh.seamChart edge reverse) (mesh.seamChart edge (!reverse)) map}

/-- The original point on the indicated side of the selected internal edge. -/
@[expose] public def seamPoint (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool) (time : Rational) :
    Purelib.Geometry.Plane.Point Rational :=
  let corner := mesh.surface.incidence.corner (.interior edge reverse)
  (mesh.triangles corner.face).edge corner.position time

/-- The supplied original overlap map reads the paired occurrence at its checked seam clock.

The original source and target parameter points belong to their actual
chart triangles. Their equality in the physical surface gives the map
domain and exact target coordinates at the paired point.
-/
public theorem seamChange_point (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (change : mesh.SeamChange edge reverse)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let paired := mesh.clock (mesh.surface.incidence.corner (.interior edge reverse)) time
    change.val.Defined (mesh.seamPoint edge reverse time) ∧
      change.val.eval (mesh.seamPoint edge reverse time) = mesh.seamPoint edge (!reverse) paired := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let last := mesh.surface.incidence.corner (.interior edge (!reverse))
  let paired := mesh.clock first time
  have mates : mesh.surface.incidence.mate first = some last :=
    mesh.surface.incidence.mate_internal_corner edge reverse
  have within := mesh.clock_bounds first last mates time lower upper
  have firstInside := mesh.contained first.face (mesh.seamPoint edge reverse time)
    ((mesh.triangles first.face).edge_contains first.position time lower upper)
  have lastInside := mesh.contained last.face (mesh.seamPoint edge (!reverse) paired)
    ((mesh.triangles last.face).edge_contains last.position paired within.1 within.2)
  exact Transition.at_meeting change.property (charts.chart (mesh.seamChart edge (!reverse))) firstInside lastInside
    (mesh.clock_agrees first last mates time lower upper)

/-- The scalar overlap clock is the original map followed by the target edge's affine coordinate.

The chart transition acts on the actual source edge parameterization.
The result is one rational polynomial quotient in the original edge time.
-/
public def seamClockProgram (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (change : mesh.SeamChange edge reverse) :
    RationalPolynomial :=
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let last := mesh.surface.incidence.corner (.interior edge (!reverse))
  let native := mesh.triangles first.face
  let target := mesh.triangles last.face
  let project := (target.edgeClockMap last.position).x
  RationalMap.Affine.onRay (project.compose (environment change.val))
    (native.vertex first.position) (native.edgeDirection first.position)

/-- The rational program is defined on the original unit clock and recovers the exact checked counterpart time.

The proof uses the original chart transition and paired physical point.
The target coordinate is the actual affine parameter of its directed edge.
-/
public theorem seamClockProgram_original (edge : Fin mesh.owner.internalEdges.length)
    (reverse : Bool) (change : mesh.SeamChange edge reverse) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let program := mesh.seamClockProgram edge reverse change
    let first := mesh.surface.incidence.corner (.interior edge reverse)
    program.Defined (ofCoordinate time) ∧ program.eval (ofCoordinate time) = ⟨mesh.clock first time, 0⟩ := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let last := mesh.surface.incidence.corner (.interior edge (!reverse))
  let native := mesh.triangles first.face
  let target := mesh.triangles last.face
  let project := (target.edgeClockMap last.position).x
  let base := native.vertex first.position
  let direction := native.edgeDirection first.position
  let paired := mesh.clock first time
  let point := RationalMap.Affine.rayPoint base direction time
  have samePoint : mesh.seamPoint edge reverse time = point := native.edge_ray first.position time
  have mapped := mesh.seamChange_point edge reverse change time lower upper
  rw [samePoint] at mapped
  have projectedPoint : project.Defined (environment (change.val.eval point)) :=
    (target.edgeClockMap_defined last.position (change.val.eval point)).1
  have coordinate (index : Fin 2) :
      (environment change.val index).eval (environment point) =
        environment (change.val.eval point) index :=
    (change.val.coordinate_eval point index).symm
  have projected : project.Defined (fun index => (environment change.val index).eval (environment point)) :=
    project.defined_congr _ _ (fun index => (coordinate index).symm) projectedPoint
  have domains := change.val.coordinate_defined point mapped.1
  have definition : (project.compose (environment change.val)).Defined (environment point) :=
    project.defined_compose _ _ domains projected
  have defined := (RationalMap.Affine.onRay_defined (project.compose (environment change.val)) base direction time).mpr
    definition
  refine ⟨defined, ?_⟩
  change (RationalMap.Affine.onRay (project.compose (environment change.val)) base direction).eval
    (ofCoordinate time) = (⟨paired, 0⟩ : Canonical)
  rw [RationalMap.Affine.onRay_eval _ _ _ _ definition,
    project.eval_compose _ _ domains projected, project.eval_congr _ _ coordinate, mapped.2]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (target.edgeClockMap_edge last.position paired)

/-- The two original oriented seam clocks recover every actual unit time on their corresponding sides.

The original mate traversal matches the same physical point. The original
chart inverse and the directed affine edge recover its parameter.
-/
public theorem seamClock_inverse (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let first := mesh.surface.incidence.corner (.interior edge reverse)
    let final := mesh.surface.incidence.corner (.interior edge (!reverse))
    mesh.clock final (mesh.clock first time) = time := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let final := mesh.surface.incidence.corner (.interior edge (!reverse))
  let paired := mesh.clock first time
  let direct := mesh.clock final paired
  let originalTriangle := mesh.triangles first.face
  let originalChart := charts.chart (mesh.source first.face)
  have mate : mesh.surface.incidence.mate first = some final :=
    mesh.surface.incidence.mate_internal_corner edge reverse
  have reverseMate := mesh.surface.incidence.mate_twice first final mate
  have joined := mesh.clock_bounds first final mate time lower upper
  have returned := mesh.clock_bounds final first reverseMate paired joined.1 joined.2
  have meeting := (mesh.clock_agrees first final mate time lower upper).trans
    (mesh.clock_agrees final first reverseMate paired joined.1 joined.2)
  let left := originalTriangle.edge first.position time
  let right := originalTriangle.edge first.position direct
  have leftInside := mesh.contained first.face left (originalTriangle.edge_contains first.position time lower upper)
  have rightInside :=
    mesh.contained first.face right (originalTriangle.edge_contains first.position direct returned.1 returned.2)
  have same : left = right := (originalChart.coordinates_position left leftInside).symm.trans
    ((congrArg (charts.coordinates (mesh.source first.face)) meeting).trans
      (originalChart.coordinates_position right rightInside))
  have aligned := congrArg (fun point => ((originalTriangle.edgeClockMap first.position).eval point).x) same
  exact (originalTriangle.edgeClockMap_edge first.position direct).symm.trans
    (aligned.symm.trans (originalTriangle.edgeClockMap_edge first.position time))

/-- Every unit time on the actual target side has a retained source value of the rational seam clock. -/
public def seamClockProgram_preimage (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (change : mesh.SeamChange edge reverse)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    { original : Rational // 0 ≤ original ∧ original ≤ 1 ∧
      (mesh.seamClockProgram edge reverse change).eval (ofCoordinate original) = ⟨time, 0⟩ } := by
  let final := mesh.surface.incidence.corner (.interior edge (!reverse))
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let original := mesh.clock final time
  have mate : mesh.surface.incidence.mate final = some first :=
    mesh.surface.incidence.mate_twice first final (mesh.surface.incidence.mate_internal_corner edge reverse)
  have inside := mesh.clock_bounds final first mate time lower upper
  have mapped := (mesh.seamClockProgram_original edge reverse change original inside.1 inside.2).2
  have inverse : mesh.clock first original = time := by
    simpa only [Bool.not_not] using mesh.seamClock_inverse edge (!reverse) time lower upper
  have aligned := congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) inverse
  exact ⟨original, inside.1, inside.2, mapped.trans aligned⟩

/-- Prepare a positive denominator floor for the actual paired-edge clock from its given unit range.

The original chart map supplies definedness at every paired point. Its
retained clock always lies in the unit interval, so Euclidean reduction
computes the denominator floor without a separate caller-supplied margin.
-/
@[noinline] public def prepareSeamClock (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (change : mesh.SeamChange edge reverse) :
    (mesh.seamClockProgram edge reverse change).ReducedFloor ⟨0, 1, by decide +kernel⟩ 1 :=
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let final := mesh.surface.incidence.corner (.interior edge (!reverse))
  let mates : mesh.surface.incidence.mate first = some final :=
    mesh.surface.incidence.mate_internal_corner edge reverse
  (mesh.seamClockProgram edge reverse change).reducedFloor ⟨0, 1, by decide +kernel⟩ 1
    (fun t inside => (mesh.seamClockProgram_original edge reverse change t inside.1 inside.2).1)
    (fun t inside => by
      rw [(mesh.seamClockProgram_original edge reverse change t inside.1 inside.2).2]
      have range := mesh.clock_bounds first final mates t inside.1 inside.2
      exact (Purelib.Data.Rat.Fraction.Order.Arithmetic.pow_le_pow_direct range.1 range.2 2).trans_eq
        (by decide +kernel))

/-- The checked positive floor and secant bounds of the actual oriented rational seam clock. -/
public abbrev SeamClockRates (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (change : mesh.SeamChange edge reverse) :=
  (floor : (mesh.seamClockProgram edge reverse change).ReducedFloor ⟨0, 1, by decide +kernel⟩ 1) ×
    RationalPolynomial.FirstOrderBounds floor

/-- Compute the original paired clock's slope and quadratic remainder from its retained floor.

The selected original chart map and edge remain the owners of both rates.
All values and first derivatives concern its exact rational clock program.
-/
@[noinline] public def prepareSeamClockRates (edge : Fin mesh.owner.internalEdges.length)
    (reverse : Bool) (change : mesh.SeamChange edge reverse) : mesh.SeamClockRates edge reverse change :=
  let floor := mesh.prepareSeamClock edge reverse change
  ⟨floor, floor.firstOrderBounds
    (fun time inside => (mesh.seamClockProgram_original edge reverse change time inside.1 inside.2).1)⟩

/-- The stored secant bound controls two actual values of the original oriented mate clock. -/
public theorem seamClock_difference_le (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool)
    (change : mesh.SeamChange edge reverse)
    {floor : (mesh.seamClockProgram edge reverse change).ReducedFloor ⟨0, 1, by decide +kernel⟩ 1}
    (rates : RationalPolynomial.FirstOrderBounds floor)
    (first last : Rational) (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    let corner := mesh.surface.incidence.corner (.interior edge reverse)
    Purelib.Data.Rat.Fraction.abs (mesh.clock corner first - mesh.clock corner last) ≤
      rates.slope * Purelib.Data.Rat.Fraction.abs (first - last) := by
  have estimate := rates.difference first last firstInside lastInside
  rw [(mesh.seamClockProgram_original edge reverse change first firstInside.1 firstInside.2).2,
    (mesh.seamClockProgram_original edge reverse change last lastInside.1 lastInside.2).2] at estimate
  exact estimate

/-- Check the selected original metric on this original paired chart overlap. -/
public def prepareSeamMetric (edge : Fin mesh.owner.internalEdges.length) (change : mesh.SeamChange edge) :=
  charts.prepareMetricOverlap (mesh.seamChart edge false) (mesh.seamChart edge true) change.property

/-- The bounded comparison retains the literal pullback from the other original chart of the seam. -/
public theorem prepareSeamMetric_pullback (edge : Fin mesh.owner.internalEdges.length) (change : mesh.SeamChange edge) :
    (mesh.prepareSeamMetric edge change).1 =
      Field.Pullback.ofMap (charts.observed (mesh.seamChart edge true)) (RationalMap.Expressions.ofMap change.val) :=
  charts.prepareMetricOverlap_pullback _ _ change.property

/-- Exact agreement of the three original coefficients on the literal pullback for this paired edge. -/
public abbrev SeamMetricIdentity (edge : Fin mesh.owner.internalEdges.length) (change : mesh.SeamChange edge) :=
  Field.CoefficientIdentities (charts.observed (mesh.seamChart edge false))
    (Field.Pullback.ofMap (charts.observed (mesh.seamChart edge true))
      (RationalMap.Expressions.ofMap change.val)).source

/-- Retain the exact attempts for every paired edge of the current checked mesh.

Each row uses the given original overlap map and the selected original
metric fields. An unmatched symbolic coefficient remains in that row.
-/
public def prepareSeamMetrics (changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge) :
    DependentVector (fun edge => type_of% (mesh.prepareSeamMetric edge (changes edge))) :=
  DependentVector.ofFn fun edge => mesh.prepareSeamMetric edge (changes edge)

/-- The stored row belongs to this exact original paired edge and its submitted overlap map. -/
public theorem prepareSeamMetrics_original
    (changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge)
    (edge : Fin mesh.owner.internalEdges.length) :
    (mesh.prepareSeamMetrics changes).get edge = mesh.prepareSeamMetric edge (changes edge) :=
  DependentVector.ofFn_get _ edge

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
