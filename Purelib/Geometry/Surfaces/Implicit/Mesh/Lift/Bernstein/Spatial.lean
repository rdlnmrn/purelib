module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original spatial error of the polynomial sections

The observed quadratic has exact vertex and midpoint coefficients from
the original lift. The spatial error accounts for the correction of each
middle Bernstein control before applying the nonnegative basis weights.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Rational.Bernstein
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Bounds.Abs (abs_of_nonnegative)
open Fraction.Order.Arithmetic (abs_nonneg_direct add_le_add_direct mul_le_mul_of_nonneg_left_direct
  mul_le_mul_of_nonneg_right_direct mul_nonneg_direct pow_le_pow_direct pow_nonneg_direct
  sq_nonneg_direct sub_nonneg_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

namespace BernsteinFace

/-- The last two original convex coefficients give the Bernstein parameter. -/
public def parameter (weights : FaceLift.ConvexWeights) : Fin 2 → Rational :=
  Fin.cases (weights.val 1) (fun _ => weights.val 2)

/-- Read the normalized parameter in the same original coordinate order. -/
public theorem parameter_coordinates (point : FaceLift.ConvexWeights) :
    parameter point 0 = point.val 1 ∧ parameter point 1 = point.val 2 := by
  unfold parameter
  exact ⟨rfl, rfl⟩

/-- The last two coefficients of the same normalized parameter lie in the standard triangle. -/
public theorem parameter_inside (point : FaceLift.ConvexWeights) :
    0 ≤ parameter point 0 ∧ 0 ≤ parameter point 1 ∧ parameter point 0 + parameter point 1 ≤ 1 := by
  refine ⟨point.property.1 1, point.property.1 2, ?_⟩
  have total := point.property.2
  rw [sumFin_succ, sumFin_succ, sumFin_succ] at total
  change point.val 0 + (point.val 1 + (point.val 2 + 0)) = 1 at total
  rw [add_zero] at total
  have rest : point.val 1 + point.val 2 ≤ point.val 1 + point.val 2 := le_rfl
  have bound := add_le_add_direct (point.property.1 0) rest
  rw [zero_add] at bound
  exact bound.trans_eq total

/-- Retain the exact convex weights of this original node lift. -/
private def nodeWeights (node : FaceLift prepared face weights) : FaceLift.ConvexWeights := by
  refine ⟨weights, (fun slot => node.weights_eq slot ▸ node.coordinates.property.1 slot), ?_⟩
  rw [← sumFin_congr node.weights_eq]
  exact node.coordinates.property.2.1

/-- Read one original node against the reference sample on the same original face.

The positional uniqueness theorem transports the modulus from the
seed's reweighting to the node's retained original sample.
-/
private theorem node_gap_le (seed : FaceLift prepared face weights) (point : FaceLift.ConvexWeights)
    {queryDepth nodeDepth : Nat} (query : (seed.withWeights point).CrossingSample queryDepth)
    {nodeWeight : Fin 3 → Rational} {node : FaceLift prepared face nodeWeight}
    (sample : node.CrossingSample nodeDepth) (spatialDepth : Nat)
    (nodeLater : spatialDepth ≤ nodeDepth) (queryLater : spatialDepth ≤ queryDepth)
    (near : FaceLift.weightGap (nodeWeights node) point ≤ 5 * (1 / 2 : Rational) ^ spatialDepth)
    (axis : Fin 3) :
    ratAbs (sample.point axis - query.point axis) ≤ seed.spatialRate axis * (1 / 2 : Rational) ^ spatialDepth := by
  let reweighted := seed.withWeights (nodeWeights node)
  let original := reweighted.crossingSample nodeDepth
  have same : sample.point axis = original.point axis :=
    (sample.sample_eq axis).trans ((congrArg (fun point => spatialCoordinate point axis)
      (node.sample_eq_of_linearPosition_eq reweighted rfl nodeDepth)).trans (original.sample_eq axis).symm)
  rw [same]
  exact FaceLift.spatialPointGap_le_halfPower original query spatialDepth nodeLater queryLater near axis

/-- The exact corrected side control uses the actual two endpoint and midpoint coordinate readings. -/
public theorem midpointCoordinate (first middle last : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (Triangle.midpointControl first middle last) axis =
      2 * spatialCoordinate middle axis + -(1 / 2) * (spatialCoordinate first axis + spatialCoordinate last axis) := by
  have all : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
  rcases all axis with h | h | h <;> subst axis <;>
    rw [Triangle.midpointControl_coordinates] <;> rfl

/-- Pay one coordinate by the six original observations and their exact corrected Bernstein controls. -/
private theorem interpolant_gap (controls : Triangle.Quadratic) (midpoints : Fin 3 → Vector3 Rational)
    (corrected : ∀ slot, controls.sides.get slot =
      Triangle.midpointControl (controls.vertices.get slot) (midpoints slot)
        (controls.vertices.get (Corner.nextPosition slot)))
    (point : FaceLift.ConvexWeights) (axis : Fin 3) (reference radius : Rational)
    (vertices : ∀ slot, ratAbs (spatialCoordinate (controls.vertices.get slot) axis - reference) ≤ radius)
    (middles : ∀ slot, ratAbs (spatialCoordinate (midpoints slot) axis - reference) ≤ radius) :
    ratAbs (spatialCoordinate (controls.position (parameter point)) axis - reference) ≤ 3 * radius := by
  let read := fun value => spatialCoordinate value axis
  have radiusNonnegative := (abs_nonneg_direct (read (controls.vertices.get 0) - reference)).trans (vertices 0)
  have vertexBound (slot : Fin 3) : ratAbs (read (controls.vertices.get slot) - reference) ≤ 3 * radius :=
    (vertices slot).trans ((one_mul radius).symm.trans_le
      (mul_le_mul_of_nonneg_right_direct (by decide +kernel) radiusNonnegative))
  have sideBound (slot : Fin 3) : ratAbs (read (controls.sides.get slot) - reference) ≤ 3 * radius := by
    dsimp only [read]
    rw [corrected slot, midpointCoordinate]
    exact Triangle.midpointControl_component_gap_le _ _ _ _ _ (vertices slot) (middles slot)
      (vertices (Corner.nextPosition slot))
  have same : spatialCoordinate (controls.position (parameter point)) axis =
      controls.component read (parameter point) := by
    have all : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
    rcases all axis with h | h | h <;> subst axis <;>
      rw [controls.position_eval] <;> exact controls.coordinate_eval _ _
  rw [same]
  have inside := parameter_inside point
  exact controls.component_gap_le read _ inside.1 inside.2.1 inside.2.2 _ _ vertexBound sideBound

/-- The retained quadratic has a uniform coordinate error against an arbitrary original lifted face parameter.

The existing spatial rate pays all six nodes at unit parameter scale.
Using the exact retained sample at the query parameter keeps the
polynomial surrogate and original implicit observation distinct.
-/
public theorem position_gap_le {depth queryDepth : Nat} (chart : BernsteinFace prepared face depth)
    (seed : FaceLift prepared face weights) (point : FaceLift.ConvexWeights)
    (query : (seed.withWeights point).CrossingSample queryDepth) (axis : Fin 3) :
    ratAbs (spatialCoordinate (chart.controls.position (parameter point)) axis - query.point axis) ≤
      3 * seed.spatialRate axis := by
  let middle := fun slot =>
    (⟨(chart.midpoints.get slot).point 0, (chart.midpoints.get slot).point 1,
      (chart.midpoints.get slot).point 2⟩ : Vector3 Rational)
  have rawGap {nodeWeight : Fin 3 → Rational} {node : FaceLift prepared face nodeWeight}
      (sample : node.CrossingSample depth) :
      ratAbs (sample.point axis - query.point axis) ≤ seed.spatialRate axis := by
    have near : FaceLift.weightGap (nodeWeights node) point ≤ 5 * (1 / 2 : Rational) ^ 0 :=
      (FaceLift.weightGap_le_two _ _).trans (by decide +kernel)
    have pay := node_gap_le seed point query sample 0 (Nat.zero_le _) (Nat.zero_le _) near axis
    rw [pow_zero, mul_one] at pay
    exact pay
  refine interpolant_gap chart.controls middle chart.side_eq point axis (query.point axis) _ ?_ ?_
  · intro slot
    rw [chart.vertex_eq, spatialCoordinate_assembled]
    exact rawGap (chart.vertices.get slot)
  · intro slot
    dsimp only [middle]
    rw [spatialCoordinate_assembled]
    exact rawGap (chart.midpoints.get slot)

/-- At depth zero use the whole source triangle, and otherwise contract it toward the original anchor.

Both parameter vectors refer to the same three original face vertices.
The returned weights give the actual affine subtriangle parameter and are
used to evaluate the original normalized lift.
-/
public def subtriangleWeights (anchor : FaceLift.ConvexWeights) (depth : Nat)
    (point : FaceLift.ConvexWeights) : FaceLift.ConvexWeights := by
  let scale := (1 / 2 : Rational) ^ depth
  have nonnegative : 0 ≤ scale := pow_nonneg_direct (by decide +kernel) _
  have upper : scale ≤ 1 := by
    have paid := pow_le_pow_direct (show (0 : Rational) ≤ 1 / 2 by decide +kernel)
      (show (1 / 2 : Rational) ≤ 1 by decide +kernel) depth
    rw [one_pow] at paid
    exact paid
  refine ⟨fun slot => (1 - scale) * anchor.val slot + scale * point.val slot, ?_, ?_⟩
  · intro slot
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).le.trans
      (add_le_add_direct (mul_nonneg_direct (sub_nonneg_direct upper) (anchor.property.1 slot))
        (mul_nonneg_direct nonnegative (point.property.1 slot)))
  · rw [sumFin_add, sumFin_mul_left, sumFin_mul_left, anchor.property.2, point.property.2]
    ring1

/-- Each actual mapped parameter coefficient is its affine combination of the two original coefficients. -/
public theorem subtriangleWeights_apply (anchor : FaceLift.ConvexWeights) (depth : Nat)
    (point : FaceLift.ConvexWeights) (slot : Fin 3) :
    (subtriangleWeights anchor depth point).val slot =
      (1 - (1 / 2 : Rational) ^ depth) * anchor.val slot + (1 / 2 : Rational) ^ depth * point.val slot := by
  unfold subtriangleWeights
  rfl

/-- The common original barycentric contraction pays every pair of local triangle parameters. -/
public theorem subtriangle_gap_le (anchor first last : FaceLift.ConvexWeights) (depth : Nat) :
    FaceLift.weightGap (subtriangleWeights anchor depth first) (subtriangleWeights anchor depth last) ≤
      5 * (1 / 2 : Rational) ^ depth := by
  let scale := (1 / 2 : Rational) ^ depth
  have nonnegative : 0 ≤ scale := pow_nonneg_direct (by decide +kernel) _
  have term (slot : Fin 3) :
      ratAbs ((subtriangleWeights anchor depth first).val slot - (subtriangleWeights anchor depth last).val slot) =
        scale * ratAbs (first.val slot - last.val slot) := by
    have gap : (subtriangleWeights anchor depth first).val slot - (subtriangleWeights anchor depth last).val slot =
        scale * (first.val slot - last.val slot) := by
      dsimp only [subtriangleWeights, scale]
      ring1
    rw [gap, Bounds.Abs.abs_mul_direct, abs_of_nonnegative nonnegative]
  rw [FaceLift.weightGap_eq, sumFin_congr term, sumFin_mul_left, ← FaceLift.weightGap_eq]
  exact (mul_le_mul_of_nonneg_left_direct (FaceLift.weightGap_le_two first last) nonnegative).trans_eq
    (mul_comm scale 2) |>.trans (mul_le_mul_of_nonneg_right_direct (by decide +kernel) nonnegative)

/-- The local Bernstein vertex has its unit mass at the actual indicated slot. -/
public def subtriangleVertex (slot : Fin 3) : FaceLift.ConvexWeights := by
  refine ⟨(fun index => if index = slot then 1 else 0), ?_, ?_⟩
  · intro index
    change 0 ≤ (if index = slot then (1 : Rational) else 0)
    split <;> decide +kernel
  · exact sumFin_ite_eq slot (fun _ => (1 : Rational))

/-- The local Bernstein edge midpoint lies halfway from the given cyclic vertex to the next. -/
public def subtriangleMidpoint (slot : Fin 3) : FaceLift.ConvexWeights :=
  subtriangleWeights (subtriangleVertex slot) 1 (subtriangleVertex (Corner.nextPosition slot))

/-- The local vertex parameter reads the same standard coordinates as the directed side's start. -/
public theorem subtriangleVertex_parameter (slot : Fin 3) (axis : Fin 2) :
    parameter (subtriangleVertex slot) axis = Triangle.edgePoint slot 0 axis := by
  have allSlots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have allAxes : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases allSlots slot with h | h | h <;> subst slot <;>
    rcases allAxes axis with h | h <;> subst axis <;> decide +kernel

/-- The local midpoint parameter reads the same standard coordinates as the directed half clock. -/
public theorem subtriangleMidpoint_parameter (slot : Fin 3) (axis : Fin 2) :
    parameter (subtriangleMidpoint slot) axis = Triangle.edgePoint slot (1 / 2) axis := by
  have allSlots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have allAxes : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases allSlots slot with h | h | h <;> subst slot <;>
    rcases allAxes axis with h | h <;> subst axis <;> decide +kernel

set_option genInjectivity false in
/-- The six retained implicit crossings of a barycentric subtriangle of one original physical face.

Both parameter mapping and finite bracket depth belong to the original
lift. Vertex and midpoint observations are stored once at their exact
contracted parameters.
-/
public structure Subtriangle (seed : FaceLift prepared face weights)
    (anchor : FaceLift.ConvexWeights) (depth : Nat) (clockDepth : Nat := depth) where
  /-- The three actual original brackets and samples at the mapped local vertices. -/
  vertices : DependentVector (fun slot =>
    (seed.withWeights (subtriangleWeights anchor depth (subtriangleVertex slot))).CrossingSample clockDepth)
  /-- The three actual original brackets and samples at the mapped local midpoints. -/
  midpoints : DependentVector (fun slot =>
    (seed.withWeights (subtriangleWeights anchor depth (subtriangleMidpoint slot))).CrossingSample clockDepth)

namespace Subtriangle

variable {seed : FaceLift prepared face weights} {anchor : FaceLift.ConvexWeights} {depth clockDepth : Nat}

/-- Sample each original node once at the selected common spatial and bracket depth. -/
public def ofLift (seed : FaceLift prepared face weights) (anchor : FaceLift.ConvexWeights)
    (depth : Nat) (clockDepth : Nat := depth) : Subtriangle seed anchor depth clockDepth :=
  ⟨DependentVector.ofFn (fun slot =>
      (seed.withWeights (subtriangleWeights anchor depth (subtriangleVertex slot))).crossingSample clockDepth),
    DependentVector.ofFn (fun slot =>
      (seed.withWeights (subtriangleWeights anchor depth (subtriangleMidpoint slot))).crossingSample clockDepth)⟩

/-- Assemble three stored coordinate readings into the original spatial vector. -/
private def assemble (point : Fin 3 → Rational) : Vector3 Rational := ⟨point 0, point 1, point 2⟩

/-- Form the interpolating controls from the same six actual subtriangle observations. -/
public def controls (saved : Subtriangle seed anchor depth clockDepth) : Triangle.Quadratic :=
  let vertex := vectorOfFn fun slot => assemble (saved.vertices.get slot).point
  ⟨vertex, vectorOfFn (fun slot => Triangle.midpointControl (vertex.get slot)
    (assemble (saved.midpoints.get slot).point) (vertex.get (Corner.nextPosition slot)))⟩

/-- Each vertex control reads its original cached crossing. -/
public theorem vertex_eq (saved : Subtriangle seed anchor depth clockDepth) (slot : Fin 3) :
    saved.controls.vertices.get slot =
      ⟨(saved.vertices.get slot).point 0, (saved.vertices.get slot).point 1, (saved.vertices.get slot).point 2⟩ := by
  unfold controls
  exact vectorOfFn_apply (fun slot => assemble (saved.vertices.get slot).point) slot

/-- Each corrected local side reads the cached original midpoint and its two cached endpoint controls. -/
public theorem side_eq (saved : Subtriangle seed anchor depth clockDepth) (slot : Fin 3) :
    saved.controls.sides.get slot =
      Triangle.midpointControl (saved.controls.vertices.get slot)
        ⟨(saved.midpoints.get slot).point 0, (saved.midpoints.get slot).point 1, (saved.midpoints.get slot).point 2⟩
        (saved.controls.vertices.get (Corner.nextPosition slot)) := by
  let vertex := vectorOfFn fun slot => assemble (saved.vertices.get slot).point
  unfold controls
  exact vectorOfFn_apply (fun slot => Triangle.midpointControl (vertex.get slot)
    (assemble (saved.midpoints.get slot).point) (vertex.get (Corner.nextPosition slot))) slot

/-- The interpolating map's error shrinks uniformly across the whole local subtriangle.

Every query is lifted at its actual contracted barycentric location.
Its original bracket may be refined later; the six cached observations
already use the selected spatial depth.
-/
public theorem position_gap_le_of_depths (saved : Subtriangle seed anchor depth clockDepth)
    (point : FaceLift.ConvexWeights)
    {queryDepth : Nat} (query : (seed.withWeights (subtriangleWeights anchor depth point)).CrossingSample queryDepth)
    (nodeLater : depth ≤ clockDepth) (queryLater : depth ≤ queryDepth) (axis : Fin 3) :
    ratAbs (spatialCoordinate (saved.controls.position (parameter point)) axis - query.point axis) ≤
      3 * (seed.spatialRate axis * (1 / 2 : Rational) ^ depth) := by
  let middle := fun slot => assemble (saved.midpoints.get slot).point
  refine interpolant_gap saved.controls middle saved.side_eq point axis (query.point axis) _ ?_ ?_
  · intro slot
    rw [saved.vertex_eq, spatialCoordinate_assembled]
    exact FaceLift.spatialPointGap_le_halfPower (saved.vertices.get slot) query depth nodeLater queryLater
      (subtriangle_gap_le anchor (subtriangleVertex slot) point depth) axis
  · intro slot
    dsimp only [middle, assemble]
    rw [spatialCoordinate_assembled]
    exact FaceLift.spatialPointGap_le_halfPower (saved.midpoints.get slot) query depth nodeLater queryLater
      (subtriangle_gap_le anchor (subtriangleMidpoint slot) point depth) axis

/-- At the original common-depth policy every node already meets the spatial cutoff. -/
public theorem position_gap_le (saved : Subtriangle seed anchor depth) (point : FaceLift.ConvexWeights)
    {queryDepth : Nat} (query : (seed.withWeights (subtriangleWeights anchor depth point)).CrossingSample queryDepth)
    (queryLater : depth ≤ queryDepth) (axis : Fin 3) :
    ratAbs (spatialCoordinate (saved.controls.position (parameter point)) axis - query.point axis) ≤
      3 * (seed.spatialRate axis * (1 / 2 : Rational) ^ depth) :=
  saved.position_gap_le_of_depths point query (Nat.le_refl _) queryLater axis

end Subtriangle

/-- Select the common barycentric and clock refinement from the requested squared position error. -/
public def subtriangleDepth (seed : FaceLift prepared face weights) (targetSq : Rational) : Nat :=
  firstQuarterBelow (9 * seed.spatialRateSq) 0 targetSq

/-- The selected stage pays every original coordinate of the polynomial-to-lift comparison.

The target is a squared coordinate error. The same finite selection
pays all three ambient axes and any later retained original bracket at
the actual contracted query parameter.
-/
public theorem Subtriangle.position_gap_sq_lt {seed : FaceLift prepared face weights}
    {anchor point : FaceLift.ConvexWeights} {targetSq : Rational} (positive : 0 < targetSq)
    (saved : Subtriangle seed anchor (subtriangleDepth seed targetSq)) {queryDepth : Nat}
    (query :
      (seed.withWeights (subtriangleWeights anchor (subtriangleDepth seed targetSq) point)).CrossingSample queryDepth)
    (queryLater : subtriangleDepth seed targetSq ≤ queryDepth) (axis : Fin 3) :
    (spatialCoordinate (saved.controls.position (parameter point)) axis - query.point axis) ^ 2 < targetSq := by
  let depth := subtriangleDepth seed targetSq
  let scale := (1 / 2 : Rational) ^ depth
  let error := spatialCoordinate (saved.controls.position (parameter point)) axis - query.point axis
  have paid : ratAbs error ≤ 3 * (seed.spatialRate axis * scale) := saved.position_gap_le point query queryLater axis
  have squared := pow_le_pow_direct (abs_nonneg_direct error) paid 2
  rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct, Fraction.Field.mul_pow_direct] at squared
  have axisPaid := mul_le_mul_of_nonneg_left_direct
    (mul_le_mul_of_nonneg_right_direct (seed.spatialRate_sq_le axis) (sq_nonneg_direct scale))
    (sq_nonneg_direct (3 : Rational))
  have range : error ^ 2 ≤ (9 * seed.spatialRateSq) * scale ^ 2 := by
    refine squared.trans (axisPaid.trans_eq ?_)
    ring1
  have square : quarterRadius (9 * seed.spatialRateSq) depth = (9 * seed.spatialRateSq) * scale ^ 2 := by
    dsimp only [scale]
    rw [quarterRadius_eq_mul_pow, show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel,
      Fraction.Field.mul_pow_direct, pow_two]
  have nonnegative := mul_nonneg_direct (show (0 : Rational) ≤ 9 by decide +kernel) seed.spatialRateSq_nonnegative
  exact ((range.trans_eq square.symm).trans_lt
    (firstQuarterBelow_accurate (9 * seed.spatialRateSq) nonnegative 0 targetSq positive))

end BernsteinFace

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
