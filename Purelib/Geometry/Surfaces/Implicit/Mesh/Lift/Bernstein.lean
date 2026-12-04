module

public import Purelib.Approximation.Rational.Bernstein.Triangle
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Polynomial surrogates of retained implicit section faces

Each face interpolates its original rational fiber samples at the three
vertices and three side midpoints. Paired faces have exactly the same
polynomial on their common edge with opposite directed clocks.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Approximation.Rational.Bernstein
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

namespace BernsteinFace

/-- The original affine vertex uses its own retained lift at a constant edge position. -/
public abbrev vertexLift (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) : FaceLift prepared face (edgeWeights slot 0) :=
  prepared.liftEdge face slot 0 (by decide +kernel) (by decide +kernel)

/-- The original directed side midpoint uses the exact unit clock one half. -/
public abbrev midpointLift (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) : FaceLift prepared face (edgeWeights slot (1 / 2)) :=
  prepared.liftEdge face slot (1 / 2) (by decide +kernel) (by decide +kernel)

end BernsteinFace

set_option genInjectivity false in
/-- One quadratic chart of samples from an original face and common root-refinement depth.

The retained vertex and midpoint brackets are the original implicit
readings. The separate polynomial interpolates their finite spatial
points and can be restricted exactly to any of the three sides.
-/
public structure BernsteinFace (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) (depth : Nat)
    where
  /-- The actual finite fiber samples at the three original vertices. -/
  vertices : DependentVector (fun slot => (BernsteinFace.vertexLift prepared face slot).CrossingSample depth)
  /-- The actual finite fiber samples at the three original side midpoints. -/
  midpoints : DependentVector (fun slot => (BernsteinFace.midpointLift prepared face slot).CrossingSample depth)
  /-- The resulting quadratic polynomial controls. -/
  controls : Triangle.Quadratic
  /-- Every vertex control reads the retained finite sample at that vertex. -/
  vertex_eq : ∀ slot, controls.vertices.get slot =
    ⟨(vertices.get slot).point 0, (vertices.get slot).point 1, (vertices.get slot).point 2⟩
  /-- The middle side control is computed from the two stored vertex controls and original midpoint. -/
  side_eq : ∀ slot, controls.sides.get slot =
    Triangle.midpointControl (controls.vertices.get slot)
      ⟨(midpoints.get slot).point 0, (midpoints.get slot).point 1, (midpoints.get slot).point 2⟩
      (controls.vertices.get (Corner.nextPosition slot))

namespace BernsteinFace

variable {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {depth : Nat}

/-- Sample an original face at its six nodes and prepare the interpolating polynomial controls. -/
public def ofLift (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) (depth : Nat) :
    BernsteinFace prepared face depth := by
  let vertices := DependentVector.ofFn (fun slot => (vertexLift prepared face slot).crossingSample depth)
  let midpoints := DependentVector.ofFn (fun slot => (midpointLift prepared face slot).crossingSample depth)
  let vertexValue := fun slot => (⟨(vertices.get slot).point 0, (vertices.get slot).point 1,
    (vertices.get slot).point 2⟩ : Vector3 Rational)
  let vertex := vectorOfFn vertexValue
  let middle := fun slot => Triangle.midpointControl (vertex.get slot)
    ⟨(midpoints.get slot).point 0, (midpoints.get slot).point 1, (midpoints.get slot).point 2⟩
    (vertex.get (Corner.nextPosition slot))
  exact ⟨vertices, midpoints, ⟨vertex, vectorOfFn middle⟩, fun slot => vectorOfFn_apply vertexValue slot,
    fun slot => vectorOfFn_apply middle slot⟩

/-- The polynomial starts each directed side at the original finite lifted vertex. -/
public theorem position_vertex (chart : BernsteinFace prepared face depth) (slot : Fin 3) :
    chart.controls.position (Triangle.edgePoint slot 0) = (vertexLift prepared face slot).sample depth := by
  rw [chart.controls.position_edge, Triangle.edgePosition_zero, chart.vertex_eq]
  exact Vector3.ext ((chart.vertices.get slot).sample_eq 0) ((chart.vertices.get slot).sample_eq 1)
    ((chart.vertices.get slot).sample_eq 2)

/-- The polynomial reads the original finite lifted midpoint on each directed side. -/
public theorem position_midpoint (chart : BernsteinFace prepared face depth) (slot : Fin 3) :
    chart.controls.position (Triangle.edgePoint slot (1 / 2)) = (midpointLift prepared face slot).sample depth := by
  rw [chart.controls.position_edge, chart.side_eq, Triangle.edgePosition_half]
  exact Vector3.ext ((chart.midpoints.get slot).sample_eq 0) ((chart.midpoints.get slot).sample_eq 1)
    ((chart.midpoints.get slot).sample_eq 2)

/-- The cached vertex control agrees with the original finite sample. -/
private theorem vertex_sample (chart : BernsteinFace prepared face depth) (slot : Fin 3) :
    chart.controls.vertices.get slot = (vertexLift prepared face slot).sample depth := by
  rw [chart.vertex_eq]
  exact Vector3.ext ((chart.vertices.get slot).sample_eq 0) ((chart.vertices.get slot).sample_eq 1)
    ((chart.vertices.get slot).sample_eq 2)

/-- The middle control is determined by the three directed original finite samples. -/
private theorem side_sample (chart : BernsteinFace prepared face depth) (slot : Fin 3) :
    chart.controls.sides.get slot =
      Triangle.midpointControl (chart.controls.vertices.get slot) ((midpointLift prepared face slot).sample depth)
        (chart.controls.vertices.get (Corner.nextPosition slot)) := by
  rw [chart.side_eq]
  have midpoint : (⟨(chart.midpoints.get slot).point 0, (chart.midpoints.get slot).point 1,
      (chart.midpoints.get slot).point 2⟩ : Vector3 Rational) = (midpointLift prepared face slot).sample depth :=
    Vector3.ext ((chart.midpoints.get slot).sample_eq 0) ((chart.midpoints.get slot).sample_eq 1)
      ((chart.midpoints.get slot).sample_eq 2)
  rw [midpoint]

/-- At the zero clock the original edge position is exactly its starting ambient key. -/
private theorem linearPosition_vertex (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) :
    prepared.linearPosition face (edgeWeights slot 0) =
      (prepared.flat.source face slot).position prepared.ambient.proposal.positions := by
  rw [prepared.linearPosition_edge, show (1 : Rational) - 0 = 1 by decide +kernel]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale] <;> rw [one_mul, zero_mul, add_zero]

/-- The three controls of actual matched sides agree in reverse order.

The manifold's original mate supplies the two endpoint identifications.
The original lift comparison gives equality of the finite midpoint
samples, so that their interpolating middle controls also agree.
-/
public theorem mate_controls {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth) :
    left.controls.vertices.get original.position = right.controls.vertices.get paired.next.position ∧
      left.controls.sides.get original.position = right.controls.sides.get paired.position ∧
      left.controls.vertices.get original.next.position = right.controls.vertices.get paired.position := by
  let positions := prepared.ambient.proposal.positions
  have edge := mesh.manifold.incidence.mate_edge original paired matched
  have sameStart : paired.next.vertex = original.vertex := congrArg Stokes.OrientedEdge.finish edge
  have sameFinish : paired.vertex = original.next.vertex := congrArg Stokes.OrientedEdge.start edge
  have vertexSame (start finish : Corner mesh.owner) (same : start.vertex = finish.vertex) :
      (vertexLift prepared start.face start.position).sample depth =
        (vertexLift prepared finish.face finish.position).sample depth := by
    apply FaceLift.sample_eq_of_linearPosition_eq _ _ _ depth
    rw [linearPosition_vertex, linearPosition_vertex]
    exact (mesh.corner_position positions start).symm.trans
      ((congrArg (fun vertex => (proposal.keys vertex).position positions) same).trans
        (mesh.corner_position positions finish))
  have first := (left.vertex_sample original.position).trans
    ((vertexSame original paired.next sameStart.symm).trans (right.vertex_sample paired.next.position).symm)
  have last := (left.vertex_sample original.next.position).trans
    ((vertexSame original.next paired sameFinish.symm).trans (right.vertex_sample paired.position).symm)
  have halfClock : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
  have midpoint : (midpointLift prepared original.face original.position).sample depth =
      (midpointLift prepared paired.face paired.position).sample depth :=
    let reversed := prepared.liftMate_sample_eq mesh original paired matched (1 / 2)
      (by decide +kernel) (by decide +kernel) depth
    reversed.trans (FaceLift.sample_eq_of_linearPosition_eq _ _ (congrArg
      (fun clock => prepared.linearPosition paired.face (edgeWeights paired.position clock)) halfClock) depth)
  refine ⟨first, ?_, last⟩
  rw [left.side_sample, right.side_sample, midpoint]
  change Triangle.midpointControl (left.controls.vertices.get original.position)
    ((midpointLift prepared paired.face paired.position).sample depth)
    (left.controls.vertices.get original.next.position) =
    Triangle.midpointControl (right.controls.vertices.get paired.position)
      ((midpointLift prepared paired.face paired.position).sample depth)
      (right.controls.vertices.get paired.next.position)
  rw [first, last, Triangle.midpointControl_reverse]

/-- The actual paired polynomial restrictions agree for every rational clock after reversal. -/
public theorem mate_position {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    (clock : Rational) :
    left.controls.position (Triangle.edgePoint original.position clock) =
      right.controls.position (Triangle.edgePoint paired.position (1 - clock)) := by
  obtain ⟨first, middle, last⟩ := mate_controls mesh original paired matched left right
  rw [left.controls.position_edge, right.controls.position_edge]
  change Triangle.edgePosition (left.controls.vertices.get original.position)
    (left.controls.sides.get original.position) (left.controls.vertices.get original.next.position) clock =
    Triangle.edgePosition (right.controls.vertices.get paired.position)
      (right.controls.sides.get paired.position) (right.controls.vertices.get paired.next.position) (1 - clock)
  rw [first, middle, last, Triangle.edgePosition_reverse]

end BernsteinFace

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
