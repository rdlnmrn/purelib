module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut
public import Purelib.Geometry.Space.Metric
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Arc
import Purelib.Data.Fin
import Purelib.Tactic.Ring

/-! # Cut an actual affine section triangle by an original ambient plane -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation
open Insertion (oldVertex newVertex)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- Evaluate the cut plane on each exact original affine section vertex. -/
@[expose] public def affineFaceLevels (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) (slot : Fin 3) : Rational :=
  let corner := (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  plane.normal.dot corner + plane.constant

/-- Reading the ambient plane at an affine section point uses the same original weighted vertex levels. -/
public theorem affineFaceLevels_read (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    plane.normal.dot (prepared.linearPosition face weights) + plane.constant =
      sumFin (fun slot => weights slot * prepared.affineFaceLevels face plane slot) := by
  let corner := fun slot => (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  let normal := plane.normal
  let constant := plane.constant
  have coordinates (read : Vector3 Rational → Rational) :
      sumFin (fun slot => weights slot * read (corner slot)) =
        weights 0 * read (corner 0) + weights 1 * read (corner 1) + weights 2 * read (corner 2) :=
    AffineCut.sum_cyclic _ 0
  have normalized : weights 0 + weights 1 + weights 2 = 1 := (AffineCut.sum_cyclic weights 0).symm.trans total
  rw [prepared.linearPosition_coordinates face weights]
  rw [coordinates Vector3.t, coordinates Vector3.r, coordinates Vector3.s]
  rw [AffineCut.sum_cyclic (fun slot => weights slot * prepared.affineFaceLevels face plane slot) 0]
  change _ = weights 0 * (normal.dot (corner 0) + constant) +
    weights 1 * (normal.dot (corner 1) + constant) + weights 2 * (normal.dot (corner 2) + constant)
  unfold Vector3.dot
  calc
    _ = weights 0 * (normal.t * (corner 0).t + normal.r * (corner 0).r + normal.s * (corner 0).s) +
        weights 1 * (normal.t * (corner 1).t + normal.r * (corner 1).r + normal.s * (corner 1).s) +
        weights 2 * (normal.t * (corner 2).t + normal.r * (corner 2).r + normal.s * (corner 2).s) +
        (weights 0 + weights 1 + weights 2) * constant := by
      rw [normalized, one_mul]
      ring1
    _ = _ := by ring1

variable {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- A transverse ambient plane cut retains the actual original triangle and both paired corner occurrences. -/
public structure AffineFaceCut (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) where
  /-- The exact transverse classification of the three actual affine vertex readings. -/
  crossing : AffineCut.Crossing (prepared.affineFaceLevels face plane)
  /-- The original paired cells the new chord will split. -/
  arc : EdgeSplit.Interior.Arc mesh.manifold.incidence
  /-- The first cell is the outgoing edge from the retained apex. -/
  entry : mesh.manifold.incidence.corner (.interior arc.entry arc.entrySide) = ⟨face, crossing.apex⟩
  /-- The last cell is the incoming edge to the same retained apex. -/
  exit : mesh.manifold.incidence.corner (.interior arc.exit arc.exitSide) =
    ⟨face, Corner.previousPosition crossing.apex⟩

set_option genInjectivity false in
/-- A checked affine face cut or the specific failed transverse vertex test. -/
public inductive AffineFaceCutOutcome (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) where
  /-- A displayed original affine vertex lies on the cutting plane. -/
  | vertex (slot : Fin 3) (zero : prepared.affineFaceLevels face plane slot = 0)
  /-- No original corner satisfies either strict transverse sign pattern. -/
  | noTransverse (nonzero : ∀ slot, prepared.affineFaceLevels face plane slot ≠ 0)
      (missing : ∀ slot reverse, ¬ AffineCut.Fits (prepared.affineFaceLevels face plane) slot reverse)
  /-- The exact chord and its original paired-edge placements. -/
  | transverse (saved : AffineFaceCut mesh face plane)

/-- Compute the affine cut directly from the original signed vertex values and closed mesh incidence. -/
public def checkAffineFaceCut (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) : AffineFaceCutOutcome mesh face plane :=
  match AffineCut.check (prepared.affineFaceLevels face plane) with
  | .vertex slot zero => .vertex slot zero
  | .noTransverse nonzero missing => .noTransverse nonzero missing
  | .transverse crossing =>
    let arc := EdgeSplit.Interior.Arc.ofCorners mesh.manifold.incidence mesh.closed ⟨face, crossing.apex⟩
      ⟨face, Corner.previousPosition crossing.apex⟩ rfl (Corner.previous_position_ne crossing.apex).1
    .transverse ⟨crossing, arc.val, arc.property.1, arc.property.2⟩

namespace AffineFaceCut

variable {mesh : SectionMesh proposal} {face : Fin prepared.flat.faceCount} {plane : Plane3 Rational}

/-- Read the physical cut point at an original parameter on the exact chord. -/
@[expose] public def point (saved : AffineFaceCut mesh face plane) (time : Rational) : Vector3 Rational :=
  prepared.linearPosition face (saved.crossing.weights time)

/-- Each parameterized point of the closed chord lies in the plane and in the original face. -/
public theorem point_on_plane (saved : AffineFaceCut mesh face plane) (time : Rational)
    (within : 0 ≤ time ∧ time ≤ 1) : plane.normal.dot (saved.point time) + plane.constant = 0 :=
  (prepared.affineFaceLevels_read face plane (saved.crossing.weights time)
    (saved.crossing.weights_convex time within).2).trans (saved.crossing.weights_level_zero time)

/-- The chord is the actual spatial affine combination of the two edge intersections. -/
public theorem point_segment (saved : AffineFaceCut mesh face plane) (time : Rational) :
    saved.point time = (Vector3.scale (1 - time) (saved.point 0)).add (Vector3.scale time (saved.point 1)) := by
  unfold point
  rw [prepared.linearPosition_coordinates face (saved.crossing.weights time),
    prepared.linearPosition_coordinates face (saved.crossing.weights 0),
    prepared.linearPosition_coordinates face (saved.crossing.weights 1)]
  let corner := fun slot => (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  have read (read : Vector3 Rational → Rational) :
      sumFin (fun slot => saved.crossing.weights time slot * read (corner slot)) =
        (1 - time) * sumFin (fun slot => saved.crossing.weights 0 slot * read (corner slot)) +
          time * sumFin (fun slot => saved.crossing.weights 1 slot * read (corner slot)) := by
    calc
      _ = sumFin (fun slot => (1 - time) * (saved.crossing.weights 0 slot * read (corner slot)) +
          time * (saved.crossing.weights 1 slot * read (corner slot))) := by
        apply sumFin_congr
        intro slot
        rw [saved.crossing.weights_affine]
        ring1
      _ = _ := by rw [sumFin_add, sumFin_mul_left, sumFin_mul_left]
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- Locate any convex affine point on the cut plane at its exact parameter on the displayed chord. -/
public def locate (saved : AffineFaceCut mesh face plane) (weights : Fin 3 → Rational)
    (convex : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1)
    (zero : plane.normal.dot (prepared.linearPosition face weights) + plane.constant = 0) :
    { time : Rational // (0 ≤ time ∧ time ≤ 1) ∧ saved.point time = prepared.linearPosition face weights } := by
  let placed := saved.crossing.locate weights convex total
    ((prepared.affineFaceLevels_read face plane weights total).symm.trans zero)
  let time := placed.val
  refine ⟨time, placed.property.1, ?_⟩
  unfold point
  rw [prepared.linearPosition_coordinates face (saved.crossing.weights time),
    prepared.linearPosition_coordinates face weights]
  let corner := fun slot => (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  have read (read : Vector3 Rational → Rational) :
      sumFin (fun slot => saved.crossing.weights time slot * read (corner slot)) =
        sumFin (fun slot => weights slot * read (corner slot)) :=
    sumFin_congr (fun slot => congrArg (fun value => value * read (corner slot)) (placed.property.2 slot))
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- Realize the actual two new vertices of the topological split by the original geometric cut endpoints. -/
public def vertexPosition (saved : AffineFaceCut mesh face plane) : Fin (proposal.vertexCount + 2) → Vector3 Rational :=
  Purelib.Data.Fin.lastCases (saved.point 1)
    (Purelib.Data.Fin.lastCases (saved.point 0)
      (fun vertex => (proposal.keys vertex).position prepared.ambient.proposal.positions))

/-- Every retained old vertex reads its exact old affine position. -/
public theorem vertexPosition_old (saved : AffineFaceCut mesh face plane) (vertex : Fin proposal.vertexCount) :
    saved.vertexPosition (oldVertex (oldVertex vertex)) =
      (proposal.keys vertex).position prepared.ambient.proposal.positions := by
  unfold vertexPosition oldVertex
  rw [Purelib.Data.Fin.lastCases_castSucc, Purelib.Data.Fin.lastCases_castSucc]

/-- The produced actual seam is directed from the exit point to the entry point of the affine cut. -/
public theorem seam_positions (saved : AffineFaceCut mesh face plane) :
    let split := saved.arc.split
    let seam := split.target.internalEdges.get split.seam
    saved.vertexPosition seam.start = saved.point 1 ∧ saved.vertexPosition seam.finish = saved.point 0 := by
  let split := saved.arc.split
  let seam := split.target.internalEdges.get split.seam
  have orientation := split.endpoints
  change seam = _ at orientation
  change saved.vertexPosition seam.start = saved.point 1 ∧ saved.vertexPosition seam.finish = saved.point 0
  rw [orientation]
  unfold vertexPosition newVertex oldVertex
  constructor
  · exact Purelib.Data.Fin.lastCases_last _ _
  · rw [Purelib.Data.Fin.lastCases_castSucc, Purelib.Data.Fin.lastCases_last]

/-- The actual geometry-directed chord insertion preserves the original whole-mesh Euler count. -/
public theorem euler_eq (saved : AffineFaceCut mesh face plane) :
    saved.arc.split.target.eulerCharacteristic = mesh.euler :=
  saved.arc.split.euler_eq.trans mesh.euler_eq_owner.symm

end AffineFaceCut

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
