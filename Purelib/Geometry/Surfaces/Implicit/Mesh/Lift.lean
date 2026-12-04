module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Tactic.Ring

/-!
# Lifting the shared edges and vertices of a checked implicit mesh

The original vertex occurrences and both orientations of an internal
edge use the same physical finite implicit samples. The checked mesh's
actual endpoint identities determine that agreement.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- Give an oriented mesh edge's start and next cyclic slot weights one minus the clock and the clock. -/
public def edgeWeights (start : Fin 3) (time : Rational) (slot : Fin 3) : Rational :=
  (if slot = start then 1 - time else 0) + (if slot = Corner.nextPosition start then time else 0)

/-- Read one exact original cyclic coefficient at the supplied oriented edge clock. -/
public theorem edgeWeights_apply (start : Fin 3) (time : Rational) (slot : Fin 3) :
    edgeWeights start time slot =
      (if slot = start then 1 - time else 0) + (if slot = Corner.nextPosition start then time else 0) := (rfl)

/-- The edge weights sum to one at every clock. -/
public theorem edgeWeights_total (start : Fin 3) (time : Rational) : sumFin (edgeWeights start time) = 1 := by
  change sumFin (fun slot => (if slot = start then 1 - time else 0) +
    (if slot = Corner.nextPosition start then time else 0)) = _
  rw [sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
  ring1

/-- The cyclic edge weights interpolate the two actual directed endpoint values. -/
public theorem edgeWeights_read (start : Fin 3) (time : Rational) (entries : Fin 3 → Rational) :
    sumFin (fun slot => edgeWeights start time slot * entries slot) =
      (1 - time) * entries start + time * entries (Corner.nextPosition start) := by
  have selected (entries : Fin 3 → Rational) (target : Fin 3) (factor : Rational) :
      sumFin (fun slot => (if slot = target then factor else 0) * entries slot) = factor * entries target := by
    calc
      _ = sumFin (fun slot => if slot = target then factor * entries slot else 0) := by
        apply sumFin_congr
        intro slot
        by_cases same : slot = target
        · rw [ite_eq_left same, ite_eq_left same]
        · rw [ite_eq_right same, ite_eq_right same, zero_mul]
      _ = _ := sumFin_ite_eq target (fun slot => factor * entries slot)
  calc
    _ = sumFin (fun slot => (if slot = start then 1 - time else 0) * entries slot +
          (if slot = Corner.nextPosition start then time else 0) * entries slot) :=
      sumFin_congr (fun _ => add_mul _ _ _)
    _ = _ := by rw [sumFin_add, selected, selected]

/-- The cyclic edge coefficients represent its directed affine spatial segment. -/
public theorem linearPosition_edge (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (start : Fin 3) (time : Rational) :
    prepared.linearPosition face (edgeWeights start time) =
      Vector3.add (Vector3.scale (1 - time)
        ((prepared.flat.source face start).position prepared.ambient.proposal.positions))
        (Vector3.scale time
          ((prepared.flat.source face (Corner.nextPosition start)).position prepared.ambient.proposal.positions)) := by
  let corners := fun slot => (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  let read (coordinate : Vector3 Rational → Rational) :=
    edgeWeights_read start time (fun slot => coordinate (corners slot))
  rw [linearPosition_coordinates]
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- A closed unit clock gives nonnegative weights at the actual cyclic edge slots. -/
public theorem edgeWeights_nonnegative (start : Fin 3) (time : Rational) (lower : 0 ≤ time)
    (upper : time ≤ 1) (slot : Fin 3) : 0 ≤ edgeWeights start time slot := by
  have nonnegative (target : Fin 3) (factor : Rational) (bound : 0 ≤ factor) :
      0 ≤ (if slot = target then factor else 0) := by
    by_cases equal : slot = target
    · rw [ite_eq_left equal]
      exact bound
    · rw [ite_eq_right equal]
  exact add_nonneg (nonnegative start (1 - time) (Arithmetic.sub_nonneg_direct upper))
    (nonnegative (Corner.nextPosition start) time lower)

/-- Lift a closed edge clock in the two original cyclic positions of the selected triangle. -/
public def liftEdge (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (start : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    FaceLift prepared face (edgeWeights start time) :=
  prepared.liftFace face (edgeWeights start time) (edgeWeights_nonnegative start time lower upper)
    (edgeWeights_total start time)

/-- Every edge clock retains its original global face's tetrahedron. -/
public theorem liftEdge_cell (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (prepared.liftEdge face slot time lower upper).cell = (prepared.flat.locate face).1 := by
  unfold liftEdge
  exact prepared.liftFace_cell _ _ _ _

/-- Lift an actual checked mesh vertex through its retained incident face occurrence.

The selected corner retains the same original oriented ambient edge key
as the requested mesh vertex.
-/
public def liftMeshVertex (prepared : Prepared input equation) {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    (corner : Corner mesh.owner) ×
      { _lift : FaceLift prepared corner.face (edgeWeights corner.position 0) //
        MeshProposal.SameKey (proposal.keys vertex) (prepared.flat.source corner.face corner.position) } :=
  let located := mesh.locateKey vertex
  ⟨located.val, ⟨prepared.liftEdge located.val.face located.val.position 0 (by decide) (by decide), located.property⟩⟩

/-- A lifted mesh vertex uses the exact original incident corner selected by the checked mesh. -/
public theorem liftMeshVertex_corner (prepared : Prepared input equation) {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    (prepared.liftMeshVertex mesh vertex).1 = (mesh.locateKey vertex).val := (rfl)

/-- The lifted vertex's tetrahedron is the row of its selected original corner. -/
public theorem liftMeshVertex_cell (prepared : Prepared input equation) {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    (prepared.liftMeshVertex mesh vertex).2.val.cell = (prepared.flat.locate (mesh.locateKey vertex).val.face).1 := by
  unfold liftMeshVertex liftEdge
  exact prepared.liftFace_cell _ _ _ _

/-- The actual paired section edges have the same physical position at opposite oriented clocks.

The incidence supplies the reversed original endpoint occurrences, and
the mesh's original directed keys identify their exact section positions.
-/
public theorem linearPosition_mate (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (matched : mesh.manifold.incidence.mate first = some last) (time : Rational) :
    prepared.linearPosition first.face (edgeWeights first.position time) =
      prepared.linearPosition last.face (edgeWeights last.position (1 - time)) := by
  let positions := prepared.ambient.proposal.positions
  let vertexPosition := fun vertex => (proposal.keys vertex).position positions
  have mates := mesh.manifold.incidence.mate_edge first last matched
  have sameStart : last.next.vertex = first.vertex := congrArg Stokes.OrientedEdge.finish mates
  have sameFinish : last.vertex = first.next.vertex := congrArg Stokes.OrientedEdge.start mates
  have starts : (prepared.flat.source first.face first.position).position positions =
      (prepared.flat.source last.face (Corner.nextPosition last.position)).position positions :=
    (mesh.corner_position positions first).symm.trans
      ((congrArg vertexPosition sameStart.symm).trans (mesh.corner_position positions last.next))
  have finishes : (prepared.flat.source first.face (Corner.nextPosition first.position)).position positions =
      (prepared.flat.source last.face last.position).position positions :=
    (mesh.corner_position positions first.next).symm.trans
      ((congrArg vertexPosition sameFinish.symm).trans (mesh.corner_position positions last))
  rw [linearPosition_edge, linearPosition_edge, starts, finishes]
  have clock : 1 - (1 - time) = time := by ring1
  rw [clock]
  exact Vector3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

/-- A checked edge pair gives identical implicit samples at opposite oriented clocks.

Both original occurrences are kept, with actual reversed endpoint
identities supplied by the retained mesh incidence check. The comparison
uses their shared weighted position in the exact original section.
-/
public theorem liftMate_sample_eq (prepared : Prepared input equation) {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) (first last : Corner mesh.owner)
    (matched : mesh.manifold.incidence.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (depth : Nat) :
    let firstLift := prepared.liftEdge first.face first.position time lower upper
    let lastLift := prepared.liftEdge last.face last.position (1 - time) (Arithmetic.sub_nonneg_direct upper)
      (by
        have bound := Arithmetic.sub_le_sub_left_direct lower (1 : Rational)
        rw [show (1 : Rational) - 0 = 1 by decide] at bound
        exact bound)
    firstLift.sample depth = lastLift.sample depth :=
  FaceLift.sample_eq_of_linearPosition_eq _ _ (prepared.linearPosition_mate mesh first last matched time) depth

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
