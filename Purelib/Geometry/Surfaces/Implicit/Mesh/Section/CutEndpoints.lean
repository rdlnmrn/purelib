module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Arc

/-! # Use retained implicit observations as the ends of an original mesh cut -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3} {prepared : Prepared input equation}
  {firstPoint lastPoint : Fin 3 → Rational}

/-- Two positive coordinates and a zero opposite coordinate locate the observation inside the displayed edge. -/
@[expose] public def LocatedFace.EdgeInterior (found : prepared.LocatedFace firstPoint) (position : Fin 3) : Prop :=
  0 < found.coordinates.val position ∧ 0 < found.coordinates.val (Corner.nextPosition position) ∧
    found.coordinates.val (Corner.previousPosition position) = 0

/-- Check the three actual original barycentric coordinates of the selected edge. -/
public instance (found : prepared.LocatedFace firstPoint) (position : Fin 3) :
    Decidable (found.EdgeInterior position) := by
  unfold LocatedFace.EdgeInterior
  infer_instance

variable {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- The two original oriented geometric endpoint observations retain their actual paired occurrences.

Both observations come from the same prepared section as the mesh.
Their strict original edge interiors and the exact occurrence readbacks
identify the two placements used by the executable local replacement.
-/
public structure CutEndpoints (mesh : SectionMesh proposal)
    (first : prepared.LocatedFace firstPoint) (last : prepared.LocatedFace lastPoint)
    (firstPosition lastPosition : Fin 3) where
  /-- The first retained observation lies strictly inside its displayed edge. -/
  firstInterior : first.EdgeInterior firstPosition
  /-- The last retained observation lies strictly inside its displayed edge. -/
  lastInterior : last.EdgeInterior lastPosition
  /-- The original paired-edge path uses the two actual observed occurrences. -/
  arc : EdgeSplit.Interior.Arc mesh.manifold.incidence
  /-- The first edge is read back in its same original oriented face corner. -/
  firstCorner : mesh.manifold.incidence.corner (.interior arc.entry arc.entrySide) = ⟨first.index, firstPosition⟩
  /-- The last edge is read back in its same original oriented face corner. -/
  lastCorner : mesh.manifold.incidence.corner (.interior arc.exit arc.exitSide) = ⟨last.index, lastPosition⟩

set_option genInjectivity false in
/-- The endpoint check retains either the actual cut occurrences or the exact unsatisfied condition. -/
public inductive CutEndpointOutcome (mesh : SectionMesh proposal)
    (first : prepared.LocatedFace firstPoint) (last : prepared.LocatedFace lastPoint)
    (firstPosition lastPosition : Fin 3) where
  /-- The original face owners are different. -/
  | differentFaces (different : last.index ≠ first.index)
  /-- The first selected edge fails its original strict support check. -/
  | firstSupport (missing : ¬ first.EdgeInterior firstPosition)
  /-- The last selected edge fails its original strict support check. -/
  | lastSupport (missing : ¬ last.EdgeInterior lastPosition)
  /-- Both supplied positions select the same original paired cell. -/
  | sameCell (index : Fin mesh.owner.internalEdges.length) (firstSide lastSide : Bool)
      (firstCorner : mesh.manifold.incidence.corner (.interior index firstSide) = ⟨first.index, firstPosition⟩)
      (lastCorner : mesh.manifold.incidence.corner (.interior index lastSide) = ⟨last.index, lastPosition⟩)
  /-- Both original interior positions produce a certified replacement. -/
  | ready (ends : CutEndpoints mesh first last firstPosition lastPosition)

/-- Validate the two actual original corner occurrences from independently retained observations.

The result retains the exact source triangles, positions and paired slot
orientations. The actual cached slot indices must be distinct.
-/
public def checkCutEndpoints (mesh : SectionMesh proposal)
    (first : prepared.LocatedFace firstPoint) (last : prepared.LocatedFace lastPoint)
    (firstPosition lastPosition : Fin 3) : CutEndpointOutcome mesh first last firstPosition lastPosition := by
  if sameFace : last.index = first.index then
    if firstFits : first.EdgeInterior firstPosition then
      if lastFits : last.EdgeInterior lastPosition then
        let incidence := mesh.manifold.incidence
        let a := EdgeSplit.Interior.Arc.pairedCorner incidence mesh.closed ⟨first.index, firstPosition⟩
        let b := EdgeSplit.Interior.Arc.pairedCorner incidence mesh.closed ⟨last.index, lastPosition⟩
        if same : b.val.1 = a.val.1 then
          have read := congrArg (fun index => incidence.corner (.interior index b.val.2)) same.symm
          exact .sameCell a.val.1 a.val.2 b.val.2 a.property (read.trans b.property)
        else
          let arc : EdgeSplit.Interior.Arc incidence := ⟨a.val.1, a.val.2, b.val.1, b.val.2, same,
            (congrArg Corner.face b.property).trans (sameFace.trans (congrArg Corner.face a.property).symm)⟩
          exact .ready ⟨firstFits, lastFits, arc, a.property, b.property⟩
      else exact .lastSupport lastFits
    else exact .firstSupport firstFits
  else exact .differentFaces sameFace

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
