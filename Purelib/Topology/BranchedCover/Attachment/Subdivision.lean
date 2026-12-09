module

public import Purelib.Topology.BranchedCover.Attachment
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Bijection.Sum
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Tactic.Ring

/-!
# Subdivision of original cyclic polygon attachments

Each original edge receives its own midpoint and each polygon its own
center. Two triangles per edge retain the original endpoint and midpoint
labels, including polygons with two sides or parallel lifted edges.
-/

public section

namespace Purelib.Topology.BranchedCover.Attachment.CyclicAttachment

open Purelib.Data.Fin.Cyclic
open Purelib.Topology.Polygon.Stokes
open Purelib.Algebra.FiniteSum.Fin

variable {sheets baseCount vertexCount : Nat} {Vertex : Type}
  {edgeStart edgeFinish : Edge sheets baseCount → Vertex}

/-- Subdivide one original edge sector into its two center-based oriented triangles.

The supplied endpoint, midpoint and center labels all belong to the same
finite vertex bank. The original edge and its midpoint are read once before
both triangles are constructed; no distinctness premise is required.
-/
@[expose] def trianglePair (attachment : CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish)
    (vertices : Vertex → Fin vertexCount) (midpoint : Edge sheets baseCount → Fin vertexCount)
    (center : Fin vertexCount) (base : Fin baseCount) :
    OrientedTriangle vertexCount × OrientedTriangle vertexCount :=
  let edge := attachment.edgeAt base
  let middle := midpoint edge
  (⟨center, vertices (edgeStart edge), middle⟩, ⟨center, middle, vertices (edgeFinish edge)⟩)

/-- The original two triangles leave the subdivided edge and their two outer radial occurrences.

Only scalar primitive readings occur in this identity. Their common
center-to-midpoint diagonal cancels with its opposite orientation.
-/
theorem trianglePair_wedge (attachment : CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish)
    (vertices : Vertex → Fin vertexCount) (midpoint : Edge sheets baseCount → Fin vertexCount)
    (center : Fin vertexCount) (base : Fin baseCount) (points : Fin vertexCount → PrimitivePoint) :
    let pair := attachment.trianglePair vertices midpoint center base
    triangleWedgeArea (points pair.1.first) (points pair.1.second) (points pair.1.third) +
      triangleWedgeArea (points pair.2.first) (points pair.2.second) (points pair.2.third) =
        edgeArea (points (vertices (edgeStart (attachment.edgeAt base)))) (points (midpoint (attachment.edgeAt base))) +
          edgeArea (points (midpoint (attachment.edgeAt base)))
            (points (vertices (edgeFinish (attachment.edgeAt base)))) +
          (edgeArea (points center) (points (vertices (edgeStart (attachment.edgeAt base)))) -
            edgeArea (points center) (points (vertices (edgeFinish (attachment.edgeAt base))))) := by
  change triangleWedgeArea (points center) (points (vertices (edgeStart (attachment.edgeAt base))))
      (points (midpoint (attachment.edgeAt base))) +
    triangleWedgeArea (points center) (points (midpoint (attachment.edgeAt base)))
      (points (vertices (edgeFinish (attachment.edgeAt base)))) = _
  unfold triangleWedgeArea edgeArea
  ring1

/-- Summing the original edge sectors cancels every radial occurrence around the retained cyclic polygon.

The original cyclic endpoint certificate identifies each final radial
reading with the next initial one. Its actual successor bijection preserves
the complete finite sum, leaving precisely the two halves of every edge.
-/
theorem trianglePair_wedge_sum (attachment : CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish)
    (vertices : Vertex → Fin vertexCount) (midpoint : Edge sheets baseCount → Fin vertexCount)
    (center : Fin vertexCount) (points : Fin vertexCount → PrimitivePoint) :
    (sumFin fun base =>
      let pair := attachment.trianglePair vertices midpoint center base
      triangleWedgeArea (points pair.1.first) (points pair.1.second) (points pair.1.third) +
        triangleWedgeArea (points pair.2.first) (points pair.2.second) (points pair.2.third)) =
      sumFin fun base =>
        edgeArea (points (vertices (edgeStart (attachment.edgeAt base)))) (points (midpoint (attachment.edgeAt base))) +
          edgeArea (points (midpoint (attachment.edgeAt base)))
            (points (vertices (edgeFinish (attachment.edgeAt base)))) := by
  have radial :
      (sumFin fun base => edgeArea (points center) (points (vertices (edgeFinish (attachment.edgeAt base))))) =
        sumFin fun base => edgeArea (points center) (points (vertices (edgeStart (attachment.edgeAt base)))) := by
    calc
      _ = sumFin (fun base => edgeArea (points center)
          (points (vertices (edgeStart
            (attachment.edgeAt (Successor.cyclicSuccessor attachment.basePositive base)))))) :=
        sumFin_congr fun base => congrArg (fun vertex => edgeArea (points center) (points (vertices vertex)))
          (attachment.continuous base)
      _ = _ := (Successor.bijection attachment.basePositive).sum_forward
        (fun base => edgeArea (points center) (points (vertices (edgeStart (attachment.edgeAt base)))))
  have sectors := sumFin_congr fun base => attachment.trianglePair_wedge vertices midpoint center base points
  exact sectors.trans (by
    rewrite [sumFin_add, sumFin_sub, radial]
    ring1)

end Purelib.Topology.BranchedCover.Attachment.CyclicAttachment
