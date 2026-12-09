module

public import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Data.Fin.Sum

/-!
# Joining two retained connected face banks

An actual opposite-edge pair connects the two original banks. The two
root-to-seam paths are prepared outside the resulting path queries.
-/

public section

namespace Purelib.Topology.Mesh.DualWalks

open Purelib.Data.Fin (addCasesDependent)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing.VertexSewing

namespace DualConnection

/-- Join two original connected face blocks through one retained opposite-edge pair.

The first root remains the root of the combined bank. Its route to the
second root is materialized once from the supplied connections and actual
shared edge, then reused by all queries into that second bank.
-/
def join {vertexCount firstCount lastCount : Nat}
    (faces : Fin (firstCount + lastCount) → OrientedTriangle vertexCount)
    (first : DualConnection (fun index => faces (Fin.castAdd lastCount index)))
    (last : DualConnection (fun index => faces (Fin.natAdd firstCount index)))
    (firstIndex : Fin firstCount) (lastIndex : Fin lastCount)
    (edge : OrientedEdge vertexCount)
    (firstMember : edge ∈ (faces (Fin.castAdd lastCount firstIndex)).boundary)
    (lastMember : edge.reverse ∈ (faces (Fin.natAdd firstCount lastIndex)).boundary) :
    DualConnection faces := by
  let liftFirst {start finish : Fin firstCount}
      (walk : DualWalk (fun index => faces (Fin.castAdd lastCount index)) start finish) :
      DualWalk faces (Fin.castAdd lastCount start) (Fin.castAdd lastCount finish) :=
    walk.map faces (fun vertex => vertex) (Fin.castAdd lastCount) (fun _ => rfl)
  let liftLast {start finish : Fin lastCount}
      (walk : DualWalk (fun index => faces (Fin.natAdd firstCount index)) start finish) :
      DualWalk faces (Fin.natAdd firstCount start) (Fin.natAdd firstCount finish) :=
    walk.map faces (fun vertex => vertex) (Fin.natAdd firstCount) (fun _ => rfl)
  let crossing : DualWalk faces (Fin.castAdd lastCount firstIndex) (Fin.natAdd firstCount lastIndex) :=
    .cons edge firstMember lastMember (.nil _)
  let toLast := (liftFirst (first.paths firstIndex)).append
    (crossing.append (liftLast (last.paths lastIndex).reverse))
  exact
    { root := Fin.castAdd lastCount first.root
      paths := fun index => addCasesDependent
        (fun firstIndex => liftFirst (first.paths firstIndex))
        (fun lastIndex => toLast.append (liftLast (last.paths lastIndex))) index }

/-- The combined connection keeps the original first root in its same face block. -/
theorem join_root {vertexCount firstCount lastCount : Nat}
    (faces : Fin (firstCount + lastCount) → OrientedTriangle vertexCount)
    (first : DualConnection (fun index => faces (Fin.castAdd lastCount index)))
    (last : DualConnection (fun index => faces (Fin.natAdd firstCount index)))
    (firstIndex : Fin firstCount) (lastIndex : Fin lastCount)
    (edge : OrientedEdge vertexCount)
    (firstMember : edge ∈ (faces (Fin.castAdd lastCount firstIndex)).boundary)
    (lastMember : edge.reverse ∈ (faces (Fin.natAdd firstCount lastIndex)).boundary) :
    (join faces first last firstIndex lastIndex edge firstMember lastMember).root =
      Fin.castAdd lastCount first.root := by
  unfold join
  rfl

end DualConnection

end Purelib.Topology.Mesh.DualWalks
