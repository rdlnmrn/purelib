module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-! # Common physical images at the original vertices of a chart mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.List

universe u v

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {Observation : Fin rootFaces → Type v} {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient Observation}

variable (mesh : Mesh original charts vertices faces)

/-- Read the original chart image of the specified mesh corner. -/
@[expose] public def cornerImage (corner : Corner mesh.owner) : Ambient :=
  charts.position (mesh.source corner.face) ((mesh.triangles corner.face).vertex corner.position)

/-- The first retained occurrence gives the common physical image of the mesh vertex. -/
@[expose] public def vertexImage (vertex : Fin vertices) : Ambient :=
  mesh.cornerImage (mesh.surface.links vertex).first

/-- The two actual corners of an original successor step have the same physical image. -/
public theorem cornerImage_eq_of_successor (first last : Corner mesh.owner)
    (step : mesh.surface.incidence.successor first = some last) :
    mesh.cornerImage first = mesh.cornerImage last := by
  change (mesh.surface.incidence.mate first).map Corner.next = some last at step
  cases paired : mesh.surface.incidence.mate first with
  | none =>
      rw [paired] at step
      cases step
  | some opposite =>
      rw [paired] at step
      have originalLast : opposite.next = last := Option.some.inj step
      have meeting := mesh.clock_agrees first opposite paired 0 (by decide +kernel) (by decide +kernel)
      have endpoints := (mesh.clock_endpoints first opposite paired).1
      have firstAtStart : (mesh.triangles first.face).edge first.position 0 =
          (mesh.triangles first.face).vertex first.position := by
        apply Point.ext <;> dsimp only [Triangle.edge, affineCombination] <;> ring1
      have lastAtFinish : (mesh.triangles opposite.face).edge opposite.position 1 =
          (mesh.triangles opposite.next.face).vertex opposite.next.position := by
        apply Point.ext <;> dsimp only [Triangle.edge, affineCombination, Corner.next] <;> ring1
      rw [endpoints, firstAtStart, lastAtFinish] at meeting
      rw [← originalLast]
      exact meeting

/-- Every bounded row in the checked vertex order has its representative's physical image. -/
public theorem cornerImage_at_vertexLink (vertex : Fin vertices)
    (index : Fin (mesh.orders vertex).corners.length) :
    mesh.cornerImage ((mesh.orders vertex).corners[index.val]'index.isLt) = mesh.vertexImage vertex := by
  let link := mesh.surface.links vertex
  have all (index : Nat) : ∀ bounded : index < (mesh.orders vertex).corners.length,
      mesh.cornerImage ((mesh.orders vertex).corners[index]'bounded) = mesh.vertexImage vertex := by
    induction index with
    | zero =>
        intro bounded
        rfl
    | succ index previous =>
        intro bounded
        have before : index < (mesh.orders vertex).corners.length :=
          Nat.lt_trans (Nat.lt_succ_self index) bounded
        have step := link.successor_at ⟨index, before⟩ bounded
        exact (mesh.cornerImage_eq_of_successor _ _ step).symm.trans (previous before)
  exact all index.val index.isLt

/-- The original chart images of all incident corners read the same actual physical mesh vertex. -/
public theorem cornerImage_eq_vertexImage (corner : Corner mesh.owner) :
    mesh.cornerImage corner = mesh.vertexImage corner.vertex := by
  let link := mesh.surface.links corner.vertex
  have covered := link.covered corner.code
  unfold Purelib.Topology.Surface.Triangulation.LinkOrder.Covered at covered
  rw [Corner.ofCode_code] at covered
  rcases Membership.getElem_of_mem (covered rfl) with ⟨index, bounded, located⟩
  exact (congrArg mesh.cornerImage located).symm.trans (mesh.cornerImage_at_vertexLink corner.vertex ⟨index, bounded⟩)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
