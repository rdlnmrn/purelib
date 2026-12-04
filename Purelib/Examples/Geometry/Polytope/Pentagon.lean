module

public import Purelib.Geometry.Plane.Metric.Euclidean
public import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Space.Polytope.Fan
import Purelib.Data.List.Membership
-- Read the original anchored fan in this exact finite facet.
import Purelib.Geometry.Space.Polytope.Boundary
import Purelib.Topology.Surface.Triangulation.Preparation
-- Evaluate the exact finite original incidence inventory produced by the facet fans.
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.Permutation -- shake: keep
import Purelib.Tactic.Ring

/-! # Comparing two actual triangulations of a strictly convex pentagon -/

namespace Purelib.Examples.Geometry.Polytope.Pentagon

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Polytope (Description Facet)
open Purelib.Geometry.Triangles.Metric (Corner Sector)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing Manifold)
open Purelib.Topology.Surface.Triangulation renaming Corner → MeshCorner

/-- The five original facet coordinates in their positive boundary cycle. -/
private def planar (vertex : Fin 5) : Point Rational :=
  if vertex.val = 0 then ⟨0, 0⟩ else if vertex.val = 1 then ⟨2, 0⟩
  else if vertex.val = 2 then ⟨3, 1⟩ else if vertex.val = 3 then ⟨2, 3⟩ else ⟨0, 2⟩

/-- The actual original spatial vertices in the common facet plane. -/
private def positions : Purelib.Data.Vector (Vector3 Rational) 5 :=
  vectorOfFn fun vertex => ⟨(planar vertex).x, (planar vertex).y, 0⟩

/-- The original pentagon's fan anchored at the first displayed vertex. -/
private def source : Facet 5 := ⟨0, 1, 2, [3, 4], ⟨0, 0, 1⟩⟩

/-- Anchor the same positively oriented pentagon at its second original vertex. -/
private def target : Facet 5 := ⟨1, 2, 3, [4, 0], ⟨0, 0, 1⟩⟩

/-- Both actual spatial fans satisfy the original strict supporting-facet check. -/
private theorem valid :
    source.Valid positions ⟨1, 1, -1⟩ ∧ target.Valid positions ⟨1, 1, -1⟩ := by decide +kernel

/-- Read each anchored fan's two actual interior diagonals from its original triangle list. -/
private def diagonals (facet : Facet 5) : List (Fin 5 × Fin 5) :=
  facet.triangles.tail.map fun triangle => (triangle.first, triangle.second)

/-- The two actual internal diagonals of each original pentagon fan. -/
public def diagonalLabels : List (Fin 5 × Fin 5) × List (Fin 5 × Fin 5) :=
  (diagonals source, diagonals target)

/-- The two original triangulations have disjoint pairs of internal diagonals. -/
public theorem separate_diagonals :
    diagonalLabels.1 = [(0, 2), (0, 3)] ∧ diagonalLabels.2 = [(1, 3), (1, 4)] := by decide +kernel

/-- The shared positive chart is precisely the intrinsic Euclidean Gram form of the two spatial axes. -/
private theorem intrinsic :
    Face.Chart.gram (⟨1, 0, 0⟩ : Vector3 Rational) ⟨0, 1, 0⟩ = Gram.euclidean := (rfl)

/-- The common affine chart reads each original spatial vertex exactly. -/
private theorem chart_vertex (vertex : Fin 5) :
    positions vertex = Vector3.add ⟨0, 0, 0⟩
      (Face.Chart.coordinates ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ (planar vertex)) := by
  unfold positions
  rewrite [vectorOfFn_apply]
  apply Vector3.ext <;> unfold Face.Chart.coordinates Vector3.add Vector3.scale <;> ring0

/-- The original indexed triangle bank of a single facet, with its genuine open boundary. -/
private def description (facet : Facet 5) : Description 5 1 :=
  ⟨positions, vectorOfFn (fun _ => facet), ⟨1, 1, -1⟩⟩

/-- The occurrence gluing of the original source facet's actual triangles. -/
private def sourceIncidence := Gluing.ofTriangulation (description source).triangulation
  (by
    intro face
    have distinct : ∀ index : Fin 3, Gluing.DistinctFace (description source).triangulation index := by
      refine @of_decide_eq_true _ (@Nat.decidableForallFin 3 _ (Gluing.distinctFaceDecidable _)) ?_
      decide +kernel
    exact distinct face)

/-- The occurrence gluing of the original alternate facet's actual triangles. -/
private def targetIncidence := Gluing.ofTriangulation (description target).triangulation
  (by
    intro face
    have distinct : ∀ index : Fin 3, Gluing.DistinctFace (description target).triangulation index := by
      refine @of_decide_eq_true _ (@Nat.decidableForallFin 3 _ (Gluing.distinctFaceDecidable _)) ?_
      decide +kernel
    exact distinct face)

/-- The original source disk's actual ordered vertex-link check succeeds. -/
private theorem sourceAccepted : (Manifold.prepareFromIncidence sourceIncidence.property).Accepted :=
  True.intro

/-- The alternate disk's actual ordered vertex-link check succeeds. -/
private theorem targetAccepted : (Manifold.prepareFromIncidence targetIncidence.property).Accepted :=
  True.intro

/-- The checked original source facet disk. -/
private theorem sourceSurface :
    Manifold sourceIncidence.val (vectorOfFn sourceIncidence.property.linkOrder) :=
  (Manifold.prepareFromIncidence sourceIncidence.property).value sourceAccepted

/-- The checked original alternate facet disk. -/
private theorem targetSurface :
    Manifold targetIncidence.val (vectorOfFn targetIncidence.property.linkOrder) :=
  (Manifold.prepareFromIncidence targetIncidence.property).value targetAccepted

/-- The original source disk's actual finite order word at this vertex. -/
private def sourceOrder (vertex : Fin 5) := (vectorOfFn sourceIncidence.property.linkOrder) vertex

/-- The original alternate disk's actual finite order word at this vertex. -/
private def targetOrder (vertex : Fin 5) := (vectorOfFn targetIncidence.property.linkOrder) vertex

/-- Read the original sector's strictly positive orientation in the common chart. -/
private def Oriented {faceCount : Nat} {owner : Stokes.Triangulation 5 faceCount} (corner : MeshCorner owner) : Prop :=
  0 < positionDeterminant (displacement (planar corner.vertex) (planar corner.next.vertex))
    (displacement (planar corner.vertex) (planar corner.previous.vertex))

/-- Decide the exact original oriented area of an occurrence. -/
private instance {faceCount : Nat} {owner : Stokes.Triangulation 5 faceCount}
    (corner : MeshCorner owner) : Decidable (Oriented corner) :=
  inferInstanceAs (Decidable (0 < positionDeterminant (displacement (planar corner.vertex) (planar corner.next.vertex))
    (displacement (planar corner.vertex) (planar corner.previous.vertex))))

/-- Read the original occurrence's intrinsic sector in the same spatial Gram chart. -/
private def sector {faceCount : Nat} {owner : Stokes.Triangulation 5 faceCount}
    (corner : MeshCorner owner) (positive : Oriented corner) : Sector Gram.euclidean :=
  intrinsic ▸ Sector.ofCorner (Corner.ofVertices
    (Face.Chart.gram (⟨1, 0, 0⟩ : Vector3 Rational) ⟨0, 1, 0⟩)
    (planar corner.vertex) (planar corner.next.vertex) (planar corner.previous.vertex) positive)

/-- The full source occurrence bank has positive metric sectors in the common chart. -/
private def sourceSectors (corner : MeshCorner (description source).triangulation) : Sector Gram.euclidean :=
  sector corner (by
    obtain ⟨face, position⟩ := corner
    have oriented : ∀ (f : Fin 3) (p : Fin 3),
        Oriented (⟨f, p⟩ : MeshCorner (description source).triangulation) := by
      refine @of_decide_eq_true _ (@Nat.decidableForallFin 3 _ (fun _ =>
        @Nat.decidableForallFin 3 _ (fun _ => inferInstance))) ?_
      decide +kernel
    exact oriented face position)

/-- The full alternate occurrence bank has positive metric sectors in the common chart. -/
private def targetSectors (corner : MeshCorner (description target).triangulation) : Sector Gram.euclidean :=
  sector corner (by
    obtain ⟨face, position⟩ := corner
    have oriented : ∀ (f : Fin 3) (p : Fin 3),
        Oriented (⟨f, p⟩ : MeshCorner (description target).triangulation) := by
      refine @of_decide_eq_true _ (@Nat.decidableForallFin 3 _ (fun _ =>
        @Nat.decidableForallFin 3 _ (fun _ => inferInstance))) ?_
      decide +kernel
    exact oriented face position)

/-- The complete original source opening reads the original checked topological link. -/
public def sourceOpening (vertex : Fin 5) : Lifted Gram.euclidean.determinant :=
  Lifted.sum Gram.euclidean_positive.2 (fun corner => (sourceSectors corner).lifted Gram.euclidean_positive)
    (sourceOrder vertex).corners

/-- The complete original alternate opening reads its own checked topological link. -/
public def targetOpening (vertex : Fin 5) : Lifted Gram.euclidean.determinant :=
  Lifted.sum Gram.euclidean_positive.2 (fun corner => (targetSectors corner).lifted Gram.euclidean_positive)
    (targetOrder vertex).corners

/-- Every source disk vertex retains the original open link convention. -/
private theorem source_open (vertex : Fin 5) : (sourceOrder vertex).closed = false :=
  (by decide +kernel : ∀ vertex : Fin 5, (sourceOrder vertex).closed = false) vertex

/-- Every alternate disk vertex retains its own original open link convention. -/
private theorem target_open (vertex : Fin 5) : (targetOrder vertex).closed = false :=
  (by decide +kernel : ∀ vertex : Fin 5, (targetOrder vertex).closed = false) vertex

/-- Every original source corner label comes from this same certified facet. -/
private theorem source_label (vertex : Fin 5) : vertex ∈ source.vertices := by
  have labels : ∀ label : Fin 5, label ∈ source.vertices := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin 5 _ (fun label =>
      @Membership.decideEq _ (instDecidableEqFin 5) label source.vertices)) ?_
    decide +kernel
  exact labels vertex

/-- The source disk retains exactly the original facet's boundary edges. -/
private theorem source_boundary (edge : Stokes.OrientedEdge 5)
    (member : edge ∈ (description source).triangulation.boundary) : edge ∈ source.edges := by
  change edge ∈ source.edges at member
  exact member

/-- The alternate disk's rotated boundary still conforms to the original facet cycle. -/
private theorem target_boundary (edge : Stokes.OrientedEdge 5)
    (member : edge ∈ (description target).triangulation.boundary) : edge ∈ source.edges := by
  let tail : List (Stokes.OrientedEdge 5) := [⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩]
  let initial : Stokes.OrientedEdge 5 := ⟨0, 1⟩
  change edge ∈ tail ++ [initial] at member
  change edge ∈ initial :: tail
  rcases Membership.mem_append.mp member with following | atStart
  · exact List.Mem.tail _ following
  · exact Membership.mem_cons.mpr (.inl (Membership.mem_singleton.mp atStart))

/-- Every original pentagon vertex has the same opening in both actual checked facet triangulations.

The two fans share no original internal diagonal. Their sectors use the
same original chart and the checker retains each disk's actual ordered
vertex link. The common boundary rays determine the complete opening.
-/
public theorem opening_agrees (vertex : Fin 5) : sourceOpening vertex = targetOpening vertex := by
  let left := sourceSurface.links vertex
  let right := targetSurface.links vertex
  have sourceRead := source.link_opening valid.1.2.2.2.2.1 left
    (source_open vertex) source_boundary
    (fun corner _ => ⟨source_label corner.vertex, source_label corner.next.vertex,
      source_label corner.previous.vertex⟩)
    ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ planar (fun label _ => chart_vertex label) (by decide +kernel)
    Gram.euclidean_positive sourceSectors (fun _ _ => rfl) (fun _ _ => rfl)
  have targetRead := source.link_opening valid.1.2.2.2.2.1 right
    (target_open vertex) target_boundary
    (fun corner _ => ⟨source_label corner.vertex, source_label corner.next.vertex,
      source_label corner.previous.vertex⟩)
    ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ planar (fun label _ => chart_vertex label) (by decide +kernel)
    Gram.euclidean_positive targetSectors (fun _ _ => rfl) (fun _ _ => rfl)
  have endpoints := source.link_endpoints_eq valid.1.2.2.2.2.1 left right
    (source_open vertex) (target_open vertex) source_boundary target_boundary
    ⟨source_label left.last.next.vertex, source_label left.first.previous.vertex⟩
    ⟨source_label right.last.next.vertex, source_label right.first.previous.vertex⟩
  have first : (sourceSectors left.last).corner.left = (targetSectors right.last).corner.left := by
    change displacement (planar left.last.vertex) (planar left.last.next.vertex) =
      displacement (planar right.last.vertex) (planar right.last.next.vertex)
    rewrite [left.last_vertex, right.last_vertex, endpoints.1]
    rfl
  have last : (sourceSectors left.first).corner.right = (targetSectors right.first).corner.right := by
    change displacement (planar left.first.vertex) (planar left.first.previous.vertex) =
      displacement (planar right.first.vertex) (planar right.first.previous.vertex)
    rewrite [left.first_vertex, right.first_vertex, endpoints.2]
    rfl
  refine sourceRead.trans (Eq.trans ?_ targetRead.symm)
  apply congrArg (Lifted.positiveTurn Gram.euclidean_positive.2)
  apply Direction.ext
  change Direction.normalizedPair (Gram.euclidean.turn
      (sourceSectors (sourceSurface.links vertex).last).corner.left
      (sourceSectors (sourceSurface.links vertex).first).corner.right) =
    Direction.normalizedPair (Gram.euclidean.turn
      (targetSectors (targetSurface.links vertex).last).corner.left
      (targetSectors (targetSurface.links vertex).first).corner.right)
  rewrite [first, last]
  rfl

end Purelib.Examples.Geometry.Polytope.Pentagon
