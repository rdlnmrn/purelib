module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append

/-! # Grouped exterior sides of an original triangular face's quadrilateral dissection -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List (Path)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {coarseCount vertexCount faceCount count : Nat}

/-- Read the oriented edge at the original quadrilateral and side indices. -/
@[expose] def occurrenceEdge (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (occurrence : Fin count × Fin 4) : OrientedEdge vertexCount :=
  (cells.get occurrence.1).boundaryEdge occurrence.2

set_option genInjectivity false in
/-- The ordered quadrilateral exterior words refine the three actual sides of an original face.

The original face vertices embed into the independently indexed
dissection bank. Each group retains its original cell-side occurrences in directed
path order. Together with both occurrences of every opposite internal pair,
these groups account for the exact supplied dissection word.
-/
structure ExteriorSubdivision (owner : Triangulation coarseCount faceCount) (face : Fin faceCount)
    (vertex : Fin coarseCount → Fin vertexCount)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count) (word : List (Fin count)) where
  /-- Distinct vertices of the original face retain distinct indices in the dissection bank. -/
  vertex_injective : ∀ first last : Fin 3,
    vertex (⟨face, first⟩ : Corner owner).vertex = vertex (⟨face, last⟩ : Corner owner).vertex →
      (⟨face, first⟩ : Corner owner).vertex = (⟨face, last⟩ : Corner owner).vertex
  /-- The exterior occurrences along each original oriented triangle side. -/
  sides : Fin 3 → List (Fin count × Fin 4)
  /-- Every exterior group starts and ends at the exact original corner vertices. -/
  endpoints : ∀ position : Fin 3,
    let edge := (⟨face, position⟩ : Corner owner).edge
    PathEndpoints (fun side => (occurrenceEdge cells side).start) (fun side => (occurrenceEdge cells side).finish)
      (sides position) (vertex edge.start) (vertex edge.finish)
  /-- The retained pairs of original internal cell-side occurrences. -/
  pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4))
  /-- Each original pair has opposite directed endpoints. -/
  opposite : ∀ pair ∈ pairs, occurrenceEdge cells pair.2 = (occurrenceEdge cells pair.1).reverse
  /-- Every supplied original occurrence appears in the exterior groups or the opposite pair inventory. -/
  incidence : List.Perm (occurrences cells word)
    (((List.ofFn fun position : Fin 3 => position).flatMap sides) ++
      pairs.flatMap (fun pair => [pair.1, pair.2]))

namespace ExteriorSubdivision

variable {owner : Triangulation coarseCount faceCount} {face : Fin faceCount}
  {vertex : Fin coarseCount → Fin vertexCount}
  {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}

/-- Read the entire exterior in the original three-side order, preserving all sub-occurrences. -/
@[expose] def exterior (subdivision : ExteriorSubdivision owner face vertex cells word) : List (Fin count × Fin 4) :=
  (List.ofFn fun position : Fin 3 => position).flatMap subdivision.sides

/-- The exterior is precisely the first, second and third original directed side words. -/
theorem exterior_eq (subdivision : ExteriorSubdivision owner face vertex cells word) :
    subdivision.exterior = subdivision.sides 0 ++ subdivision.sides 1 ++ subdivision.sides 2 := by
  let positions := (List.ofFn fun position : Fin 3 => position)
  change positions.flatMap subdivision.sides = _
  have order : positions = [0, 1, 2] := by
    dsimp only [positions]
    rewrite [Purelib.Data.List.OfFn.Basic.ofFn_succ, Purelib.Data.List.OfFn.Basic.ofFn_succ,
      Purelib.Data.List.OfFn.Basic.ofFn_succ, List.ofFn_zero]
    rfl
  rewrite [order]
  change subdivision.sides 0 ++ (subdivision.sides 1 ++ (subdivision.sides 2 ++ [])) = _
  rewrite [Purelib.Data.List.Append.append_nil, List.append_assoc]
  rfl

/-- The whole ordered exterior returns to the original triangle's starting vertex. -/
theorem exterior_endpoints (subdivision : ExteriorSubdivision owner face vertex cells word) :
    PathEndpoints (fun side => (occurrenceEdge cells side).start) (fun side => (occurrenceEdge cells side).finish)
      subdivision.exterior (vertex (⟨face, 0⟩ : Corner owner).vertex)
      (vertex (⟨face, 0⟩ : Corner owner).vertex) := by
  rewrite [subdivision.exterior_eq]
  exact ((subdivision.endpoints 0).append (subdivision.endpoints 1)).append (subdivision.endpoints 2)

/-- View one exterior group as the existing dependent path on its actual directed occurrences. -/
def path (subdivision : ExteriorSubdivision owner face vertex cells word) (position : Fin 3) :
    Path (fun start finish => {side : Fin count × Fin 4 //
      (occurrenceEdge cells side).start = start ∧ (occurrenceEdge cells side).finish = finish})
      (fun _ => True) (vertex (⟨face, position⟩ : Corner owner).edge.start)
      ((subdivision.sides position).map fun side => (occurrenceEdge cells side).finish) :=
  (subdivision.endpoints position).toPath _ _ _

/-- The dependent path finishes at the next original corner of that same triangle side. -/
theorem path_terminal (subdivision : ExteriorSubdivision owner face vertex cells word) (position : Fin 3) :
    (subdivision.path position).terminal = vertex (⟨face, position⟩ : Corner owner).edge.finish :=
  (subdivision.endpoints position).toPath_terminal _ _ _

/-- Reading the actual dependent steps recovers that same exterior group in order. -/
theorem path_readSteps (subdivision : ExteriorSubdivision owner face vertex cells word) (position : Fin 3) :
    (subdivision.path position).readSteps (fun step => step.val) = subdivision.sides position :=
  (subdivision.endpoints position).toPath_readSteps _ _ _

/-- Reading and flattening the three actual dependent paths recovers the exact exterior of the incidence check. -/
theorem paths_flatten (subdivision : ExteriorSubdivision owner face vertex cells word) :
    (List.ofFn fun position : Fin 3 => position).flatMap
      (fun position => (subdivision.path position).readSteps (fun step => step.val)) = subdivision.exterior :=
  Purelib.Data.List.Flatten.flatMap_congr_direct _ _ _ (fun position _ => subdivision.path_readSteps position)

end ExteriorSubdivision

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison
