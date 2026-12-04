module

import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.ClippedTriangle

/-! Ordinary-import replay of the cyclic occurrence and actual crossing children. -/

namespace TestPurelib.Geometry.AffineCutReadbacks

open Purelib.Geometry.Triangles
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A triangle whose second corner is strictly across the vertical axis from the others. -/
private def triangle : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨-1, 1⟩, ⟨2, 2⟩⟩

/-- The strict crossing uses the original second corner as the cyclic apex. -/
private def apex : AffineCut.Apex (ClippedTriangle.lineStart .x 0)
    (ClippedTriangle.lineEnd .x 0) triangle := by
  refine ⟨1, ⟨true, ?_, ?_, ?_⟩⟩
  all_goals
    rw [AffineCut.rotate_one, ClippedTriangle.reading_axis]
    decide +kernel

/-- The actual factory retains its fractions, points and children in one cache. -/
private def cache := AffineCut.acquireCrossing (ClippedTriangle.lineStart .x 0)
  (ClippedTriangle.lineEnd .x 0) triangle apex

/-- All cyclic starts reconstruct the same literal original face occurrences. -/
example : AffineCut.rotate triangle 0 = triangle ∧
    AffineCut.rotate triangle 1 = ⟨triangle.second, triangle.third, triangle.first⟩ ∧
    AffineCut.rotate triangle 2 = ⟨triangle.third, triangle.first, triangle.second⟩ :=
  ⟨AffineCut.rotate_zero _, AffineCut.rotate_one _, AffineCut.rotate_two _⟩

/-- The retained cyclic face is the second-corner rotation of the actual input. -/
example : cache.original = ⟨triangle.second, triangle.third, triangle.first⟩ :=
  cache.original_eq.trans (AffineCut.rotate_one triangle)

/-- The three ordered children use exactly the two points retained by that cache. -/
example : cache.children.1 = ⟨cache.original.first, cache.points.1, cache.points.2⟩ ∧
    cache.children.2.1 = ⟨cache.points.1, cache.original.second, cache.original.third⟩ ∧
    cache.children.2.2 = ⟨cache.points.1, cache.original.third, cache.points.2⟩ := by
  constructor
  · exact (congrArg Prod.fst cache.children_eq).trans (AffineCut.childFactory_first _ _ _)
  constructor
  · exact (congrArg (fun children => children.2.1) cache.children_eq).trans
      (AffineCut.childFactory_second _ _ _)
  · exact (congrArg (fun children => children.2.2) cache.children_eq).trans
      (AffineCut.childFactory_third _ _ _)

/-- Both retained fractions satisfy the strict crossing bounds. -/
example : (0 < cache.fractions.1 ∧ cache.fractions.1 ≤ 1) ∧
    (0 < cache.fractions.2 ∧ cache.fractions.2 ≤ 1) := cache.bounds

end TestPurelib.Geometry.AffineCutReadbacks
