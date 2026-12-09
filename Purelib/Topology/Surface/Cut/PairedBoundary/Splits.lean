module
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Polygon.Stokes

public import Purelib.Topology.Surface.Cut.PairedBoundary
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Sewing.PolygonSewing.BoundarySplit
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.List.Append

/-! Selected original nested boundary splits supply one original projected
pairing and both actual cut paths while sharing the supplied first remainder
without repeating an occurrence search or cyclic-tail construction. -/

namespace Purelib.Topology.Surface.Cut.PairedBoundary

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs

/-- The same nested splits retain both original open paths after their selected occurrences are removed. -/
private theorem paths_of_splits {count : Nat} {edges : List (OrientedEdge count)}
    (first : BoundarySplit edges) (remaining : List (OrientedEdge count)) (remaining_eq : remaining = first.rest)
    (second : BoundarySplit remaining) {anchor : Fin count}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish second.before first.edge.finish second.edge.start ∧
      PathEndpoints OrientedEdge.start OrientedEdge.finish second.after second.edge.finish first.edge.start := by
  cases remaining_eq
  have original := first.rest_path closed
  rewrite [second.equation] at original
  obtain ⟨middle, beforePath, following⟩ := PolygonSewing.PathEndpoints.split_append
    second.before (second.edge :: second.after) original
  cases following with
  | cons afterPath => exact ⟨beforePath, afterPath⟩

/-- The supplied retained remainder preserves the original two-split occurrence incidence. -/
private theorem occurrences_of_splits {count : Nat} {edges : List (OrientedEdge count)}
    (first : BoundarySplit edges) (remaining : List (OrientedEdge count)) (remaining_eq : remaining = first.rest)
    (second : BoundarySplit remaining) :
    EdgeReordering edges (second.rest ++ [first.edge, second.edge]) := by
  cases remaining_eq
  exact BoundarySplit.two_rests_occurrences first second

/-- Exchange the same two residual cut pieces without identifying their endpoints. -/
private theorem residual_order {count : Nat} {remaining : List (OrientedEdge count)}
    (second : BoundarySplit remaining) :
    EdgeReordering second.rest (second.before ++ second.after) :=
  Eq.mp (congrArg₂ EdgeReordering (Append.append_nil (second.after ++ second.before))
    (Append.append_nil (second.before ++ second.after)))
      (EdgeCancellation.EdgeReordering.append_swap second.after second.before [])

/-- Retain a projected pair and both original cut paths from their already selected nested splits.

The two supplied cut edges keep their own endpoints and opposite
projected labels. The supplied cached first remainder is shared by the
second split and retained Split; its identity is used only by proof helpers.
The same second remainder supplies the residual boundary. The original
pairing and Split owners store the complete occurrence incidence and
both nonempty paths without a lookup or pairing scan.
-/
public def ofSplits {source target : Nat} (labels : Fin source → Fin target)
    {edges : List (OrientedEdge source)} (first : BoundarySplit edges)
    (remaining : List (OrientedEdge source)) (remaining_eq : remaining = first.rest)
    (second : BoundarySplit remaining)
    (opposite : VertexSewing.OrientedEdge.map labels second.edge =
      (VertexSewing.OrientedEdge.map labels first.edge).reverse)
    (noReverse : ∀ left ∈ second.rest, ∀ right ∈ second.rest,
      VertexSewing.OrientedEdge.map labels right ≠ (VertexSewing.OrientedEdge.map labels left).reverse)
    {anchor : Fin source} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (beforePositive : 0 < second.before.length) (afterPositive : 0 < second.after.length) :
    (pairing : ProjectedEdgePairing labels edges) ×
      (actual : {pair : ProjectedEdgePair labels // pairing.pairs = [pair]}) × Split pairing actual.val := by
  let actual : ProjectedEdgePair labels := ⟨first.edge, second.edge, opposite⟩
  let pairing : ProjectedEdgePairing labels edges :=
    { boundary := second.rest
      pairs := [actual]
      incidence := occurrences_of_splits first remaining remaining_eq second
      noReverse := noReverse }
  have paths := paths_of_splits first remaining remaining_eq second closed
  let split : Split pairing actual :=
    ⟨⟨first, rfl⟩, ⟨remaining, remaining_eq⟩, second, rfl, paths.1, paths.2,
      beforePositive, afterPositive, residual_order second⟩
  exact ⟨pairing, ⟨actual, rfl⟩, split⟩

/-- The selected-split pairing stores exactly the same second cyclic remainder. -/
public theorem ofSplits_boundary {source target : Nat} (labels : Fin source → Fin target)
    {edges : List (OrientedEdge source)} (first : BoundarySplit edges)
    (remaining : List (OrientedEdge source)) (remaining_eq : remaining = first.rest)
    (second : BoundarySplit remaining)
    (opposite : VertexSewing.OrientedEdge.map labels second.edge =
      (VertexSewing.OrientedEdge.map labels first.edge).reverse)
    (noReverse : ∀ left ∈ second.rest, ∀ right ∈ second.rest,
      VertexSewing.OrientedEdge.map labels right ≠ (VertexSewing.OrientedEdge.map labels left).reverse)
    {anchor : Fin source} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (beforePositive : 0 < second.before.length) (afterPositive : 0 < second.after.length) :
    (ofSplits labels first remaining remaining_eq second opposite noReverse closed
      beforePositive afterPositive).1.boundary =
      second.rest := by rfl

/-- The same selected pair retains its two actual original cut edges. -/
public theorem ofSplits_edges {source target : Nat} (labels : Fin source → Fin target)
    {edges : List (OrientedEdge source)} (first : BoundarySplit edges)
    (remaining : List (OrientedEdge source)) (remaining_eq : remaining = first.rest)
    (second : BoundarySplit remaining)
    (opposite : VertexSewing.OrientedEdge.map labels second.edge =
      (VertexSewing.OrientedEdge.map labels first.edge).reverse)
    (noReverse : ∀ left ∈ second.rest, ∀ right ∈ second.rest,
      VertexSewing.OrientedEdge.map labels right ≠ (VertexSewing.OrientedEdge.map labels left).reverse)
    {anchor : Fin source} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (beforePositive : 0 < second.before.length) (afterPositive : 0 < second.after.length) :
    (ofSplits labels first remaining remaining_eq second opposite noReverse closed
      beforePositive afterPositive).2.1.val.first =
        first.edge ∧
      (ofSplits labels first remaining remaining_eq second opposite noReverse closed
      beforePositive afterPositive).2.1.val.second =
        second.edge := by
  exact ⟨rfl, rfl⟩

/-- Both retained split pieces are the original selected prefix and suffix. -/
public theorem ofSplits_words {source target : Nat} (labels : Fin source → Fin target)
    {edges : List (OrientedEdge source)} (first : BoundarySplit edges)
    (remaining : List (OrientedEdge source)) (remaining_eq : remaining = first.rest)
    (second : BoundarySplit remaining)
    (opposite : VertexSewing.OrientedEdge.map labels second.edge =
      (VertexSewing.OrientedEdge.map labels first.edge).reverse)
    (noReverse : ∀ left ∈ second.rest, ∀ right ∈ second.rest,
      VertexSewing.OrientedEdge.map labels right ≠ (VertexSewing.OrientedEdge.map labels left).reverse)
    {anchor : Fin source} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (beforePositive : 0 < second.before.length) (afterPositive : 0 < second.after.length) :
    (ofSplits labels first remaining remaining_eq second opposite noReverse closed
      beforePositive afterPositive).2.2.2.2.val.before =
        second.before ∧
      (ofSplits labels first remaining remaining_eq second opposite noReverse closed
      beforePositive afterPositive).2.2.2.2.val.after =
        second.after := by
  exact ⟨rfl, rfl⟩

end Purelib.Topology.Surface.Cut.PairedBoundary
