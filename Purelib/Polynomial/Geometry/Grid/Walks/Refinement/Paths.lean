module

public import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Topology.Chain.PathBoundary

/-! Actual oriented grid-side, grid-edge and grid-walk refinements retain
their original endpoint paths, including the complete reversed words. -/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Every original oriented side word joins the same selected rectangle endpoints.

Top and left reverse both the original subedge order and each directed
coordinate pair. The exact endpoint path therefore retains their negative
orientation without changing the underlying dyadic subdivision.
-/
theorem edges_endpoints (side : GridSide) (depth : Nat) (box : Box) :
    PathEndpoints Prod.fst Prod.snd (side.edges depth box)
      (side.start box) (side.finish box) := by
  cases side with
  | bottom => exact PreparedBoxBoundary.horizontalEdges_endpoints depth _ _ _
  | right => exact PreparedBoxBoundary.verticalEdges_endpoints depth _ _ _
  | top =>
      exact (PreparedBoxBoundary.horizontalEdges_endpoints depth _ _ _).reverse
        Prod.swap (fun _ => rfl) (fun _ => rfl)
  | left =>
      exact (PreparedBoxBoundary.verticalEdges_endpoints depth _ _ _).reverse
        Prod.swap (fun _ => rfl) (fun _ => rfl)

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

namespace Purelib.Polynomial.Geometry.Grid.Walks

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient}

/-- Refining one actual signed grid edge preserves its exact retained endpoints.

The positive branches use the same horizontal or vertical dyadic word.
The reverse branch reverses both the full original child order and every
directed coordinate pair.
-/
theorem Edge.refinedKeys_endpoints (depth : Nat) : {first last : Canonical} →
    (edge : Edge grid first last) →
      PathEndpoints Prod.fst Prod.snd (edge.refinedKeys depth) first last
  | _, _, .horizontal interval _member line _onAxis =>
      PreparedBoxBoundary.horizontalEdges_endpoints depth
        interval.lower.coordinate interval.upper.coordinate line.coordinate
  | _, _, .vertical interval _member line _onAxis =>
      PreparedBoxBoundary.verticalEdges_endpoints depth
        line.coordinate interval.lower.coordinate interval.upper.coordinate
  | _, _, .reverse edge =>
      (edge.refinedKeys_endpoints depth).reverse Prod.swap (fun _ => rfl) (fun _ => rfl)

/-- The same refined original grid walk retains its full ordered endpoint path. -/
theorem Walk.refinedKeys_endpoints (depth : Nat) : {first last : Canonical} →
    (walk : Walk grid first last) →
      PathEndpoints Prod.fst Prod.snd (walk.refinedKeys depth) first last
  | _, _, .nil point => .nil point
  | _, _, .cons edge tail => (edge.refinedKeys_endpoints depth).append (tail.refinedKeys_endpoints depth)

end Purelib.Polynomial.Geometry.Grid.Walks

end
