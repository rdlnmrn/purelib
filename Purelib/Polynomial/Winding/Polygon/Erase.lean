module
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Cyclic.Successor

public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Winding.Polygon.Triangulation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Data.Vector.Remove
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-!
# Exact winding accounting for one vertex deletion

The original clipped boundary retains its computed chord occurrence. Its
prefix and suffix identify the old two incident sides, including deletion
of the anchor. The removed triangle accounts for the difference of the
two boundary sums; neither sum is asserted to remain unchanged.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Basic

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Data.Int
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes

variable {vertexCount size : Nat}

/-- The anchored boundary sum reads the same ordered cyclic polynomial winding table.

The exact edge-list identity preserves every original bounded label and
its closing occurrence. Mapping the same coordinate reading transports
the scalar sum without identifying functions or changing vertex owners.
-/
theorem edgeSum_eq_cyclicSum (polynomial : CoefficientPolynomial) (coordinates : Fin vertexCount → Canonical)
    (positive : 0 < size + 1) (vertices : Vec (Fin vertexCount) (size + 1)) :
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
        (List.ofFn fun index : Fin (size + 1) =>
          (Path.Segment.segment polynomial (coordinates (vertices index))
            (coordinates (vertices (Successor.cyclicSuccessor positive index)))).doubledWinding).sum := by
  let weight := fun edge : OrientedEdge vertexCount =>
    (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding
  have edges := congrArg (List.map weight) (VertexWord.boundary_eq_ofFn positive vertices)
  have readings := OfFn.Basic.map_ofFn
    (function := fun index : Fin (size + 1) =>
      (⟨vertices index, vertices (Successor.cyclicSuccessor positive index)⟩ : OrientedEdge vertexCount))
    (transform := weight)
  exact congrArg List.sum (edges.trans readings)

/-- Deleting one original occurrence subtracts precisely its oriented corner triangle from the boundary winding.

The computed chord belongs to the same retained clipped word. Its reverse
closes the removed triangle, and its two other sides are the original
incident occurrences. Arbitrary polynomial values, repeated coordinates
and deletion of the anchor require no nonvanishing or orientation input.
-/
theorem edgeSum_erase (polynomial : CoefficientPolynomial) (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (size + 2)) (position : Fin (size + 2)) :
    let split := VertexWord.eraseSplit vertices position
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
        ((VertexWord.boundary (Remove.erase vertices position)).map fun edge =>
          (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum +
          ((Path.Segment.segment polynomial (coordinates split.edge.start)
              (coordinates (vertices position))).doubledWinding +
            (Path.Segment.segment polynomial (coordinates (vertices position))
              (coordinates split.edge.finish)).doubledWinding +
            (Path.Segment.segment polynomial (coordinates split.edge.finish)
              (coordinates split.edge.start)).doubledWinding) := by
  let split := VertexWord.eraseSplit vertices position
  let weight := fun edge : OrientedEdge vertexCount =>
    (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding
  let before := (split.before.map weight).sum
  let after := (split.after.map weight).sum
  let first := (Path.Segment.segment polynomial (coordinates split.edge.start)
    (coordinates (vertices position))).doubledWinding
  let last := (Path.Segment.segment polynomial (coordinates (vertices position))
    (coordinates split.edge.finish)).doubledWinding
  let diagonal := weight split.edge
  have expanded := winding_reordering polynomial coordinates (VertexWord.eraseSplit_reinsert vertices position)
  change ((split.before ++ ⟨split.edge.start, vertices position⟩ ::
    ⟨vertices position, split.edge.finish⟩ :: split.after).map weight).sum = _ at expanded
  rewrite [Map.map_append, Fold.sum_append Arithmetic.zero_add Arithmetic.add_assoc] at expanded
  change before + (first + (last + after)) = ((VertexWord.boundary vertices).map weight).sum at expanded
  have clipped := congrArg (fun edges : List (OrientedEdge vertexCount) => (edges.map weight).sum) split.equation
  rewrite [Map.map_append, Fold.sum_append Arithmetic.zero_add Arithmetic.add_assoc] at clipped
  change ((VertexWord.boundary (Remove.erase vertices position)).map weight).sum =
    before + (diagonal + after) at clipped
  have reverse := segmentRaw_reverse polynomial (coordinates split.edge.start) (coordinates split.edge.finish)
  calc
    _ = before + (first + (last + after)) := expanded.symm
    _ = (before + (diagonal + after)) + (first + last + -diagonal) := by ring1
    _ = _ := by
      rewrite [clipped, reverse]
      rfl

end Purelib.Polynomial.Winding.Polygon.Basic
