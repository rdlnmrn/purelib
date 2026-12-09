module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Topology.Polygon.Stokes
public import Purelib.Data.List.Map

/-!
# Finite constructions of original geometric balance derivations

These constructions retain the actual signed expressions and their finite
occurrence order. They apply only the explicit geometric regrouping, reversal,
cancellation and half-plane unit rules; no mixed-parameter numerical carrier
or quotient of expressions is introduced.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Balance

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount} {realization : FaceBank owner inputs} {Item : Type}

/-- Apply each retained local derivation to its same original entry in a finite ordered sum. -/
@[expose] def sum_congr (left right : Item → Expression realization) : (values : List Item) →
    (∀ entry ∈ values, Balance realization (left entry) (right entry)) →
    Balance realization (Expression.sum (values.map left)) (Expression.sum (values.map right))
  | [], _ => .refl .zero
  | head :: tail, same => .add (same head (List.Mem.head tail))
      (sum_congr left right tail (fun entry member => same entry (List.Mem.tail head member)))

/-- Interchange the same four displayed signed contributions using only actual regrouping and reordering. -/
@[expose] def interchange (first second third fourth : Expression realization) :
    Balance realization (.add (.add first second) (.add third fourth))
      (.add (.add first third) (.add second fourth)) :=
  .trans (.associate first second (.add third fourth))
    (.trans (.add (.refl first) (.symm (.associate second third fourth)))
      (.trans (.add (.refl first) (.add (.commute second third) (.refl fourth)))
        (.trans (.add (.refl first) (.associate third second fourth))
          (.symm (.associate first third (.add second fourth))))))

/-- The same original ordered concatenation balances to the composition of its two actual local sums. -/
@[expose] def sum_append : (left right : List (Expression realization)) →
    Balance realization (Expression.sum (left ++ right)) (.add (Expression.sum left) (Expression.sum right))
  | [], right => .symm (.zero_left (Expression.sum right))
  | head :: tail, right =>
      .trans (.add (.refl head) (sum_append tail right))
        (.symm (.associate head (Expression.sum tail) (Expression.sum right)))

/-- Pointwise signed composition balances to the separate original finite sums by retained finite interchange. -/
@[expose] def sum_pairs (left right : Item → Expression realization) : (values : List Item) →
    Balance realization (Expression.sum (values.map fun entry => .add (left entry) (right entry)))
      (.add (Expression.sum (values.map left)) (Expression.sum (values.map right)))
  | [] => .symm (.zero_left .zero)
  | head :: tail => .trans (.add (.refl (.add (left head) (right head))) (sum_pairs left right tail))
      (interchange (left head) (right head) (Expression.sum (tail.map left)) (Expression.sum (tail.map right)))

/-- Signed reversal balances to the same original ordered list of reversed contributions. -/
@[expose] def negate_sum : (values : List (Expression realization)) →
    Balance realization (.negate (Expression.sum values)) (Expression.sum (values.map Expression.negate))
  | [] => .negate_zero
  | head :: tail => .trans (.negate_add head (Expression.sum tail))
      (.add (.refl (.negate head)) (negate_sum tail))

/-- Sum displayed half-plane unit counts by exact finite integer addition. -/
@[expose] def sum_halves : (values : List Int) →
    Balance realization (Expression.sum (values.map Expression.half)) (.half (values.foldr Int.add 0))
  | [] => .symm .half_zero
  | head :: tail => .trans (.add (.refl (.half head)) (sum_halves tail))
      (.half_add head (tail.foldr Int.add 0))

/-- Sum the same retained actual corner fibers by composing their original local geometric sector sums. -/
@[expose] def corners_flatMap (fiber : Item → List (Surface.Triangulation.Corner owner)) : (values : List Item) →
    Balance realization (Expression.corners (values.flatMap fiber))
      (Expression.sum (values.map fun entry => Expression.corners (fiber entry)))
  | [] => .refl .zero
  | head :: tail => by
      have append : (fiber head ++ tail.flatMap fiber).map (Expression.corner (realization := realization)) =
          (fiber head).map Expression.corner ++ (tail.flatMap fiber).map Expression.corner := by
        exact Purelib.Data.List.Map.map_append _ _ _
      change Balance realization (Expression.sum ((fiber head ++ tail.flatMap fiber).map Expression.corner)) _
      rewrite [append]
      exact .trans (sum_append _ _) (.add (.refl (Expression.corners (fiber head))) (corners_flatMap fiber tail))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Balance
