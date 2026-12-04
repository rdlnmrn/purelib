module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Balance
import Purelib.Data.List.Map

/-!
# Signed expressions under actual ordered corner refinement

Pointwise occurrence readbacks identify the displayed replacement grammar.
Finite corner sums retain their actual order, with regrouping expressed as
an original Balance derivation. Signed subtraction uses only the retained
sum and removed contribution derivations, rather than an assumed residual.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List

variable {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount} {original : FaceBank owner inputs}
  {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount}
  {targetInputs : VectorData FaceData targetFaceCount}

namespace Expression

/-- Pointwise agreement of ordered corner fibers preserves the complete signed replacement expression. -/
theorem refine_congr (target : FaceBank targetOwner targetInputs)
    (first last : Corner owner → List (Corner targetOwner)) (same : ∀ occurrence, first occurrence = last occurrence)
    (value : Expression original) : value.refine target first = value.refine target last := by
  induction value with
  | zero => rfl
  | half count => rfl
  | corner occurrence => exact congrArg (corners (realization := target)) (same occurrence)
  | add left right before after => exact congrArg₂ Expression.add before after
  | negate value retained => exact congrArg Expression.negate retained

/-- Replacing original corners commutes with the same displayed finite expression sum in its retained order. -/
theorem refine_sum (target : FaceBank targetOwner targetInputs)
    (fiber : Corner owner → List (Corner targetOwner)) (values : List (Expression original)) :
    (sum values).refine target fiber = sum (values.map (refine target fiber)) := by
  induction values with
  | nil => rfl
  | cons head tail retained => exact congrArg (Expression.add (head.refine target fiber)) retained

/-- An original ordered corner list refines to the same ordered list of its actual replacement corner sums. -/
theorem refine_corners (target : FaceBank targetOwner targetInputs)
    (fiber : Corner owner → List (Corner targetOwner)) (occurrences : List (Corner owner)) :
    (corners (realization := original) occurrences).refine target fiber =
      sum (occurrences.map fun occurrence => corners (fiber occurrence)) := by
  induction occurrences with
  | nil => rfl
  | cons head tail retained => exact congrArg (Expression.add (corners (fiber head))) retained

end Expression

namespace Balance

/-- Regroup the same two displayed corner words into their original concatenated occurrence sum. -/
@[expose] def corners_append (left right : List (Corner owner)) :
    Balance original (Expression.corners (left ++ right))
      (.add (Expression.corners left) (Expression.corners right)) := by
  change Balance original (Expression.sum ((left ++ right).map Expression.corner)) _
  rewrite [Map.map_append]
  exact sum_append _ _

/-- Reorder the same actual corner occurrences without changing their retained geometric expression. -/
@[expose] def corners_reorder {left right : List (Corner owner)} (ordering : List.Perm left right) :
    Balance original (Expression.corners left) (Expression.corners right) :=
  .reorder (left.map Expression.corner) (right.map Expression.corner) (by
    induction ordering with
    | nil => exact .nil
    | cons head tail retained => exact .cons _ retained
    | swap first last tail => exact .swap _ _ _
    | trans first last before after => exact .trans before after)

/-- Regroup the displayed refined original corner list into its exact concatenated target occurrence word. -/
@[expose] def refine_corners (target : FaceBank targetOwner targetInputs)
    (fiber : Corner owner → List (Corner targetOwner)) (occurrences : List (Corner owner)) :
    Balance target ((Expression.corners (realization := original) occurrences).refine target fiber)
      (Expression.corners (occurrences.flatMap fiber)) := by
  rewrite [Expression.refine_corners]
  exact .symm (corners_flatMap fiber occurrences)

/-- Isolate the second actual signed contribution using the retained total and first contribution derivations.

The construction inserts the original first expression and its own reversal,
regroups those exact terms and applies the supplied derivations. It introduces
no freely chosen cancellation or desired residual balance premise.
-/
@[expose] def subtract_left {left right total removed : Expression original}
    (whole : Balance original (.add left right) total) (first : Balance original left removed) :
    Balance original right (.add (.negate removed) total) :=
  .trans (.symm (.zero_left right))
    (.trans (.add (.symm (.cancel left)) (.refl right))
      (.trans (.add (.commute left (.negate left)) (.refl right))
        (.trans (.associate (.negate left) left right) (.add (.negate first) whole))))

end Balance

end Purelib.Geometry.Surfaces.Triangulation.Turning
