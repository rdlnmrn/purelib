module

import Purelib.Geometry.Surfaces.Triangulation.Turning.Refinement
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.OldVertexLink

/-! # Original occurrence turning refinement

The original incidence and its two ordered child corners are used directly with
independently supplied source and target face banks.
-/

namespace TestPurelib.Geometry.OccurrenceTurningRefinement

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} (incidence : OccurrenceIncidence gluing)
  {inputs : VectorData FaceData faceCount}
  {targetInputs : VectorData FaceData (childCount owner)}
  (original : FaceBank owner inputs) (target : FaceBank (triangulation incidence) targetInputs)

/-- The actual original corner expands to its incoming and outgoing children in order. -/
private def fiber (corner : Corner owner) : List (Corner (triangulation incidence)) :=
  [incoming incidence corner, outgoing incidence corner]

/-- The expression operation retains the selected original occurrence and both child occurrences. -/
example (corner : Corner owner) :
    (Expression.corner corner : Expression original).refine target (fiber incidence) =
      Expression.corners [incoming incidence corner, outgoing incidence corner] := rfl

/-- A signed source expression preserves its actual fibers under pointwise agreement. -/
example (other : Corner owner → List (Corner (triangulation incidence)))
    (same : ∀ corner, fiber incidence corner = other corner) (value : Expression original) :
    value.refine target (fiber incidence) = value.refine target other :=
  Expression.refine_congr target _ _ same value

/-- Refinement distributes over the displayed ordered source expression list. -/
example (values : List (Expression original)) :
    (Expression.sum values).refine target (fiber incidence) =
      Expression.sum (values.map (Expression.refine target (fiber incidence))) :=
  Expression.refine_sum target _ values

/-- The actual original corner word is regrouped into its ordered incoming/outgoing word. -/
example (occurrences : List (Corner owner)) :
    Balance target ((Expression.corners (realization := original) occurrences).refine target (fiber incidence))
      (Expression.corners (occurrences.flatMap (fiber incidence))) :=
  Balance.refine_corners target _ occurrences

end TestPurelib.Geometry.OccurrenceTurningRefinement
