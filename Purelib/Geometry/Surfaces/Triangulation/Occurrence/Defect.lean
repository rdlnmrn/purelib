module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

/-! # Lifted contributions of original corner occurrences

The evaluator reads the original face cache and an ordered link directly.  It
also applies to occurrence gluings whose source is not a simplicial manifold.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

/-- Transport an actual original cached corner through its own positive face map. -/
@[expose] def corner (bank : FaceBank owner inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (occurrence : Corner owner) : Lifted parameter :=
  Lifted.transport (maps.get occurrence.face) (factorPositive occurrence.face) positive
    ((bank.get occurrence.face).cornerTurn occurrence.position)

/-- Subtract the ordered actual corner turns from the link's full or half turn.

The supplied order retains every corner occurrence, including repetitions of
vertex labels or edge cells. Signed complete turns remain in the lifted result. -/
@[expose] def vertexContribution (bank : FaceBank owner inputs) (order : LinkOrder owner)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) : Lifted parameter :=
  Lifted.compose (if order.closed then Lifted.fullTurn positive else Lifted.halfTurn positive)
    (Lifted.sum positive (corner bank positive maps factorPositive) order.corners).inverse

/-- An empty submitted order contributes its selected full or half turn. -/
theorem vertexContribution_empty (bank : FaceBank owner inputs) (order : LinkOrder owner)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (empty : order.corners = []) :
    vertexContribution bank order positive maps factorPositive =
      if order.closed then Lifted.fullTurn positive else Lifted.halfTurn positive := by
  unfold vertexContribution
  rewrite [empty]
  change Lifted.compose _ (Lifted.zero positive).inverse = _
  rewrite [Lifted.inverse_zero, Lifted.compose_zero]
  rfl

/-- A zero-face source has no corner occurrences, so any submitted order selects its unit turn. -/
theorem vertexContribution_noFaces {source : Stokes.Triangulation vertexCount 0}
    {sourceInputs : VectorData FaceData 0} (bank : FaceBank source sourceInputs) (order : LinkOrder source)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (sourceInputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) :
    vertexContribution bank order positive maps factorPositive =
      if order.closed then Lifted.fullTurn positive else Lifted.halfTurn positive := by
  have empty : order.corners = [] := by
    cases order.corners with
    | nil => rfl
    | cons first _ => exact Fin.elim0 first.face
  exact vertexContribution_empty bank order positive maps factorPositive empty

/-- The same original bank, maps and link evaluate to the same lifted contribution. -/
theorem vertexContribution_eq_evaluate {orders : VectorData (LinkOrder owner) vertexCount}
    {bank : FaceBank owner inputs} (common : Turning.CommonParameter bank parameter)
    (vertex : Fin vertexCount) :
    vertexContribution bank (orders vertex) common.positive common.maps common.factor_positive =
      (Turning.Expression.vertexContribution (realization := bank) (orders := orders) vertex).evaluate common := by
  rewrite [Turning.Expression.evaluate_vertexContribution]
  unfold vertexContribution Turning.Expression.unitWeight
  cases (orders vertex).closed with
  | false =>
      change Lifted.compose (Lifted.halfTurn common.positive) _ =
        Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn common.positive) 1) _
      rewrite [Lifted.naturalMultiple_one]
      rfl
  | true =>
      change Lifted.compose (Lifted.fullTurn common.positive) _ =
        Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn common.positive) 2) _
      change Lifted.compose (Lifted.fullTurn common.positive) _ =
        Lifted.compose (Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn common.positive) 1)
          (Lifted.halfTurn common.positive)) _
      rewrite [Lifted.naturalMultiple_one, Lifted.halfTurn_compose]
      rfl

end Purelib.Geometry.Surfaces.Triangulation.Occurrence
