module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

/-!
# Evaluation of actual original vertex contributions

Each evaluated sector sum reads its original ordered corner occurrences.
Interior defect and boundary turning subtract that actual sum from the full
or half turn selected by the original checked link, retaining signed winding.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}

namespace CommonParameter

/-- The once-materialized constant-parameter map bank retains unit factor at each actual original face index. -/
theorem ofConstant_factor (positive : 0 < parameter)
    (parameter_eq : ∀ index, (inputs index).form.determinant = parameter) (index : Fin faceCount) :
    ((ofConstant (bank := realization.bank) positive parameter_eq).maps.get index).factor = 1 := by
  let entries : (selected : Fin faceCount) →
      Pair.ParameterMap Rational (inputs selected).form.determinant parameter := fun selected =>
    Pair.ParameterMap.ofFactor 1 (by decide) ((parameter_eq selected).trans (by
      rewrite [Fraction.one_mul, Fraction.one_mul]
      rfl))
  dsimp only [ofConstant, ofMaps]
  exact congrArg (fun map : Pair.ParameterMap Rational (inputs index).form.determinant parameter => map.factor)
    (DependentVector.ofFn_get entries index)

/-- A mapped actual cached corner pair identifies its canonical zero-winding lift in the same original common bank. -/
theorem corner_eq_of_pair (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    (expected : Lifted parameter)
    (pair_eq : (common.maps.get occurrence.face).apply
      ((realization.bank.get occurrence.face).directions occurrence.position).value = expected.direction.value)
    (winding_eq : expected.winding = 0) : common.corner occurrence = expected := by
  apply Lifted.ext
  · apply Direction.ext
    change Direction.normalizedPair ((common.maps.get occurrence.face).apply
      ((realization.bank.get occurrence.face).directions occurrence.position).value) = expected.direction.value
    exact (congrArg Direction.normalizedPair pair_eq).trans
      (congrArg Direction.value (Direction.ofPair_value expected.direction))
  · exact winding_eq.symm

end CommonParameter

namespace Expression

/-- An actual original interior defect evaluates to one full turn minus its same ordered incident corner sum. -/
theorem evaluate_interiorDefect (common : CommonParameter realization.bank parameter) (vertex : Fin vertexCount) :
    (interiorDefect (orders := orders) vertex).evaluate common = Lifted.compose (Lifted.fullTurn common.positive)
      (Lifted.sum common.positive common.corner (orders vertex).corners).inverse := by
  change Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn common.positive) 2)
    ((corners (orders vertex).corners).evaluate common).inverse = _
  rewrite [evaluate_corners]
  change Lifted.compose
    (Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn common.positive) 1) (Lifted.halfTurn common.positive))
    (Lifted.sum common.positive common.corner (orders vertex).corners).inverse = _
  rewrite [Lifted.naturalMultiple_one, Lifted.halfTurn_compose]
  rfl

/-- Actual original straight-edge boundary turning subtracts the same incident corner sum from one half turn. -/
theorem evaluate_boundaryTurning (common : CommonParameter realization.bank parameter) (vertex : Fin vertexCount) :
    (boundaryTurning (orders := orders) vertex).evaluate common = Lifted.compose (Lifted.halfTurn common.positive)
      (Lifted.sum common.positive common.corner (orders vertex).corners).inverse := by
  change Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn common.positive) 1)
    ((corners (orders vertex).corners).evaluate common).inverse = _
  rewrite [Lifted.naturalMultiple_one, evaluate_corners]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
