module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side

import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Gaussian.Cast
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Polynomial.Bounds.Horner
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Triangulation (Corner Slot slotCount)

/-- Compute the single missing horizontal coordinate budget from the same original coframe interpolation table. -/
@[expose] public def horizontal : Horner := Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound

/-- Compute the single missing vertical coordinate budget before constructing the actual grid bank. -/
@[expose] public def vertical : Horner := Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound

/-- Retain the same already certified quantitative image floor without changing its numerical expression. -/
@[expose] public def floor : Rational := (1 * 1 : Rational) ^ 2 * 1 / (2 + upper)

/-- The actual preparation field type retains both original coordinate and Horner cache owners. -/
@[expose]
public def Preparation : Type 2 := Grid.Prepared Box.unit (coordinates 0) (coordinates 1) horizontal vertical floor

/-- Construct only the missing grid bank from the same coframe geometry and exact retained coordinate budgets. -/
@[expose] public def preparation : {retained : Preparation // Grid.CanonicalVertices retained} :=
  Grid.Matrix.prepare Box.unit matrix ray coordinates (Grid.Matrix.coefficients_value matrix ray)
    horizontal vertical rfl rfl 1 1 1 upper (by decide) (by decide) (by decide) upper_nonnegative
    (by decide) (by decide) (by decide) (by decide) bounds

/-- The actual retained preparation is read directly from its original constructor result. -/
@[expose] public def prepared : Preparation := preparation.val

/-- The original parameter box has its genuine two strict coordinate widths. -/
public theorem proper : Box.unit.Proper := ⟨by decide, by decide⟩

/-- The same genuine grid captures its actual coordinate mesh, paths and original leaf scan adopters once. -/
@[expose] public def filling : Grid.Filled prepared := Grid.fill prepared proper

/-- The two actual coordinate budgets retain their complete existing Horner-factory equations. -/
private theorem budget_original :
    horizontal = Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound ∧
      vertical = Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound := ⟨rfl, rfl⟩

/-- The new preparation retains the complete original matrix constructor and both supplied cached Horner values. -/
private theorem preparation_original : preparation =
    Grid.Matrix.prepare Box.unit matrix ray coordinates (Grid.Matrix.coefficients_value matrix ray)
      horizontal vertical rfl rfl 1 1 1 upper (by decide) (by decide) (by decide) upper_nonnegative
      (by decide) (by decide) (by decide) (by decide) bounds := by rfl

/-- The materialized filling is exactly the existing operation on that same saved preparation. -/
private theorem filling_original : filling = Grid.fill prepared proper := by rfl

/-- Canonical parameter vertices are inherited from the same actual prepared result. -/
public theorem canonical : Grid.CanonicalVertices prepared := preparation.property

/-- The global scan bank retains each original leaf comparison under the same inverse incidence code. -/
private theorem comparison_original (index : Fin (slotCount filling.realization.mesh.triangulation)) :
    HEq (filling.originalComparisons.get index)
      (Grid.cornerComparison prepared filling.realization.mesh
        (Corner.ofCode filling.realization.mesh.triangulation
          (filling.realization.gluing.corners index))) :=
  filling.comparisonReadback index

/-- Actual incidence and retained whole-leaf products derive full turn, crossing and raw boundary cancellation. -/
private theorem boundary_readings :
    Lifted.sum (by decide : (0 : Rational) < 1)
        (fun slot => (comparison filling.originalComparisons slot).traversal.turn)
        (Slot.boundaryOccurrences filling.realization.mesh.triangulation) =
      Lifted.zero (by decide) ∧
    boundaryCrossings filling.originalComparisons = 0 ∧
      sumFin
        (fun index => (path filling.originalPaths (.boundary index)).doubledWinding) = 0 :=
  Grid.Filled.boundary_readings_of_comparisons filling (by decide) filling.originalComparisons canonical

/-- The initial whole interpolation side is the same original source preparation's tangent field. -/
public theorem initial_source (time : Rational) :
    Grid.image (coordinates 0) (coordinates 1) ⟨0, time⟩ = (sourcePreparations.get 1).chartTangent time := by
  have actual := Grid.Matrix.coefficients_value matrix ray (⟨0, time⟩ : Canonical)
  change Grid.image (coordinates 0) (coordinates 1) ⟨0, time⟩ =
    Point.Vector.transform (Matrix.identityInterpolation
      (Matrix.map (fun table => table.eval (Point.environment (⟨0, time⟩ : Point Rational))) matrix) 0)
      (⟨ray.x.eval (Point.environment (⟨0, time⟩ : Point Rational)),
        ray.y.eval (Point.environment (⟨0, time⟩ : Point Rational))⟩ : Point Rational) at actual
  rewrite [Matrix.identityInterpolation_zero, Point.Vector.transform_identity] at actual
  have rayValue : (⟨ray.x.eval (Point.environment (⟨0, time⟩ : Point Rational)),
      ray.y.eval (Point.environment (⟨0, time⟩ : Point Rational))⟩ : Point Rational) = sourceVelocities.get 1 := by
    apply Point.ext <;> exact Sparse.eval_constant _ _
  exact actual.trans (rayValue.trans (source_tangent 1 time).symm)

/-- Retain the original ordered right-boundary leaf codes once outside all occurrence readers. -/
private def rightCodes := Grid.boundaryIndices prepared 1

/-- The bounded right-occurrence type keeps its exact original retained code-list owner. -/
private def RightIndex : Type := Fin rightCodes.length

/-- Read each same original right code without regenerating the side word or its mesh. -/
private def rightCode (index : RightIndex) : Fin prepared.leaves.length :=
  rightCodes[index.val]'index.isLt

/-- Each right occurrence reads its same retained original leaf box. -/
private def rightLeaf (index : RightIndex) : Box :=
  prepared.leaves[(rightCode index).val]'(rightCode index).isLt

/-- The retained right word has the complete original code-list factory equation. -/
private theorem rightCodes_original : rightCodes = Grid.boundaryIndices prepared 1 := by rfl

/-- True original boundary membership puts every selected leaf on interpolation coordinate one. -/
private theorem right_on_side (index : RightIndex) : (rightLeaf index).xUpper = 1 :=
  Grid.boundaryIndices_on_side prepared 1 index

/-- Every same retained boundary leaf stays in the original parameter box. -/
private theorem right_refines (index : RightIndex) : (rightLeaf index).Refines Box.unit := by
  have member : rightLeaf index ∈ prepared.leaves := List.getElem_mem (rightCode index).isLt
  have retained := Eq.mp (congrArg (fun leaves : List Box => rightLeaf index ∈ leaves)
    (Grid.prepared_leaves prepared)) member
  exact PreparedBoxPartitions.cells_refine prepared.actualDepth Box.unit retained

/-- Read the actual chronological source parameter of one original right-boundary affine restriction. -/
private def rightTime (index : RightIndex) (time : Rational) : Rational :=
  (rightLeaf index).yLower + time * ((rightLeaf index).yUpper - (rightLeaf index).yLower)

/-- A true right-side leaf segment reads both original transverse and chronological parameter coordinates. -/
private theorem right_parameters (leaf : Box) (onSide : leaf.xUpper = 1) (time : Rational) :
    Affine.line (Corners.sideStart leaf 1) (Corners.sideFinish leaf 1 - Corners.sideStart leaf 1) time =
      (⟨1, leaf.yLower + time * (leaf.yUpper - leaf.yLower)⟩ : Canonical) := by
  have first : Corners.sideStart leaf (1 : Fin 4) = (⟨leaf.xUpper, leaf.yLower⟩ : Canonical) := by
    dsimp only [Corners.sideStart]
    rewrite [ite_eq_right (by decide : (1 : Fin 4).val ≠ 0), ite_eq_left (by decide : (1 : Fin 4).val = 1)]
    rfl
  have last : Corners.sideFinish leaf (1 : Fin 4) = (⟨leaf.xUpper, leaf.yUpper⟩ : Canonical) := by
    dsimp only [Corners.sideFinish]
    rewrite [ite_eq_right (by decide : (1 : Fin 4).val ≠ 0), ite_eq_left (by decide : (1 : Fin 4).val = 1)]
    rfl
  rewrite [first, last]
  apply Canonical.ext
  · dsimp only [Affine.line]
    simp only [-eq_self, -iff_self, Basic.add_re, Basic.mul_re, Basic.sub_re, Basic.sub_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    exact (show leaf.xUpper + (time * (leaf.xUpper - leaf.xUpper) -
      0 * (leaf.yUpper - leaf.yLower)) = leaf.xUpper by ring1).trans onSide
  · dsimp only [Affine.line]
    simp only [-eq_self, -iff_self, Basic.add_im, Basic.mul_im, Basic.sub_re, Basic.sub_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1

/-- Genuine retained leaf endpoints put every whole subinterval point in the original physical source interval. -/
private theorem rightTime_inside (index : RightIndex) (time : Rational)
    (lower : 0 ≤ time) (beforeOne : time ≤ 1) : 0 ≤ rightTime index time ∧ rightTime index time ≤ 1 := by
  have leafInside : (rightLeaf index).Contains (Affine.line (Corners.sideStart (rightLeaf index) 1)
      (Corners.sideFinish (rightLeaf index) 1 - Corners.sideStart (rightLeaf index) 1) time) :=
    Box.contains_line (Grid.WholeSides.start_inside (rightLeaf index) 1)
      (Grid.WholeSides.finish_inside (rightLeaf index) 1) ⟨lower, beforeOne⟩
  have actual := (right_refines index).contains leafInside
  have point := right_parameters (rightLeaf index) (right_on_side index) time
  have retained := Eq.mp (congrArg (fun point : Canonical => Box.unit.Contains point) point) actual
  exact retained.2.2

/-- Actual ordered boundary intervals form the original complete chronological north-side chain. -/
private theorem right_chain : EndpointInterval.Chain 0 1
    (rightCodes.map (fun code =>
      let leaf := prepared.leaves[code.val]'code.isLt
      (⟨leaf.yLower, leaf.yUpper⟩ : EndpointInterval))) :=
  Grid.boundary_cells_chain prepared Canonical.im 1

/-- The same saved original right-leaf polynomial reads the whole affine restriction of the retained coframe curve. -/
private theorem right_value (index : RightIndex) (time : Rational) :
    Path.value (Grid.boundaryPath prepared 1 (rightCode index)) (1 : Rational) time =
      terminal (rightTime index time) := by
  have retained := Grid.boundaryPath_value prepared canonical 1 (rightCode index) time
  have actual := right_parameters (rightLeaf index) (right_on_side index) time
  exact retained.trans (congrArg (fun parameters : Canonical =>
    let value := Grid.image (coordinates 0) (coordinates 1) parameters
    (⟨value.x, value.y⟩ : Pair Rational 1)) actual)

/-- Each actual right-boundary comparison remains the complete original same-leaf scan cache. -/
private theorem right_comparison_original (index : RightIndex) :
    HEq (Grid.boundaryComparison prepared 1 (rightCode index))
      (comparison (Grid.getLeaf prepared (rightCode index)).originalComparisons (Grid.sideSlot 1)) :=
  Grid.boundaryComparison_original prepared 1 (rightCode index)

/-- Each whole right-boundary occurrence retains the original varying Trace phase and actual physical tangent. -/
private theorem right_physical (index : RightIndex) (time : Rational)
    (lower : 0 ≤ time) (beforeOne : time ≤ 1) :
    (Traces.retained.get 1).output.outputPrepared.position 1 (rightTime index time) *
        Path.value (Grid.boundaryPath prepared 1 (rightCode index)) (1 : Rational) time =
      Pair.scale
        (Coframe.retained.1.eval (Point.environment ((sourcePoints (rightTime index time)).get 1)) ^ 2 *
          ((1 + ((sourcePoints (rightTime index time)).get 1).y ^ 2) ^ 2))
        ((Jacobian.Boundary.PhysicalSources.Side.prepared 1).position 1 (rightTime index time)) := by
  have inside := rightTime_inside index time lower beforeOne
  exact (congrArg (fun value : Pair Rational 1 =>
    (Traces.retained.get 1).output.outputPrepared.position 1 (rightTime index time) * value)
    (right_value index time)).trans (physical_boundary (rightTime index time) inside.1 inside.2)

/-- The original frame-product correction retains its strictly positive radial factor on each occurrence. -/
private theorem right_physical_positive (index : RightIndex) (time : Rational) :
    0 < Coframe.retained.1.eval (Point.environment ((sourcePoints (rightTime index time)).get 1)) ^ 2 *
      ((1 + ((sourcePoints (rightTime index time)).get 1).y ^ 2) ^ 2) :=
  physical_scale_positive (rightTime index time)

end Coframe.North.Mesh

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
