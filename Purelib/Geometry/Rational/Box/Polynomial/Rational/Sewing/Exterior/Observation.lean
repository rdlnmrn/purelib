module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing.Exterior
import Purelib.Integration.Partition.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Tactic.Ring

/-! # Observed connections of the original grouped exterior paths -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison.ExteriorSubdivision

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Purelib.Integration.Partition
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {coarseCount vertexCount faceCount count : Nat}
  {owner : Triangulation coarseCount faceCount} {face : Fin faceCount}
  {vertex : Fin coarseCount → Fin vertexCount}
  {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}

/-- Read the oriented time interval of an original fine side in the coarse side's parameter. -/
@[expose] def occurrenceInterval (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (coordinate : Fin vertexCount → Rational) (side : Fin count × Fin 4) : Interval :=
  let edge := occurrenceEdge cells side
  ⟨coordinate edge.start, coordinate edge.finish⟩

/-- Compare the two original observed connections along one grouped exterior side.

The original coarse connection and complete fine observed fold are supplied
with their retained programmes and the same cached dependent path.
The true affine subinterval on each original step derives the clock
bounds. Actual positional and scaled tangent identities transport the
common form to the same observed fine path.
-/
def compareSide (subdivision : ExteriorSubdivision owner face vertex cells word) (position : Fin 3)
    (forms : VectorData (RationalFunction 2) 2)
    (coarse : RationalCurve) (coarseDifferential : coarse.Differential)
    (reference : RefinementProgram) (referenceAdmitted : reference.Admits
      (RationalForm.coefficient forms coarse coarseDifferential))
    (referenceObserved : reference.Observation)
    (stages : ∀ depth, RefinementProgram.PrimitiveStage reference depth)
    (curves : Fin count × Fin 4 → RationalCurve)
    (differentials : ∀ side, (curves side).Differential)
    (programs : Fin count × Fin 4 → RefinementProgram)
    (admitted : ∀ side ∈ subdivision.sides position,
      (programs side).Admits (RationalForm.coefficient forms (curves side) (differentials side)))
    (observations : ∀ side, (programs side).Observation)
    (coordinate : Fin vertexCount → Rational)
    (firstEndpoint : coordinate (vertex (⟨face, position⟩ : Corner owner).edge.start) = 0)
    (lastEndpoint : coordinate (vertex (⟨face, position⟩ : Corner owner).edge.finish) = 1)
    (within : ∀ side ∈ subdivision.sides position, (occurrenceInterval cells coordinate side).Valid)
    (points : ∀ side ∈ subdivision.sides position, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      (curves side).point time = coarse.point (Affine.sourceParameter (occurrenceInterval cells coordinate side) time))
    (tangents : ∀ side ∈ subdivision.sides position, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      let interval := occurrenceInterval cells coordinate side
      (differentials side).tangent time = coarseDifferential.tangent (Affine.sourceParameter interval time) *
        (⟨interval.finish - interval.start, 0⟩ : Canonical))
    (savedPath : {value : type_of% (subdivision.path position) // value = subdivision.path position})
    (fold : Sum.ObservedFold (fun index => (observations (savedPath.val.step index).val).output)
      (fun index => (observations (savedPath.val.step index).val).geometric) savedPath.val.positions) :
    NamedEquivalent referenceObserved.output.name fold.value.name := by
  let path := savedPath.val
  let occurrence := fun index => (path.step index).val
  let interval := fun index => occurrenceInterval cells coordinate (occurrence index)
  let clock := fun index => Affine.sourceParameter (interval index)
  let speed := fun index => (interval index).finish - (interval index).start
  have wordOriginal : path.readSteps (fun step => step.val) = subdivision.sides position :=
    (congrArg (fun actual => actual.readSteps (fun step => step.val)) savedPath.property).trans
      (subdivision.path_readSteps position)
  have terminalOriginal : path.terminal = vertex (⟨face, position⟩ : Corner owner).edge.finish :=
    (congrArg (fun actual => actual.terminal) savedPath.property).trans (subdivision.path_terminal position)
  have member (index : Fin ((subdivision.sides position).map fun side => (occurrenceEdge cells side).finish).length) :
      occurrence index ∈ subdivision.sides position := by
    rewrite [← wordOriginal, path.readSteps_eq_ofFn]
    exact Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  refine RefinementProgram.path_whole_output_equivalent_ofObservedFold path
    (fun step => programs step.val) (fun step => RationalForm.coefficient forms _ (differentials step.val))
    (fun index => admitted (occurrence index) (member index)) coordinate clock (fun index _ => speed index)
    ?_ ?_ (fun index time lower upper => Affine.sourceParameter_bounds (within _ (member index)) lower upper)
    (fun index => speed index ^ 2) (fun index => speed index ^ 2) (fun _ => 0)
    (fun _ _ _ _ => le_refl _) ?_ ?_ reference _ referenceAdmitted ?_ firstEndpoint
    ((congrArg coordinate terminalOriginal).trans lastEndpoint) stages referenceObserved
    (fun index => observations (occurrence index)) fold
  · intro index
    have start : clock index 0 = (interval index).start := by
      dsimp only [clock, Affine.sourceParameter]
      ring1
    exact start.trans (congrArg coordinate (path.step index).property.1)
  · intro index
    have finish : clock index 1 = (interval index).finish := by
      dsimp only [clock, Affine.sourceParameter]
      ring1
    exact finish.trans (congrArg coordinate (path.step index).property.2)
  · intro index first last _ _ _ _
    exact (show (clock index first - clock index last) ^ 2 = speed index ^ 2 * (first - last) ^ 2 by
      dsimp only [clock, speed, Affine.sourceParameter]
      ring1).le
  · intro index first last _ _ _ _
    exact (show (clock index first - clock index last - speed index * (first - last)) ^ 2 =
        0 * (first - last) ^ 4 by
      dsimp only [clock, speed, Affine.sourceParameter]
      ring1).le
  · intro index time lower upper
    exact RationalForm.coefficient_of_point_scaled_tangent forms coarseDifferential
      (differentials (occurrence index)) (clock index time) time (speed index)
      (points (occurrence index) (member index) time lower upper)
      (tangents (occurrence index) (member index) time lower upper)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison.ExteriorSubdivision
