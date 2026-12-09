module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing.Exterior.Observation
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Basic

/-! # Green sewing with the original grouped exterior observations -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison.ExteriorSubdivision

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon.Stokes (Triangulation)

variable {coarseCount vertexCount faceCount count : Nat}
  {owner : Triangulation coarseCount faceCount} {face : Fin faceCount}
  {vertex : Fin coarseCount → Fin vertexCount}
  {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
  {programs : VectorData (VectorData RefinementProgram 4) count}

/-- A side observation uses the exact saved path and retained fine observations of one coarse side. -/
abbrev ObservedSide (subdivision : ExteriorSubdivision owner face vertex cells word)
    (position : Fin 3) (observations : ∀ side, (occurrenceProgram programs side).Observation) :=
  (path : {value : type_of% (subdivision.path position) // value = subdivision.path position}) ×
    Sum.ObservedFold (fun index => (observations (path.val.step index).val).output)
      (fun index => (observations (path.val.step index).val).geometric) path.val.positions

/-- An observed side fold reads exactly the same ordered fine programme labels. -/
theorem ObservedSide.output_original {subdivision : ExteriorSubdivision owner face vertex cells word}
    {position : Fin 3} {observations : ∀ side, (occurrenceProgram programs side).Observation}
    (row : ObservedSide subdivision position observations) :
    row.2.value = RefinementProgram.outputSum ((subdivision.sides position).map (occurrenceProgram programs)) := by
  let path := row.1.val
  let program := occurrenceProgram programs
  have original : path.readSteps (fun step => step.val) = subdivision.sides position :=
    (congrArg (fun actual => actual.readSteps (fun step => step.val)) row.1.property).trans
      (subdivision.path_readSteps position)
  have readback := RefinementProgram.observedFold_output (fun index => program (path.step index).val)
    (fun index => observations (path.step index).val) path.positions row.2
  have mapped := (path.map_positions (fun step => program step.val)).trans
    (path.map_readSteps (fun step => step.val) program).symm
  exact readback.trans (congrArg RefinementProgram.outputSum
    (mapped.trans (congrArg (List.map program) original)))

/-- Assemble the three original coarse-to-fine observations in their exact exterior order.

Both complete original folds and the same original fine observation
bank are retained. The supplied comparisons concern each individual
side and its own directed path.
-/
def compareConnections (subdivision : ExteriorSubdivision owner face vertex cells word)
    (coarsePrograms : Fin 3 → RefinementProgram)
    (coarseObservations : ∀ position, (coarsePrograms position).Observation)
    (observations : ∀ side, (occurrenceProgram programs side).Observation)
    (coarse : Sum.ObservedFold (fun position => (coarseObservations position).output)
      (fun position => (coarseObservations position).geometric) (List.ofFn fun position : Fin 3 => position))
    (fine : Sum.ObservedFold (fun side => (observations side).output)
      (fun side => (observations side).geometric) subdivision.exterior)
    (rows : ∀ position, ObservedSide subdivision position observations)
    (compared : ∀ position, NamedEquivalent (coarseObservations position).output.name (rows position).2.value.name) :
    NamedEquivalent coarse.value.name fine.value.name := by
  let positions := List.ofFn (fun position : Fin 3 => position)
  let sourceHeads := fun position => (coarseObservations position).output
  let targetHeads := fun side => (observations side).output
  let sourceOriginal := fun position => (coarseObservations position).output_original
  let targetOriginal := fun side => (observations side).output_original
  let outputs := fun position => (rows position).2.value
  let originals := fun position => (rows position).output_original
  have first := RefinementProgram.observedFold_output coarsePrograms coarseObservations positions coarse
  have last := RefinementProgram.observedFold_output (occurrenceProgram programs) observations
    subdivision.exterior fine
  let result := RefinementProgram.outputSum_flatMap_compare_ofObservations coarsePrograms subdivision.sides
    (occurrenceProgram programs) sourceHeads targetHeads sourceOriginal targetOriginal outputs originals compared
    positions coarse.value fine.value first last
  have original := RefinementProgram.outputSum_flatMap_compare_ofObservations_original coarsePrograms subdivision.sides
    (occurrenceProgram programs) sourceHeads targetHeads sourceOriginal targetOriginal outputs originals compared
    positions coarse.value fine.value first last
  exact Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
    original.1 original.2) result.equivalent

/-- Sew the original Green cells to the three coarse physical connections through their directed exterior groups.

Genuine reversed interior curves and tangents cancel the original seam
programmes. The original finely indexed exterior fold serves both that
Green sewing and the grouped comparison with the supplied coarse fold.
-/
def sewObserved (subdivision : ExteriorSubdivision owner face vertex cells word)
    {areas : VectorData CachedProgram count} {locals : Bank areas programs}
    (retained : SumComparison locals word)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (opposite : ∀ pair ∈ subdivision.pairs, Opposite cells curves differentials pair)
    (coarsePrograms : Fin 3 → RefinementProgram)
    (coarseObservations : ∀ position, (coarsePrograms position).Observation)
    (observations : ∀ side, (occurrenceProgram programs side).Observation)
    (coarse : Sum.ObservedFold (fun position => (coarseObservations position).output)
      (fun position => (coarseObservations position).geometric) (List.ofFn fun position : Fin 3 => position))
    (fine : Sum.ObservedFold (fun side => (observations side).output)
      (fun side => (observations side).geometric) subdivision.exterior)
    (rows : ∀ position, ObservedSide subdivision position observations)
    (compared : ∀ position, NamedEquivalent (coarseObservations position).output.name (rows position).2.value.name) :
    NamedEquivalent retained.area.name coarse.value.name := by
  let heads := vectorOfFn fun cell => vectorOfFn fun side => (observations (cell, side)).output
  have original (cell : Fin count) (side : Fin 4) : (heads.get cell).get side = ((programs.get cell).get side).output :=
    (congrArg (fun row : VectorData CoherentNamed 4 => row.get side) (vectorOfFn_apply _ cell)).trans
      ((vectorOfFn_apply _ side).trans (observations (cell, side)).output_original)
  have fineOriginal := RefinementProgram.observedFold_output (occurrenceProgram programs) observations
    subdivision.exterior fine
  let sewnFine := Family.SourceComparison.sewn cells retained forms curves differentials admitted heads original
    subdivision.exterior subdivision.pairs subdivision.incidence opposite fine.value fineOriginal
  exact sewnFine.trans (subdivision.compareConnections coarsePrograms coarseObservations observations
    coarse fine rows compared).symm

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison.ExteriorSubdivision
