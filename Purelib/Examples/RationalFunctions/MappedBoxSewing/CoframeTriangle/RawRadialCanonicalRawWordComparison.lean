module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonicalAdoption
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonicalRawWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawAggregate

import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Equivalence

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

namespace Coframe.Triangle.Raw.Radial.Canonical.RawWord

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The original raw corner word contributes its same three singleton source rows. -/
private def sourceRows : VectorData (List (Fin 3)) 3 := vectorOfFn fun position => [position]

/-- Each source singleton retains its original bounded corner occurrence. -/
private theorem source_row (position : Fin 3) : sourceRows.get position = [position] :=
  vectorOfFn_apply _ position

/-- Select the original three radial target words from the retained six-row column without replaying maps. -/
private def targetRows : VectorData (List Cell) 3 :=
  .cons (Aggregate.targetRows.get 1) (.cons (Aggregate.targetRows.get 3)
    (.cons (Aggregate.targetRows.get 5) .nil))

/-- The selected target row is exactly the original cached occurrence word at its original code. -/
private theorem target_row (position : Fin 3) : targetRows.get position =
    Aggregate.targetRows.get (Corners.codes.get position) := by
  refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
    (fun empty => Fin.elim0 empty) last) next) position

/-- Actual singleton incidence identifies the complete source row without changing a programme head. -/
private theorem source_row_values (position : Fin 3) :
    ((Aggregate.sourceRows.get (Corners.codes.get position)).map Aggregate.head) =
      ((sourceRows.get position).map head) := by
  rewrite [Aggregate.source_row_original, source_row]
  exact congrArg (fun value : CoherentNamed => [value]) (Aggregate.corner_head position)

/-- Exact occurrence incidence transports the complete old paid root-to-cell tuple type. -/
private theorem row_type (position : Fin 3) :
    Aggregate.Row (Corners.codes.get position) = Sum.OutputComparison
      ((sourceRows.get position).map head) ((targetRows.get position).map Canonical.head) :=
  congrArg₂ Sum.OutputComparison (source_row_values position)
    (congrArg (fun word : List Cell => word.map Canonical.head) (target_row position).symm)

/-- Every paid root-to-cell tuple is adopted from the original retained row bank before word assembly. -/
private def rows : DependentVector fun position => Sum.OutputComparison
    ((sourceRows.get position).map head) ((targetRows.get position).map Canonical.head) :=
  .ofFn fun position => Eq.mp (row_type position) (Aggregate.rows.get (Corners.codes.get position))

/-- All original outputs, target folds and request controllers survive the exact row-index adoption. -/
private theorem row_retained (position : Fin 3) : HEq (rows.get position)
    (Aggregate.rows.get (Corners.codes.get position)) := by
  have retained {first last : Type _} (same : first = last) (value : first) : HEq (Eq.mp same value) value := by
    cases same
    rfl
  change HEq ((DependentVector.ofFn _).get position) _
  rewrite [DependentVector.ofFn_get]
  exact retained (row_type position) (Aggregate.rows.get (Corners.codes.get position))

/-- The original three singleton rows flatten to the unchanged forward source occurrence word. -/
private theorem source_word : CoframeSources.rawWord.flatMap (fun position => sourceRows.get position) =
    forward := by
  change sourceRows.get 0 ++ (sourceRows.get 1 ++ (sourceRows.get 2 ++ [])) = [0, 1, 2]
  rewrite [source_row 0, source_row 1, source_row 2]
  rfl

/-- The three selected old radial rows retain exactly the original canonical cell word and order. -/
private theorem target_word : CoframeSources.rawWord.flatMap (fun position => targetRows.get position) = cells :=
  Aggregate.target_word

/-- The same saved forward raw fold is the actual singleton-row whole output. -/
private theorem source_fold : forwardFolds.value = Sum.sumList
    ((CoframeSources.rawWord.flatMap fun position => sourceRows.get position).map head) :=
  forwardFolds.value_eq.trans
    (congrArg (fun word : List (Fin 3) => Sum.sumList (word.map head)) source_word.symm)

/-- The same saved canonical cell fold is the actual retained target-row whole output. -/
private theorem target_fold : folds.1 = Sum.sumList
    ((CoframeSources.rawWord.flatMap fun position => targetRows.get position).map Canonical.head) :=
  congrArg (fun word : List Cell => Sum.sumList (word.map Canonical.head)) target_word.symm

/-- Only the absent whole row-sewing payment is constructed, using all complete original row factors. -/
private def flattened := Sum.flatMap_ofObservations sourceRows targetRows head Canonical.head rows
  CoframeSources.rawWord forwardFolds.value folds.1 source_fold target_fold

/-- The complete new sewing tuple uses the exact retained row bank and supplied old whole folds. -/
private theorem flattened_factory : flattened =
    Sum.flatMap_ofObservations sourceRows targetRows head Canonical.head rows
      CoframeSources.rawWord forwardFolds.value folds.1 source_fold target_fold := by rfl

/-- Both whole operands are the same original cached folds supplied to the row-sewing constructor. -/
private theorem flattened_original : flattened.first = forwardFolds.value ∧ flattened.last = folds.1 :=
  Sum.flatMap_ofObservations_original ..

/-- Paid partition factors attach the actual three raw programmes to their original retained canonical cell fold. -/
public def cellsCompared : NamedEquivalent forwardFolds.value.name folds.1.name :=
  Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
    flattened_original.1 flattened_original.2) flattened.comparison

/-- The original endpoint Reading pays both saved endpoint terms before yielding the same period.

Its signed count is the independently proved original crossing count one.
-/
@[expose]
public def sourcePeriod : NamedEquivalent forwardFolds.value.name period.1.name := cellsCompared.trans endpointPeriod

/-- The complete source-period comparison preserves the exact new sewing then old endpoint-payment association. -/
private theorem source_period_original : sourcePeriod = cellsCompared.trans endpointPeriod := by rfl

end Coframe.Triangle.Raw.Radial.Canonical.RawWord

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
