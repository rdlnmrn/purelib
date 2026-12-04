module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawAggregate

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Data.Gaussian.Basic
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

namespace Coframe.Triangle.Raw.Backwards

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Four genuinely absent reversed programmes retain the shared stationary source and the three original corners. -/
@[expose] public def uniquePrograms : VectorData RefinementProgram 4 :=
  .cons Sides.program.reverseParameter
    (.cons (Corners.sources.get 0).program.reverseParameter
      (.cons (Corners.sources.get 1).program.reverseParameter
        (.cons (Corners.sources.get 2).program.reverseParameter .nil)))

/-- The unique programme bank retains its exact original four parameter-reversal constructors. -/
private theorem unique_programs_original : uniquePrograms =
    .cons Sides.program.reverseParameter
      (.cons (Corners.sources.get 0).program.reverseParameter
        (.cons (Corners.sources.get 1).program.reverseParameter
          (.cons (Corners.sources.get 2).program.reverseParameter .nil))) := by rfl

/-- Construct only the missing four complete reversed programme observations before any word consumer. -/
public def uniqueObservations : DependentVector fun index : Fin 4 => (uniquePrograms.get index).Observation :=
  .ofFn fun index => RefinementProgram.Observation.prepare (uniquePrograms.get index)

/-- Every missing observation has its complete actual same-programme constructor equation. -/
private theorem unique_observation_original (index : Fin 4) : uniqueObservations.get index =
    RefinementProgram.Observation.prepare (uniquePrograms.get index) := DependentVector.ofFn_get _ index

/-- Original six occurrence indices select the same shared reversed stationary programme at all three side entries. -/
@[expose] public def programs : VectorData RefinementProgram 6 :=
  .cons (uniquePrograms.get 0) (.cons (uniquePrograms.get 1)
    (.cons (uniquePrograms.get 0) (.cons (uniquePrograms.get 2)
      (.cons (uniquePrograms.get 0) (.cons (uniquePrograms.get 3) .nil)))))

/-- Every actual backward occurrence is the exact original source programme's genuine parameter reversal. -/
public theorem program_original (index : Fin 6) : programs.get index =
    (Boundary.programs.get index).reverseParameter := by
  refine Fin.cases rfl (fun second => Fin.cases rfl (fun third => Fin.cases rfl
    (fun fourth => Fin.cases rfl (fun fifth => Fin.cases rfl
      (fun sixth => Fin.cases rfl (fun empty => Fin.elim0 empty) sixth) fifth) fourth) third) second) index

/-- Complete original backward observations are adopted once in the same six-occurrence source order. -/
@[expose] public def observations : DependentVector fun index : Fin 6 => (programs.get index).Observation :=
  .cons (uniqueObservations.get 0) (.cons (uniqueObservations.get 1)
    (.cons (uniqueObservations.get 0) (.cons (uniqueObservations.get 2)
      (.cons (uniqueObservations.get 0) (.cons (uniqueObservations.get 3) .nil)))))

/-- All three stationary occurrences retain one complete reversed observation, without repeated factories. -/
private theorem stationary_original : HEq (observations.get 0) (uniqueObservations.get 0) ∧
    HEq (observations.get 2) (uniqueObservations.get 0) ∧ HEq (observations.get 4) (uniqueObservations.get 0) :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The same programme models have the true negative original stage samples. -/
private theorem sample_original (index : Fin 6) (stage : Nat) :
    ((programs.get index).model stage).integralSample =
      -((Boundary.programs.get index).model stage).integralSample := by
  rewrite [program_original]
  exact RefinementProgram.reverseParameter_integralSample _ _

/-- The actual backward programme admits the reversed raw edge's genuine negative unit derivative. -/
public theorem admitted (index : Fin 6) : (programs.get index).Admits
    (fun time => (⟨-Path.turning ((whole index).edges 3).reverse
      ((whole index).edges 3).reverse.derivatives 1 (1 - time), 0⟩ : Canonical)) := by
  rewrite [program_original]
  exact Boundary.backward_admitted index

/-- Retain the actual reverse occurrence order once, independently of any source or winding conclusion. -/
@[expose] public def word : List (Fin 6) := JacobianTriangle.word.reverse

/-- The actual backward word is the original six source occurrences in their exact reversed order. -/
private theorem word_original : word = JacobianTriangle.word.reverse := by rfl

/-- Read the old original whole source observations, retaining their outputs. -/
private def firstHead (index : Fin 6) := (Boundary.observations.get index).output

/-- Read the same old complete source observations' geometric views. -/
private def firstView (index : Fin 6) := (Boundary.observations.get index).geometric

/-- Read the new complete backward observation's retained productive output. -/
@[expose] public def lastHead (index : Fin 6) := (observations.get index).output

/-- Read the new complete backward observation's retained geometric stream. -/
public def lastView (index : Fin 6) := (observations.get index).geometric

/-- Cache only the absent geometric fold of the exact original forward observation word. -/
private def forwardView := Sum.geometricList (JacobianTriangle.word.map firstView)

/-- Cache the genuinely missing backward whole output and geometric folds from the same new complete observations. -/
@[expose] public def folds := (Sum.sumList (word.map lastHead), Sum.geometricList (word.map lastView))

/-- The unchanged original whole productive output retains its exact source-programme word. -/
private theorem first_output : Aggregate.output =
    RefinementProgram.outputSum (JacobianTriangle.word.map fun index => Boundary.programs.get index) :=
  Aggregate.output_programs

/-- The retained forward geometric fold has the same original source-programme provenance. -/
private theorem first_geometric : forwardView =
    RefinementProgram.geometricSum (JacobianTriangle.word.map fun index => Boundary.programs.get index) := by
  have rows (items : List (Fin 6)) : Sum.geometricList (items.map firstView) =
      RefinementProgram.geometricSum (items.map fun index => Boundary.programs.get index) := by
    induction items with
    | nil => exact Sum.geometricList_nil
    | cons index remaining prior =>
      exact (Sum.geometricList_cons _ _).trans
        (congrArg₂ GeometricApproximation.add (Boundary.observations.get index).geometric_original prior)
  exact rows _

/-- The backward productive fold retains its exact actual programme word. -/
public theorem last_output : folds.1 = RefinementProgram.outputSum (word.map fun index => programs.get index) := by
  have stored := Map.map_congr_left (function := lastHead) (other := fun index => (programs.get index).output)
    (values := word) (fun index _ => (observations.get index).output_original)
  exact (congrArg Sum.sumList (stored.trans
    (Map.map_map (fun program : RefinementProgram => program.output)
      (fun index => programs.get index) word).symm)).trans
      (RefinementProgram.outputSum_eq_sumList _).symm

/-- The backward geometric fold retains its exact actual programme word. -/
private theorem last_geometric : folds.2 =
    RefinementProgram.geometricSum (word.map fun index => programs.get index) := by
  have rows (items : List (Fin 6)) : Sum.geometricList (items.map lastView) =
      RefinementProgram.geometricSum (items.map fun index => programs.get index) := by
    induction items with
    | nil => exact Sum.geometricList_nil
    | cons index remaining prior =>
      exact (Sum.geometricList_cons _ _).trans
        (congrArg₂ GeometricApproximation.add (observations.get index).geometric_original prior)
  exact rows _

/-- Only the missing forward whole-word factor is completed from the same saved individual controllers. -/
private def firstCompared := Sum.equivalent_geometric_ofHeadComparisons firstHead firstView
  (fun index => (Boundary.observations.get index).comparison) JacobianTriangle.word Aggregate.output forwardView rfl rfl

/-- The new backward whole-word factor consumes each completed reversed observation's existing controller. -/
private def lastCompared := Sum.equivalent_geometric_ofHeadComparisons lastHead lastView
  (fun index => (observations.get index).comparison) word folds.1 folds.2 rfl rfl

/-- Exact original model reversal compares the actual backward output with the negation of the same forward output. -/
public def compared : NamedEquivalent folds.1.name (CoherentNamed.neg Aggregate.output).name :=
  RefinementProgram.outputSum_reverseParameter_ofComparisons (fun index => Boundary.programs.get index)
    (fun index => programs.get index) program_original firstHead lastHead
    (fun index => (Boundary.observations.get index).output_original)
    (fun index => (observations.get index).output_original) JacobianTriangle.word word word_original
    Aggregate.output folds.1 forwardView folds.2 first_output last_output first_geometric last_geometric
    firstCompared lastCompared

/-- The complete reversal factor retains both supplied actual whole controllers and original programme/word inputs. -/
private theorem compared_original : compared =
    RefinementProgram.outputSum_reverseParameter_ofComparisons (fun index => Boundary.programs.get index)
      (fun index => programs.get index) program_original firstHead lastHead
      (fun index => (Boundary.observations.get index).output_original)
      (fun index => (observations.get index).output_original) JacobianTriangle.word word word_original
      Aggregate.output folds.1 forwardView folds.2 first_output last_output first_geometric last_geometric
      firstCompared lastCompared := by rfl

/-- The actual backward source word has the negative of the same original retained canonical period.

The source period comparison is already paid by the original finite
partition/primitive chain. Only the genuinely reversed programme samples
and both completed whole controllers establish the new signed relation;
no inverse turn or backward admission is substituted for output payment.
-/
@[expose] public def period : NamedEquivalent folds.1.name (CoherentNamed.neg Radial.Canonical.period.1).name :=
  compared.trans (coherentNeg_respects Aggregate.output Radial.Canonical.period.1 Aggregate.source_period)

/-- The signed period factor retains the exact original source-period controller and new paid reversal in order. -/
private theorem period_original : period = compared.trans
    (coherentNeg_respects Aggregate.output Radial.Canonical.period.1 Aggregate.source_period) := by rfl

end Coframe.Triangle.Raw.Backwards

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
