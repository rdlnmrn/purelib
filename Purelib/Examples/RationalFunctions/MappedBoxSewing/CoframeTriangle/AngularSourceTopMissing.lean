module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBottomMissing

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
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

namespace Coframe.Triangle.Angular.Source.Top.Missing

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The two absent top programmes retain their same original preceding occurrence positions. -/
@[expose] public def codes : VectorData (Fin 6) 2 := .cons 3 (.cons 4 .nil)

/-- Genuine six-word incidence identifies their following retained bottom occurrences. -/
private theorem following (index : Fin 2) : JacobianTriangle.successor (codes.get index) =
    Bottom.Missing.codes.get index := by
  refine Fin.cases rfl (fun last => Fin.cases rfl (fun empty => Fin.elim0 empty) last) index

/-- Whole coframe incidence and actual polynomial first jets derive the signed reflected top coefficient. -/
public theorem reflected_turning (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives 1 time =
      -Path.turning ((whole (JacobianTriangle.successor index)).edges 0)
        ((whole (JacobianTriangle.successor index)).edges 0).derivatives 1 (1 - time) := by
  exact Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.WholeSides.reflected_turning
    (whole index) (whole (JacobianTriangle.successor index)) (field_reflected index)
    1 (by decide) time lower upper

/-- Construct only the two missing reverse-parameter programmes from the same completed bottom source programmes. -/
@[expose] public def programs : VectorData RefinementProgram 2 := vectorOfFn fun index =>
  (Bottom.Missing.sources.get index).program.reverseParameter

/-- Both signed programmes retain the exact original forward source as their reversal parent. -/
private theorem program_original (index : Fin 2) : programs.get index =
    (Bottom.Missing.sources.get index).program.reverseParameter := vectorOfFn_apply _ index

/-- Actual reversal admission retains the genuine opposite coefficient and signed parameter. -/
private theorem reversed_admitted (index : Fin 2) : (programs.get index).Admits
    (fun time => -(⟨Path.turning (Bottom.Missing.edges.get index)
      (Bottom.Missing.edges.get index).derivatives 1 (1 - time), 0⟩ : Canonical)) := by
  rewrite [program_original]
  exact (Bottom.Missing.original_admitted index).reverseParameter

/-- Actual following-corner geometry admits each new signed source to its same original top polynomial edge. -/
public theorem admitted (index : Fin 2) : (programs.get index).Admits
    (fun time => (⟨Path.turning ((whole (codes.get index)).edges 2)
      ((whole (codes.get index)).edges 2).derivatives 1 time, 0⟩ : Canonical)) := by
  apply (reversed_admitted index).congr
  intro time lower upper
  have original := reflected_turning (codes.get index) time lower upper
  have edge := (Bottom.Missing.edge_original index).trans
    (congrArg (fun selected : Fin 6 => (whole selected).edges 0) (following index).symm)
  have reading := congrArg (fun actual => Path.turning actual actual.derivatives 1 (1 - time)) edge
  apply Basic.ext
  · change -Path.turning (Bottom.Missing.edges.get index)
      (Bottom.Missing.edges.get index).derivatives 1 (1 - time) = _
    exact (congrArg (fun value : Rational => -value) reading).trans original.symm
  · change -(0 : Rational) = 0
    ring1

/-- Complete each genuinely missing reversed source observation once before any adjacent-word consumer. -/
@[expose] public def observations : DependentVector fun index : Fin 2 => (programs.get index).Observation :=
  .ofFn fun index => RefinementProgram.Observation.prepare (programs.get index)

/-- The complete signed observations retain their exact original preparation factory. -/
private theorem observation_original (index : Fin 2) : observations.get index =
    RefinementProgram.Observation.prepare (programs.get index) := DependentVector.ofFn_get _ index

/-- Each actual adjacent top/bottom pair has its exact original source-output owners. -/
@[expose] public def Cancellation (index : Fin 2) : Type := NamedEquivalent
  (CoherentNamed.add (observations.get index).output (Bottom.Missing.observations.get index).output).name
  (CoherentNamed.Coherence.exact 0).name

/-- Genuine reverse substitution pays top then following bottom with both actual saved controller factors. -/
public def cancelAt (index : Fin 2) : Cancellation index :=
  (reversed_admitted index).reverse_output_zero_ofHeadComparisons (Bottom.Missing.original_admitted index)
    (fun time _ _ => by
      rewrite [show (1 : Rational) - (1 - time) = time by ring1]
      apply Basic.ext <;> dsimp only [Basic.neg_re, Basic.neg_im] <;> ring1)
    (observations.get index).output (Bottom.Missing.observations.get index).output
    (observations.get index).geometric (Bottom.Missing.observations.get index).geometric
    (observations.get index).output_original (Bottom.Missing.observations.get index).output_original
    (observations.get index).geometric_original (Bottom.Missing.observations.get index).geometric_original
    (observations.get index).comparison (Bottom.Missing.observations.get index).comparison
    (observations.get index).comparison_original (Bottom.Missing.observations.get index).comparison_original

/-- Retain both paid adjacent cancellations once outside all whole boundary/source consumers. -/
@[expose] public def cancellations : DependentVector Cancellation := .ofFn cancelAt

/-- The completed pair bank keeps its exact original one-pass payment factory. -/
private theorem cancellation_original (index : Fin 2) : cancellations.get index = cancelAt index :=
  DependentVector.ofFn_get _ index

end Coframe.Triangle.Angular.Source.Top.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
