module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSource

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial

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

namespace Coframe.North.Angular.Source.Horizontal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Original horizontal restriction preserves the same scalar polynomial reading on every actual parameter. -/
private theorem restriction_scalar (table : Sparse Rational 2) (level time : Rational) :
    Evaluation.scalarEval time (Sparse.horizontal level table) =
      table.eval (fun component => if component.val = 0 then time else level) := by
  have actual := congrArg Basic.re (Sparse.horizontal_eval level time table)
  change (GaussianEvaluation.eval (Sparse.horizontal level table)
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- Every scalar is bounded above by one plus its square, using only finite ordered-field arithmetic. -/
private theorem scalar_upper (value upper : Rational) (bounded : value ^ 2 ≤ upper) : value ≤ upper + 1 := by
  have sum := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (value - 1))
    (Arithmetic.sq_nonneg_direct value)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct sum (show (0 : Rational) ≤ 1 / 2 by decide)
  have shifted := Arithmetic.add_le_add_direct (Basic.le_refl value) paid
  have half : value ≤ value ^ 2 + 1 / 2 := (show value = value + (1 / 2) * (0 + 0) by ring1).trans_le
    (shifted.trans_eq (by
      calc
        _ = ((1 / 2 : Rational) * 2) * value ^ 2 +
            (1 - (1 / 2 : Rational) * 2) * value + 1 / 2 := by ring1
        _ = _ := by rewrite [show (1 / 2 : Rational) * 2 = 1 by decide]; ring1))
  exact half.trans (Arithmetic.add_le_add_direct bounded (by decide : (1 / 2 : Rational) ≤ 1))

/-- Retain the actual lower and upper horizontal parameter levels in their original boundary order. -/
@[expose] public def levels : VectorData Rational 2 := .cons 0 (.cons 1 .nil)

/-- The actual bottom is ascending and the actual top is descending, retaining both original signed endpoints. -/
@[expose] public def intervals : VectorData Interval 2 := .cons ⟨0, 1⟩ (.cons ⟨1, 0⟩ .nil)

/-- Both retained original levels lie in the same genuine unit image parameter box. -/
private theorem level_inside (index : Fin 2) : 0 ≤ levels.get index ∧ levels.get index ≤ 1 :=
  (by decide : ∀ index : Fin 2, 0 ≤ levels.get index ∧ levels.get index ≤ 1) index

/-- Retain only the two missing actual horizontal rational restrictions from the same original angular form. -/
@[expose] public def raw : VectorData RationalPolynomial 2 :=
  vectorOfFn (fun index => (forms.get 0).horizontal (levels.get index))

/-- Every raw source retains its original form and actual fixed-level restriction. -/
public theorem raw_original (index : Fin 2) :
    raw.get index = (forms.get 0).horizontal (levels.get index) := vectorOfFn_apply _ index

/-- The actual positive raw denominator floor is shared; the retained square ceiling yields a true scalar ceiling. -/
public def upper := (data.get 0).get 1 + 1

/-- Read the original same-coefficient numerator budget rather than constructing another bound cache. -/
public def numeratorBound := (data.get 0).get 2

/-- The two original signed endpoint pairs retain their genuine separate unit-interval range witnesses. -/
private theorem endpoints (index : Fin 2) :
    (0 ≤ (intervals.get index).start ∧ (intervals.get index).start ≤ 1) ∧
      (0 ≤ (intervals.get index).finish ∧ (intervals.get index).finish ≤ 1) :=
  (by decide : ∀ index : Fin 2,
    (0 ≤ (intervals.get index).start ∧ (intervals.get index).start ≤ 1) ∧
      (0 ≤ (intervals.get index).finish ∧ (intervals.get index).finish ≤ 1)) index

/-- The same original image-floor and stored Horner bounds admit both genuine raw horizontal restrictions. -/
private theorem raw_bounds (index : Fin 2) :
    RefinementProgram.RationalBounds (raw.get index) Mesh.floor upper numeratorBound := by
  refine ⟨floor_positive, (bounded 0).2.2.1, ?_⟩
  intro time lower beforeOne
  have inside : Box.unit.Contains (⟨time, levels.get index⟩ : Canonical) :=
    ⟨lower, beforeOne, (level_inside index).1, (level_inside index).2⟩
  have actual := (bounded 0).2.2.2.2.2 (⟨time, levels.get index⟩ : Canonical) inside
  rewrite [raw_original]
  dsimp only [RationalFunction.horizontal]
  rewrite [restriction_scalar, restriction_scalar]
  exact ⟨denominator_lower 0 _ inside, scalar_upper _ _ actual.2.1, actual.2.2.1⟩

/-- Exact dependent source type retains each original rational expression, signed interval and genuine budget. -/
@[expose]
public def Item (index : Fin 2) : Type := RefinementProgram.AffineSource (raw.get index) (intervals.get index)
  Mesh.floor upper (((intervals.get index).finish - (intervals.get index).start) ^ 2 * numeratorBound)

/-- Construct only the missing original affine/reciprocal programme caches over their genuine signed bounds. -/
public def sourceAt (index : Fin 2) : Item index :=
  RefinementProgram.AffineSource.ofInterval (raw.get index) (intervals.get index) Mesh.floor upper
    (((intervals.get index).finish - (intervals.get index).start) ^ 2 * numeratorBound)
    (RefinementProgram.AffineSource.bounds_ofEndpoints (raw.get index) (intervals.get index)
      Mesh.floor upper numeratorBound (raw_bounds index)
      (endpoints index).1 (endpoints index).2)

/-- Retain both complete missing source caches before completing any head or comparison controller. -/
@[expose] public def sources : DependentVector Item := .ofFn sourceAt

/-- Every complete source has its original same-index factory equation. -/
private theorem source_original (index : Fin 2) : sources.get index = sourceAt index :=
  DependentVector.ofFn_get _ index

/-- The true source programme admits its actual signed raw restriction, without an output equality premise. -/
public theorem signed_admitted (index : Fin 2) : (sources.get index).program.Admits
    (fun time => (⟨(intervals.get index).finish - (intervals.get index).start, 0⟩ : Canonical) *
      (raw.get index).eval ⟨Purelib.Integration.Partition.Affine.sourceParameter (intervals.get index) time, 0⟩) :=
  (sources.get index).admits_ofEndpoints Mesh.floor upper numeratorBound (raw_bounds index)
    (endpoints index).1 (endpoints index).2

/-- The same actual bottom source is admitted to the genuine increasing horizontal form coefficient. -/
public theorem bottom_admitted : (sources.get 0).program.Admits (Box.bottomCoefficient Box.unit (forms.get 0)) := by
  apply (signed_admitted 0).congr
  intro time lower beforeOne
  have actual := (forms.get 0).horizontal_eval 0 time
    (form_defined (⟨time, 0⟩ : Canonical) ⟨lower, beforeOne, (show (0 : Rational) ≤ 0 by decide),
      (show (0 : Rational) ≤ 1 by decide)⟩ 0)
  change (⟨(1 : Rational) - 0, 0⟩ : Canonical) * ((forms.get 0).horizontal 0).eval
    (⟨(0 : Rational) + (1 - 0) * time, 0⟩ : Canonical) = _
  dsimp only [Box.bottomCoefficient, Box.unit]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1,
    show (0 : Rational) + time * (1 - 0) = time by ring1, actual]
  apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- The same actual top source is admitted with its genuine negative horizontal displacement. -/
public theorem top_admitted : (sources.get 1).program.Admits (Box.topCoefficient Box.unit (forms.get 0)) := by
  apply (signed_admitted 1).congr
  intro time lower beforeOne
  have afterZero := Arithmetic.sub_nonneg_direct beforeOne
  have beforeOne' : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have actual := (forms.get 0).horizontal_eval 1 (1 - time)
    (form_defined (⟨1 - time, 1⟩ : Canonical) ⟨afterZero, beforeOne', (show (0 : Rational) ≤ 1 by decide),
      (show (1 : Rational) ≤ 1 by decide)⟩ 0)
  change (⟨(0 : Rational) - 1, 0⟩ : Canonical) * ((forms.get 0).horizontal 1).eval
    (⟨(1 : Rational) + (0 - 1) * time, 0⟩ : Canonical) = _
  dsimp only [Box.topCoefficient, Box.unit]
  rewrite [show (1 : Rational) + (0 - 1) * time = 1 - time by ring1,
    show (1 : Rational) + time * (0 - 1) = 1 - time by ring1, actual]
  apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- Both genuinely absent complete source observations are constructed once from those same retained programmes. -/
@[expose] public def observations : DependentVector fun index : Fin 2 => (sources.get index).program.Observation :=
  .ofFn (fun index => RefinementProgram.Observation.prepare (sources.get index).program)

/-- Every retained complete observation has the exact original same-programme factory equation. -/
private theorem observation_original (index : Fin 2) : observations.get index =
    RefinementProgram.Observation.prepare (sources.get index).program := DependentVector.ofFn_get _ index

end Coframe.North.Angular.Source.Horizontal

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
