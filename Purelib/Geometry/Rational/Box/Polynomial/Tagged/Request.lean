module
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Program

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Comparison
public import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Finite positive-radius requests for actual tagged-box readings -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Rational

/-- Allocate one eightieth of the requested squared radius to each local error component. -/
@[expose] def requestBudget (radius : Rational) : Rational := radius ^ 2 / 80

/-- Select an actual model depth whose retained residual is below the request budget. -/
@[expose] def requestDepth (scale radius : Rational) : Nat :=
  Geometric.Search.firstQuarterBelow scale 0 (requestBudget radius)

/-- Select a positive mesh tolerance that pays the chosen model's computed coefficient slope. -/
@[expose] def requestTolerance (box : Box) (model : Sparse Rational 2) (radius : Rational) : Rational :=
  Budget.Weighted.allowance (requestBudget radius) (Sparse.Bounds.bounds model box.coordinateSqBound).slope

/-- Build the original box's finite tagged mesh for the selected model and requested radius. -/
@[expose] def requestMesh (box : Box) (model : Sparse Rational 2) (radius : Rational) : Tagged.Mesh box :=
  Tagged.Mesh.forTolerance box (requestTolerance box model radius)

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}

/-- A supplied fine mesh is close to every sufficiently late original cached sample.

The finite depth pays the original uniform residual; the same chosen model's
coefficient slope determines the mesh tolerance. The supplied mesh, original
box, source, program, model and exact signed tag readings are retained throughout. No
integral equality or global chart comparison is assumed.
-/
theorem request_fine_later_sample_error_sq_le (integrates : Integrates family source scale program)
    (radius : Rational) (positive : 0 < radius) (later : Nat)
    (ordered : requestDepth scale radius ≤ later) (mesh : Tagged.Mesh box)
    (fine : mesh.Fine (requestTolerance box
      (Sparse.sub (Sparse.derivative 0 (vertical (requestDepth scale radius)))
        (Sparse.derivative 1 (horizontal (requestDepth scale radius)))) radius)) :
    Norm.Basic.normSq (program.approximation.sample later -
      (⟨mesh.reading source, 0⟩ : Canonical)) ≤
      (radius * Box.Content.boxContent box) ^ 2 := by
  let budget := requestBudget radius
  let depth := requestDepth scale radius
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  let slope := (Sparse.Bounds.bounds model box.coordinateSqBound).slope
  let tolerance := requestTolerance box model radius
  have budgetPositive : 0 < budget := by
    apply Fraction.Order.Field.div_pos_direct _ (by decide +kernel)
    rw [pow_two]
    exact Arithmetic.mul_pos_direct positive positive
  have residual := (Geometric.Search.firstQuarterBelow_accurate scale integrates.nonnegative 0 budget budgetPositive).le
  have laterResidual : quarterRadius scale later ≤ budget :=
    (quarterRadius_antitone integrates.nonnegative ordered).trans residual
  have slopeNonnegative : 0 ≤ slope :=
    (Sparse.Bounds.nonnegative model box.coordinateSqBound box.coordinateSqBound_nonneg).2
  have tolerancePositive : 0 < tolerance := Budget.Weighted.allowance_positive budgetPositive slopeNonnegative
  have spatial := Budget.Weighted.mul_allowance_le budgetPositive.le slopeNonnegative
  have sumBound := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct residual spatial) residual
  have threeBound := Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound (by decide : (0 : Rational) ≤ 3)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct laterResidual threeBound) (by decide : (0 : Rational) ≤ 8)
  have budgetEq : 80 * budget = radius ^ 2 := by
    change 80 * (radius ^ 2 / 80) = radius ^ 2
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have payment : 8 * (quarterRadius scale later +
      3 * (quarterRadius scale depth + slope * tolerance +
        quarterRadius scale depth)) ≤ radius ^ 2 := by
    calc
      _ ≤ _ := paid
      _ = 80 * budget := by ring1
      _ = _ := budgetEq
  let laterModel := Sparse.sub (Sparse.derivative 0 (vertical later))
    (Sparse.derivative 1 (horizontal later))
  have meshPaid := mesh.paid_of_fine (Box.refines_refl box) source laterModel model
    (quarterRadius scale later) (quarterRadius scale depth) tolerance
    tolerancePositive.le (integrates.residual later) (integrates.residual depth) fine
  exact integrates.tagged_sample_error_sq_le later mesh _ _ radius positive.le payment meshPaid

/-- Every positive request selects a finite mesh close to every sufficiently late original sample. -/
theorem request_later_sample_error_sq_le (integrates : Integrates family source scale program)
    (radius : Rational) (positive : 0 < radius) (later : Nat)
    (ordered : requestDepth scale radius ≤ later) :
    let depth := requestDepth scale radius
    let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
    Norm.Basic.normSq (program.approximation.sample later -
      (⟨(requestMesh box model radius).reading source, 0⟩ : Canonical)) ≤
      (radius * Box.Content.boxContent box) ^ 2 := by
  let model := Sparse.sub (Sparse.derivative 0 (vertical (requestDepth scale radius)))
    (Sparse.derivative 1 (horizontal (requestDepth scale radius)))
  have budgetPositive : 0 < requestBudget radius := by
    apply Fraction.Order.Field.div_pos_direct _ (by decide +kernel)
    rw [pow_two]
    exact Arithmetic.mul_pos_direct positive positive
  have slopeNonnegative := (Sparse.Bounds.nonnegative model box.coordinateSqBound box.coordinateSqBound_nonneg).2
  have tolerancePositive := Budget.Weighted.allowance_positive budgetPositive slopeNonnegative
  exact integrates.request_fine_later_sample_error_sq_le radius positive later ordered _
    (Tagged.Mesh.forTolerance_fine box _ tolerancePositive)

/-- The selected model stage itself obeys the same finite tagged request. -/
theorem request_sample_error_sq_le (integrates : Integrates family source scale program)
    (radius : Rational) (positive : 0 < radius) :
    let depth := requestDepth scale radius
    let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
    Norm.Basic.normSq (program.approximation.sample depth -
      (⟨(requestMesh box model radius).reading source, 0⟩ : Canonical)) ≤
      (radius * Box.Content.boxContent box) ^ 2 :=
  integrates.request_later_sample_error_sq_le radius positive _ (Nat.le_refl _)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

end
