module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Program
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Integration.CertifiedProgram.Process

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Selected tagged-box comparison with an original polynomial program -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Rational

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}

/-- A selected finite mesh compares actual tagged source readings to the original program sample.

The two displayed model depths may differ. The first is the original
program sample; the second supplies a finite coefficient-slope variation
bound. The positive mesh request constructs its own cut tree, and the
explicit rational payment combines both original whole-box residuals with
that computed slope and the selected mesh tolerance.
-/
theorem selected_sample_error_sq_le (integrates : Integrates family source scale program)
    (depth modelDepth : Nat) (tolerance radius : Rational)
    (tolerancePositive : 0 < tolerance) (radiusNonnegative : 0 ≤ radius)
    (payment : 8 * (quarterRadius scale depth +
        3 * (quarterRadius scale modelDepth +
          (Sparse.Bounds.bounds
            (Sparse.sub (Sparse.derivative 0 (vertical modelDepth)) (Sparse.derivative 1 (horizontal modelDepth)))
            box.coordinateSqBound).slope * tolerance + quarterRadius scale modelDepth)) ≤ radius ^ 2) :
    Norm.Basic.normSq (program.approximation.sample depth -
      (⟨(Tagged.Mesh.forTolerance box tolerance).reading source, 0⟩ : Canonical)) ≤
      (radius * Box.Content.boxContent box) ^ 2 := by
  let mesh := Tagged.Mesh.forTolerance box tolerance
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  let variationModel := Sparse.sub (Sparse.derivative 0 (vertical modelDepth))
    (Sparse.derivative 1 (horizontal modelDepth))
  have paid := mesh.paid_of_fine (Box.refines_refl box) source model variationModel
    (quarterRadius scale depth) (quarterRadius scale modelDepth) tolerance
    tolerancePositive.le (integrates.residual depth) (integrates.residual modelDepth)
    (Tagged.Mesh.forTolerance_fine box tolerance tolerancePositive)
  exact integrates.tagged_sample_error_sq_le depth mesh _ _ radius radiusNonnegative payment paid

/-- Two independently selected fine meshes compare their readings through one original prepared sample.

Each payment uses its own variation model and mesh tolerance, together with
the residual at the shared prepared index. The result keeps the actual output
state's ball and separately bounds both readings against its center, as well
as bounding their mutual difference. The two meshes evaluate the same source
on the same original box; this is not a comparison of independent integrals. -/
theorem selected_readings_output_error_sq_le (integrates : Integrates family source scale program)
    (start : Nat) (target : Rational) (targetPositive : 0 < target)
    (state : program.output.name.process.State)
    (firstDepth secondDepth : Nat) (firstTolerance secondTolerance firstRadius secondRadius : Rational)
    (firstPositive : 0 < firstTolerance) (secondPositive : 0 < secondTolerance)
    (firstNonnegative : 0 ≤ firstRadius) (secondNonnegative : 0 ≤ secondRadius)
    (firstPayment : 8 * (quarterRadius scale
        (program.prepare ⟨start, target, targetPositive⟩).index +
      3 * (quarterRadius scale firstDepth +
        (Sparse.Bounds.bounds (Sparse.sub (Sparse.derivative 0 (vertical firstDepth))
          (Sparse.derivative 1 (horizontal firstDepth))) box.coordinateSqBound).slope * firstTolerance +
        quarterRadius scale firstDepth)) ≤ firstRadius ^ 2)
    (secondPayment : 8 * (quarterRadius scale
        (program.prepare ⟨start, target, targetPositive⟩).index +
      3 * (quarterRadius scale secondDepth +
        (Sparse.Bounds.bounds (Sparse.sub (Sparse.derivative 0 (vertical secondDepth))
          (Sparse.derivative 1 (horizontal secondDepth))) box.coordinateSqBound).slope * secondTolerance +
        quarterRadius scale secondDepth)) ≤ secondRadius ^ 2) :
    let first := (Tagged.Mesh.forTolerance box firstTolerance).reading source
    let second := (Tagged.Mesh.forTolerance box secondTolerance).reading source
    let prepared := program.prepare ⟨start, target, targetPositive⟩
    let ball := program.output.name.process.ball state
    Norm.Basic.normSq ((⟨first, 0⟩ : Canonical) - (⟨second, 0⟩ : Canonical)) ≤
        2 * ((firstRadius * Box.Content.boxContent box) ^ 2 +
          (secondRadius * Box.Content.boxContent box) ^ 2) ∧
      Norm.Basic.normSq (ball.center - (⟨first, 0⟩ : Canonical)) ≤
        2 * (4 * (prepared.radiusSq + ball.radiusSq) +
          (firstRadius * Box.Content.boxContent box) ^ 2) ∧
      Norm.Basic.normSq (ball.center - (⟨second, 0⟩ : Canonical)) ≤
        2 * (4 * (prepared.radiusSq + ball.radiusSq) +
          (secondRadius * Box.Content.boxContent box) ^ 2) := by
  let prepared := program.prepare ⟨start, target, targetPositive⟩
  let ball := program.output.name.process.ball state
  let first : Canonical := ⟨(Tagged.Mesh.forTolerance box firstTolerance).reading source, 0⟩
  let second : Canonical := ⟨(Tagged.Mesh.forTolerance box secondTolerance).reading source, 0⟩
  have one := integrates.selected_sample_error_sq_le prepared.index firstDepth firstTolerance firstRadius
    firstPositive firstNonnegative firstPayment
  have two := integrates.selected_sample_error_sq_le prepared.index secondDepth secondTolerance secondRadius
    secondPositive secondNonnegative secondPayment
  change Norm.Basic.normSq ((program.stage prepared.index).sample - first) ≤ _ at one
  change Norm.Basic.normSq ((program.stage prepared.index).sample - second) ≤ _ at two
  rewrite [← prepared.cache_eq] at one two
  have output := prepared.output_center_le program.output rfl state ball rfl
  have pair := Norm.Bounds.normSq_sub_le_via first prepared.cache.sample second
  rw [Norm.Bounds.normSq_sub_symm first prepared.cache.sample] at pair
  have firstBall := Norm.Bounds.normSq_sub_le_via ball.center prepared.cache.sample first
  rw [Norm.Bounds.normSq_sub_symm ball.center prepared.cache.sample] at firstBall
  have secondBall := Norm.Bounds.normSq_sub_le_via ball.center prepared.cache.sample second
  rw [Norm.Bounds.normSq_sub_symm ball.center prepared.cache.sample] at secondBall
  refine ⟨pair.trans ?_, firstBall.trans ?_, secondBall.trans ?_⟩
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct one two) (by decide)
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct output one) (by decide)
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct output two) (by decide)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

end
