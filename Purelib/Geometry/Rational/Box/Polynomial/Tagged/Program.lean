module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-! # The retained polynomial program sample and an actual tagged sum -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}

/-- A paid finite cut mesh compares its actual source sum to the original cached program sample.

The polynomial is precisely the original family's differentiated table at
this stage, and the program sample is its proved coefficient moment. The
mesh and its tags retain their original signed source readings.
-/
theorem tagged_sample_error_sq_le (integrates : Integrates family source scale program)
    (depth : Nat) (mesh : Tagged.Mesh box) (residualBound variationBound radius : Rational)
    (radiusNonnegative : 0 ≤ radius)
    (payment : 8 * (residualBound + variationBound) ≤ radius ^ 2)
    (paid : mesh.Paid source
      (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth)))
      residualBound variationBound) :
    Norm.Basic.normSq (program.approximation.sample depth - (⟨mesh.reading source, 0⟩ : Canonical)) ≤
      (radius * Box.Content.boxContent box) ^ 2 := by
  have bounds := mesh.moment_error_bounds source
    (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth)))
    residualBound variationBound radius radiusNonnegative payment paid
  have square := Bounds.Square.sq_le_sq_of_bounds bounds.1 bounds.2
  rewrite [integrates.sample_moment depth]
  change (Sparse.rectangleIntegral box
      (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))) -
      mesh.reading source) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
  calc
    _ = (Sparse.rectangleIntegral box
      (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))) -
      mesh.reading source) ^ 2 := by ring1
    _ ≤ _ := square

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

end
