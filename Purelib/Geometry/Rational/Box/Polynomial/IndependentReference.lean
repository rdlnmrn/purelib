module

public import Purelib.Geometry.Rational.Box.Polynomial.Bernstein.Approximation
public import Purelib.Integration.Polynomial.Multivariate.CoordinatePrimitive
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Independent sampled reference on an original box

The reference uses fresh original-grid source samples at each stage. Its
vertical component is the coordinate primitive of that sampled polynomial;
the native polynomial family only supplies the source modulus and magnitude.
-/

public section

namespace Purelib.Geometry.Rational.Box.Bernstein

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Box.PolynomialBoundary
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Rational

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {native : CachedProgram}

/-- The sampled polynomial at the original stage, constructed from its retained table. -/
@[expose] def referencePolynomial (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat) : Sparse Rational 2 :=
  (stageData box horizontal vertical scale source depth).2

/-- The reference polynomial consumes the same stage's retained original-grid sample table. -/
theorem referencePolynomial_table (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat) :
    referencePolynomial box horizontal vertical scale source depth =
      polynomial box (stageDegree box horizontal vertical scale depth)
        (stageData box horizontal vertical scale source depth).1 :=
  stageData_polynomial box horizontal vertical scale source depth

/-- The sampled polynomial's first-coordinate primitive, used as the vertical component. -/
@[expose] def referenceVertical (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat) : Sparse Rational 2 :=
  (referencePolynomial box horizontal vertical scale source depth).coordinatePrimitive

/-- The oriented original-box boundary of each sampled polynomial's coordinate primitive. -/
@[expose] def referenceFamily (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) :
    Family (box := box) (fun _ => Sparse.zero) (referenceVertical box horizontal vertical scale source) :=
  fun depth => (referencePolynomial box horizontal vertical scale source depth).coordinatePrimitiveBoundary box

/-- The actual curl of the reference component reads the same sampled polynomial. -/
theorem referenceCurl (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat)
    (environment : Fin 2 → Rational) :
    (Sparse.sub (Sparse.derivative 0 (referenceVertical box horizontal vertical scale source depth))
      (Sparse.derivative 1 (Sparse.zero : Sparse Rational 2))).eval environment =
      (referencePolynomial box horizontal vertical scale source depth).eval environment := by
  unfold referenceVertical
  rewrite [Sparse.eval_sub, Sparse.derivative_coordinatePrimitive]
  change _ - 0 = _
  ring1

/-- Every sampled reference curl satisfies the proven original-source stage residual. -/
theorem referenceResidual (integrates : Family.Integrates family source scale native)
    (depth : Nat) (point : Canonical) (inside : box.Contains point) :
    (source point - (Sparse.sub
      (Sparse.derivative 0 (referenceVertical box horizontal vertical scale source depth))
      (Sparse.derivative 1 (Sparse.zero : Sparse Rational 2))).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
      quarterRadius 1 depth := by
  rewrite [referenceCurl]
  exact stageResidual integrates depth point inside

/-- The explicit reference program allowance pays both unit residual and box coherence. -/
@[expose] def referenceErrorScale (box : Box) : Rational :=
  1 + 16 * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2

/-- The actual box coherence contribution is nonnegative. -/
theorem referenceCoherence_nonnegative (box : Box) :
    0 ≤ 16 * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 :=
  Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)

/-- The reference allowance pays the unit stage residual scale. -/
theorem referenceErrorScale_pays (box : Box) : 1 ≤ referenceErrorScale box := by
  change (1 : Rational) ≤ 1 + _
  have paid := Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl)
    (referenceCoherence_nonnegative box)
  exact (show (1 : Rational) = 1 + 0 by ring1).trans_le paid

/-- The reference allowance is nonnegative on every original box. -/
theorem referenceErrorScale_nonnegative (box : Box) : 0 ≤ referenceErrorScale box :=
  (show (0 : Rational) ≤ 1 by decide).trans (referenceErrorScale_pays box)

/-- Actual sampled residuals derive coherence of the independent boundary family. -/
theorem referenceCoherent (integrates : Family.Integrates family source scale native) :
    Family.Coherent (referenceFamily box horizontal vertical scale source) (referenceErrorScale box) := by
  have coherent : Family.Coherent (referenceFamily box horizontal vertical scale source)
      (16 * (1 : Rational) * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2) :=
    Family.coherent_of_residual (referenceFamily box horizontal vertical scale source)
    source 1 (by decide) (referenceResidual integrates)
  intro earlier later ordered
  have paid := coherent ordered
  have scaleOrder : 16 * (1 : Rational) *
      ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 ≤ referenceErrorScale box := by
    change 16 * (1 : Rational) * _ ≤ 1 + 16 * _
    have added := Arithmetic.add_le_add_direct (show (0 : Rational) ≤ 1 by decide)
      (show 16 * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 ≤
        16 * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 from le_rfl)
    have equality : 16 * (1 : Rational) *
        ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 =
        0 + 16 * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by ring1
    exact equality.trans_le added
  exact paid.trans (quarterRadius_scale_mono scaleOrder earlier)

/-- The fresh-sample boundary family supplies its own executable cached reference program. -/
@[expose] def referenceProgram (integrates : Family.Integrates family source scale native) : CachedProgram :=
  Family.program (referenceFamily box horizontal vertical scale source) (referenceErrorScale box)
    (referenceErrorScale_nonnegative box) (referenceCoherent integrates)

/-- The independent program integrates the original source, with every family sample retained. -/
theorem referenceIntegrates (integrates : Family.Integrates family source scale native) :
    Family.Integrates (referenceFamily box horizontal vertical scale source) source 1
      (referenceProgram integrates) :=
  Family.Integrates.ofProgram _ source 1 (by decide) (referenceErrorScale box)
    (referenceErrorScale_nonnegative box) (referenceCoherent integrates) (referenceErrorScale_pays box)
    (referenceProgram integrates) rfl (referenceResidual integrates)

/-- Every reference program sample is the integral of its actual sampled boundary at that stage. -/
theorem referenceProgram_sample (integrates : Family.Integrates family source scale native) (depth : Nat) :
    (referenceProgram integrates).approximation.sample depth =
      (referenceFamily box horizontal vertical scale source depth).integral :=
  (referenceIntegrates integrates).sample depth

end Purelib.Geometry.Rational.Box.Bernstein

end
