module

public import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original zero polynomial boundary families and their integrand admission

The same supplied four-side boundary cache is retained at every stage.
Actual Green moments derive coherence. A proved zero physical integrand
then supplies whole-box residuals and the original cached program's genuine
Integrates certificate; no integral or output value is an input.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Zero

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational

/-- Retain the exact original zero polynomial coefficient table. -/
@[expose] def polynomial : Sparse Rational 2 := Sparse.constant 0

/-- Adopt the supplied original four-side zero-coefficient cache at every stage without rebuilding it. -/
@[expose] def family {box : Box} (boundary : PolynomialBoundary box polynomial polynomial) :
    Family (box := box) (fun _ => polynomial) (fun _ => polynomial) := fun _ => boundary

variable {box : Box}
variable (original : Family (box := box) (fun _ => polynomial) (fun _ => polynomial))

/-- Exact Green reads the same supplied original zero-coefficient boundary moment as zero. -/
theorem moment (depth : Nat) : (original depth).integral = (0 : Canonical) := by
  rewrite [(original depth).green]
  rfl

/-- The actual retained original Green moments derive zero-scale source-family coherence. -/
theorem coherent : Family.Coherent original 0 := by
  intro earlier later _
  rewrite [moment, moment, Basic.sub_self, Norm.Basic.normSq_zero,
    quarterRadius_eq_mul_pow, Fraction.Field.zero_mul_direct]
  exact Fraction.Order.Basic.le_refl 0

/-- A proved actual zero integrand has zero residual against these same original differentiated coefficient tables. -/
theorem residual (integrand : Canonical → Rational) (zero : ∀ point, integrand point = 0)
    (depth : Nat) (point : Canonical) (_inside : box.Contains point) :
    (integrand point -
      (Sparse.sub (Sparse.derivative 0 polynomial) (Sparse.derivative 1 polynomial)).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
      quarterRadius 0 depth := by
  rewrite [zero point, Sparse.eval_sub]
  dsimp only [polynomial]
  rewrite [Sparse.eval_partial_constant, Sparse.eval_partial_constant]
  change ((0 : Rational) - (0 - 0)) ^ 2 ≤ _
  rewrite [show ((0 : Rational) - (0 - 0)) ^ 2 = 0 by ring1]
  exact quarterRadius_nonneg (by decide) depth

/-- Adopt an actual original zero-coefficient source program for its proved zero physical integrand.

The supplied family and cached program remain indices. Their erased original
construction equation supplies sample/Green identity; the actual integrand
proof supplies every whole-box residual and its zero-scale payment.
-/
theorem integrates (integrand : Canonical → Rational) (zero : ∀ point, integrand point = 0)
    (program : CachedProgram) (same : program = Family.program original 0 (by decide) (coherent original)) :
    Family.Integrates original integrand 0 program :=
  Family.Integrates.ofProgram original integrand 0 (by decide) 0 (by decide) (coherent original)
    (by decide) program same (residual integrand zero)

/-- Actual integrand admission and Green samples compare the supplied retained zero-family program with zero.

The original physical coefficient, family and program remain inputs. Its
erased constructor equation adopts the same original stage caches. The
whole-box residual certificate is constructed first, then its actual sample
law derives the operational comparison; no integral or output is input.
-/
def output_equivalent (integrand : Canonical → Rational) (zero : ∀ point, integrand point = 0)
    (program : CachedProgram) (same : program = Family.program original 0 (by decide) (coherent original)) :
    Equivalence.NamedEquivalent program.output.name (CoherentNamed.Coherence.exact 0).name :=
  program.output_equivalent_geometric.trans
    (Program.Comparison.geometricNamed_equivalent_zero program.geometric (fun depth =>
      ((integrates original integrand zero program same).sample depth).trans (moment original depth)))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Zero
