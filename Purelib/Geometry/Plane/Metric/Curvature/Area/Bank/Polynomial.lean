module

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Bounds
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Retained polynomial-family and physical-bank moments

Genuine source, transport and physical-reading payments establish the
negative-curvature moment residual for the same retained physical bank.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}

/-- Three independently paid density, exterior and polynomial errors fit the original physical cell radius. -/
private theorem residual_payment (model exterior reading span factor : Rational)
    (modelPaid : model ^ 2 ≤ (span / 4) ^ 2) (exteriorPaid : exterior ^ 2 ≤ (span / 4) ^ 2)
    (readingPaid : reading ^ 2 ≤ (factor / 2 - 1) * span ^ 2) :
    (model + exterior + reading) ^ 2 ≤ ((factor * span) / 2) ^ 2 := by
  have first := (Bounds.Square.Boundary.add_sq_le_three model exterior reading).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct modelPaid exteriorPaid) readingPaid)
      (by decide : (0 : Rational) ≤ 3))
  have margin : 0 ≤ ((factor / 2 - 3 / 2) ^ 2 + 3 / 8) * span ^ 2 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (by decide : (0 : Rational) ≤ 3 / 8))
      (Arithmetic.sq_nonneg_direct _)
  have scalar (value width two four eight : Rational)
      (first : 6 * two ^ 2 = 3 * two) (last : 9 * two ^ 2 + 3 * eight = 3 - 6 * four ^ 2) :
      ((value * two - 3 * two) ^ 2 + 3 * eight) * width ^ 2 =
        (value * width * two) ^ 2 -
          3 * ((width * four) ^ 2 + (width * four) ^ 2 + (value * two - 1) * width ^ 2) := by
    calc
      _ = value ^ 2 * two ^ 2 * width ^ 2 - (6 * two ^ 2) * value * width ^ 2 +
          (9 * two ^ 2 + 3 * eight) * width ^ 2 := by ring1
      _ = value ^ 2 * two ^ 2 * width ^ 2 - (3 * two) * value * width ^ 2 +
          (3 - 6 * four ^ 2) * width ^ 2 := by rewrite [first, last]; rfl
      _ = _ := by ring1
  exact first.trans (Arithmetic.le_of_sub_nonneg_direct (margin.trans_eq (by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    exact scalar factor span (2 : Rational)⁻¹ (4 : Rational)⁻¹ (8 : Rational)⁻¹ (by decide) (by decide))))

/-- Independent source, physical transport and reading payments certify the original bank's polynomial moments.

The polynomial is the actual curl at the chosen source depth. The supplied
family and cached program retain their original box and integrand; the two
physical payments refer to the actual sample, point and signed reading.
No physical reading, source stage or bank is reconstructed.
-/
theorem momentResiduals_of_integrates {root : Box} {factor allowance : Rational}
    {nonnegative : 0 ≤ factor}
    (physical : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := root) horizontal vertical) (integrand : Canonical → Rational)
    (scale : Rational) (program : CachedProgram)
    (integrates : Family.Integrates family integrand scale program) (depth : Nat)
    (payment : ∀ sample ∈ physical.bank.samples,
      quarterRadius scale depth ≤ (sample.span / 4) ^ 2)
    (reading : Sample expressions → Point Rational → Rational)
    (physicalPaid : ∀ sample ∈ physical.bank.samples, ∀ point : Point Rational,
      sample.box.Contains ⟨point.x, point.y⟩ →
      (integrand ⟨point.x, point.y⟩ + reading sample point) ^ 2 ≤ (sample.span / 4) ^ 2 ∧
      (sample.signed - reading sample point) ^ 2 ≤ (factor / 2 - 1) * sample.span ^ 2) :
    MomentResiduals physical.bank
      (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))) := by
  intro sample member abscissa ordinate left right lower upper
  let point : Point Rational := ⟨abscissa, ordinate⟩
  have contained : sample.box.Contains ⟨point.x, point.y⟩ := ⟨left, right, lower, upper⟩
  have inside := (physical.conditions sample member).1.contains contained
  have model := integrates.residual depth ⟨point.x, point.y⟩ inside
  let polynomial := Sparse.sub (Sparse.derivative 0 (vertical depth))
    (Sparse.derivative 1 (horizontal depth))
  let value := polynomial.eval (fun component => if component.val = 0 then point.x else point.y)
  have modelPaid : (value - integrand ⟨point.x, point.y⟩) ^ 2 ≤ (sample.span / 4) ^ 2 := by
    have reverse : (value - integrand ⟨point.x, point.y⟩) ^ 2 =
        (integrand ⟨point.x, point.y⟩ - value) ^ 2 := by ring1
    exact reverse.trans_le (model.trans (payment sample member))
  have actual := physicalPaid sample member point contained
  have paid := residual_payment (value - integrand ⟨point.x, point.y⟩)
    (integrand ⟨point.x, point.y⟩ + reading sample point)
    (sample.signed - reading sample point) sample.span factor modelPaid
    actual.1 actual.2
  exact (show (value + sample.signed) ^ 2 =
    ((value - integrand ⟨point.x, point.y⟩) +
      (integrand ⟨point.x, point.y⟩ + reading sample point) +
      (sample.signed - reading sample point)) ^ 2 by ring1).trans_le paid

/-- A prepared source sample is the exact saved moment of the same reachable physical bank.

The original one-box frontier and its finite refinement provenance identify
the supplied whole moment with the same curl moment at the actual prepared
index. Neither the program nor the physical moment bank is rebuilt.
-/
theorem Reachable.prepared_sample_moment {root : Box} {factor allowance : Rational}
    {nonnegative : 0 ≤ factor}
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (boxes : initial.bank.samples.map Sample.box = [root])
    (saved : Reachable admitted bounds initial)
    {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := root) horizontal vertical} {integrand : Canonical → Rational}
    {scale : Rational} {program : CachedProgram}
    (integrates : Family.Integrates family integrand scale program)
    {request : Purelib.Integration.CertifiedProgram.Request}
    (prepared : Purelib.Integration.CertifiedProgram.Program.Prepared program request)
    (polynomial : Sparse Rational 2)
    (original : polynomial = Sparse.sub (Sparse.derivative 0 (vertical prepared.index))
      (Sparse.derivative 1 (horizontal prepared.index)))
    (moments : Bank.Moments saved.val.bank polynomial) :
    prepared.cache.sample = (⟨moments.whole, 0⟩ : Canonical) := by
  have whole := Reachable.moment_whole admitted bounds initial boxes saved polynomial moments
  have sample := integrates.prepared_sample_moment prepared
  rewrite [← original] at sample
  exact sample.trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) whole.symm)

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On
