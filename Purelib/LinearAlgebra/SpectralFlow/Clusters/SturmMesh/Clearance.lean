module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
import Purelib.RootIsolation.Sturm.Count.Localization
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Hermitian.Gram

/-! Algebraic exclusion of every real determinant root on a certified Hermitian clearance interval. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings.IntervalClearance

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Matrix.Hermitian
open Path
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RootIsolation.Sturm.Count
open Clusters (realEventPolynomial realEventPolynomial_eval)

variable {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} {l u : Fraction.Rational} {le : l ≤ u}

/-- The determinant quadrance has a uniform positive rational floor on the whole clearance interval. -/
theorem determinant_floor (cert : IntervalClearance p h l u le) :
    ∃ g : Fraction.Rational, 0 < g ∧ ∀ t, l ≤ t → t ≤ u → g ≤ (realEventPolynomial p).eval t := by
  obtain ⟨g, positive, gap⟩ := cert.uniformActionGap
  refine ⟨g ^ n, Fraction.Order.Arithmetic.pow_pos_direct positive n, fun t ht hu => ?_⟩
  let a := p.eval t
  have herm : IsHermitian (gram a) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have det := coercive_determinant_lower g positive (gram a) herm (fun v => by
    rw [quadraticForm_gram_re]
    exact gap t ht hu v)
  rw [scalarDeterminant_gram_re] at det
  rw [realEventPolynomial_eval]
  exact det

/-- Every interior ordered algebraic parameter of a clearance interval has nonzero determinant quadrance. -/
theorem determinant_regular_at_root (cert : IntervalClearance p h l u le) {q : CoordinatePolynomial}
    {c : Interval.Proper.Cell} (fits : l ≤ c.interval.lower ∧ c.interval.upper ≤ u) (nz : q.isZero = false)
    (r : RationalOrderedRoot q c.interval.lower c.interval.upper) :
    evalPolyRing r.embedding.ringMap (realEventPolynomial p) r.point ≠ 0 := by
  obtain ⟨g, gp, lower⟩ := cert.determinant_floor
  exact r.order.pos_ne_zero (pos_at_root_of_floor c nz r gp (fun t ht => lower t (fits.1.trans ht.1)
    (ht.2.trans fits.2)))

end Purelib.LinearAlgebra.SpectralFlow.Crossings.IntervalClearance

end
