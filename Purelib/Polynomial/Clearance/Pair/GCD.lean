module

public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Polynomial.Dense.GCD
public import Purelib.Polynomial.Clearance.Box.Region
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
public import Purelib.Geometry.Rational.Box.Interval
import Purelib.Polynomial.Clearance.Pair.Bezout
import Purelib.Polynomial.Clearance.Pair.Product
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # Clearance through a retained coordinate gcd

The exact extended Euclidean record retains the common factor and both
coprime cofactors of the original coordinate pair. Clearance for that real
common factor combines with the positive Bézout clearance of its cofactors.
-/

public section

namespace Purelib.Polynomial.Clearance.Pair.GCD

open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (eval_zero)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

/-- Lift a positive squared gcd floor to both original coordinate polynomials.

The original Euclidean factors and their unit identity supply a positive
clearance for the reduced pair. Multiplication by the same real common
factor preserves both original factorizations without another Euclidean run.
-/
def certificate {p q : CoordinatePolynomial} {interval : Interval.Bounds}
    (data : Dense.GCD.BezoutResult p q) (common : Certificate data.gcd 0 interval) : Certificate p q interval :=
  let reduced : Rational.Bezout.Basic.CoprimeCertificate data.pFactor data.qFactor :=
    ⟨data.factorLeft, data.factorRight, data.factorIdentity⟩
  common.complexProduct (Bezout.certificateOfCoprime reduced interval)
    (fun point => (data.pIdentity point).trans (by rewrite [eval_zero]; ring1))
    (fun point => (data.qIdentity point).trans (by rewrite [eval_zero]; ring1))

/-- Use real-axis clearance of the exact Gaussian embedding of the retained gcd.

The original closed rational interval determines the same degenerate real
box. The exact coefficient embedding and its evaluation law transport the
squared gcd floor before the coprime factors restore the original pair.
-/
def certificateOfRegion {p q : CoordinatePolynomial} {interval : Interval.Bounds}
    (data : Dense.GCD.BezoutResult p q)
    (clearance : RegionClearance (Rational.Map.Gaussian.gaussianPolynomial data.gcd)
      (Box.Interval.intervalBox interval)) : Certificate p q interval :=
  certificate data ⟨clearance.bound, clearance.positive, by
    intro parameter inside
    have lower := clearance.lower _ (Box.Interval.ofCoordinate_mem_intervalBox inside)
    rewrite [Rational.Map.Gaussian.eval_gaussianPolynomial, Norm.Basic.normSq_eq_canonical,
      Cast.ofCoordinate_normSq] at lower
    rewrite [eval_zero]
    exact lower.trans_eq (by ring1)⟩

end Purelib.Polynomial.Clearance.Pair.GCD

end
