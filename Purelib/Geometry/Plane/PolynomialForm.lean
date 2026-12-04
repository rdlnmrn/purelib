module

public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Multivariate.Rational.Partial

/-!
# Polynomial one-forms on the rational plane

An original two-entry sparse coefficient bank supplies its contraction with
an actual point and tangent, and its differentiated exterior coefficient.
Both operations retain that bank without another coefficient owner.
-/

public section

namespace Purelib.Geometry.Plane.PolynomialForm

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Contract an actual supplied original polynomial coefficient bank with the same original point and tangent. -/
@[expose] def value (original : VectorData (Sparse Rational 2) 2) (point tangent : Point Rational) : Rational :=
  let environment := Point.environment point
  (original 0).eval environment * tangent.x + (original 1).eval environment * tangent.y

/-- Compute the actual original sparse exterior coefficient from the same supplied polynomial model bank. -/
@[expose] def exterior (original : VectorData (Sparse Rational 2) 2) : Sparse Rational 2 :=
  Sparse.sub (Sparse.derivative 0 (original 1)) (Sparse.derivative 1 (original 0))

end Purelib.Geometry.Plane.PolynomialForm
