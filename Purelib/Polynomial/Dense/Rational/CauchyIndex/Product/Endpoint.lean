module
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Sign.CauchyIndex.Endpoint
import Purelib.Data.Rat.Sign.CauchyIndex.Product
import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Data.Rat

open Purelib

open Purelib.Polynomial

section
@[expose] public section

/-!
# Local constructive Cauchy-product assembly

The analytic/event part of the product theorem need only reduce three finite
signed-remainder chains to their one-sided endpoint contributions.  This file
packages exactly that data and applies the audited finite sign table.  Product
coordinates are related by four displayed endpoint equalities, avoiding any
polynomial extensionality principle.
-/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Endpoint

set_option genInjectivity false in
/-- One-sided endpoint index, stop-endpoint imaginary nonvanishing and sign stability for one coordinate pair. -/
structure PairEndpointData (P Q : Basic.CoordinatePolynomial) (a b : Fraction.Rational) : Prop where
  /-- The pair Cauchy index equals its one-sided endpoint contribution. -/
  index : Basic.Sturm.cauchyIndex2 P Q a b =
    Sign.CauchyIndex.Endpoint.leftEndpointIndex2 (P.eval a) (Q.eval a) (P.eval b) (Q.eval b)
  /-- The imaginary coordinate is nonzero at the stop endpoint. -/
  imagStop : Q.eval b ≠ 0
  /-- The real coordinate starts at zero or retains a strict sign across the endpoints. -/
  realStable : P.eval a = 0 ∨ 0 < P.eval a * P.eval b
  /-- The imaginary coordinate starts at zero or retains a strict sign across the endpoints. -/
  imagStable : Q.eval a = 0 ∨ 0 < Q.eval a * Q.eval b

set_option genInjectivity false in
/-- Complex multiplication identities relating the product coordinates to the two factors at both endpoints. -/
structure ProductEndpointRelations (A B C D E H : Basic.CoordinatePolynomial) (a b : Fraction.Rational) :
    Prop where
  /-- The product real coordinate obeys complex multiplication at the start. -/
  realStart : E.eval a = A.eval a * C.eval a - B.eval a * D.eval a
  /-- The product imaginary coordinate obeys complex multiplication at the start. -/
  imagStart : H.eval a = A.eval a * D.eval a + B.eval a * C.eval a
  /-- The product real coordinate obeys complex multiplication at the stop. -/
  realStop : E.eval b = A.eval b * C.eval b - B.eval b * D.eval b
  /-- The product imaginary coordinate obeys complex multiplication at the stop. -/
  imagStop : H.eval b = A.eval b * D.eval b + B.eval b * C.eval b

set_option genInjectivity false in
/-- All finite facts needed on one resolved one-sided event cell. -/
structure LocalEndpointData
    (A B C D E H : Basic.CoordinatePolynomial) (a b : Fraction.Rational) : Prop where
  /-- Local one-sided endpoint facts for the first factor pair `(A, B)`. -/
  left : PairEndpointData A B a b
  /-- Local one-sided endpoint facts for the second factor pair `(C, D)`. -/
  right : PairEndpointData C D a b
  /-- Local one-sided endpoint facts for the product pair `(E, H)`. -/
  product : PairEndpointData E H a b
  /-- At least one coordinate of the first factor is nonzero at the start. -/
  factorLeftStart : A.eval a ≠ 0 ∨ B.eval a ≠ 0
  /-- At least one coordinate of the second factor is nonzero at the start. -/
  factorRightStart : C.eval a ≠ 0 ∨ D.eval a ≠ 0
  /-- Complex multiplication coordinate identities at both endpoints. -/
  relations : ProductEndpointRelations A B C D E H a b

namespace LocalEndpointData

variable {A B C D E H : Basic.CoordinatePolynomial} {a b : Fraction.Rational}

/-- The first factor index equals its one-sided endpoint contribution. -/
theorem leftIndex (data : LocalEndpointData A B C D E H a b) :
    Basic.Sturm.cauchyIndex2 A B a b =
      Sign.CauchyIndex.Endpoint.leftEndpointIndex2 (A.eval a) (B.eval a) (A.eval b) (B.eval b) :=
  data.left.index

/-- The second factor index equals its one-sided endpoint contribution. -/
theorem rightIndex (data : LocalEndpointData A B C D E H a b) :
    Basic.Sturm.cauchyIndex2 C D a b =
      Sign.CauchyIndex.Endpoint.leftEndpointIndex2 (C.eval a) (D.eval a) (C.eval b) (D.eval b) :=
  data.right.index

/-- The product index equals its one-sided endpoint contribution. -/
theorem productIndex (data : LocalEndpointData A B C D E H a b) :
    Basic.Sturm.cauchyIndex2 E H a b =
      Sign.CauchyIndex.Endpoint.leftEndpointIndex2 (E.eval a) (H.eval a) (E.eval b) (H.eval b) :=
  data.product.index

/-- The first factor imaginary coordinate is nonzero at the stop. -/
theorem leftImagStop (data : LocalEndpointData A B C D E H a b) : B.eval b ≠ 0 :=
  data.left.imagStop

/-- The second factor imaginary coordinate is nonzero at the stop. -/
theorem rightImagStop (data : LocalEndpointData A B C D E H a b) : D.eval b ≠ 0 :=
  data.right.imagStop

/-- The product imaginary coordinate is nonzero at the stop. -/
theorem productImagStop (data : LocalEndpointData A B C D E H a b) : H.eval b ≠ 0 :=
  data.product.imagStop

/-- The first factor real coordinate starts at zero or retains a strict sign across the endpoints. -/
theorem leftRealStable (data : LocalEndpointData A B C D E H a b) :
    A.eval a = 0 ∨ 0 < A.eval a * A.eval b :=
  data.left.realStable

/-- The first factor imaginary coordinate starts at zero or retains a strict sign across the endpoints. -/
theorem leftImagStable (data : LocalEndpointData A B C D E H a b) :
    B.eval a = 0 ∨ 0 < B.eval a * B.eval b :=
  data.left.imagStable

/-- The second factor real coordinate starts at zero or retains a strict sign across the endpoints. -/
theorem rightRealStable (data : LocalEndpointData A B C D E H a b) :
    C.eval a = 0 ∨ 0 < C.eval a * C.eval b :=
  data.right.realStable

/-- The second factor imaginary coordinate starts at zero or retains a strict sign across the endpoints. -/
theorem rightImagStable (data : LocalEndpointData A B C D E H a b) :
    D.eval a = 0 ∨ 0 < D.eval a * D.eval b :=
  data.right.imagStable

/-- The product real coordinate starts at zero or retains a strict sign across the endpoints. -/
theorem productRealStable (data : LocalEndpointData A B C D E H a b) :
    E.eval a = 0 ∨ 0 < E.eval a * E.eval b :=
  data.product.realStable

/-- The product imaginary coordinate starts at zero or retains a strict sign across the endpoints. -/
theorem productImagStable (data : LocalEndpointData A B C D E H a b) :
    H.eval a = 0 ∨ 0 < H.eval a * H.eval b :=
  data.product.imagStable

/-- The product real coordinate obeys complex multiplication at the start. -/
theorem productRealStart (data : LocalEndpointData A B C D E H a b) :
    E.eval a = A.eval a * C.eval a - B.eval a * D.eval a :=
  data.relations.realStart

/-- The product imaginary coordinate obeys complex multiplication at the start. -/
theorem productImagStart (data : LocalEndpointData A B C D E H a b) :
    H.eval a = A.eval a * D.eval a + B.eval a * C.eval a :=
  data.relations.imagStart

/-- The product real coordinate obeys complex multiplication at the stop. -/
theorem productRealStop (data : LocalEndpointData A B C D E H a b) :
    E.eval b = A.eval b * C.eval b - B.eval b * D.eval b :=
  data.relations.realStop

/-- The product imaginary coordinate obeys complex multiplication at the stop. -/
theorem productImagStopEq (data : LocalEndpointData A B C D E H a b) :
    H.eval b = A.eval b * D.eval b + B.eval b * C.eval b :=
  data.relations.imagStop

end LocalEndpointData

/-- The finite local endpoint data implies the complete doubled product
identity on that cell. -/
theorem
  auxiliaryProductFormula_of_localEndpointData
    {A B C D E H : Basic.CoordinatePolynomial} {a b : Fraction.Rational}
    (data : LocalEndpointData A B C D E H a b) :
    Basic.AuxiliaryProductFormula A B C D E H a b := by
  unfold Basic.AuxiliaryProductFormula
    Basic.auxiliaryEndpointCorrection2
  rw [data.leftIndex, data.rightIndex, data.productIndex,
    data.productRealStart, data.productImagStart,
    data.productRealStop, data.productImagStopEq]
  exact Sign.CauchyIndex.Product.coordinateLocalProductTable
    (A.eval a) (B.eval a) (C.eval a) (D.eval a)
    (A.eval b) (B.eval b) (C.eval b) (D.eval b)
    data.factorLeftStart data.factorRightStart
    data.leftImagStop data.rightImagStop
    (by simpa only [← data.productImagStopEq] using data.productImagStop)
    data.leftRealStable data.leftImagStable
    data.rightRealStable data.rightImagStable
    (by
        simpa only [← data.productRealStart, ← data.productRealStop]
          using data.productRealStable)
    (by
        simpa only [← data.productImagStart, ← data.productImagStopEq]
          using data.productImagStable)

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Endpoint

end
