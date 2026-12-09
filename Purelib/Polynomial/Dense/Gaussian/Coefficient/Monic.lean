module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Data.List.DropWhile.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact descending coefficient tables of monic Gaussian-rational polynomials. -/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Coefficient

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

set_option genInjectivity false in
/-- The non-leading entries of a monic polynomial in descending coefficient order. -/
structure Monic where
  /-- The original descending non-leading entries. -/
  values : List Canonical

constructive_injectivity Monic

namespace Monic

/-- The exact degree is the number of non-leading entries. -/
@[expose] def degree (reference : Monic) : Nat := reference.values.length

/-- Read the same entries after the monic leading coefficient. -/
@[expose] def polynomial (reference : Monic) : DensePolynomial Canonical :=
  ⟨1 :: reference.values⟩

/-- The monic coefficient list is already normalized. -/
theorem polynomial_normalized (reference : Monic) : reference.polynomial.normalize = reference.polynomial := by
  apply DensePolynomial.ext
  change (1 :: reference.values).dropWhile (fun value : Canonical => decide (value = 0)) = _
  exact Purelib.Data.List.DropWhile.cons_of_false (fun value : Canonical => decide (value = 0))
    1 reference.values (decide_eq_false Purelib.Data.Gaussian.BoundaryCanonical.one_ne_zero)

/-- The polynomial read from the table has exactly its displayed degree. -/
theorem polynomial_natDegree (reference : Monic) : reference.polynomial.natDegree = reference.degree := by
  change reference.polynomial.normalize.coeffs.length - 1 = _
  rw [reference.polynomial_normalized]
  rfl

end Monic

end Purelib.Polynomial.Dense.Gaussian.Coefficient

end
