module

public import Purelib.Polynomial.Dense.Gaussian.PowerSum
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
public import Purelib.Polynomial.Dense.Gaussian.Antiderivative

-- The coefficient and primitive readbacks reduce the original dense fold and mixed constructor.
import Purelib.Polynomial.Dense.Gaussian.PowerSum
import Purelib.Data.List.OfFn.Basic

/-! # Coefficient envelopes of the original weighted reciprocal polynomial -/

namespace Purelib.Polynomial.Dense.Gaussian.PowerSum

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Antiderivative (denseAntiderivative)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients (Envelope)
open Purelib.Riemann.Normalization

variable {count : Nat}

/-- A common coefficient envelope for the original ordered reciprocal powers and their row factors. -/
@[expose] public def coefficientEnvelope (rows : Data.Vector Envelope count)
    (inverse : CoefficientPolynomial) : Envelope :=
  let inverseEnvelope := Envelope.ofPolynomial inverse
  (List.ofFn fun row : Fin count => (rows row).mul (inverseEnvelope.power (row.val + 1))).foldl Envelope.add ⟨0, 0⟩

/-- The literal original full reciprocal sum fits the supplied row envelopes.

The same fixed inverse enters every row power. The ordered envelope fold
pays the unchanged polynomial operations of the saved rows.
-/
public theorem coefficientEnvelope_fits (rows : Data.Vector CoefficientPolynomial count)
    (bounds : Data.Vector Envelope count) (inverse : CoefficientPolynomial)
    (fit : ∀ row, (bounds row).Fits (rows row)) :
    (coefficientEnvelope bounds inverse).Fits (polynomial rows inverse) := by
  let seed := Envelope.ofPolynomial inverse
  let term (row : Fin count) :=
    (rows row * Dense.Power.power inverse (row.val + 1), (bounds row).mul (seed.power (row.val + 1)))
  have rowFit (row : Fin count) : (term row).2.Fits (term row).1 :=
    (fit row).mul ((Envelope.ofPolynomial_fits inverse).power (row.val + 1))
  have empty : (⟨0, 0⟩ : Envelope).Fits (0 : CoefficientPolynomial) :=
    ⟨Nat.le_refl _, (by decide : (0 : Rational) ≤ 0), True.intro⟩
  have paid := Envelope.fits_foldl_add (List.ofFn term) (fun pair member => by
    obtain ⟨row, read⟩ := List.OfFn.Basic.mem_ofFn.mp member
    cases read
    exact rowFit row) empty
  rw [List.OfFn.Basic.map_ofFn, List.OfFn.Basic.map_ofFn] at paid
  exact paid

/-- The original mixed constructor stores the literal dense antiderivative of its full retained polynomial. -/
public theorem prepareMixedPrimitive_value_eq {degree : Nat.Positive.RootDegree} {source : CoefficientPolynomial}
    (supplied : CoefficientPolynomial) (source_eq : supplied = source) (rows : Data.Vector CoefficientPolynomial count)
    {box : Box} (model : InverseRootPolynomial.Model source box degree) (inverse : Canonical)
    (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree) (index : Nat) :
    let mixed := prepareMixedPrimitive supplied source_eq rows model inverse inverse_eq index
    mixed.primitive.value = denseAntiderivative mixed.polynomial := by
  cases source_eq
  rfl

end Purelib.Polynomial.Dense.Gaussian.PowerSum
