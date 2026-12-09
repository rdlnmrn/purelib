module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive.Remainder
import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope.Composition
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope

-- These proofs follow the literal cleared-row fold and the original density constructor.
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
import Purelib.Data.List.OfFn.Basic
import Purelib.Polynomial.Power.Gaussian

/-! # A coefficient-independent envelope of the original fixed-slope density -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Coefficients (Envelope)
open Dense.Gaussian.Substitution.Composition (compose)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation
open Owner.Local.Fibre.Neighborhood (Coordinate)
open Track.Inverse.Neighborhood (FixedSlopeAnchor)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {ambient : Box} {track : Track.Basic.WindingOneTrack curve.polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate curve.polynomial ambient}
  {neighborhood : Track.Inverse.Neighborhood track separation}
  {zeroInside : neighborhood.fibre.box.Contains 0} {center : Coordinate neighborhood.fibre 0 zeroInside}

/-- Bound the original cleared numerator with its unchanged finite polynomial substitution. -/
public def clearedCompositionEnvelope (curve : Curve sheets DegreeShape) (base : CoefficientPolynomial) : Envelope :=
  let substitution := Envelope.ofPolynomial base
  (List.ofFn fun row : Fin (sheets - 1) =>
    (curve.normalizedRowEnvelope row).composition substitution).foldl
      (fun acc next => acc.shiftOne.add next) ⟨0, 0⟩

/-- The retained numerator sum advances the exact degree shift at each stored coefficient row. -/
private theorem shiftedFold_fits :
    ∀ (terms : List (CoefficientPolynomial × Envelope))
      {initial : CoefficientPolynomial} {bound : Envelope},
      (∀ row ∈ terms, row.2.Fits row.1) → bound.Fits initial →
      ((terms.map Prod.snd).foldl (fun acc row => acc.shiftOne.add row) bound).Fits
        ((terms.map Prod.fst).foldl (fun acc row => DensePolynomial.shift 1 acc + row) initial)
  | [], _, _, _, fit => fit
  | row :: rest, _, _, fits, fit =>
      shiftedFold_fits rest (fun following member => fits following (.tail row member))
        (fit.shiftOne.add (fits row (.head rest)))

/-- Every normalized original coefficient vector pays the same exact composed numerator envelope. -/
public theorem RowPolynomials.clearedCompositionEnvelope_fits
    (rows : curve.RowPolynomials coefficients) (bounded : ∀ index, normSq (coefficients index) ≤ 2)
    (base : CoefficientPolynomial) :
    (curve.clearedCompositionEnvelope base).Fits (rows.composeCleared base) := by
  let term (row : Fin (sheets - 1)) :=
    (compose (rows.val row) base, (curve.normalizedRowEnvelope row).composition (Envelope.ofPolynomial base))
  have carried (row : Fin (sheets - 1)) : (term row).2.Fits (term row).1 :=
    (rows.normalizedRowEnvelope_fits bounded row).compose (Envelope.ofPolynomial_fits base)
  have empty : (⟨0, 0⟩ : Envelope).Fits (0 : CoefficientPolynomial) :=
    ⟨Nat.le_refl 0, (by decide : (0 : Rational) ≤ 0), True.intro⟩
  have paid := shiftedFold_fits (List.ofFn term) (fun pair member => by
    obtain ⟨row, read⟩ := List.OfFn.Basic.mem_ofFn.mp member
    cases read
    exact carried row) empty
  rw [List.OfFn.Basic.map_ofFn, List.OfFn.Basic.map_ofFn] at paid
  have folded (entries : List CoefficientPolynomial) (initial : CoefficientPolynomial) :
      (entries.foldl (fun acc row => DensePolynomial.shift 1 acc + compose row base) initial) =
        ((entries.map (fun row => compose row base)).foldl (fun acc row => DensePolynomial.shift 1 acc + row) initial)
        := by
    induction entries generalizing initial with
    | nil => rfl
    | cons first rest ih =>
      exact ih (DensePolynomial.shift 1 initial + compose first base)
  rw [RowPolynomials.composeCleared_eq, folded, List.OfFn.Basic.map_ofFn]
  exact paid

/-- Bound the complete original density at the same finite inverse and reciprocal stages.

The sheet power and reciprocal derivative are the original polynomials
of the fixed slope anchor. Only the original row coefficient values
vary under their common normalized envelope.
-/
public def fixedSlopeDensityEnvelope (anchor : FixedSlopeAnchor center) (positive : 0 < sheets)
    (inverseDepth reciprocalDepth : Nat) : Envelope :=
  let targets := Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
  let model := anchor.approximation targets inverseDepth
  let inverse := anchor.inverseDerivative model reciprocalDepth
  let bound := (curve.clearedCompositionEnvelope model).mul (Envelope.ofPolynomial inverse)
  ⟨bound.count, normSq (sheets : Canonical) * bound.quadrance⟩

/-- The normalized density envelope pays the literal original polynomial at the fixed model stages. -/
public theorem RowPolynomials.fixedSlopeDensityEnvelope_fits
    (rows : curve.RowPolynomials coefficients) (bounded : ∀ index, normSq (coefficients index) ≤ 2)
    (anchor : FixedSlopeAnchor center) (positive : 0 < sheets) (inverseDepth reciprocalDepth : Nat) :
    (fixedSlopeDensityEnvelope anchor positive inverseDepth reciprocalDepth).Fits
      (rows.polynomialDensity anchor positive inverseDepth reciprocalDepth) := by
  let targets := Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
  let model := anchor.approximation targets inverseDepth
  let inverse := anchor.inverseDerivative model reciprocalDepth
  have fit := (rows.clearedCompositionEnvelope_fits bounded model).mul (Envelope.ofPolynomial_fits inverse)
  rw [RowPolynomials.polynomialDensity_eq]
  exact fit.scale_le (sheets : Canonical) (Rat.Fraction.Order.Basic.le_refl _)

end Purelib.Curves.Superelliptic.Curve
