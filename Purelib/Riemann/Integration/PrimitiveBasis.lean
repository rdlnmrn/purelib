module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Riemann.Comparison.PrimitiveEdgeComparison
import Purelib.Riemann.Normalization.ContinuedInverseRoot
import Purelib.Riemann.Normalization.InverseModelDerivativeBounds
import Purelib.Riemann.Normalization.InverseModelPrimitiveBounds
import Purelib.Algebra.Field.ExplicitField
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Readings.SeededPrimitiveBounds
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.EvaluationLower
import Purelib.Riemann.Readings.PreparedObservationInterpolation

public import Purelib.Riemann.Normalization.InverseRootPrimitive
import Purelib.Riemann.Integration.PreparedNumeratorVariation
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Fraction.Order

@[expose] public section

/-!
# Coefficient-uniform shared local primitives

Compute one inverse-root refinement and a structural bank of its monomial
primitives before receiving a coefficient vector.  Every vertex in the box
uses the same polynomial combination.  The increment error is homogeneous in
the squared coefficient norm, including the zero vector and arbitrarily small
nonzero vectors.  This supplies local analytic data; it does not identify the
cut-surface boundary with the global period programs.
-/

namespace Purelib.Riemann.Integration

open Purelib.Riemann.Integration.PreparedNumeratorVariation (basisNumerator basisNumerator_eval)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Riemann.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Riemann.Comparison.PrimitiveEdgeComparison (RegionClearance)
open Purelib.Riemann.Normalization.InverseModelDerivativeBounds (DerivativeBounds)
open Purelib.Riemann.Normalization.InverseModelPrimitiveBounds (PrimitiveDerivativeBounds)
open Purelib.Polynomial.Geometry.EvaluationLower (coefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound denseHornerNormBounds_nonneg
  normSq_eval_le_denseEvalNormBound)

open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian Polynomial Box half correction
  residualStep correction_residual residualStep_contracts Model)

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.LinearAlgebra

namespace PrimitiveBasis

/-- A structural vector of Gaussian rational coefficients. -/
abbrev Coefficients (count : Nat) := Gaussian.Energy.GaussianVector count

set_option genInjectivity false in
/-- A numerator polynomial with its retained local primitive model.

Each entry stores the model at the same continuation patch and refinement index, allowing a structural vector to retain
the full primitive bank. -/
structure NumeratorPrimitive {polynomial : Polynomial} {siteCount : Nat}
    (patch : ContinuedNeighborhood polynomial siteCount) (index : Nat) where
  /-- The retained numerator polynomial. -/ numerator : Polynomial
  /-- The primitive model for this exact numerator, patch and index. -/ model : PrimitiveModel patch index numerator

constructive_injectivity NumeratorPrimitive

set_option genInjectivity false in
/-- A numerator polynomial with certified primitive derivative bounds.

The bounds share the supplied inverse-root derivative data and do not depend on a later refinement index. -/
structure NumeratorDerivativeBudget {polynomial : Polynomial} {box : Box}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box}
    (root : DerivativeBounds clearance initial) where
  /-- The numerator whose derivative estimates are retained. -/ numerator : Polynomial
  /-- The certified primitive derivative bounds for this numerator. -/ bounds : PrimitiveDerivativeBounds root numerator

constructive_injectivity NumeratorDerivativeBudget

open Purelib.Data in
set_option genInjectivity false in
/-- Cached numerator bounds and coefficient-independent error scales for a monomial primitive basis. -/
structure BasisScales (count : Nat) where
  /-- The structural vector of cached numerator norm bounds. -/
  numeratorBounds : Data.Vector Coordinate count
  /-- The cached sum of all numerator norm bounds. -/
  totalNumerator : Coordinate
  /-- The cached sum of all primitive remainder bounds. -/
  totalRemainder : Coordinate
  /-- The cached coefficient-independent Taylor error scale. -/
  taylorScale : Coordinate
  /-- The cached coefficient-independent inverse-root reading scale. -/
  readingScale : Coordinate
  /-- The cached coefficient-reading bound per unit squared coefficient norm. -/
  coefficientScale : Coordinate

open Purelib.Algebra in
open Purelib.Polynomial in
set_option genInjectivity false in
/-- Monomial evaluation and aggregate scale identities for a primitive basis or preflight bank. -/
structure BasisScaleLaws {polynomial : Polynomial} {siteCount count : Nat}
    (patch : ContinuedNeighborhood polynomial siteCount) (scales : BasisScales count)
    (numerators : Fin count → Polynomial) (remainderBounds : Fin count → Coordinate) : Prop where
  /-- Every retained numerator evaluates as its indexed monomial. -/
  numerator_eq : ∀ row point, (numerators row).eval point = point ^ row.val
  /-- Every numerator cache equals its finite coefficient bound on the patch box. -/
  numeratorBounds_eq : ∀ row,
    scales.numeratorBounds row = denseEvalNormBound (numerators row) patch.box
  /-- The numerator total equals the finite sum of the retained bounds. -/
  totalNumerator_eq : scales.totalNumerator = FiniteSum.Fin.sumFin (fun row => scales.numeratorBounds row)
  /-- The remainder total equals the finite sum of the retained per-term remainder bounds. -/
  totalRemainder_eq : scales.totalRemainder = FiniteSum.Fin.sumFin remainderBounds
  /-- The Taylor scale is twice the basis size times the remainder total. -/
  taylorScale_eq : scales.taylorScale = 2 * (count : Coordinate) * scales.totalRemainder
  /-- The reading scale is twice the basis size times the numerator total and inverse-error scale. -/
  readingScale_eq : scales.readingScale = 2 * (count : Coordinate) * scales.totalNumerator * patch.inverseErrorScale
  /-- The coefficient scale is the basis size times the numerator total divided by the retained positive root lower
    bound. -/
  coefficientScale_eq : scales.coefficientScale = (count : Coordinate) * scales.totalNumerator / patch.rootLower

open Purelib.Riemann in
open Purelib.Data in
set_option genInjectivity false in
/-- A monomial numerator bank and cached bounds prepared before choosing a refinement index.

The structural terms share one inverse-root derivative bound. Their numerator and remainder totals determine the Taylor,
reading and coefficient scales independently of a later coefficient vector. -/
structure PrimitiveBasisPreflight {polynomial : Polynomial} {siteCount : Nat}
    (patch : ContinuedNeighborhood polynomial siteCount) (count : Nat) where
  /-- Shared inverse-root derivative bounds for the patch's base model. -/
  rootBounds : DerivativeBounds (Readings.SeededPrimitiveBounds.clearance patch.base) patch.base.model
  /-- The retained structural vector of numerator derivative budgets. -/
  terms : Data.Vector (NumeratorDerivativeBudget rootBounds) count
  /-- Cached numerator bounds and coefficient-independent error scales. -/
  scales : BasisScales count
  /-- Monomial evaluation and aggregate scale identities for the preflight bank. -/
  laws : BasisScaleLaws patch scales (fun row => (terms row).numerator) (fun row => 4 * (terms row).bounds.bound)

constructive_injectivity PrimitiveBasisPreflight

end PrimitiveBasis

namespace PrimitiveBasis.PrimitiveBasisPreflight

section
variable {polynomial : Polynomial} {siteCount count : Nat} {patch : ContinuedNeighborhood polynomial siteCount}

/-- Every retained numerator evaluates as its indexed monomial. -/
theorem numerator_eq (preflight : PrimitiveBasisPreflight patch count) :
    ∀ row point, (preflight.terms row).numerator.eval point = point ^ row.val :=
  preflight.laws.numerator_eq

open Purelib.Data in
/-- The structural vector of cached numerator norm bounds. -/
abbrev numeratorBounds (preflight : PrimitiveBasisPreflight patch count) : Data.Vector Coordinate count :=
  preflight.scales.numeratorBounds

open Purelib.Polynomial in
/-- Every numerator cache equals its finite coefficient bound on the patch box. -/
theorem numeratorBounds_eq (preflight : PrimitiveBasisPreflight patch count) :
    ∀ row, preflight.numeratorBounds row =
      denseEvalNormBound (preflight.terms row).numerator patch.box :=
  preflight.laws.numeratorBounds_eq

/-- The cached sum of all numerator norm bounds. -/
abbrev totalNumerator (preflight : PrimitiveBasisPreflight patch count) : Coordinate :=
  preflight.scales.totalNumerator

open Purelib.Algebra in
/-- The numerator total equals the finite sum of the retained bounds. -/
theorem totalNumerator_eq (preflight : PrimitiveBasisPreflight patch count) :
    preflight.totalNumerator = FiniteSum.Fin.sumFin (fun row => preflight.numeratorBounds row) :=
  preflight.laws.totalNumerator_eq

/-- The cached sum of all primitive remainder bounds. -/
abbrev totalRemainder (preflight : PrimitiveBasisPreflight patch count) : Coordinate :=
  preflight.scales.totalRemainder

open Purelib.Algebra in
/-- The remainder total is the sum of four times each retained derivative bound. -/
theorem totalRemainder_eq (preflight : PrimitiveBasisPreflight patch count) :
    preflight.totalRemainder = FiniteSum.Fin.sumFin (fun row => 4 * (preflight.terms row).bounds.bound) :=
  preflight.laws.totalRemainder_eq

/-- The cached coefficient-independent Taylor error scale. -/
abbrev taylorScale (preflight : PrimitiveBasisPreflight patch count) : Coordinate :=
  preflight.scales.taylorScale

/-- The Taylor scale is twice the basis size times the remainder total. -/
theorem taylorScale_eq (preflight : PrimitiveBasisPreflight patch count) :
    preflight.taylorScale = 2 * (count : Coordinate) * preflight.totalRemainder :=
  preflight.laws.taylorScale_eq

/-- The cached coefficient-independent inverse-root reading scale. -/
abbrev readingScale (preflight : PrimitiveBasisPreflight patch count) : Coordinate :=
  preflight.scales.readingScale

/-- The reading scale is twice the basis size times the numerator total and inverse-error scale. -/
theorem readingScale_eq (preflight : PrimitiveBasisPreflight patch count) :
    preflight.readingScale = 2 * (count : Coordinate) * preflight.totalNumerator * patch.inverseErrorScale :=
  preflight.laws.readingScale_eq

/-- The cached coefficient-reading bound per unit squared coefficient norm. -/
abbrev coefficientScale (preflight : PrimitiveBasisPreflight patch count) : Coordinate :=
  preflight.scales.coefficientScale

/-- The coefficient scale is the basis size times the numerator total divided by the retained positive root lower
bound. -/
theorem coefficientScale_eq (preflight : PrimitiveBasisPreflight patch count) :
    preflight.coefficientScale = (count : Coordinate) * preflight.totalNumerator / patch.rootLower :=
  preflight.laws.coefficientScale_eq

end

open Purelib.Algebra in
open Purelib.Riemann in
open Purelib.Approximation in
open Purelib.Data in
open Purelib.Polynomial in
/-- Compute the monomial derivative bank and its scalar budgets once.

Retain structural vectors, exact finite totals and their defining equations for the supplied continuation patch and
basis size. -/
def build {polynomial : Polynomial} {siteCount : Nat}
    (patch : ContinuedNeighborhood polynomial siteCount) (count : Nat) : PrimitiveBasisPreflight patch count :=
  let rootBounds := (Readings.SeededPrimitiveBounds.derivativeBounds patch.base)
  let terms : Data.Vector (NumeratorDerivativeBudget rootBounds) count := Vector.Basic.vectorOfFn fun row =>
    let numerator := basisNumerator row
    ⟨numerator, PrimitiveDerivativeBounds.build rootBounds numerator⟩
  let bounds := Vector.Basic.vectorOfFn fun row => denseEvalNormBound (terms row).numerator
    patch.box
  let total := FiniteSum.Fin.sumFin (fun row => bounds row)
  let totalRemainder := FiniteSum.Fin.sumFin (fun row => 4 * (terms row).bounds.bound)
  let rationalCount := Rational.Budget.Aggregate.countCoordinate count
  { rootBounds := rootBounds
    terms := terms
    scales :=
      { numeratorBounds := bounds
        totalNumerator := total
        totalRemainder := totalRemainder
        taylorScale := 2 * rationalCount * totalRemainder
        readingScale := 2 * rationalCount * total * patch.inverseErrorScale
        coefficientScale := rationalCount * total / patch.rootLower }
    laws :=
      { numerator_eq := fun row point => by rw [Vector.Basic.vectorOfFn_apply]; exact basisNumerator_eval row point
        numeratorBounds_eq := fun row => Vector.Basic.vectorOfFn_apply _ row
        totalNumerator_eq := rfl
        totalRemainder_eq := rfl
        taylorScale_eq := by dsimp only [rationalCount]; rw [Rational.Budget.Aggregate.countCoordinate_eq]
        readingScale_eq := by dsimp only [rationalCount]; rw [Rational.Budget.Aggregate.countCoordinate_eq]
        coefficientScale_eq := by dsimp only [rationalCount]; rw [Rational.Budget.Aggregate.countCoordinate_eq] } }

end PrimitiveBasis.PrimitiveBasisPreflight

open Purelib.Data in
set_option genInjectivity false in
/-- A retained bank of monomial primitive models at one continuation index.

Its structural entries share the patch and index, with cached numerator bounds and exact aggregate scales that can be
reused for every coefficient vector. -/
structure PrimitiveBasis {polynomial : Polynomial} {siteCount : Nat}
    (patch : ContinuedNeighborhood polynomial siteCount) (index count : Nat) where
  /-- The retained structural vector of numerator primitive models. -/
  terms : Data.Vector (PrimitiveBasis.NumeratorPrimitive patch index) count
  /-- Cached numerator bounds and coefficient-independent error scales. -/
  scales : PrimitiveBasis.BasisScales count
  /-- Monomial evaluation and aggregate scale identities for the primitive bank. -/
  laws : PrimitiveBasis.BasisScaleLaws patch scales (fun row => (terms row).numerator)
    (fun row => (terms row).model.primitive.remainderBound)

constructive_injectivity PrimitiveBasis

namespace PrimitiveBasis

variable {polynomial : Polynomial} {siteCount index count : Nat}
  {patch : ContinuedNeighborhood polynomial siteCount}

/-- Every retained numerator evaluates as its indexed monomial. -/
theorem numerator_eq (basis : PrimitiveBasis patch index count) :
    ∀ row point, (basis.terms row).numerator.eval point = point ^ row.val :=
  basis.laws.numerator_eq

open Purelib.Data in
/-- The structural vector of cached numerator norm bounds. -/
abbrev numeratorBounds (basis : PrimitiveBasis patch index count) : Data.Vector Coordinate count :=
  basis.scales.numeratorBounds

open Purelib.Polynomial in
/-- Every numerator cache equals its finite coefficient bound on the patch box. -/
theorem numeratorBounds_eq (basis : PrimitiveBasis patch index count) :
    ∀ row, basis.numeratorBounds row =
      denseEvalNormBound (basis.terms row).numerator patch.box :=
  basis.laws.numeratorBounds_eq

/-- The cached sum of all numerator norm bounds. -/
abbrev totalNumerator (basis : PrimitiveBasis patch index count) : Coordinate :=
  basis.scales.totalNumerator

open Purelib.Algebra in
/-- The numerator total equals the finite sum of the retained bounds. -/
theorem totalNumerator_eq (basis : PrimitiveBasis patch index count) :
    basis.totalNumerator = FiniteSum.Fin.sumFin (fun row => basis.numeratorBounds row) :=
  basis.laws.totalNumerator_eq

/-- The cached sum of all primitive remainder bounds. -/
abbrev totalRemainder (basis : PrimitiveBasis patch index count) : Coordinate :=
  basis.scales.totalRemainder

open Purelib.Algebra in
/-- The remainder total equals the finite sum of the retained per-term bounds. -/
theorem totalRemainder_eq (basis : PrimitiveBasis patch index count) :
    basis.totalRemainder = FiniteSum.Fin.sumFin (fun row => (basis.terms row).model.primitive.remainderBound) :=
  basis.laws.totalRemainder_eq

/-- The cached coefficient-independent Taylor error scale. -/
abbrev taylorScale (basis : PrimitiveBasis patch index count) : Coordinate :=
  basis.scales.taylorScale

/-- The Taylor scale is twice the basis size times the remainder total. -/
theorem taylorScale_eq (basis : PrimitiveBasis patch index count) :
    basis.taylorScale = 2 * (count : Coordinate) * basis.totalRemainder :=
  basis.laws.taylorScale_eq

/-- The cached coefficient-independent inverse-root reading scale. -/
abbrev readingScale (basis : PrimitiveBasis patch index count) : Coordinate :=
  basis.scales.readingScale

/-- The reading scale is twice the basis size times the numerator total and inverse-error scale. -/
theorem readingScale_eq (basis : PrimitiveBasis patch index count) :
    basis.readingScale = 2 * (count : Coordinate) * basis.totalNumerator * patch.inverseErrorScale :=
  basis.laws.readingScale_eq

/-- The cached coefficient-reading bound per unit squared coefficient norm. -/
abbrev coefficientScale (basis : PrimitiveBasis patch index count) : Coordinate :=
  basis.scales.coefficientScale

/-- The coefficient scale is the basis size times the numerator total divided by the retained positive root lower
bound. -/
theorem coefficientScale_eq (basis : PrimitiveBasis patch index count) :
    basis.coefficientScale = (count : Coordinate) * basis.totalNumerator / patch.rootLower :=
  basis.laws.coefficientScale_eq

open Purelib.Algebra in
open Purelib.Data in
/-- Construct the primitive bank from cached derivative data at a selected index.

Compute the refined inverse-root model once and reuse it in every primitive entry, preserving the preflight's scalar
caches and their exact equations. -/
def ofPreflight (preflight : PrimitiveBasisPreflight patch count) (index : Nat) :
    PrimitiveBasis patch index count :=
  let rootModel := patch.base.refine index
  let terms : Data.Vector (NumeratorPrimitive patch index) count := Vector.Basic.vectorOfFn fun row =>
    { numerator := (preflight.terms row).numerator
      model := PrimitiveModel.ofBounds patch index (preflight.terms row).numerator (preflight.terms row).bounds
        rootModel rfl }
  { terms := terms
    scales := preflight.scales
    laws :=
      { numerator_eq := fun row point => by rw [Vector.Basic.vectorOfFn_apply]; exact preflight.numerator_eq row point
        numeratorBounds_eq := fun row => by rw [Vector.Basic.vectorOfFn_apply]; exact preflight.numeratorBounds_eq row
        totalNumerator_eq := preflight.totalNumerator_eq
        totalRemainder_eq := by
          change preflight.totalRemainder = _
          rw [preflight.totalRemainder_eq]
          apply FiniteSum.Fin.sumFin_congr
          intro row
          rw [Vector.Basic.vectorOfFn_apply]
          rfl
        taylorScale_eq := preflight.taylorScale_eq
        readingScale_eq := preflight.readingScale_eq
        coefficientScale_eq := preflight.coefficientScale_eq } }

/-- Prepare monomial bounds and construct their shared primitive bank at the specified index. -/
def build (patch : ContinuedNeighborhood polynomial siteCount) (index count : Nat) :
    PrimitiveBasis patch index count := ofPreflight (PrimitiveBasisPreflight.build patch count) index

/-- Constructing a basis preserves the preflight reading scale exactly. -/
theorem ofPreflight_readingScale (preflight : PrimitiveBasisPreflight patch count) (index : Nat) :
    (ofPreflight preflight index).readingScale = preflight.readingScale := rfl

/-- Constructing a basis preserves the preflight coefficient scale exactly. -/
theorem ofPreflight_coefficientScale (preflight : PrimitiveBasisPreflight patch count) (index : Nat) :
    (ofPreflight preflight index).coefficientScale = preflight.coefficientScale := rfl

/-- Constructing a basis preserves the preflight Taylor scale exactly. -/
theorem ofPreflight_taylorScale (preflight : PrimitiveBasisPreflight patch count) (index : Nat) :
    (ofPreflight preflight index).taylorScale = preflight.taylorScale := rfl

section
open Purelib.Algebra
/-- Each entry of a nonnegative finite family is at most its sum. -/
private theorem entry_le_sum {size : Nat} (values : Fin size → Coordinate)
    (nonnegative : ∀ row, 0 ≤ values row) (row : Fin size) : values row ≤ FiniteSum.Fin.sumFin values := by
  rw [← FiniteSum.Fin.sumFin_ite_eq row values]
  apply FiniteSum.Rational.Order.Positivity.sumFin_mono
  intro entry
  by_cases equal : entry = row
  · rw [ite_eq_left equal]
  · rw [ite_eq_right equal]
    exact nonnegative entry

/-- A finite sum of nonnegative rational entries is nonnegative. -/
private theorem sum_nonnegative {size : Nat} (values : Fin size → Coordinate)
    (nonnegative : ∀ row, 0 ≤ values row) : 0 ≤ FiniteSum.Fin.sumFin values := by
  have bound := FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ => 0) values nonnegative
  simpa only [FiniteSum.Fin.sumFin_zero] using bound

end

open Purelib.Polynomial in
/-- Each cached numerator norm bound is nonnegative. -/
theorem numeratorBound_nonnegative (basis : PrimitiveBasis patch index count) (row : Fin count) :
    0 ≤ basis.numeratorBounds row := by
  rw [basis.numeratorBounds_eq]
  exact (denseHornerNormBounds_nonneg _ _).1

/-- The cached total numerator bound is nonnegative. -/
theorem totalNumerator_nonnegative (basis : PrimitiveBasis patch index count) : 0 ≤ basis.totalNumerator := by
  rw [basis.totalNumerator_eq]
  exact sum_nonnegative _ basis.numeratorBound_nonnegative

/-- The cached total primitive remainder bound is nonnegative. -/
theorem totalRemainder_nonnegative (basis : PrimitiveBasis patch index count) : 0 ≤ basis.totalRemainder := by
  rw [basis.totalRemainder_eq]
  exact sum_nonnegative _ (fun row => (basis.terms row).model.primitive.remainderBound_nonnegative)

/-- Each primitive remainder bound is at most the retained total. -/
theorem remainder_le_total (basis : PrimitiveBasis patch index count) (row : Fin count) :
    (basis.terms row).model.primitive.remainderBound ≤ basis.totalRemainder := by
  rw [basis.totalRemainder_eq]
  exact entry_le_sum _ (fun row => (basis.terms row).model.primitive.remainderBound_nonnegative) row

open Purelib.Data in
open Purelib.Polynomial in
/-- Inside the continuation box, each numerator's squared norm is bounded by the retained total. -/
theorem numerator_le_total (basis : PrimitiveBasis patch index count) (row : Fin count)
    {point : Gaussian} (inside : patch.box.Contains point) : normSq ((basis.terms row).numerator.eval point) ≤
      basis.totalNumerator := by
  have localBound := normSq_eval_le_denseEvalNormBound (basis.terms row).numerator inside
  rw [← basis.numeratorBounds_eq, Gaussian.Norm.Basic.normSq_eq_canonical] at localBound
  rw [basis.totalNumerator_eq]
  exact localBound.trans (entry_le_sum _ basis.numeratorBound_nonnegative row)

open Purelib.Algebra in
/-- Evaluate a coefficient-weighted sum of the retained primitive polynomials.

A single coordinate determines the value, so equal coordinates reuse the same polynomial expression regardless of mesh
ownership. -/
def value (basis : PrimitiveBasis patch index count) (coefficients : Coefficients count) (point : Gaussian) : Gaussian
  :=
  FiniteSum.Fin.sumFin (fun row => coefficients row * (basis.terms row).model.primitive.value.eval point)

open Purelib.Algebra in
open Purelib.Data in
/-- Scaling all coefficients scales the shared primitive value by the same Gaussian scalar. -/
theorem value_scale (basis : PrimitiveBasis patch index count) (coefficients : Coefficients count)
    (scalar point : Gaussian) :
    basis.value (Vector.Basic.vectorOfFn fun row => scalar * coefficients row) point = scalar * basis.value coefficients
      point := by
  unfold value
  calc
    _ = FiniteSum.Fin.sumFin (fun row => scalar * (coefficients row * (basis.terms row).model.primitive.value.eval
      point)) :=
      FiniteSum.Fin.sumFin_congr (fun row => by rw [Vector.Basic.vectorOfFn_apply]; ring1)
    _ = _ := FiniteSum.Fin.sumFin_mul_left scalar _

open Purelib.Algebra in
open Purelib.Riemann in
open Purelib.Polynomial in
/-- Evaluate the coefficient polynomial as the corresponding sum of retained monomial numerators. -/
theorem numerator_sum (basis : PrimitiveBasis patch index count) (coefficients : Coefficients count) (point : Gaussian)
  :
    (coefficientPolynomial coefficients).eval point =
      FiniteSum.Fin.sumFin (fun row => coefficients row * (basis.terms row).numerator.eval point) := by
  change Dense.Basic.DensePolynomial.evalCoeffs point (List.ofFn coefficients).reverse = _
  rw [Readings.PreparedObservationInterpolation.eval_reverse_ofFn]
  exact FiniteSum.Fin.sumFin_congr (fun row => by rw [basis.numerator_eq])

section
open Purelib.Data
/-- The finite squared coefficient norm is nonnegative. -/
theorem coefficientNorm_nonnegative (coefficients : Coefficients count) : 0 ≤ coefficientNormSq coefficients :=
  sum_nonnegative _ (fun row => normSq_nonneg (coefficients row))

/-- The cached coefficient scale is nonnegative. -/
theorem coefficientScale_nonnegative (basis : PrimitiveBasis patch index count) : 0 ≤ basis.coefficientScale := by
  rw [basis.coefficientScale_eq]
  exact Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)) basis.totalNumerator_nonnegative)
    patch.rootLower_positive.le

/-- The cached Taylor scale is nonnegative. -/
theorem taylorScale_nonnegative (basis : PrimitiveBasis patch index count) : 0 ≤ basis.taylorScale := by
  rw [basis.taylorScale_eq]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide)
      (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count))) basis.totalRemainder_nonnegative

/-- The cached reading scale is nonnegative. -/
theorem readingScale_nonnegative (basis : PrimitiveBasis patch index count) : 0 ≤ basis.readingScale := by
  rw [basis.readingScale_eq]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count))) basis.totalNumerator_nonnegative)
    patch.inverseErrorScale_positive.le

end

open Purelib.Approximation in
/-- The geometric error scale for a primitive increment between two points.

Combine the Taylor scale times squared movement squared with the geometrically refined reading scale times squared
movement; this quantity is independent of the coefficient vector. -/
def incrementScale (basis : PrimitiveBasis patch index count) (start finish : Gaussian) : Coordinate :=
  basis.taylorScale * normSq (finish - start) ^ 2 +
    quarterRadius basis.readingScale index * normSq (finish - start)

open Purelib.Approximation in
open Purelib.Data in
/-- The geometric increment error scale is nonnegative. -/
theorem incrementScale_nonnegative (basis : PrimitiveBasis patch index count) (start finish : Gaussian) :
    0 ≤ basis.incrementScale start finish :=
  add_nonneg
    (Arithmetic.mul_nonneg_direct basis.taylorScale_nonnegative
      (Arithmetic.sq_nonneg_direct _))
    (Arithmetic.mul_nonneg_direct
      (quarterRadius_nonneg basis.readingScale_nonnegative index)
        (normSq_nonneg _))

open Purelib.Algebra in
open Purelib.Data in
open Purelib.Polynomial in
/-- Bound an actual coefficient reading by squared coefficient norm times the cached coefficient scale.

The point lies in the continuation box and the root is possible in the retained process; its positive root margin
supplies the denominator bound. -/
theorem operational_coefficient_bound (basis : PrimitiveBasis patch index count) (coefficients : Coefficients count)
    {point : Gaussian} (inside : patch.box.Contains point) (sample : ContinuedNeighborhood.Point patch point)
    (state : sample.certificate.value.name.process.State) {root : Gaussian}
    (possible : sample.certificate.value.name.process.Possible state root) :
    normSq ((coefficientPolynomial coefficients).eval point / root) ≤
      coefficientNormSq coefficients * basis.coefficientScale := by
  have rootBound := sample.candidate_lower state possible
  have rootPositive := patch.rootLower_positive.trans_le rootBound
  have rootNonzero : root ≠ 0 := by
    intro zero
    rw [zero, normSq_zero] at rootPositive
    exact (lt_irrefl _ rootPositive)
  have localBounds : ∀ row : Fin count,
      normSq (coefficients row * (basis.terms row).numerator.eval point) ≤
        normSq (coefficients row) * basis.totalNumerator := by
    intro row
    rw [normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (basis.numerator_le_total row inside)
      (normSq_nonneg _)
  have numeratorBound := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
    (fun row => coefficients row * (basis.terms row).numerator.eval point)
    (fun row => normSq (coefficients row) * basis.totalNumerator)
    (fun row => (Gaussian.Norm.Basic.normSq_eq_canonical _).le.trans (localBounds row))
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at numeratorBound
  rw [← basis.numerator_sum, FiniteSum.Fin.sumFin_mul_right] at numeratorBound
  have paid : basis.coefficientScale * patch.rootLower = (count : Coordinate) * basis.totalNumerator := by
    rw [basis.coefficientScale_eq]
    exact Rat.Fraction.Field.div_mul_cancel_of_ne _ _ patch.rootLower_positive.ne'
  rw [normSq_div _ _ rootNonzero, ← Rat.Fraction.Field.div_eq_mul_inv_direct]
  apply (Field.div_le_iff_pos rootPositive).mpr
  calc
    _ ≤ (count : Coordinate) * (coefficientNormSq coefficients * basis.totalNumerator) := numeratorBound
    _ = coefficientNormSq coefficients * (basis.coefficientScale * patch.rootLower) := by rw [paid]; ring1
    _ = (coefficientNormSq coefficients * basis.coefficientScale) * patch.rootLower := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct rootBound
      (Arithmetic.mul_nonneg_direct (coefficientNorm_nonnegative coefficients)
        basis.coefficientScale_nonnegative)

open Purelib.Algebra in
open Purelib.Polynomial in
/-- Collect coefficient-weighted primitive errors into the shared primitive increment error.

The finite identity preserves the same starting coefficient polynomial, root and endpoint displacement. -/
private theorem error_sum (basis : PrimitiveBasis patch index count) (coefficients : Coefficients count)
    (start finish root : Gaussian) :
    FiniteSum.Fin.sumFin (fun row => coefficients row * ((basis.terms row).model.primitive.value.eval finish -
      (basis.terms row).model.primitive.value.eval start -
        ((basis.terms row).numerator.eval start / root) * (finish - start))) =
      basis.value coefficients finish - basis.value coefficients start -
        ((coefficientPolynomial coefficients).eval start / root) * (finish - start) := by
  rw [basis.numerator_sum]
  calc
    _ = FiniteSum.Fin.sumFin (fun row => coefficients row * (basis.terms row).model.primitive.value.eval finish -
          coefficients row * (basis.terms row).model.primitive.value.eval start -
            (coefficients row * (basis.terms row).numerator.eval start) * (root⁻¹ * (finish - start))) :=
      FiniteSum.Fin.sumFin_congr (fun row => by rw [Field.ExplicitField.div_eq_mul_inv]; ring1)
    _ = _ := by
      rw [FiniteSum.Fin.sumFin_sub, FiniteSum.Fin.sumFin_sub, FiniteSum.Fin.sumFin_mul_right,
        Field.ExplicitField.div_eq_mul_inv]
      unfold value
      ring1

open Purelib.Algebra in
open Purelib.Approximation in
open Purelib.Data in
open Purelib.Polynomial in
/-- Bound a shared primitive increment error homogeneously in the coefficient vector.

Both endpoints lie in the continuation box, and the root is possible at the selected reading state. The squared error is
at most the squared coefficient norm times the cached Taylor and refined reading contributions. -/
theorem operational_increment_bound (basis : PrimitiveBasis patch index count) (coefficients : Coefficients count)
    {start finish : Gaussian} (startInside : patch.box.Contains start) (finishInside : patch.box.Contains finish)
    (sample : ContinuedNeighborhood.Point patch start) {root : Gaussian}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState index) root) :
    normSq (basis.value coefficients finish - basis.value coefficients start -
      ((coefficientPolynomial coefficients).eval start / root) * (finish - start)) ≤
        coefficientNormSq coefficients * (basis.taylorScale * normSq (finish - start) ^ 2 +
          quarterRadius basis.readingScale index * normSq (finish - start)) := by
  let distance := normSq (finish - start)
  let error := quarterRadius patch.inverseErrorScale index
  have errorNonnegative : 0 ≤ error := quarterRadius_nonneg patch.inverseErrorScale_positive.le
    index
  have localBounds : ∀ row : Fin count,
      normSq (coefficients row * ((basis.terms row).model.primitive.value.eval finish -
        (basis.terms row).model.primitive.value.eval start -
          ((basis.terms row).numerator.eval start / root) * (finish - start))) ≤
        normSq (coefficients row) * (2 * (basis.totalRemainder * distance ^ 2 + basis.totalNumerator * error *
          distance)) := by
    intro row
    have bound := (basis.terms row).model.operational_increment_bound startInside finishInside sample possible
    have taylor := Arithmetic.mul_le_mul_of_nonneg_right_direct (basis.remainder_le_total row)
      (Arithmetic.sq_nonneg_direct distance)
    have reading := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (basis.numerator_le_total row startInside)
        errorNonnegative)
      (normSq_nonneg (finish - start))
    rw [normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add taylor reading) (by
        decide)))
      (normSq_nonneg _)
  have bounded := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
    (fun row => coefficients row * ((basis.terms row).model.primitive.value.eval finish -
      (basis.terms row).model.primitive.value.eval start -
        ((basis.terms row).numerator.eval start / root) * (finish - start)))
    (fun row => normSq (coefficients row) *
      (2 * (basis.totalRemainder * distance ^ 2 + basis.totalNumerator * error * distance)))
    (fun row => (Gaussian.Norm.Basic.normSq_eq_canonical _).le.trans (localBounds row))
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at bounded
  rw [basis.error_sum, FiniteSum.Fin.sumFin_mul_right] at bounded
  apply bounded.trans_eq
  rw [basis.taylorScale_eq, basis.readingScale_eq]
  simp only [coefficientNormSq, distance, error, quarterRadius,
    Field.ExplicitField.div_eq_mul_inv]
  ring1

end PrimitiveBasis

namespace PrimitiveBasis.PrimitiveBasisPreflight

variable {polynomial : Polynomial} {siteCount count : Nat} {patch : ContinuedNeighborhood polynomial siteCount}

/-- The preflight reading scale is nonnegative. -/
theorem readingScale_nonnegative (preflight : PrimitiveBasisPreflight patch count) : 0 ≤ preflight.readingScale :=
  (ofPreflight preflight 0).readingScale_nonnegative

/-- The preflight coefficient scale is nonnegative. -/
theorem coefficientScale_nonnegative (preflight : PrimitiveBasisPreflight patch count) : 0 ≤ preflight.coefficientScale
  :=
  (ofPreflight preflight 0).coefficientScale_nonnegative

/-- The preflight Taylor scale is nonnegative. -/
theorem taylorScale_nonnegative (preflight : PrimitiveBasisPreflight patch count) : 0 ≤ preflight.taylorScale :=
  (ofPreflight preflight 0).taylorScale_nonnegative

end PrimitiveBasis.PrimitiveBasisPreflight

end Purelib.Riemann.Integration
