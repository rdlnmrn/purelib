module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Curves.Superelliptic.Differentials.Charts
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.GetD
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Polynomial.Dense.Gaussian

/-!
# The original saved coefficient rows in primitive infinity coordinates

Every weighted row reads its coefficients from the same saved affine row
table. Its powers are the nonnegative infinity orders of the original
legal differential indices. The weighted vector has its own exact view;
it is not an affine RowPolynomials certificate for a different curve.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Coefficients (Envelope)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The polynomial numerator of one original legal monomial in primitive infinity coordinates. -/
def Differential.infinityNumeratorPolynomial (differential : Differential curve) : CoefficientPolynomial :=
  (Dense.Power.power Monomial.Coordinate.coordinatePolynomial differential.infinityOrder).scale
    (-(curve.infinityBasePower : Canonical))

/-- The original polynomial numerator reads the same signed power at every point, including the origin. -/
theorem Differential.infinityNumeratorPolynomial_eval (differential : Differential curve) (point : Canonical) :
    differential.infinityNumeratorPolynomial.eval point =
      -(curve.infinityBasePower : Canonical) * point ^ differential.infinityOrder := by
  rw [infinityNumeratorPolynomial, Dense.Basic.DensePolynomial.eval_scale, Dense.Power.eval_power,
    Monomial.Coordinate.coordinatePolynomial_eval]

namespace Curve

/-- A coefficient-independent ceiling for the exact weighted monomials in one infinity row.

The finite fold reads the same original legal denominator and exponent
indices. Every normalized coefficient contributes at most twice the
quadrance of the original signed base power.
-/
@[expose] def infinityRowEnvelope (curve : Curve sheets DegreeShape)
    (denominator : Fin (sheets - 1)) : Envelope :=
  let scale := normSq (-(curve.infinityBasePower : Canonical)) * 2
  let terms := List.ofFn fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
    let power := Dense.Power.power Monomial.Coordinate.coordinatePolynomial
      (curve.infinityRootPower * (denominator.val + 1) -
        (curve.infinityBasePower * (index.val + 1) + 1))
    let base := Envelope.ofPolynomial power
    (⟨base.count, scale * base.quadrance⟩ : Envelope)
  terms.foldl Envelope.add ⟨0, 0⟩

end Curve

namespace Curve.RowPolynomials

/-- Read an original local coefficient at its complementary position in the SAME saved descending row table. -/
def coefficient (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1))
    (index : Fin (curve.differentialCount (denominator.val + 1))) : Canonical :=
  getD (rows.val denominator).coeffs index.rev.val 0

/-- The actual saved coefficient is the original complete-vector entry at that legal family index. -/
theorem coefficient_eq (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1))
    (index : Fin (curve.differentialCount (denominator.val + 1))) :
    rows.coefficient denominator index = coefficients (Differential.ofFamily curve denominator index).index := by
  let entries := fun entry : Fin (curve.differentialCount (denominator.val + 1)) =>
    coefficients (Differential.ofFamily curve denominator entry).index
  have table := (congrArg Dense.Basic.DensePolynomial.coeffs (rows.row_eq denominator)).trans
    (curve.rowPolynomial_coeffs coefficients denominator)
  have reading := congrArg (fun values : List Canonical => getD values index.rev.val 0) table
  have reverseTable := OfFn.reverse_ofFn entries
  have reverseReading := congrArg (fun values : List Canonical => getD values index.rev.val 0) reverseTable
  have retained := OfFn.Basic.getD_ofFn (fun entry => entries entry.rev) index.rev 0
  exact reading.trans (reverseReading.trans (retained.trans (congrArg entries (Fin.rev_rev index))))

/-- Build one weighted row with the original primitive powers supplied as actual scalar values. -/
private def infinityRowAt (rows : curve.RowPolynomials coefficients) (basePower rootPower : Nat)
    (denominator : Fin (sheets - 1)) : CoefficientPolynomial :=
  let scalar := -(basePower : Canonical)
  (List.ofFn fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
    (Dense.Power.power Monomial.Coordinate.coordinatePolynomial
      (rootPower * (denominator.val + 1) - (basePower * (index.val + 1) + 1))).scale
        (scalar * rows.coefficient denominator index)).foldl (fun first last => first + last) 0

/-- Build one weighted row from every saved coefficient and its same original nonnegative infinity order. -/
def infinityRow (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1)) : CoefficientPolynomial :=
  let basePower := curve.infinityBasePower
  let rootPower := curve.infinityRootPower
  infinityRowAt rows basePower rootPower denominator

/-- The weighted row evaluates as the original complete coefficients at their same legal infinity powers. -/
theorem infinityRow_eval (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1))
    (point : Canonical) :
    (rows.infinityRow denominator).eval point =
      sumFin (fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        coefficients (Differential.ofFamily curve denominator index).index *
          (-(curve.infinityBasePower : Canonical) *
            point ^ (Differential.ofFamily curve denominator index).infinityOrder)) := by
  have terms :
      (List.ofFn fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        (Dense.Power.power Monomial.Coordinate.coordinatePolynomial
          (curve.infinityRootPower * (denominator.val + 1) -
            (curve.infinityBasePower * (index.val + 1) + 1))).scale
              (-(curve.infinityBasePower : Canonical) * rows.coefficient denominator index)).map
                (fun polynomial => polynomial.eval point) =
      List.ofFn (fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        coefficients (Differential.ofFamily curve denominator index).index *
          (-(curve.infinityBasePower : Canonical) *
            point ^ (Differential.ofFamily curve denominator index).infinityOrder)) :=
    OfFn.Basic.map_ofFn.trans (OfFn.Basic.ofFn_congr fun index => by
      change ((Dense.Power.power Monomial.Coordinate.coordinatePolynomial
        (curve.infinityRootPower * (denominator.val + 1) -
          (curve.infinityBasePower * (index.val + 1) + 1))).scale
            (-(curve.infinityBasePower : Canonical) * rows.coefficient denominator index)).eval point = _
      rw [Dense.Basic.DensePolynomial.eval_scale, Dense.Power.eval_power,
        Monomial.Coordinate.coordinatePolynomial_eval, rows.coefficient_eq]
      have order : curve.infinityRootPower * (denominator.val + 1) -
          (curve.infinityBasePower * (index.val + 1) + 1) =
            (Differential.ofFamily curve denominator index).infinityOrder := by
        unfold Differential.infinityOrder
        rw [Differential.ofFamily_denominatorPower, Differential.ofFamily_exponent]
      rw [order]
      ring1)
  exact (Dense.Basic.DensePolynomial.eval_foldl_add _ 0 point).trans (by
    rw [Dense.Basic.DensePolynomial.eval_zero, terms]
    rfl)

/-- The original weighted polynomials retained once in unchanged proper-denominator order. -/
@[expose] def InfinityRows (rows : curve.RowPolynomials coefficients) : Type :=
  {values : Data.Vector CoefficientPolynomial (sheets - 1) //
    ∀ denominator, values denominator = rows.infinityRow denominator}

/-- Materialize each weighted row once from the actual saved affine coefficient table. -/
def prepareInfinityRows (rows : curve.RowPolynomials coefficients) : rows.InfinityRows :=
  let basePower := curve.infinityBasePower
  let rootPower := curve.infinityRootPower
  ⟨vectorOfFn (fun denominator => infinityRowAt rows basePower rootPower denominator),
    fun denominator => vectorOfFn_apply _ denominator⟩

/-- A retained weighted row reads the same original complete coefficient and infinity-power sum. -/
theorem InfinityRows.eval {rows : curve.RowPolynomials coefficients} (weighted : rows.InfinityRows)
    (denominator : Fin (sheets - 1)) (point : Canonical) :
    (weighted.val denominator).eval point =
      sumFin (fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        coefficients (Differential.ofFamily curve denominator index).index *
          (-(curve.infinityBasePower : Canonical) *
            point ^ (Differential.ofFamily curve denominator index).infinityOrder)) :=
  (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point)
    (weighted.property denominator)).trans (rows.infinityRow_eval denominator point)

/-- Every normalized original coefficient vector pays the same weighted row envelope.

The lookup is the original saved coefficient and its original power;
the proof compares the literal polynomial produced by the retained row.
-/
theorem InfinityRows.envelope_fits {rows : curve.RowPolynomials coefficients}
    (weighted : rows.InfinityRows) (bounded : ∀ index, normSq (coefficients index) ≤ 2)
    (denominator : Fin (sheets - 1)) :
    (curve.infinityRowEnvelope denominator).Fits (weighted.val denominator) := by
  let scalar := -(curve.infinityBasePower : Canonical)
  let term (index : Fin (curve.differentialCount (denominator.val + 1))) :=
    Dense.Power.power Monomial.Coordinate.coordinatePolynomial
      (curve.infinityRootPower * (denominator.val + 1) -
        (curve.infinityBasePower * (index.val + 1) + 1))
  let entry (index : Fin (curve.differentialCount (denominator.val + 1))) :=
    let base := Envelope.ofPolynomial (term index)
    ((term index).scale (scalar * rows.coefficient denominator index),
      (⟨base.count, (normSq scalar * 2) * base.quadrance⟩ : Envelope))
  have fits (index : Fin (curve.differentialCount (denominator.val + 1))) :
      (entry index).2.Fits (entry index).1 := by
    have coefficientBound := (congrArg normSq (rows.coefficient_eq denominator index)).trans_le
      (bounded (Differential.ofFamily curve denominator index).index)
    have bound := (normSq_mul scalar (rows.coefficient denominator index)).trans_le
      (mul_le_mul_of_nonneg_left_direct coefficientBound (normSq_nonneg scalar))
    exact (Envelope.ofPolynomial_fits (term index)).scale_le _ bound
  have empty : (⟨0, 0⟩ : Envelope).Fits (0 : CoefficientPolynomial) :=
    ⟨Nat.le_refl _, (by decide : (0 : Rational) ≤ 0), True.intro⟩
  have paid := Envelope.fits_foldl_add (List.ofFn entry) (fun pair member => by
    obtain ⟨index, read⟩ := OfFn.Basic.mem_ofFn.mp member
    cases read
    exact fits index) empty
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at paid
  rw [weighted.property denominator]
  exact paid

end Curve.RowPolynomials

end Purelib.Curves.Superelliptic
