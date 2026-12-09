module

public import Purelib.Polynomial.Laurent.Matrix.Recurrence
public import Purelib.Polynomial.Laurent.Circle
import Purelib.Polynomial.Laurent.Circle.Transport
public import Purelib.Polynomial.Laurent.Toeplitz
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Polynomial.Winding.Circle.Operations
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Polynomial.Winding.Circle.Product

/-!
# Matrix Laurent–Toeplitz index theorem, direct-sum, product, unimodular, and Wiener–Hopf laws

Establishes the constructive matrix Toeplitz index theorem
`index(T_F) = -winding(det F)` against the independently computed unit-circle
winding of `F.detSymbol`, connects it directly to the coupled `BlockRecurrence`
normal form (`dim ker T_F - dim coker T_F = -winding(det F)`), and proves
direct-sum additivity, product additivity, adjoint negation, unimodular
invariance, and partial-index formulas for certified matrix Wiener–Hopf
factorizations.
-/

public section

namespace Purelib.Polynomial.Laurent.Matrix

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Data.Int.Arithmetic (eq_of_mul_eq_mul_left)
open Purelib.Polynomial.Winding.Circle.Comparison (raw_eq_of_eval_eq)

/-! ## Normalization and determinant circle comparison from `Certificate F.detPoly` -/

/-- Exact unit-circle quadrance preservation `normSq (z^k * w) = normSq w`. -/
private theorem normSq_pow_mul_unit {z : Canonical} (hUnit : z.normSq = 1) (k : Nat) (w : Canonical) :
    normSq (z ^ k * w) = normSq w := by
  have h1 : normSq (z ^ k) = 1 := by
    rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
  rw [Gaussian.Norm.Basic.normSq_mul, h1, one_mul]

/-- Exact nonzero guard on the unit circle. -/
private theorem unit_ne_zero {z : Canonical} (hUnit : z.normSq = 1) : z ≠ 0 := by
  intro h0
  rw [h0, Gaussian.Basic.Canonical.normSq_zero] at hUnit
  exact (by decide : (0 : Rational) ≠ 1) hUnit

/-- Any `F : MatrixLaurent n` with whole-circle determinant clearance `Certificate F.detPoly`
yields a nonzero `Normalized F.detSymbol` automatically. -/
def detNormalizedOfCert {n : Nat} (F : MatrixLaurent n) (hDet : Certificate F.detPoly) :
    Normalized F.detSymbol :=
  match hPrep : F.detSymbol.prepare with
  | .normalized res => res
  | .zero obs =>
      False.elim (by
        have hUnit : (1 : Canonical).normSq = 1 := Gaussian.Basic.Canonical.normSq_one
        have hOneNe : (1 : Canonical) ≠ 0 := unit_ne_zero hUnit
        have hShifted0 : obs.shifted.eval 1 = 0 := DensePolynomial.eval_eq_zero_of_isZero obs.zero 1
        have hSym0 : F.detSymbol.eval 1 = 0 := by
          have hPoly := F.detSymbol.eval_polynomialize obs.rawShift
            (by rw [obs.rawShift_spec]) 1 (F.detSymbol.definedAt_of_nonzero hOneNe)
          rw [obs.shifted_spec, DensePolynomial.eval_normalize] at hShifted0
          rw [hPoly, one_pow, one_mul] at hShifted0
          exact hShifted0
        have hDet0 : F.detPoly.eval 1 = 0 := by
          rw [F.eval_detPoly 1 hOneNe, ← F.eval_detSymbol 1 hOneNe, hSym0, mul_zero]
        exact hDet.eval_ne hUnit hDet0)

/-- Transport a whole-circle `Certificate F.detPoly` to `Certificate (detNormalized.polynomial)`. -/
def detNormalizedCert {n : Nat} {F : MatrixLaurent n} (hDet : Certificate F.detPoly)
    (detNorm : Normalized F.detSymbol) : Certificate detNorm.polynomial where
  bound := hDet.bound
  positive := hDet.positive
  lower := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    have hNorm : normSq (detNorm.polynomial.eval z) = normSq (F.detPoly.eval z) := by
      rw [detNorm.polynomial_eval z (F.detSymbol.definedAt_of_nonzero hz),
        F.eval_detPoly z hz, ← F.eval_detSymbol z hz,
        normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit]
    rw [hNorm]
    exact hDet.lower z hUnit

/-- Exact relation between the independent winding of `F.detSymbol` and the raw circle winding
of `F.detPoly`: `4 * detCircle.reading.winding = raw (prepare F.detPoly) - 4 * (n * F.poleBound)`. -/
theorem detCircle_winding_eq_detPoly_raw {n : Nat} {F : MatrixLaurent n}
    (hDet : Certificate F.detPoly) (detNorm : Normalized F.detSymbol)
    (detPaths : Boundary.Substitutions detNorm.polynomial)
    (detClearance : Boundary.Clearance detPaths)
    (detCircle : Laurent.Circle.Comparison detNorm detPaths detClearance) :
    4 * detCircle.reading.winding =
      Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) - 4 * ((n * F.poleBound : Nat) : Int) := by
  let lhsShift := DensePolynomial.shift (n * F.poleBound) detNorm.polynomial
  let rhsShift := DensePolynomial.shift detNorm.poleOrder F.detPoly
  have hShiftEq : ∀ z : Canonical, z.normSq = 1 → rhsShift.eval z = lhsShift.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    unfold lhsShift rhsShift
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift,
      detNorm.polynomial_eval z (F.detSymbol.definedAt_of_nonzero hz),
      F.eval_detPoly z hz, ← F.eval_detSymbol z hz]
    ring1
  let normCert := detNormalizedCert hDet detNorm
  let lhsPaths := Boundary.Substitutions.prepare lhsShift
  let rhsPaths := Boundary.Substitutions.prepare rhsShift
  let detPolyPaths := Boundary.Substitutions.prepare F.detPoly
  have hEq := raw_eq_of_eval_eq (normCert.shift (n * F.poleBound))
    lhsPaths rhsPaths hShiftEq
  have hL := Winding.Circle.raw_shift normCert detPaths (n * F.poleBound) lhsPaths
  have hR := Winding.Circle.raw_shift hDet detPolyPaths detNorm.poleOrder rhsPaths
  have hRawNorm : Winding.Circle.raw detPaths = 4 * (detCircle.polynomial.inventory.insideCount : Int) :=
    detCircle.polynomial.raw_eq
  have hWinding : detCircle.reading.winding =
      (detCircle.polynomial.inventory.insideCount : Int) - (detNorm.poleOrder : Int) :=
    detCircle.winding_eq
  have hComb : Winding.Circle.raw detPaths + 4 * ((n * F.poleBound : Nat) : Int) =
      Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) + 4 * (detNorm.poleOrder : Int) := by
    rw [← hL, ← hEq, hR]
  rw [hRawNorm] at hComb
  rw [hWinding]
  omega0

/-- Any two whole-circle boundary-clear matrix Laurent symbols whose determinants agree on `S¹`
have identical `detSymbol` winding. -/
theorem detCircle_winding_eq_of_det_eval_eq {m n : Nat} {F : MatrixLaurent m} {G : MatrixLaurent n}
    (hF : Certificate F.detPoly) (hG : Certificate G.detPoly)
    (normF : Normalized F.detSymbol) (normG : Normalized G.detSymbol)
    (pathsF : Boundary.Substitutions normF.polynomial) (pathsG : Boundary.Substitutions normG.polynomial)
    (clearF : Boundary.Clearance pathsF) (clearG : Boundary.Clearance pathsG)
    (circleF : Laurent.Circle.Comparison normF pathsF clearF)
    (circleG : Laurent.Circle.Comparison normG pathsG clearG)
    (hDetEq : ∀ z : Canonical, z.normSq = 1 → G.detSymbol.eval z = F.detSymbol.eval z) :
    circleG.reading.winding = circleF.reading.winding := by
  let lhs := DensePolynomial.shift (m * F.poleBound) G.detPoly
  let rhs := DensePolynomial.shift (n * G.poleBound) F.detPoly
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhs.eval z = lhs.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    unfold lhs rhs
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift,
      F.eval_detPoly z hz, G.eval_detPoly z hz,
      ← F.eval_detSymbol z hz, ← G.eval_detSymbol z hz, hDetEq z hUnit]
    ring1
  let lhsPaths := Boundary.Substitutions.prepare lhs
  let rhsPaths := Boundary.Substitutions.prepare rhs
  let fPaths := Boundary.Substitutions.prepare F.detPoly
  let gPaths := Boundary.Substitutions.prepare G.detPoly
  have hEq := raw_eq_of_eval_eq (hG.shift (m * F.poleBound))
    lhsPaths rhsPaths hEvalEq
  have hL := Winding.Circle.raw_shift hG gPaths (m * F.poleBound) lhsPaths
  have hR := Winding.Circle.raw_shift hF fPaths (n * G.poleBound) rhsPaths
  have hWF := detCircle_winding_eq_detPoly_raw hF normF pathsF clearF circleF
  have hWG := detCircle_winding_eq_detPoly_raw hG normG pathsG clearG circleG
  have hComb : Winding.Circle.raw (Boundary.Substitutions.prepare G.detPoly) + 4 * ((m * F.poleBound : Nat) : Int) =
      Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) + 4 * ((n * G.poleBound : Nat) : Int) := by
    rw [← hL, ← hEq, hR]
  exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by omega0)

/-! ## General `MatrixComparison` and constructive matrix Toeplitz index theorem -/

set_option genInjectivity false in
/-- Complete constructive matrix Laurent–Toeplitz comparison for any boundary-clear `F : MatrixLaurent n`.

Retains the whole-circle determinant clearance `Certificate F.detPoly`, the independent
scalar `Laurent.Circle.Comparison` of `F.detSymbol`, the unimodular polynomial
diagonalization `U(z) P(z) V(z) = diag(d_i(z))`, and independent multiplicity-aware
circle comparisons for every diagonal factor `d_i(z)`. Works for arbitrary polynomials
(including irrational/complex roots and repeated roots). -/
structure MatrixComparison {n : Nat} (F : MatrixLaurent n) : Type 1 where
  /-- Whole-circle determinant clearance certificate for `F.detPoly`. -/
  detPolyCert : Certificate F.detPoly
  /-- Normalized scalar determinant symbol `F.detSymbol`. -/
  detNormalized : Normalized F.detSymbol
  /-- Cached boundary substitutions for `detNormalized.polynomial`. -/
  detPaths : Boundary.Substitutions detNormalized.polynomial
  /-- Cached boundary clearance for `detNormalized.polynomial`. -/
  detClearance : Boundary.Clearance detPaths
  /-- Independent scalar circle winding comparison for `F.detSymbol`. -/
  detCircle : Laurent.Circle.Comparison detNormalized detPaths detClearance
  /-- Constructive unimodular polynomial diagonalization `U P V = diag(d_i)` of `F.polyMatrix`. -/
  diag : PolyDiag F.polyMatrix
  /-- Independent multiplicity-aware circle comparisons for each diagonal polynomial `d_i`. -/
  diagComparisons : ∀ i : Fin n,
    RootIsolation.Multiplicity.Circle.Comparison
      (Boundary.Substitutions.prepare (diag.diag i))
      ((diag.diagCertificate detPolyCert i).onBoundary (Boundary.Substitutions.prepare (diag.diag i)))

constructive_injectivity MatrixComparison

namespace MatrixComparison

/-- Construct a complete `MatrixComparison F` automatically from `Certificate F.detPoly`. -/
def prepare {n : Nat} (F : MatrixLaurent n) (hDet : Certificate F.detPoly) : MatrixComparison F :=
  let detNormalized := detNormalizedOfCert F hDet
  let detPaths := Boundary.Substitutions.prepare detNormalized.polynomial
  let detClearance := (detNormalizedCert hDet detNormalized).onBoundary detPaths
  let detCircle := Laurent.Circle.Comparison.prepare detNormalized detPaths detClearance
  let diag := PolyDiag.compute F.polyMatrix
  let diagComparisons := fun i : Fin n =>
    RootIsolation.Multiplicity.Circle.Comparison.prepare
      (Boundary.Substitutions.prepare (diag.diag i))
      ((diag.diagCertificate hDet i).onBoundary (Boundary.Substitutions.prepare (diag.diag i)))
      (diag.diag_norm i)
  { detPolyCert := hDet, detNormalized, detPaths, detClearance, detCircle, diag, diagComparisons }

/-- Construct a `MatrixComparison F` from a retained coupled `BlockRecurrence F`, reusing its
diagonalization and determinant certificate directly. -/
def ofBlockRecurrence {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) : MatrixComparison F :=
  let hDet := rec.detPolyCertificate
  let detNormalized := detNormalizedOfCert F hDet
  let detPaths := Boundary.Substitutions.prepare detNormalized.polynomial
  let detClearance := (detNormalizedCert hDet detNormalized).onBoundary detPaths
  let detCircle := Laurent.Circle.Comparison.prepare detNormalized detPaths detClearance
  let diagComparisons := fun i : Fin n =>
    RootIsolation.Multiplicity.Circle.Comparison.prepare
      (Boundary.Substitutions.prepare (rec.diag.diag i))
      ((rec.diag.diagCertificate hDet i).onBoundary (Boundary.Substitutions.prepare (rec.diag.diag i)))
      (rec.diag.diag_norm i)
  { detPolyCert := hDet, detNormalized, detPaths, detClearance, detCircle
    diag := rec.diag, diagComparisons }

/-- Construct a `MatrixComparison F` from a whole-circle lower bound on `normSq (det(F(z)))`. -/
def ofDetBound {n : Nat} (F : MatrixLaurent n) (bound : Rational) (hPos : 0 < bound)
    (hLower : ∀ z : Canonical, z.normSq = 1 → bound ≤ normSq (F.detSymbol.eval z)) :
    MatrixComparison F :=
  let hDet : Certificate F.detPoly :=
    { bound := bound
      positive := hPos
      lower := fun z hUnit => by
        have hz : z ≠ 0 := unit_ne_zero hUnit
        rw [F.eval_detPoly z hz, ← F.eval_detSymbol z hz, normSq_pow_mul_unit hUnit]
        exact hLower z hUnit }
  prepare F hDet

/-- Independently computed unit-circle winding number of `det(F(z))`. -/
@[expose] def detWinding {n : Nat} {F : MatrixLaurent n} (comp : MatrixComparison F) : Int :=
  comp.detCircle.reading.winding

/-- Total inside root multiplicity summed across all diagonalized factors `d_i`. -/
@[expose] def totalInsideCount {n : Nat} {F : MatrixLaurent n} (comp : MatrixComparison F) : Nat :=
  sumFinNat fun i => (comp.diagComparisons i).inventory.insideCount

/-- Matrix Toeplitz boundary index `n * poleBound - ∑_i insideCount(d_i)`. -/
@[expose] def index {n : Nat} {F : MatrixLaurent n} (comp : MatrixComparison F) : Int :=
  ((n * F.poleBound : Nat) : Int) - (comp.totalInsideCount : Int)

/-- **Constructive matrix Toeplitz index theorem:**
`comp.index = -comp.detWinding` against the independently computed unit-circle winding of `det F`. -/
theorem index_eq_neg_winding_det {n : Nat} {F : MatrixLaurent n} (comp : MatrixComparison F) :
    comp.index = -comp.detWinding := by
  have hDetW := detCircle_winding_eq_detPoly_raw comp.detPolyCert comp.detNormalized
    comp.detPaths comp.detClearance comp.detCircle
  have hDiagRaw := comp.diag.detPoly_raw_eq_sum_diag comp.detPolyCert
  have hSumDiag : sumFinInt (fun i : Fin n => Winding.Circle.raw (Boundary.Substitutions.prepare (comp.diag.diag i))) =
      4 * (comp.totalInsideCount : Int) := by
    unfold totalInsideCount
    rw [intCast_sumFinNat, sumFinInt_mul_left]
    apply sumFinInt_congr; intro i
    exact (comp.diagComparisons i).raw_eq
  rw [hDiagRaw, hSumDiag] at hDetW
  unfold index detWinding
  exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by omega0)

/-- The coupled `BlockRecurrence` index `dim ker T_F - dim coker T_F` equals `MatrixComparison.index`. -/
theorem blockRecurrence_index_eq {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) :
    rec.index = (ofBlockRecurrence rec).index := by
  have hRecRaw := rec.detPoly_raw_eq
  let comp := ofBlockRecurrence rec
  have hDiagRaw := comp.diag.detPoly_raw_eq_sum_diag comp.detPolyCert
  have hSumDiag : sumFinInt (fun i : Fin n => Winding.Circle.raw (Boundary.Substitutions.prepare (comp.diag.diag i))) =
      4 * (comp.totalInsideCount : Int) := by
    unfold totalInsideCount
    rw [intCast_sumFinNat, sumFinInt_mul_left]
    apply sumFinInt_congr; intro i
    exact (comp.diagComparisons i).raw_eq
  have hSame : (4 : Int) * (rec.totalInside : Int) = 4 * (comp.totalInsideCount : Int) := by
    rw [← hRecRaw, hDiagRaw, hSumDiag]
  have hEq : (rec.totalInside : Int) = (comp.totalInsideCount : Int) :=
    eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hSame
  change rec.index = comp.index
  rw [rec.index_eq]; unfold index; rw [hEq, Purelib.Algebra.NatCast.mul]

/-- **Coupled matrix Toeplitz index theorem:**
for any coupled `BlockRecurrence F`, the actual normal-form dimensions satisfy
`dim ker T_F - dim coker T_F = -winding(det F)`. -/
theorem blockRecurrence_index_eq_neg_winding_det {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) :
    (rec.kernelDim : Int) - (rec.cokerDim : Int) = -(ofBlockRecurrence rec).detWinding := by
  change rec.index = -(ofBlockRecurrence rec).detWinding
  exact (blockRecurrence_index_eq rec).trans (ofBlockRecurrence rec).index_eq_neg_winding_det

/-- Determinant-winding invariance under pointwise equality of `det` on `S¹`. -/
theorem index_eq_of_det_eval_eq {m n : Nat} {F : MatrixLaurent m} {G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G)
    (hDetEq : ∀ z : Canonical, z.normSq = 1 → G.detSymbol.eval z = F.detSymbol.eval z) :
    compG.index = compF.index := by
  rw [compG.index_eq_neg_winding_det, compF.index_eq_neg_winding_det]
  exact congrArg Neg.neg (detCircle_winding_eq_of_det_eval_eq
    compF.detPolyCert compG.detPolyCert compF.detNormalized compG.detNormalized
    compF.detPaths compG.detPaths compF.detClearance compG.detClearance
    compF.detCircle compG.detCircle hDetEq)

/-- Whole-circle `detPoly` certificate for `F.mul G` from `MatrixComparison F` and `MatrixComparison G`. -/
def mulDetPolyCert {n : Nat} {F G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G) :
    Certificate (F.mul G).detPoly where
  bound := compF.detPolyCert.bound * compG.detPolyCert.bound
  positive := mul_pos_direct compF.detPolyCert.positive compG.detPolyCert.positive
  lower := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    have hNorm : normSq ((F.mul G).detPoly.eval z) =
        normSq (F.detPoly.eval z) * normSq (G.detPoly.eval z) := by
      rw [(F.mul G).eval_detPoly z hz, ← (F.mul G).eval_detSymbol z hz,
        MatrixLaurent.eval_detSymbol_mul F G z hz,
        F.eval_detPoly z hz, G.eval_detPoly z hz,
        ← F.eval_detSymbol z hz, ← G.eval_detSymbol z hz,
        normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit,
        Gaussian.Norm.Basic.normSq_mul]
    rw [hNorm]
    exact mul_le_mul_direct (compF.detPolyCert.lower z hUnit) (compG.detPolyCert.lower z hUnit)
      compG.detPolyCert.positive.le (Gaussian.Norm.Basic.normSq_nonneg _)

/-- Construct the product `MatrixComparison (F.mul G)` from `compF` and `compG`. -/
def mul {n : Nat} {F G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G) :
    MatrixComparison (F.mul G) :=
  prepare (F.mul G) (mulDetPolyCert compF compG)

/-- **Product additivity of the matrix Toeplitz index:**
`index(F * G) = index(F) + index(G)` for any two boundary-clear `n × n` matrix Laurent symbols. -/
theorem mul_index {n : Nat} {F G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G)
    (compFG : MatrixComparison (F.mul G)) :
    compFG.index = compF.index + compG.index := by
  rw [compFG.index_eq_neg_winding_det, compF.index_eq_neg_winding_det, compG.index_eq_neg_winding_det]
  let lhs := DensePolynomial.shift (n * F.poleBound + n * G.poleBound) (F.mul G).detPoly
  let rhs := DensePolynomial.shift (n * (F.mul G).poleBound) (F.detPoly * G.detPoly)
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhs.eval z = lhs.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    unfold lhs rhs
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_mul,
      (F.mul G).eval_detPoly z hz, F.eval_detPoly z hz, G.eval_detPoly z hz,
      ← (F.mul G).eval_detSymbol z hz, ← F.eval_detSymbol z hz, ← G.eval_detSymbol z hz,
      MatrixLaurent.eval_detSymbol_mul F G z hz, pow_add]
    ring1
  let lhsPaths := Boundary.Substitutions.prepare lhs
  let rhsPaths := Boundary.Substitutions.prepare rhs
  let prodPaths := Boundary.Substitutions.prepare (F.detPoly * G.detPoly)
  let fgPaths := Boundary.Substitutions.prepare (F.mul G).detPoly
  let fPaths := Boundary.Substitutions.prepare F.detPoly
  let gPaths := Boundary.Substitutions.prepare G.detPoly
  have hEq := raw_eq_of_eval_eq
    (compFG.detPolyCert.shift (n * F.poleBound + n * G.poleBound)) lhsPaths rhsPaths hEvalEq
  have hL := Winding.Circle.raw_shift compFG.detPolyCert fgPaths (n * F.poleBound + n * G.poleBound) lhsPaths
  have hR := Winding.Circle.raw_shift (compF.detPolyCert.product compG.detPolyCert)
    prodPaths (n * (F.mul G).poleBound) rhsPaths
  have hMul := Winding.Circle.raw_mul compF.detPolyCert compG.detPolyCert fPaths gPaths prodPaths
  have hWF := detCircle_winding_eq_detPoly_raw compF.detPolyCert compF.detNormalized
    compF.detPaths compF.detClearance compF.detCircle
  have hWG := detCircle_winding_eq_detPoly_raw compG.detPolyCert compG.detNormalized
    compG.detPaths compG.detClearance compG.detCircle
  have hWFG := detCircle_winding_eq_detPoly_raw compFG.detPolyCert compFG.detNormalized
    compFG.detPaths compFG.detClearance compFG.detCircle
  have hComb : Winding.Circle.raw (Boundary.Substitutions.prepare (F.mul G).detPoly) +
        4 * ((n * F.poleBound + n * G.poleBound : Nat) : Int) =
      (Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) +
        Winding.Circle.raw (Boundary.Substitutions.prepare G.detPoly)) +
        4 * ((n * (F.mul G).poleBound : Nat) : Int) := by
    rw [← hL, ← hEq, hR, hMul]
  unfold detWinding
  exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by omega0)

/-- Whole-circle `detPoly` certificate for `F.directSum G` from `compF` and `compG`. -/
def directSumDetPolyCert {m n : Nat} {F : MatrixLaurent m} {G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G) :
    Certificate (F.directSum G).detPoly where
  bound := compF.detPolyCert.bound * compG.detPolyCert.bound
  positive := mul_pos_direct compF.detPolyCert.positive compG.detPolyCert.positive
  lower := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    have hNorm : normSq ((F.directSum G).detPoly.eval z) =
        normSq (F.detPoly.eval z) * normSq (G.detPoly.eval z) := by
      rw [(F.directSum G).eval_detPoly z hz, ← (F.directSum G).eval_detSymbol z hz,
        MatrixLaurent.eval_detSymbol_directSum F G z hz,
        F.eval_detPoly z hz, G.eval_detPoly z hz,
        ← F.eval_detSymbol z hz, ← G.eval_detSymbol z hz,
        normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit,
        Gaussian.Norm.Basic.normSq_mul]
    rw [hNorm]
    exact mul_le_mul_direct (compF.detPolyCert.lower z hUnit) (compG.detPolyCert.lower z hUnit)
      compG.detPolyCert.positive.le (Gaussian.Norm.Basic.normSq_nonneg _)

/-- Construct the block direct-sum `MatrixComparison (F.directSum G)` from `compF` and `compG`. -/
def directSum {m n : Nat} {F : MatrixLaurent m} {G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G) :
    MatrixComparison (F.directSum G) :=
  prepare (F.directSum G) (directSumDetPolyCert compF compG)

/-- **Block direct-sum additivity of the matrix Toeplitz index:**
`index(F ⊕ G) = index(F) + index(G)`. -/
theorem directSum_index {m n : Nat} {F : MatrixLaurent m} {G : MatrixLaurent n}
    (compF : MatrixComparison F) (compG : MatrixComparison G)
    (compFG : MatrixComparison (F.directSum G)) :
    compFG.index = compF.index + compG.index := by
  rw [compFG.index_eq_neg_winding_det, compF.index_eq_neg_winding_det, compG.index_eq_neg_winding_det]
  let lhs := DensePolynomial.shift (m * F.poleBound + n * G.poleBound) (F.directSum G).detPoly
  let rhs := DensePolynomial.shift ((m + n) * (F.directSum G).poleBound) (F.detPoly * G.detPoly)
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhs.eval z = lhs.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    unfold lhs rhs
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_mul,
      (F.directSum G).eval_detPoly z hz, F.eval_detPoly z hz, G.eval_detPoly z hz,
      ← (F.directSum G).eval_detSymbol z hz, ← F.eval_detSymbol z hz, ← G.eval_detSymbol z hz,
      MatrixLaurent.eval_detSymbol_directSum F G z hz, pow_add]
    ring1
  let lhsPaths := Boundary.Substitutions.prepare lhs
  let rhsPaths := Boundary.Substitutions.prepare rhs
  let prodPaths := Boundary.Substitutions.prepare (F.detPoly * G.detPoly)
  let fgPaths := Boundary.Substitutions.prepare (F.directSum G).detPoly
  let fPaths := Boundary.Substitutions.prepare F.detPoly
  let gPaths := Boundary.Substitutions.prepare G.detPoly
  have hEq := raw_eq_of_eval_eq
    (compFG.detPolyCert.shift (m * F.poleBound + n * G.poleBound)) lhsPaths rhsPaths hEvalEq
  have hL := Winding.Circle.raw_shift compFG.detPolyCert fgPaths (m * F.poleBound + n * G.poleBound) lhsPaths
  have hR := Winding.Circle.raw_shift (compF.detPolyCert.product compG.detPolyCert)
    prodPaths ((m + n) * (F.directSum G).poleBound) rhsPaths
  have hMul := Winding.Circle.raw_mul compF.detPolyCert compG.detPolyCert fPaths gPaths prodPaths
  have hWF := detCircle_winding_eq_detPoly_raw compF.detPolyCert compF.detNormalized
    compF.detPaths compF.detClearance compF.detCircle
  have hWG := detCircle_winding_eq_detPoly_raw compG.detPolyCert compG.detNormalized
    compG.detPaths compG.detClearance compG.detCircle
  have hWFG := detCircle_winding_eq_detPoly_raw compFG.detPolyCert compFG.detNormalized
    compFG.detPaths compFG.detClearance compFG.detCircle
  have hComb : Winding.Circle.raw (Boundary.Substitutions.prepare (F.directSum G).detPoly) +
        4 * ((m * F.poleBound + n * G.poleBound : Nat) : Int) =
      (Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) +
        Winding.Circle.raw (Boundary.Substitutions.prepare G.detPoly)) +
        4 * (((m + n) * (F.directSum G).poleBound : Nat) : Int) := by
    rw [← hL, ← hEq, hR, hMul]
  unfold detWinding
  exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by omega0)

/-- Whole-circle `detPoly` certificate for `F.adjointSymbol` from `compF`. -/
def adjointDetPolyCert {n : Nat} {F : MatrixLaurent n} (compF : MatrixComparison F) :
    Certificate F.adjointSymbol.detPoly where
  bound := compF.detPolyCert.bound
  positive := compF.detPolyCert.positive
  lower := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    have hNorm : normSq (F.adjointSymbol.detPoly.eval z) = normSq (F.detPoly.eval z) := by
      rw [F.adjointSymbol.eval_detPoly z hz, ← F.adjointSymbol.eval_detSymbol z hz,
        F.eval_detSymbol_adjoint_unit ((Gaussian.Norm.Basic.normSq_eq_canonical z).trans hUnit),
        F.eval_detPoly z hz, ← F.eval_detSymbol z hz,
        normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit,
        Gaussian.Norm.Basic.normSq_conj]
    rw [hNorm]
    exact compF.detPolyCert.lower z hUnit

/-- Construct the unit-circle adjoint `MatrixComparison F.adjointSymbol` from `compF`. -/
def adjoint {n : Nat} {F : MatrixLaurent n} (compF : MatrixComparison F) :
    MatrixComparison F.adjointSymbol :=
  prepare F.adjointSymbol (adjointDetPolyCert compF)

/-- **Adjoint negation of the matrix Toeplitz index:**
`index(F^*) = -index(F)`. -/
theorem adjoint_index {n : Nat} {F : MatrixLaurent n}
    (compF : MatrixComparison F) (compAdj : MatrixComparison F.adjointSymbol) :
    compAdj.index = -compF.index := by
  rw [compAdj.index_eq_neg_winding_det, compF.index_eq_neg_winding_det]
  have hAdjTr := Laurent.Circle.Transport.Comparison.adjoint compF.detCircle
  have hAdjEval : ∀ z : Canonical, z.normSq = 1 →
      F.adjointSymbol.detSymbol.eval z = hAdjTr.symbol.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    have hUnit' : normSq z = 1 := (Gaussian.Norm.Basic.normSq_eq_canonical z).trans hUnit
    rw [hAdjTr.symbol_eq, F.eval_detSymbol_adjoint_unit hUnit', F.detSymbol.eval_adjoint_unit z hz hUnit]
    rfl
  let lhs := DensePolynomial.shift hAdjTr.normalized.poleOrder F.adjointSymbol.detPoly
  let rhs := DensePolynomial.shift (n * F.adjointSymbol.poleBound) hAdjTr.normalized.polynomial
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhs.eval z = lhs.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    unfold lhs rhs
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift,
      F.adjointSymbol.eval_detPoly z hz, ← F.adjointSymbol.eval_detSymbol z hz,
      hAdjTr.normalized.polynomial_eval z (hAdjTr.symbol.definedAt_of_nonzero hz),
      hAdjEval z hUnit]
    ring1
  let lhsPaths := Boundary.Substitutions.prepare lhs
  let rhsPaths := Boundary.Substitutions.prepare rhs
  let adjPolyPaths := Boundary.Substitutions.prepare F.adjointSymbol.detPoly
  have hEq := raw_eq_of_eval_eq
    (compAdj.detPolyCert.shift hAdjTr.normalized.poleOrder) lhsPaths rhsPaths hEvalEq
  have hL := Winding.Circle.raw_shift compAdj.detPolyCert adjPolyPaths hAdjTr.normalized.poleOrder lhsPaths
  have hR := Winding.Circle.raw_shift hAdjTr.margin hAdjTr.paths (n * F.adjointSymbol.poleBound) rhsPaths
  have hWAdj := detCircle_winding_eq_detPoly_raw compAdj.detPolyCert compAdj.detNormalized
    compAdj.detPaths compAdj.detClearance compAdj.detCircle
  have hTrRaw : Winding.Circle.raw hAdjTr.paths = 4 * (hAdjTr.result.polynomial.inventory.insideCount : Int) :=
    hAdjTr.result.polynomial.raw_eq
  have hTrWind : hAdjTr.result.reading.winding =
      (hAdjTr.result.polynomial.inventory.insideCount : Int) - (hAdjTr.normalized.poleOrder : Int) :=
    hAdjTr.result.winding_eq
  have hTrNeg : hAdjTr.result.reading.winding = -compF.detCircle.reading.winding := by
    have h := hAdjTr.winding_eq
    change hAdjTr.result.reading.winding = (-1 : Int) * compF.detCircle.reading.winding at h
    rw [h]; ring1
  have hComb : Winding.Circle.raw (Boundary.Substitutions.prepare F.adjointSymbol.detPoly) +
        4 * (hAdjTr.normalized.poleOrder : Int) =
      Winding.Circle.raw hAdjTr.paths + 4 * ((n * F.adjointSymbol.poleBound : Nat) : Int) := by
    rw [← hL, ← hEq, hR]
  rw [hTrRaw] at hComb
  unfold detWinding
  exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by omega0)

/-- Any polynomial unimodular `U = ofPolyMatrix P` with polynomial inverse `PInv` on `S¹`
has `detWinding = 0` and `index = 0`. -/
theorem polyUnimodular_index_zero {n : Nat} (P PInv : PolyMatrix n)
    (hR : ∀ z : Canonical, z.normSq = 1 →
      SquareMatrix.Multiplication.mul (Evaluation.evalMatrix z P) (Evaluation.evalMatrix z PInv) =
        SquareMatrix.Multiplication.identity)
    (compU : MatrixComparison (MatrixLaurent.ofPolyMatrix P)) :
    compU.index = 0 := by
  let pP := (Determinant.determinant n P).normalize
  let pPInv := (Determinant.determinant n PInv).normalize
  have hDetInv : ∀ z : Canonical, z.normSq = 1 → pP.eval z * pPInv.eval z = 1 := fun z hUnit => by
    unfold pP pPInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant]
    change scalarDeterminant n (Evaluation.evalMatrix z P) *
        scalarDeterminant n (Evaluation.evalMatrix z PInv) = 1
    rw [← scalarDeterminant_mul, hR z hUnit, scalarDeterminant_identity]
  have hCertP := certificateOfPolyInverse pP pPInv hDetInv
  have hRawP := raw_zero_of_polyInverse pP pPInv (DensePolynomial.normalize_normalize _)
    (DensePolynomial.normalize_normalize _) hDetInv
  let U := MatrixLaurent.ofPolyMatrix P
  let shiftedP := DensePolynomial.shift (n * U.poleBound) pP
  have hEv : ∀ z : Canonical, z.normSq = 1 → U.detPoly.eval z = shiftedP.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    unfold shiftedP pP U
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_normalize, Determinant.eval_determinant,
      MatrixLaurent.eval_detPoly _ z hz, MatrixLaurent.eval_ofPolyMatrix]
    exact mul_comm _ _
  have hEq := raw_eq_of_eval_eq (hCertP.shift (n * U.poleBound))
    (Boundary.Substitutions.prepare shiftedP) (Boundary.Substitutions.prepare U.detPoly) hEv
  have hSh := Winding.Circle.raw_shift hCertP (Boundary.Substitutions.prepare pP) (n * U.poleBound)
    (Boundary.Substitutions.prepare shiftedP)
  have hW := detCircle_winding_eq_detPoly_raw compU.detPolyCert compU.detNormalized
    compU.detPaths compU.detClearance compU.detCircle
  have h4Zero : 4 * compU.detCircle.reading.winding = 0 := by
    rw [hW, hEq, hSh, hRawP]; ring1
  have hZero : compU.detWinding = 0 := by
    unfold detWinding
    exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
      (h4Zero.trans (by ring1))
  rw [compU.index_eq_neg_winding_det, hZero]; rfl

/-- **Unimodular left invariance:**
multiplying `F` on the left by any unimodular `U` with `compU.index = 0` preserves `index`. -/
theorem unimodular_left_index {n : Nat} {U F : MatrixLaurent n}
    (compU : MatrixComparison U) (hZero : compU.index = 0)
    (compF : MatrixComparison F) (compUF : MatrixComparison (U.mul F)) :
    compUF.index = compF.index := by
  rw [mul_index compU compF compUF, hZero, zero_add]

/-- **Unimodular right invariance:**
multiplying `F` on the right by any unimodular `V` with `compV.index = 0` preserves `index`. -/
theorem unimodular_right_index {n : Nat} {F V : MatrixLaurent n}
    (compF : MatrixComparison F) (compV : MatrixComparison V) (hZero : compV.index = 0)
    (compFV : MatrixComparison (F.mul V)) :
    compFV.index = compF.index := by
  rw [mul_index compF compV compFV, hZero, add_zero]

end MatrixComparison

/-! ## Certified matrix Wiener–Hopf factorization and partial indices -/

/-- Diagonal monomial matrix Laurent symbol `diag(z^{κ_0}, ..., z^{κ_{n-1}})`. -/
@[expose] def diagMonomials {n : Nat} (κ : Fin n → Int) : MatrixLaurent n :=
  MatrixLaurent.ofDiag fun i => monomialLaurent 1 (κ i)

/-- Evaluating `diagMonomials κ` yields `scalarDiag (fun i => (monomialLaurent 1 (κ i)).eval z)`. -/
private theorem eval_diagMonomials {n : Nat} (κ : Fin n → Int) (z : Canonical) :
    (diagMonomials κ).eval z = scalarDiag fun i => (monomialLaurent 1 (κ i)).eval z := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold diagMonomials scalarDiag
  rw [MatrixLaurent.eval_ofDiag, SquareMatrix.matrixOfFn_apply]

/-- Whole-circle unit-margin `Certificate` for `(diagMonomials κ).detPoly`. -/
def diagMonomials_detPoly_cert {n : Nat} (κ : Fin n → Int) :
    Certificate (diagMonomials κ).detPoly where
  bound := 1
  positive := by decide
  lower := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    rw [(diagMonomials κ).eval_detPoly z hz, ← (diagMonomials κ).eval_detSymbol z hz,
      normSq_pow_mul_unit hUnit, (diagMonomials κ).eval_detSymbol z hz,
      eval_diagMonomials, scalarDeterminant_scalarDiag]
    have hUnitProd : ∀ {k : Nat} (f : Fin k → Int),
        normSq (prodFin fun i : Fin k => (monomialLaurent 1 (f i)).eval z) = 1 := by
      intro k f
      induction k with
      | zero => exact Gaussian.Norm.Basic.normSq_one
      | succ r ih =>
          change normSq ((monomialLaurent 1 (f 0)).eval z *
            prodFin fun i : Fin r => (monomialLaurent 1 (f i.succ)).eval z) = 1
          rw [Gaussian.Norm.Basic.normSq_mul, ih (fun i => f i.succ), mul_one]
          rw [eval_monomialLaurent, one_mul]
          cases hExp : Data.Int.Exponent.ofInt (f 0) with
          | nonnegative m =>
              change normSq (z ^ m) = 1
              rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
          | negative m =>
              change normSq ((z ^ (m + 1))⁻¹) = 1
              have hPow1 : normSq (z ^ (m + 1)) = 1 := by
                rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
              have hPowNe : z ^ (m + 1) ≠ 0 := by
                intro h0; rw [h0, Gaussian.Norm.Basic.normSq_zero] at hPow1
                exact (by decide : (0 : Rational) ≠ 1) hPow1
              have hMul : normSq ((z ^ (m + 1))⁻¹) * normSq (z ^ (m + 1)) = 1 := by
                rw [← Gaussian.Norm.Basic.normSq_mul,
                  Gaussian.Basic.Canonical.inv_mul_cancel _ hPowNe, Gaussian.Norm.Basic.normSq_one]
              rw [hPow1, mul_one] at hMul; exact hMul
    rw [hUnitProd κ]

/-- 1D monomial `diag(z^k)` has matrix Toeplitz index `-k`. -/
private theorem diagMonomial1_index (k : Int) (comp : MatrixComparison (diagMonomials fun _ : Fin 1 => k)) :
    comp.index = -k := by
  let F0 : MatrixLaurent 1 := diagMonomials fun _ : Fin 1 => k
  change comp.index = -k
  rw [comp.index_eq_neg_winding_det]
  have hW := detCircle_winding_eq_detPoly_raw comp.detPolyCert comp.detNormalized
    comp.detPaths comp.detClearance comp.detCircle
  have hSign : 4 * comp.detCircle.reading.winding = 4 * k → -comp.detWinding = -k := by
    intro hk
    unfold MatrixComparison.detWinding
    exact congrArg Neg.neg (eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hk)
  apply hSign
  have hDetVal : ∀ z : Canonical, z ≠ 0 → F0.detPoly.eval z =
      z ^ (1 * F0.poleBound) * (monomialLaurent 1 k).eval z := by
    intro z hz
    rw [F0.eval_detPoly z hz]
    have hF0 : F0.eval z = scalarDiag fun _ : Fin 1 => (monomialLaurent 1 k).eval z :=
      eval_diagMonomials (fun _ : Fin 1 => k) z
    rw [hF0, scalarDeterminant_scalarDiag]
    change z ^ (1 * F0.poleBound) * ((monomialLaurent 1 k).eval z * 1) = _
    rw [mul_one]
  set p := 1 * F0.poleBound
  cases k with
  | ofNat a =>
      have hEv : ∀ z : Canonical, z.normSq = 1 →
          (DensePolynomial.shift (p + a) (DensePolynomial.constant (1 : Canonical))).eval z =
            F0.detPoly.eval z := by
        intro z hUnit
        have hz : z ≠ 0 := unit_ne_zero hUnit
        rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul,
          hDetVal z hz, eval_monomialLaurent, one_mul, pow_add]
        rfl
      have hEq := raw_eq_of_eval_eq comp.detPolyCert
        (Boundary.Substitutions.prepare F0.detPoly)
        (Boundary.Substitutions.prepare (DensePolynomial.shift (p + a) (DensePolynomial.constant 1)))
        hEv
      have hSh := Winding.Circle.raw_shift (Certificate.constant 1 (by decide))
        (Boundary.Substitutions.prepare (DensePolynomial.constant 1)) (p + a)
        (Boundary.Substitutions.prepare (DensePolynomial.shift (p + a) (DensePolynomial.constant 1)))
      rw [Winding.Circle.raw_constant 1, zero_add] at hSh
      have hOfNat : Int.ofNat a = (a : Int) := rfl
      rw [hW, ← hEq, hSh, hOfNat]; omega0
  | negSucc a =>
      have hEv : ∀ z : Canonical, z.normSq = 1 →
          (DensePolynomial.shift p (DensePolynomial.constant (1 : Canonical))).eval z =
            (DensePolynomial.shift (a + 1) F0.detPoly).eval z := by
        intro z hUnit
        have hz : z ≠ 0 := unit_ne_zero hUnit
        rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul,
          hDetVal z hz, eval_monomialLaurent, one_mul]
        change z ^ p = (z ^ p * (z ^ (a + 1))⁻¹) * z ^ (a + 1)
        have hPowNe : z ^ (a + 1) ≠ 0 := by
          have hP : normSq (z ^ (a + 1)) = 1 := by
            rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
          intro h0; rw [h0, Gaussian.Norm.Basic.normSq_zero] at hP
          exact (by decide : (0 : Rational) ≠ 1) hP
        calc
          z ^ p = z ^ p * 1 := (mul_one _).symm
          _ = z ^ p * ((z ^ (a + 1))⁻¹ * z ^ (a + 1)) := by
            rw [Gaussian.Basic.Canonical.inv_mul_cancel _ hPowNe]
          _ = (z ^ p * (z ^ (a + 1))⁻¹) * z ^ (a + 1) := by ring1
      have hEq := raw_eq_of_eval_eq (comp.detPolyCert.shift (a + 1))
        (Boundary.Substitutions.prepare (DensePolynomial.shift (a + 1) F0.detPoly))
        (Boundary.Substitutions.prepare (DensePolynomial.shift p (DensePolynomial.constant 1)))
        hEv
      have hShL := Winding.Circle.raw_shift comp.detPolyCert
        (Boundary.Substitutions.prepare F0.detPoly) (a + 1)
        (Boundary.Substitutions.prepare (DensePolynomial.shift (a + 1) F0.detPoly))
      have hShR := Winding.Circle.raw_shift (Certificate.constant 1 (by decide))
        (Boundary.Substitutions.prepare (DensePolynomial.constant 1)) p
        (Boundary.Substitutions.prepare (DensePolynomial.shift p (DensePolynomial.constant 1)))
      rw [Winding.Circle.raw_constant 1, zero_add] at hShR
      have hRaw : Winding.Circle.raw (Boundary.Substitutions.prepare F0.detPoly) + 4 * ((a + 1 : Nat) : Int) =
          4 * (p : Int) := by
        rw [← hShL, ← hEq, hShR]
      change 4 * comp.detCircle.reading.winding = 4 * -((a + 1 : Nat) : Int)
      rw [hW]
      change Winding.Circle.raw (Boundary.Substitutions.prepare F0.detPoly) - 4 * (p : Int) =
        4 * -((a + 1 : Nat) : Int)
      omega0

/-- Raw circle winding of `diagMonomials κ` gives `index = -∑_i κ_i`. -/
theorem diagMonomials_index {n : Nat} (κ : Fin n → Int)
    (comp : MatrixComparison (diagMonomials κ)) :
    comp.index = -sumFinInt κ := by
  induction n with
  | zero =>
      have hDet1 : ∀ z : Canonical, z.normSq = 1 →
          (diagMonomials κ).detSymbol.eval z = (MatrixLaurent.identity 0).detSymbol.eval z := by
        intro z hUnit
        have hz : z ≠ 0 := unit_ne_zero hUnit
        rw [(diagMonomials κ).eval_detSymbol z hz, (MatrixLaurent.identity 0).eval_detSymbol z hz]
        rfl
      have hIdCert : Certificate (MatrixLaurent.identity 0).detPoly :=
        { bound := 1, positive := by decide, lower := fun z hUnit => by
            have hz : z ≠ 0 := unit_ne_zero hUnit
            rw [(MatrixLaurent.identity 0).eval_detPoly z hz, ← (MatrixLaurent.identity 0).eval_detSymbol z hz,
              normSq_pow_mul_unit hUnit, (MatrixLaurent.identity 0).eval_detSymbol z hz,
              MatrixLaurent.eval_identity, scalarDeterminant_identity, Gaussian.Norm.Basic.normSq_one] }
      have hIdComp := MatrixComparison.prepare (MatrixLaurent.identity 0) hIdCert
      have hEq := MatrixComparison.index_eq_of_det_eval_eq hIdComp comp hDet1
      rw [hEq]
      unfold MatrixComparison.index MatrixComparison.totalInsideCount
      rfl
  | succ m ih =>
      let F0 : MatrixLaurent 1 := diagMonomials (fun _ : Fin 1 => κ 0)
      let Ftail : MatrixLaurent m := diagMonomials (fun i : Fin m => κ i.succ)
      let comp0 := MatrixComparison.prepare F0 (diagMonomials_detPoly_cert _)
      let compTail := MatrixComparison.prepare Ftail (diagMonomials_detPoly_cert _)
      let compSum := comp0.directSum compTail
      have hDetEq : ∀ z : Canonical, z.normSq = 1 →
          (diagMonomials κ).detSymbol.eval z = (F0.directSum Ftail).detSymbol.eval z := by
        intro z hUnit
        have hz : z ≠ 0 := unit_ne_zero hUnit
        rw [(diagMonomials κ).eval_detSymbol z hz,
          MatrixLaurent.eval_detSymbol_directSum F0 Ftail z hz,
          F0.eval_detSymbol z hz, Ftail.eval_detSymbol z hz]
        unfold F0 Ftail
        rw [eval_diagMonomials, eval_diagMonomials, eval_diagMonomials,
          scalarDeterminant_scalarDiag, scalarDeterminant_scalarDiag, scalarDeterminant_scalarDiag]
        change (monomialLaurent 1 (κ 0)).eval z * _ = ((monomialLaurent 1 (κ 0)).eval z * 1) * _
        ring1
      have hSame := MatrixComparison.index_eq_of_det_eval_eq compSum comp hDetEq
      have hAdd := MatrixComparison.directSum_index comp0 compTail compSum
      have hTail := ih (fun i => κ i.succ) compTail
      have hOne : comp0.index = -κ 0 := diagMonomial1_index (κ 0) comp0
      rw [hSame, hAdd, hOne, hTail]
      change -κ 0 + -sumFinInt (fun i => κ i.succ) = -(κ 0 + sumFinInt fun i => κ i.succ)
      ring1

set_option genInjectivity false in
/-- Certified matrix Wiener–Hopf factorization `F(z) = F_-(z) diag(z^{κ_0}, …, z^{κ_{n-1}}) F_+(z)`
with unimodular zero-winding outer factors `F_-, F_+` and integer partial indices `κ_i`. -/
structure MatrixWienerHopf {n : Nat} (F : MatrixLaurent n) : Type 1 where
  /-- Outer minus factor `F_-(z)`. -/
  minus : MatrixLaurent n
  /-- Outer plus factor `F_+(z)`. -/
  plus : MatrixLaurent n
  /-- Integer partial indices `κ_0, …, κ_{n-1}`. -/
  partialIndices : Fin n → Int
  /-- Matrix comparison certifying `minus` is boundary-clear with index `0`. -/
  minusComp : MatrixComparison minus
  /-- `minus` has zero determinant winding / index. -/
  minus_index_zero : minusComp.index = 0
  /-- Matrix comparison certifying `plus` is boundary-clear with index `0`. -/
  plusComp : MatrixComparison plus
  /-- `plus` has zero determinant winding / index. -/
  plus_index_zero : plusComp.index = 0
  /-- Exact unit-circle factorization `F(z) = F_-(z) diag(z^{κ_i}) F_+(z)`. -/
  factor_eq : ∀ z : Canonical, z.normSq = 1 →
    F.eval z = ((minus.mul (diagMonomials partialIndices)).mul plus).eval z

constructive_injectivity MatrixWienerHopf

namespace MatrixWienerHopf

/-- Kernel dimension from partial indices: `∑_i max(-κ_i, 0)`. -/
@[expose] def kernelDim {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F) : Nat :=
  sumFinNat fun i => Int.toNat (-wh.partialIndices i)

/-- Cokernel dimension from partial indices: `∑_i max(κ_i, 0)`. -/
@[expose] def cokerDim {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F) : Nat :=
  sumFinNat fun i => Int.toNat (wh.partialIndices i)

/-- Partial-index Fredholm defect equals `-∑_i κ_i`. -/
theorem index_eq_neg_sum_partialIndices {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F) :
    (wh.kernelDim : Int) - (wh.cokerDim : Int) = -sumFinInt wh.partialIndices := by
  unfold kernelDim cokerDim
  rw [intCast_sumFinNat, intCast_sumFinNat]
  have aux : ∀ {k : Nat} (f : Fin k → Int),
      sumFinInt (fun i => ((Int.toNat (-f i) : Nat) : Int)) -
        sumFinInt (fun i => ((Int.toNat (f i) : Nat) : Int)) = -sumFinInt f := by
    intro k f
    induction k with
    | zero => rfl
    | succ r ih =>
        change (((Int.toNat (-f 0) : Nat) : Int) + sumFinInt fun i => ((Int.toNat (-f i.succ) : Nat) : Int)) -
          (((Int.toNat (f 0) : Nat) : Int) + sumFinInt fun i => ((Int.toNat (f i.succ) : Nat) : Int)) =
          -(f 0 + sumFinInt fun i => f i.succ)
        have hTail := ih (fun i => f i.succ)
        have h0 : ((Int.toNat (-f 0) : Nat) : Int) - ((Int.toNat (f 0) : Nat) : Int) = -f 0 := by
          cases f 0 with
          | ofNat a =>
              cases a with
              | zero => rfl
              | succ b => change (0 : Int) - ((b + 1 : Nat) : Int) = -((b + 1 : Nat) : Int); ring1
          | negSucc a => change ((a + 1 : Nat) : Int) - 0 = ((a + 1 : Nat) : Int); ring1
        calc
          (((Int.toNat (-f 0) : Nat) : Int) + sumFinInt fun i => ((Int.toNat (-f i.succ) : Nat) : Int)) -
              (((Int.toNat (f 0) : Nat) : Int) + sumFinInt fun i => ((Int.toNat (f i.succ) : Nat) : Int)) =
            (((Int.toNat (-f 0) : Nat) : Int) - ((Int.toNat (f 0) : Nat) : Int)) +
              (sumFinInt (fun i => ((Int.toNat (-f i.succ) : Nat) : Int)) -
                sumFinInt (fun i => ((Int.toNat (f i.succ) : Nat) : Int))) := by ring1
          _ = -f 0 + -sumFinInt (fun i => f i.succ) := by rw [h0, hTail]
          _ = -(f 0 + sumFinInt fun i => f i.succ) := by ring1
  exact aux wh.partialIndices

/-- Whole-circle `detPoly` certificate for `F` derived directly from a `MatrixWienerHopf F`. -/
def detPolyCert {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F) :
    Certificate F.detPoly :=
  let diagComp := MatrixComparison.prepare (diagMonomials wh.partialIndices)
    (diagMonomials_detPoly_cert wh.partialIndices)
  let prodComp := (wh.minusComp.mul diagComp).mul wh.plusComp
  { bound := prodComp.detPolyCert.bound
    positive := prodComp.detPolyCert.positive
    lower := fun z hUnit => by
      have hz : z ≠ 0 := unit_ne_zero hUnit
      have hNorm : normSq (F.detPoly.eval z) =
          normSq (((wh.minus.mul (diagMonomials wh.partialIndices)).mul wh.plus).detPoly.eval z) := by
        rw [F.eval_detPoly z hz, ← F.eval_detSymbol z hz,
          ((wh.minus.mul (diagMonomials wh.partialIndices)).mul wh.plus).eval_detPoly z hz,
          ← ((wh.minus.mul (diagMonomials wh.partialIndices)).mul wh.plus).eval_detSymbol z hz,
          normSq_pow_mul_unit hUnit, normSq_pow_mul_unit hUnit,
          F.eval_detSymbol z hz,
          ((wh.minus.mul (diagMonomials wh.partialIndices)).mul wh.plus).eval_detSymbol z hz,
          wh.factor_eq z hUnit]
      rw [hNorm]
      exact prodComp.detPolyCert.lower z hUnit }

/-- Construct a `MatrixComparison F` directly from a certified `MatrixWienerHopf F`. -/
def toComparison {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F) :
    MatrixComparison F :=
  MatrixComparison.prepare F wh.detPolyCert

/-- Partial-index kernel minus cokernel dimension equals `compF.index` for any `MatrixComparison F`. -/
theorem index_eq_comparison_index {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F)
    (compF : MatrixComparison F) :
    (wh.kernelDim : Int) - (wh.cokerDim : Int) = compF.index := by
  let diagComp := MatrixComparison.prepare (diagMonomials wh.partialIndices)
    (diagMonomials_detPoly_cert wh.partialIndices)
  let prodComp := (wh.minusComp.mul diagComp).mul wh.plusComp
  have hDetEq : ∀ z : Canonical, z.normSq = 1 →
      F.detSymbol.eval z = ((wh.minus.mul (diagMonomials wh.partialIndices)).mul wh.plus).detSymbol.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := unit_ne_zero hUnit
    rw [F.eval_detSymbol z hz,
      ((wh.minus.mul (diagMonomials wh.partialIndices)).mul wh.plus).eval_detSymbol z hz,
      wh.factor_eq z hUnit]
  have hSame := MatrixComparison.index_eq_of_det_eval_eq prodComp compF hDetEq
  have hProd : prodComp.index = -sumFinInt wh.partialIndices := by
    rw [MatrixComparison.mul_index (wh.minusComp.mul diagComp) wh.plusComp prodComp,
      MatrixComparison.mul_index wh.minusComp diagComp (wh.minusComp.mul diagComp),
      wh.minus_index_zero, wh.plus_index_zero, zero_add, add_zero,
      diagMonomials_index wh.partialIndices diagComp]
  rw [wh.index_eq_neg_sum_partialIndices, hSame, hProd]

/-- Partial-index kernel minus cokernel dimension equals `-winding(det F)` for any `MatrixComparison F`. -/
theorem index_eq_neg_winding_det {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F)
    (compF : MatrixComparison F) :
    (wh.kernelDim : Int) - (wh.cokerDim : Int) = -compF.detWinding :=
  (wh.index_eq_comparison_index compF).trans compF.index_eq_neg_winding_det

/-- Self-contained determinant-winding identity using `wh.toComparison` without requiring an external `compF`. -/
theorem index_eq_neg_toComparison_detWinding {n : Nat} {F : MatrixLaurent n} (wh : MatrixWienerHopf F) :
    (wh.kernelDim : Int) - (wh.cokerDim : Int) = -wh.toComparison.detWinding :=
  wh.index_eq_neg_winding_det wh.toComparison

end MatrixWienerHopf

end Purelib.Polynomial.Laurent.Matrix

end
