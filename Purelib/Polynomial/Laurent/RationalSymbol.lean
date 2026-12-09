module

public import Purelib.Polynomial.Laurent.Matrix.Recurrence
public import Purelib.RootIsolation.Multiplicity.Circle.Comparison
public import Purelib.RootIsolation.Multiplicity.Circle.Recurrence
public import Purelib.RationalFunctions.Winding.Circle
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Multiplication
import Purelib.Data.Gaussian.Field
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Polynomial.Winding.Circle.Product

/-!
# General rational symbols `P / Q` and finite state/recurrence realizations

Constructs a boundary-guarded rational symbol `f = P / Q`, its independent
unit-circle quotient winding (`RationalFunctions.Winding.Circle.Reading`), its
retained numerator/denominator recurrence realization, equivalent-realization
comparison, certified common-factor cancellation as a domain extension, and an
explicit finite coupled state-boundary normal form `B_{P/Q}(s) = Q_+ s mod P_-`
proving `boundaryIndex(P / Q) = insideMultiplicity(Q) - insideMultiplicity(P)`.
-/

public section

namespace Purelib.Polynomial.Laurent.RationalSymbol

open Purelib.Data
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Field
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.Matrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Laurent.Matrix (InsideFactorization polyCoeffAt polySumFin eval_polySumFin
  eval_eq_sumFin_polyCoeffAt sumFin_pow_coeffs_eq sumFin_pow_eq_zero_of_div)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.Polynomial.Winding.Circle renaming raw → circleRaw
open Purelib.Polynomial.Winding.Circle (raw_mul)
open Purelib.Polynomial.Winding.Circle.Comparison (raw_eq_of_eval_eq)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.RationalFunctions.Winding.Circle (Paths Reading raw_eq_sub)
open Purelib.RootIsolation.Multiplicity.Circle renaming Comparison → CircleComparison
open Purelib.RootIsolation.Multiplicity.Circle renaming Recurrence → RootRecurrence

/-! ## Boundary-guarded rational symbols `P / Q` -/

set_option genInjectivity false in
/-- A finite rational symbol `f(z) = P(z) / Q(z)` retaining normalized nonzero numerator and
denominator polynomials and explicit denominator-nonvanishing domain guards. -/
structure Symbol where
  /-- Normalized nonzero numerator polynomial `P`. -/
  num : CoefficientPolynomial
  /-- Normalized nonzero denominator polynomial `Q`. -/
  den : CoefficientPolynomial
  /-- Normalization witness for `P`. -/
  num_norm : num.normalize = num
  /-- Normalization witness for `Q`. -/
  den_norm : den.normalize = den
  /-- Nonzero witness for `P`. -/
  num_nz : num.isZero = false
  /-- Nonzero witness for `Q`. -/
  den_nz : den.isZero = false

constructive_injectivity Symbol

namespace Symbol

/-- Explicit domain guard: `P / Q` is defined at `z` whenever `Q(z) ≠ 0`. -/
@[expose] def DefinedAt (sym : Symbol) (z : Canonical) : Prop :=
  sym.den.eval z ≠ 0

/-- Guarded quotient evaluation `P(z) / Q(z)` at any Gaussian rational point `z`. -/
@[expose] def eval (sym : Symbol) (z : Canonical) : Canonical :=
  sym.num.eval z / sym.den.eval z

/-- Two rational symbols are equivalent on `S¹` when `P₁(z) Q₂(z) = P₂(z) Q₁(z)` on `S¹`. -/
@[expose] def EquivOnCircle (s₁ s₂ : Symbol) : Prop :=
  ∀ z : Canonical, z.normSq = 1 → s₁.num.eval z * s₂.den.eval z = s₂.num.eval z * s₁.den.eval z

/-- On the unit circle, `EquivOnCircle` implies pointwise quotient equality whenever both denominators
are nonzero. -/
theorem eval_eq_of_equiv {s₁ s₂ : Symbol} (hEq : EquivOnCircle s₁ s₂)
    {z : Canonical} (hUnit : z.normSq = 1) (hd1 : s₁.DefinedAt z) (hd2 : s₂.DefinedAt z) :
    s₁.eval z = s₂.eval z := by
  unfold eval
  have hCross := hEq z hUnit
  have h1 : (s₁.num.eval z / s₁.den.eval z) * (s₁.den.eval z * s₂.den.eval z) =
      s₁.num.eval z * s₂.den.eval z := by
    calc
      (s₁.num.eval z / s₁.den.eval z) * (s₁.den.eval z * s₂.den.eval z) =
          ((s₁.num.eval z / s₁.den.eval z) * s₁.den.eval z) * s₂.den.eval z := by ring1
      _ = s₁.num.eval z * s₂.den.eval z := by
            rw [ExplicitField.div_mul_cancel _ hd1]
  have h2 : (s₂.num.eval z / s₂.den.eval z) * (s₁.den.eval z * s₂.den.eval z) =
      s₂.num.eval z * s₁.den.eval z := by
    calc
      (s₂.num.eval z / s₂.den.eval z) * (s₁.den.eval z * s₂.den.eval z) =
          ((s₂.num.eval z / s₂.den.eval z) * s₂.den.eval z) * s₁.den.eval z := by ring1
      _ = s₂.num.eval z * s₁.den.eval z := by
            rw [ExplicitField.div_mul_cancel _ hd2]
  have hMulEq : (s₁.num.eval z / s₁.den.eval z) * (s₁.den.eval z * s₂.den.eval z) =
      (s₂.num.eval z / s₂.den.eval z) * (s₁.den.eval z * s₂.den.eval z) :=
    h1.trans (hCross.trans h2.symm)
  have hProdNe : s₁.den.eval z * s₂.den.eval z ≠ 0 :=
    ExplicitField.mul_ne_zero hd1 hd2
  have hCancel := congrArg (fun x => x / (s₁.den.eval z * s₂.den.eval z)) hMulEq
  rw [ExplicitField.mul_div_cancel_right _ _ hProdNe,
    ExplicitField.mul_div_cancel_right _ _ hProdNe] at hCancel
  exact hCancel

end Symbol

/-! ## General boundary-clear rational realization and independent quotient winding -/

set_option genInjectivity false in
/-- Complete boundary-clear circle realization of one normalized polynomial factor `p`,
retaining its unit-circle boundary substitutions, whole-circle clearance, argument-principle
root inventory, and zero-shift recurrence normal form. -/
structure FactorRealization (p : CoefficientPolynomial) where
  /-- Unit-circle boundary substitutions of `p`. -/
  paths : Boundary.Substitutions p
  /-- Whole-circle clearance of `p`. -/
  clearance : Boundary.Clearance paths
  /-- Independent argument-principle root inventory of `p`. -/
  comp : CircleComparison paths clearance
  /-- Retained zero-shift recurrence normal form of `p`. -/
  recurrence : RootRecurrence comp.inventory comp.argument 0

set_option genInjectivity false in
/-- Complete finite realization of a boundary-clear rational symbol `f = P / Q`.

Retains both numerator and denominator circle realizations (`num` and `den`)
and the independent unit-circle quotient chart-event winding (`quotientReading`) on `P / Q`. -/
structure QuotientRealization (sym : Symbol) where
  /-- Complete circle realization of the numerator `P`. -/
  num : FactorRealization sym.num
  /-- Complete circle realization of the denominator `Q`. -/
  den : FactorRealization sym.den
  /-- Retained conjugate-denominator quotient paths for `P / Q`. -/
  quotientPaths : Paths num.paths den.paths
  /-- Quotient paths are the exact automatic constructor. -/
  quotientPaths_eq : quotientPaths = Paths.prepare num.paths den.paths
  /-- Independent unit-circle chart-event winding reading of the actual quotient `P / Q`. -/
  quotientReading : Reading quotientPaths num.clearance den.clearance
  /-- Quotient reading is the exact independent constructor. -/
  quotientReading_eq : quotientReading = Reading.prepare quotientPaths num.clearance den.clearance

namespace QuotientRealization

/-- Prepare the complete finite realization of a rational symbol `P / Q` from whole-circle
numerator and denominator clearance certificates. -/
@[expose] def prepare (sym : Symbol)
    (numCert : Certificate sym.num) (denCert : Certificate sym.den) :
    QuotientRealization sym :=
  let numPaths := Boundary.Substitutions.prepare sym.num
  let denPaths := Boundary.Substitutions.prepare sym.den
  let numClearance := numCert.onBoundary numPaths
  let denClearance := denCert.onBoundary denPaths
  let numComp := CircleComparison.prepare numPaths numClearance sym.num_norm
  let denComp := CircleComparison.prepare denPaths denClearance sym.den_norm
  let numRec := RootRecurrence.prepare numComp.inventory numComp.argument 0
    (fun h => False.elim (Nat.not_lt_zero 0 h))
  let denRec := RootRecurrence.prepare denComp.inventory denComp.argument 0
    (fun h => False.elim (Nat.not_lt_zero 0 h))
  let num : FactorRealization sym.num :=
    { paths := numPaths, clearance := numClearance, comp := numComp, recurrence := numRec }
  let den : FactorRealization sym.den :=
    { paths := denPaths, clearance := denClearance, comp := denComp, recurrence := denRec }
  let quotientPaths := Paths.prepare num.paths den.paths
  let quotientReading := Reading.prepare quotientPaths num.clearance den.clearance
  { num, den, quotientPaths, quotientPaths_eq := rfl, quotientReading, quotientReading_eq := rfl }

/-- Prepare a realization directly from boundary-chart clearances `Boundary.Clearance`. -/
@[expose] def ofClearance (sym : Symbol)
    (numPaths : Boundary.Substitutions sym.num) (numClearance : Boundary.Clearance numPaths)
    (denPaths : Boundary.Substitutions sym.den) (denClearance : Boundary.Clearance denPaths) :
    QuotientRealization sym :=
  let numComp := CircleComparison.prepare numPaths numClearance sym.num_norm
  let denComp := CircleComparison.prepare denPaths denClearance sym.den_norm
  let numRec := RootRecurrence.prepare numComp.inventory numComp.argument 0
    (fun h => False.elim (Nat.not_lt_zero 0 h))
  let denRec := RootRecurrence.prepare denComp.inventory denComp.argument 0
    (fun h => False.elim (Nat.not_lt_zero 0 h))
  let num : FactorRealization sym.num :=
    { paths := numPaths, clearance := numClearance, comp := numComp, recurrence := numRec }
  let den : FactorRealization sym.den :=
    { paths := denPaths, clearance := denClearance, comp := denComp, recurrence := denRec }
  let quotientPaths := Paths.prepare num.paths den.paths
  let quotientReading := Reading.prepare quotientPaths num.clearance den.clearance
  { num, den, quotientPaths, quotientPaths_eq := rfl, quotientReading, quotientReading_eq := rfl }

variable {sym : Symbol}

/-- Signed boundary index read directly from the two retained recurrence normal forms
`num.recurrence.defect - den.recurrence.defect`. -/
@[expose] def boundaryIndex (r : QuotientRealization sym) : Int :=
  RootRecurrence.defect r.num.recurrence - RootRecurrence.defect r.den.recurrence

/-- **Fundamental rational Toeplitz index law:**
`boundaryIndex(P / Q) = insideMultiplicity(Q) - insideMultiplicity(P)`. -/
theorem boundaryIndex_eq_insideMultiplicity_sub (r : QuotientRealization sym) :
    r.boundaryIndex = (r.den.comp.inventory.insideCount : Int) - (r.num.comp.inventory.insideCount : Int) := by
  unfold boundaryIndex
  rw [RootRecurrence.defect_eq r.num.recurrence, RootRecurrence.defect_eq r.den.recurrence]
  ring1

/-- The independently computed unit-circle quotient winding equals
`insideMultiplicity(P) - insideMultiplicity(Q)`. -/
theorem quotientWinding_eq_sub (r : QuotientRealization sym) :
    r.quotientReading.winding =
      (r.num.comp.inventory.insideCount : Int) - (r.den.comp.inventory.insideCount : Int) := by
  have hRaw := (r.quotientReading.raw_eq.symm.trans
    (raw_eq_sub r.quotientPaths r.num.clearance r.den.clearance)).trans
    (congrArg₂ (fun a b : Int => a - b) r.num.comp.raw_eq r.den.comp.raw_eq)
  exact Purelib.Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
    (hRaw.trans (by ring1))

/-- The recurrence boundary index equals the negative of the independent quotient circle winding. -/
theorem boundaryIndex_eq_neg_quotientWinding (r : QuotientRealization sym) :
    r.boundaryIndex = -r.quotientReading.winding := by
  rw [r.boundaryIndex_eq_insideMultiplicity_sub, r.quotientWinding_eq_sub]
  ring1

/-- The rational symbol is defined at every unit-circle point (`Q(z) ≠ 0`). -/
theorem definedAt_unit (r : QuotientRealization sym) {z : Canonical} (hUnit : z.normSq = 1) :
    sym.DefinedAt z := by
  intro hZero
  have hLow := r.den.comp.margin.toCertificate.lower z hUnit
  rw [hZero, Gaussian.Norm.Basic.normSq_zero] at hLow
  exact not_lt_of_ge hLow r.den.comp.margin.toCertificate.positive

/-- The rational symbol is nonzero at every unit-circle point (`P(z) / Q(z) ≠ 0`). -/
theorem eval_ne_zero_unit (r : QuotientRealization sym) {z : Canonical} (hUnit : z.normSq = 1) :
    sym.eval z ≠ 0 := by
  have hNumNe : sym.num.eval z ≠ 0 := by
    intro hZero
    have hLow := r.num.comp.margin.toCertificate.lower z hUnit
    rw [hZero, Gaussian.Norm.Basic.normSq_zero] at hLow
    exact not_lt_of_ge hLow r.num.comp.margin.toCertificate.positive
  have hDenNe := r.definedAt_unit hUnit
  intro hEval0
  have hMul := congrArg (fun x => x * sym.den.eval z) hEval0
  unfold Symbol.eval at hMul
  rw [ExplicitField.div_mul_cancel _ hDenNe, zero_mul] at hMul
  exact hNumNe hMul

/-- **Equivalent-realization invariance:** any two boundary-clear realizations whose quotients
agree on `S¹` (`P₁ Q₂ = P₂ Q₁`) have identical boundary index and identical quotient winding. -/
theorem equivalent_realizations_agree {s₁ s₂ : Symbol}
    (r₁ : QuotientRealization s₁) (r₂ : QuotientRealization s₂)
    (hEquiv : Symbol.EquivOnCircle s₁ s₂) :
    r₁.boundaryIndex = r₂.boundaryIndex ∧
    r₁.quotientReading.winding = r₂.quotientReading.winding := by
  let cP1 := r₁.num.comp.margin.toCertificate
  let cQ1 := r₁.den.comp.margin.toCertificate
  let cP2 := r₂.num.comp.margin.toCertificate
  let cQ2 := r₂.den.comp.margin.toCertificate
  let pL := Boundary.Substitutions.prepare (s₁.num * s₂.den)
  let pR := Boundary.Substitutions.prepare (s₂.num * s₁.den)
  have hRawEq := raw_eq_of_eval_eq (cP1.product cQ2) pL pR (fun z hUnit => by
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    exact (hEquiv z hUnit).symm)
  have hMulL := raw_mul cP1 cQ2 r₁.num.paths r₂.den.paths pL
  have hMulR := raw_mul cP2 cQ1 r₂.num.paths r₁.den.paths pR
  have hSum : circleRaw r₁.num.paths + circleRaw r₂.den.paths =
      circleRaw r₂.num.paths + circleRaw r₁.den.paths :=
    hMulL.symm.trans (hRawEq.symm.trans hMulR)
  rw [r₁.num.comp.raw_eq, r₂.den.comp.raw_eq, r₂.num.comp.raw_eq, r₁.den.comp.raw_eq] at hSum
  have hW : r₁.quotientReading.winding = r₂.quotientReading.winding := by
    rw [r₁.quotientWinding_eq_sub, r₂.quotientWinding_eq_sub]
    have h4 : (4 : Int) * ((r₁.num.comp.inventory.insideCount : Int) - (r₁.den.comp.inventory.insideCount : Int)) =
        (4 : Int) * ((r₂.num.comp.inventory.insideCount : Int) - (r₂.den.comp.inventory.insideCount : Int)) := by
      omega0
    exact Purelib.Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) h4
  have hIdx : r₁.boundaryIndex = r₂.boundaryIndex := by
    rw [r₁.boundaryIndex_eq_neg_quotientWinding, r₂.boundaryIndex_eq_neg_quotientWinding, hW]
  exact ⟨hIdx, hW⟩

end QuotientRealization

/-! ## Certified common-factor cancellation as a domain extension -/

/-- Product of two nonzero Gaussian-rational polynomials is nonzero. -/
theorem mul_isZero_false {p q : CoefficientPolynomial}
    (hp : p.isZero = false) (hq : q.isZero = false) : (p * q).isZero = false :=
  Purelib.Polynomial.Dense.Gaussian.Multiplication.product_isZero_false hp hq

/-- Construct the scaled symbol `(C * P) / (C * Q)` with an explicit boundary-clear common factor `C`. -/
@[expose] def scaleCommonFactor (sym : Symbol) (factor : CoefficientPolynomial)
    (hFactorNz : factor.isZero = false) : Symbol where
  num := factor * sym.num
  den := factor * sym.den
  num_norm := DensePolynomial.normalize_mul factor sym.num
  den_norm := DensePolynomial.normalize_mul factor sym.den
  num_nz := mul_isZero_false hFactorNz sym.num_nz
  den_nz := mul_isZero_false hFactorNz sym.den_nz

/-- Unconditional domain extension: every point in the uncancelled domain of `(C * P) / (C * Q)`
lies in the cancelled domain of `P / Q`, without requiring unit-circle clearance of `C`. -/
theorem scaleCommonFactor_domain_extends (baseSym : Symbol) (factor : CoefficientPolynomial)
    (hFactorNz : factor.isZero = false) {z : Canonical}
    (hDef : (scaleCommonFactor baseSym factor hFactorNz).DefinedAt z) :
    baseSym.DefinedAt z := by
  intro hQ0
  apply hDef
  change (factor * baseSym.den).eval z = 0
  rw [DensePolynomial.eval_mul, hQ0, mul_zero]

/-- Unconditional value agreement: `(C * P) / (C * Q)` agrees identically with `P / Q` at every
point of the uncancelled domain, without requiring unit-circle clearance of `C`. -/
theorem scaleCommonFactor_eval_agrees (baseSym : Symbol) (factor : CoefficientPolynomial)
    (hFactorNz : factor.isZero = false) {z : Canonical}
    (hDef : (scaleCommonFactor baseSym factor hFactorNz).DefinedAt z) :
    (scaleCommonFactor baseSym factor hFactorNz).eval z = baseSym.eval z := by
  have hQNe : baseSym.den.eval z ≠ 0 :=
    scaleCommonFactor_domain_extends baseSym factor hFactorNz hDef
  have hCNe : factor.eval z ≠ 0 := by
    intro hC0
    apply hDef
    change (factor * baseSym.den).eval z = 0
    rw [DensePolynomial.eval_mul, hC0, zero_mul]
  unfold Symbol.eval scaleCommonFactor
  dsimp only
  rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  have hProdNe : factor.eval z * baseSym.den.eval z ≠ 0 := ExplicitField.mul_ne_zero hCNe hQNe
  have hEq : (factor.eval z * baseSym.num.eval z) / (factor.eval z * baseSym.den.eval z) *
      (factor.eval z * baseSym.den.eval z) =
      (baseSym.num.eval z / baseSym.den.eval z) * (factor.eval z * baseSym.den.eval z) := by
    rw [ExplicitField.div_mul_cancel _ hProdNe]
    calc
      factor.eval z * baseSym.num.eval z =
          factor.eval z * ((baseSym.num.eval z / baseSym.den.eval z) * baseSym.den.eval z) := by
            rw [ExplicitField.div_mul_cancel _ hQNe]
      _ = (baseSym.num.eval z / baseSym.den.eval z) * (factor.eval z * baseSym.den.eval z) := by ring1
  have hCancel := congrArg (fun x => x / (factor.eval z * baseSym.den.eval z)) hEq
  rw [ExplicitField.mul_div_cancel_right _ _ hProdNe,
    ExplicitField.mul_div_cancel_right _ _ hProdNe] at hCancel
  exact hCancel

set_option genInjectivity false in
/-- Certified common-factor cancellation `(C * P) / (C * Q) ↦ P / Q` as a domain extension.

Every point where `C(z) Q(z) ≠ 0` remains in the cancelled domain with the exact same quotient
value, while roots of `C` become removable singularities newly admitted in the extended domain,
and both boundary index and independent quotient winding are preserved identically. -/
structure CommonFactorExtension (baseSym : Symbol) (factor : CoefficientPolynomial)
    (hFactorNz : factor.isZero = false) where
  /-- Whole-circle clearance for the cancelled common factor `C`. -/
  factorCert : Certificate factor
  /-- The cancelled (extended-domain) realization `P / Q`. -/
  cancelled : QuotientRealization baseSym
  /-- The uncancelled realization `(C * P) / (C * Q)`. -/
  uncancelled : QuotientRealization (scaleCommonFactor baseSym factor hFactorNz)

namespace CommonFactorExtension

/-- Construct a certified common-factor cancellation from a boundary-clear common factor `C`
and a realization of `P / Q`. -/
@[expose] def prepare {baseSym : Symbol} (cancelled : QuotientRealization baseSym)
    (factor : CoefficientPolynomial) (hFactorNz : factor.isZero = false)
    (factorCert : Certificate factor) : CommonFactorExtension baseSym factor hFactorNz :=
  let numCert := factorCert.product cancelled.num.comp.margin.toCertificate
  let denCert := factorCert.product cancelled.den.comp.margin.toCertificate
  let uncancelled := QuotientRealization.prepare (scaleCommonFactor baseSym factor hFactorNz) numCert denCert
  { factorCert, cancelled, uncancelled }

variable {baseSym : Symbol} {factor : CoefficientPolynomial} {hFactorNz : factor.isZero = false}

/-- Common-factor cancellation preserves both boundary index and independent quotient winding. -/
theorem index_and_winding_preserved (ext : CommonFactorExtension baseSym factor hFactorNz) :
    ext.uncancelled.boundaryIndex = ext.cancelled.boundaryIndex ∧
    ext.uncancelled.quotientReading.winding = ext.cancelled.quotientReading.winding :=
  QuotientRealization.equivalent_realizations_agree ext.uncancelled ext.cancelled (fun z _ => by
    change (factor * baseSym.num).eval z * baseSym.den.eval z =
      baseSym.num.eval z * (factor * baseSym.den).eval z
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    ring1)

end CommonFactorExtension

/-! ## Explicit finite state-boundary matrix `B_{P/Q}(s) = Q_+ s mod P_-` and `NormalForm` -/

/-- Build the `m_P × m_Q` Bezout/state-boundary matrix `B_{P/Q}` over `Canonical`,
whose column `k < m_Q` holds the remainder coefficients of `Q_+(z) * z^k mod P_-(z)`. -/
@[expose] def stateBoundaryMatrix (pIn qOut : CoefficientPolynomial) (mP mQ : Nat) :
    Rectangular Canonical mP mQ :=
  Rectangular.ofFn fun row col =>
    polyCoeffAt ((DensePolynomial.shift col.val qOut).divMod pIn).remainder.normalize row.val

set_option genInjectivity false in
/-- Explicit finite state-space realization of `P / Q` built from certified inside/outside
splittings `P = P_- P_+` and `Q = Q_- Q_+` over `Canonical`, retaining the actual
`m_P × m_Q` state-boundary matrix `B_{P/Q}`, its computed `NormalForm`, explicit kernel
polynomials `s(z)` (`deg s < m_Q`) with exact divisibility `P_- ∣ Q_+ * s`, and the
proved comparison against `QuotientRealization.boundaryIndex`. -/
structure ExplicitStateRealization (sym : Symbol) where
  /-- Certified inside/outside splitting `P = P_- P_+`. -/
  numSplit : InsideFactorization sym.num
  /-- Certified inside/outside splitting `Q = Q_- Q_+`. -/
  denSplit : InsideFactorization sym.den
  /-- Retained general quotient realization on the same symbol `P / Q`. -/
  quotient : QuotientRealization sym
  /-- Computed rectangular normal form of the `m_P × m_Q` state-boundary matrix `B_{P/Q}`. -/
  normal : NormalForm (stateBoundaryMatrix numSplit.inside denSplit.outside
    numSplit.inside.natDegree denSplit.inside.natDegree)

namespace ExplicitStateRealization

/-- Construct the explicit finite state-boundary normal form from inside/outside splittings of `P` and `Q`. -/
@[expose] def prepare (sym : Symbol)
    (numSplit : InsideFactorization sym.num) (denSplit : InsideFactorization sym.den) :
    ExplicitStateRealization sym :=
  let quotient := QuotientRealization.prepare sym numSplit.toCertificate denSplit.toCertificate
  let mat := stateBoundaryMatrix numSplit.inside denSplit.outside
    numSplit.inside.natDegree denSplit.inside.natDegree
  let normal := NormalForm.compute mat
  { numSplit, denSplit, quotient, normal }

variable {sym : Symbol}

/-- Kernel dimension of the actual finite state-boundary map `B_{P/Q}`. -/
@[expose] def kernelDim (r : ExplicitStateRealization sym) : Nat :=
  r.denSplit.inside.natDegree - r.normal.rank

/-- Cokernel dimension of the actual finite state-boundary map `B_{P/Q}`. -/
@[expose] def cokerDim (r : ExplicitStateRealization sym) : Nat :=
  r.numSplit.inside.natDegree - r.normal.rank

/-- Signed Fredholm state-boundary index `dim ker B_{P/Q} - dim coker B_{P/Q}`. -/
@[expose] def stateIndex (r : ExplicitStateRealization sym) : Int :=
  (r.kernelDim : Int) - (r.cokerDim : Int)

/-- Explicit kernel state polynomial `s(z) = ∑_{k < m_Q} v_k z^k` associated to free kernel
coordinates `coords : Vec Canonical r.kernelDim`. -/
@[expose] def kernelPoly (r : ExplicitStateRealization sym)
    (coords : Vec Canonical r.kernelDim) : CoefficientPolynomial :=
  let v := r.normal.kernelVector coords
  polySumFin fun k : Fin r.denSplit.inside.natDegree =>
    DensePolynomial.shift k.val (DensePolynomial.constant (v k))

/-- Explicit quotient polynomial `q(z)` witnessing `Q_+(z) * s(z) = q(z) * P_-(z)`. -/
@[expose] def kernelQuotient (r : ExplicitStateRealization sym)
    (coords : Vec Canonical r.kernelDim) : CoefficientPolynomial :=
  let v := r.normal.kernelVector coords
  polySumFin fun k : Fin r.denSplit.inside.natDegree =>
    DensePolynomial.scale (v k)
      ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).quotient

/-- Every constructed kernel polynomial `s(z)` satisfies exact divisibility
`Q_+(z) * s(z) = kernelQuotient(z) * P_-(z)` for every `z : Canonical`. -/
theorem kernelPoly_divisible (r : ExplicitStateRealization sym)
    (coords : Vec Canonical r.kernelDim) (z : Canonical) :
    r.denSplit.outside.eval z * (r.kernelPoly coords).eval z =
      (r.kernelQuotient coords).eval z * r.numSplit.inside.eval z := by
  let v := r.normal.kernelVector coords
  have hKer : Rectangular.apply (stateBoundaryMatrix r.numSplit.inside r.denSplit.outside
      r.numSplit.inside.natDegree r.denSplit.inside.natDegree) v =
      vectorOfFn fun _ => 0 := r.normal.matrix_kernelVector coords
  let remPoly (k : Fin r.denSplit.inside.natDegree) : CoefficientPolynomial :=
    ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).remainder.normalize
  have hRemLen : ∀ k, (remPoly k).coeffs.length ≤ r.numSplit.inside.natDegree := by
    intro k
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt
      (DensePolynomial.shift k.val r.denSplit.outside) r.numSplit.inside r.numSplit.inside_ne_zero
    have hEq : (remPoly k).coeffs.length =
        ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).remainder.degreeCount := rfl
    have hDeg : r.numSplit.inside.degreeCount = r.numSplit.inside.natDegree + 1 := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount
      cases hC : r.numSplit.inside.normalize.coeffs with
      | nil =>
          have hz : r.numSplit.inside.isZero = true := by unfold DensePolynomial.isZero; rw [hC]; rfl
          have hNz := r.numSplit.inside_ne_zero
          rw [hz] at hNz; cases hNz
      | cons _ _ => change _ + 1 = (_ + 1 - 1) + 1; omega0
    omega0
  have hRemZero : sumFin (fun k : Fin r.denSplit.inside.natDegree => v k * (remPoly k).eval z) = 0 := by
    calc
      sumFin (fun k : Fin r.denSplit.inside.natDegree => v k * (remPoly k).eval z) =
          sumFin (fun k : Fin r.denSplit.inside.natDegree =>
            sumFin fun row : Fin r.numSplit.inside.natDegree =>
              (polyCoeffAt (remPoly k) row.val * v k) * z ^ row.val) := by
        apply sumFin_congr; intro k
        rw [eval_eq_sumFin_polyCoeffAt (remPoly k) _ (hRemLen k) z, ← sumFin_mul_left]
        apply sumFin_congr; intro row; ring1
      _ = sumFin (fun row : Fin r.numSplit.inside.natDegree =>
            sumFin fun k : Fin r.denSplit.inside.natDegree =>
              (polyCoeffAt (remPoly k) row.val * v k) * z ^ row.val) := sumFin_swap _
      _ = sumFin (fun row : Fin r.numSplit.inside.natDegree =>
            (sumFin fun k : Fin r.denSplit.inside.natDegree =>
              polyCoeffAt (remPoly k) row.val * v k) * z ^ row.val) := by
        apply sumFin_congr; intro row
        rw [← sumFin_mul_right]
      _ = 0 := by
        refine (sumFin_congr fun row => ?_).trans sumFin_zero
        have hRow := congrArg (fun vec : Vec Canonical r.numSplit.inside.natDegree => vec row) hKer
        rw [Rectangular.apply_at, vectorOfFn_apply] at hRow
        have hEntry : sumFin (fun k : Fin r.denSplit.inside.natDegree =>
            stateBoundaryMatrix r.numSplit.inside r.denSplit.outside
              r.numSplit.inside.natDegree r.denSplit.inside.natDegree row k * v k) =
            sumFin (fun k : Fin r.denSplit.inside.natDegree => polyCoeffAt (remPoly k) row.val * v k) := by
          apply sumFin_congr; intro k
          unfold stateBoundaryMatrix
          rw [Rectangular.ofFn_apply]
        rw [← hEntry, hRow, zero_mul]
  unfold kernelPoly kernelQuotient
  rw [eval_polySumFin, eval_polySumFin, ← sumFin_mul_left, ← sumFin_mul_right]
  have hSplit : sumFin (fun k : Fin r.denSplit.inside.natDegree =>
      r.denSplit.outside.eval z * (DensePolynomial.shift k.val (DensePolynomial.constant (v k))).eval z) =
      sumFin (fun k : Fin r.denSplit.inside.natDegree =>
        (DensePolynomial.scale (v k)
          ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).quotient).eval z *
          r.numSplit.inside.eval z + v k * (remPoly k).eval z) := by
    apply sumFin_congr; intro k
    have hDiv := DensePolynomial.divMod_eval_equation (DensePolynomial.shift k.val r.denSplit.outside)
      r.numSplit.inside z
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_scale]
    unfold remPoly
    rw [DensePolynomial.eval_normalize]
    rw [DensePolynomial.eval_shift] at hDiv
    calc
      r.denSplit.outside.eval z * (v k * z ^ k.val) = v k * (r.denSplit.outside.eval z * z ^ k.val) := by ring1
      _ = v k * (((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).quotient.eval z *
            r.numSplit.inside.eval z +
          ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).remainder.eval z) := by
            rw [← hDiv]; ring1
      _ = _ := by ring1
  rw [hSplit, sumFin_add, hRemZero, add_zero]

/-- **Injectivity of state-boundary kernel polynomials:** distinct free coordinates produce
distinct kernel state polynomials (even up to pointwise evaluation). -/
theorem kernelPoly_injective (r : ExplicitStateRealization sym)
    (c₁ c₂ : Vec Canonical r.kernelDim)
    (hEq : ∀ z : Canonical, (r.kernelPoly c₁).eval z = (r.kernelPoly c₂).eval z) :
    c₁ = c₂ := by
  apply r.normal.kernelVector_injective
  apply vector_ext; intro k
  apply sumFin_pow_coeffs_eq
    (fun j : Fin r.denSplit.inside.natDegree => r.normal.kernelVector c₁ j)
    (fun j : Fin r.denSplit.inside.natDegree => r.normal.kernelVector c₂ j)
  intro z
  have hz := hEq z
  unfold kernelPoly at hz
  rw [eval_polySumFin, eval_polySumFin] at hz
  have hSimp : ∀ (v : Vec Canonical r.denSplit.inside.natDegree),
      sumFin (fun j : Fin r.denSplit.inside.natDegree =>
        (DensePolynomial.shift j.val (DensePolynomial.constant (v j))).eval z) =
      sumFin (fun j : Fin r.denSplit.inside.natDegree => v j * z ^ j.val) := fun v => by
    apply sumFin_congr; intro j
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
  rw [hSimp, hSimp] at hz
  exact hz

/-- **Completeness (exact characterization) of state-boundary kernel polynomials:** every
polynomial `s` of degree `< m_Q` satisfying exact divisibility `Q_+(z) * s(z) = q(z) * P_-(z)`
is uniquely realized by `r.kernelPoly coords`. -/
theorem kernelPoly_complete (r : ExplicitStateRealization sym)
    (s q : CoefficientPolynomial)
    (hLen : s.coeffs.length ≤ r.denSplit.inside.natDegree)
    (hDiv : ∀ z : Canonical, r.denSplit.outside.eval z * s.eval z = q.eval z * r.numSplit.inside.eval z) :
    ∃ coords : Vec Canonical r.kernelDim,
      (∀ z : Canonical, s.eval z = (r.kernelPoly coords).eval z) ∧
      (∀ other : Vec Canonical r.kernelDim,
        (∀ z : Canonical, s.eval z = (r.kernelPoly other).eval z) → other = coords) := by
  let v : Vec Canonical r.denSplit.inside.natDegree := vectorOfFn fun k => polyCoeffAt s k.val
  let remPoly (k : Fin r.denSplit.inside.natDegree) : CoefficientPolynomial :=
    ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).remainder.normalize
  have hRemLen : ∀ k, (remPoly k).coeffs.length ≤ r.numSplit.inside.natDegree := by
    intro k
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt
      (DensePolynomial.shift k.val r.denSplit.outside) r.numSplit.inside r.numSplit.inside_ne_zero
    have hEq : (remPoly k).coeffs.length =
        ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).remainder.degreeCount := rfl
    have hDeg : r.numSplit.inside.degreeCount = r.numSplit.inside.natDegree + 1 := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount
      cases hC : r.numSplit.inside.normalize.coeffs with
      | nil =>
          have hz : r.numSplit.inside.isZero = true := by unfold DensePolynomial.isZero; rw [hC]; rfl
          have hNz := r.numSplit.inside_ne_zero
          rw [hz] at hNz; cases hNz
      | cons _ _ => change _ + 1 = (_ + 1 - 1) + 1; omega0
    omega0
  let cRow (row : Fin r.numSplit.inside.natDegree) : Canonical :=
    sumFin fun k : Fin r.denSplit.inside.natDegree => polyCoeffAt (remPoly k) row.val * v k
  let quotSum : CoefficientPolynomial :=
    polySumFin fun k : Fin r.denSplit.inside.natDegree =>
      DensePolynomial.scale (v k)
        ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).quotient
  have hRemDiv : ∀ z : Canonical,
      (sumFin fun row : Fin r.numSplit.inside.natDegree => cRow row * z ^ row.val) =
        (q - quotSum).eval z * r.numSplit.inside.eval z := by
    intro z
    have hRemEval : (sumFin fun row : Fin r.numSplit.inside.natDegree => cRow row * z ^ row.val) =
        sumFin fun k : Fin r.denSplit.inside.natDegree => v k * (remPoly k).eval z := by
      calc
        sumFin (fun row => cRow row * z ^ row.val) =
            sumFin (fun row => sumFin fun k : Fin r.denSplit.inside.natDegree =>
              (polyCoeffAt (remPoly k) row.val * v k) * z ^ row.val) := by
          apply sumFin_congr; intro row; unfold cRow; rw [← sumFin_mul_right]
        _ = sumFin (fun k : Fin r.denSplit.inside.natDegree =>
              sumFin fun row : Fin r.numSplit.inside.natDegree =>
                (polyCoeffAt (remPoly k) row.val * v k) * z ^ row.val) := sumFin_swap _
        _ = sumFin (fun k : Fin r.denSplit.inside.natDegree => v k * (remPoly k).eval z) := by
          apply sumFin_congr; intro k
          rw [eval_eq_sumFin_polyCoeffAt (remPoly k) _ (hRemLen k) z, ← sumFin_mul_left]
          apply sumFin_congr; intro row; ring1
    have hTotal : r.denSplit.outside.eval z * s.eval z =
        quotSum.eval z * r.numSplit.inside.eval z +
          sumFin fun k : Fin r.denSplit.inside.natDegree => v k * (remPoly k).eval z := by
      rw [eval_eq_sumFin_polyCoeffAt s _ hLen z, ← sumFin_mul_left]
      unfold quotSum
      rw [eval_polySumFin, ← sumFin_mul_right, ← sumFin_add]
      apply sumFin_congr; intro k
      rw [DensePolynomial.eval_scale]
      unfold remPoly v
      rw [vectorOfFn_apply, DensePolynomial.eval_normalize]
      have hDivK := DensePolynomial.divMod_eval_equation
        (DensePolynomial.shift k.val r.denSplit.outside) r.numSplit.inside z
      rw [DensePolynomial.eval_shift] at hDivK
      calc
        r.denSplit.outside.eval z * (polyCoeffAt s k.val * z ^ k.val) =
            polyCoeffAt s k.val * (r.denSplit.outside.eval z * z ^ k.val) := by ring1
        _ = polyCoeffAt s k.val *
              (((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).quotient.eval z *
                r.numSplit.inside.eval z +
              ((DensePolynomial.shift k.val r.denSplit.outside).divMod r.numSplit.inside).remainder.eval z) := by
                rw [← hDivK]; ring1
        _ = _ := by ring1
    rw [hRemEval, DensePolynomial.eval_sub]
    have hD := hDiv z
    rw [hTotal] at hD
    calc
      sumFin (fun k => v k * (remPoly k).eval z) =
          (quotSum.eval z * r.numSplit.inside.eval z + sumFin fun k => v k * (remPoly k).eval z) -
          quotSum.eval z * r.numSplit.inside.eval z := by ring1
      _ = q.eval z * r.numSplit.inside.eval z - quotSum.eval z * r.numSplit.inside.eval z := by rw [hD]
      _ = (q.eval z - quotSum.eval z) * r.numSplit.inside.eval z := by ring1
  have hKer : Rectangular.apply (stateBoundaryMatrix r.numSplit.inside r.denSplit.outside
      r.numSplit.inside.natDegree r.denSplit.inside.natDegree) v = vectorOfFn fun _ => 0 := by
    apply vector_ext; intro row
    rw [Rectangular.apply_at, vectorOfFn_apply]
    have hEntry : sumFin (fun k : Fin r.denSplit.inside.natDegree =>
        stateBoundaryMatrix r.numSplit.inside r.denSplit.outside
          r.numSplit.inside.natDegree r.denSplit.inside.natDegree row k * v k) = cRow row := by
      apply sumFin_congr; intro k
      unfold stateBoundaryMatrix
      rw [Rectangular.ofFn_apply]
    exact hEntry.trans (sumFin_pow_eq_zero_of_div r.numSplit.inside_ne_zero cRow (q - quotSum) hRemDiv row)
  let coords := r.normal.kernelCoordinates v
  have hRec : r.normal.kernelVector coords = v := r.normal.kernelVector_coordinates v hKer
  have hEvalEq : ∀ z : Canonical, s.eval z = (r.kernelPoly coords).eval z := by
    intro z
    unfold kernelPoly
    rw [hRec, eval_polySumFin, eval_eq_sumFin_polyCoeffAt s _ hLen z]
    apply sumFin_congr; intro k
    unfold v
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, vectorOfFn_apply]
  exact ⟨coords, hEvalEq, fun other hOther =>
    r.kernelPoly_injective other coords fun z => (hOther z).symm.trans (hEvalEq z)⟩

/-- **State-boundary vs quotient index comparison theorem:**
the explicit `NormalForm` Fredholm index `dim ker B_{P/Q} - dim coker B_{P/Q}` equals
`insideMultiplicity(Q) - insideMultiplicity(P)` and equals `quotient.boundaryIndex`. -/
theorem stateIndex_eq_quotient_boundaryIndex (r : ExplicitStateRealization sym) :
    r.stateIndex = r.quotient.boundaryIndex ∧
    r.stateIndex = (r.denSplit.inside.natDegree : Int) - (r.numSplit.inside.natDegree : Int) := by
  have hRank : r.stateIndex = (r.denSplit.inside.natDegree : Int) - (r.numSplit.inside.natDegree : Int) := by
    unfold stateIndex kernelDim cokerDim
    have hCol := r.normal.rank_le_columns
    have hRow := r.normal.rank_le_rows
    omega0
  have hNumDeg : r.numSplit.inside.natDegree = r.quotient.num.comp.inventory.insideCount := by
    have hRaw1 := r.numSplit.raw_eq
    have hRaw2 := r.quotient.num.comp.raw_eq
    have hEq := raw_eq_of_eval_eq r.numSplit.toCertificate
      (Boundary.Substitutions.prepare sym.num) r.quotient.num.paths (fun _ _ => rfl)
    rw [hRaw1, hRaw2] at hEq
    omega0
  have hDenDeg : r.denSplit.inside.natDegree = r.quotient.den.comp.inventory.insideCount := by
    have hRaw1 := r.denSplit.raw_eq
    have hRaw2 := r.quotient.den.comp.raw_eq
    have hEq := raw_eq_of_eval_eq r.denSplit.toCertificate
      (Boundary.Substitutions.prepare sym.den) r.quotient.den.paths (fun _ _ => rfl)
    rw [hRaw1, hRaw2] at hEq
    omega0
  refine ⟨?_, hRank⟩
  rw [hRank, r.quotient.boundaryIndex_eq_insideMultiplicity_sub, hNumDeg, hDenDeg]

end ExplicitStateRealization

end Purelib.Polynomial.Laurent.RationalSymbol

end
