module

public import Purelib.Polynomial.Laurent.RationalSymbol
public import Purelib.Polynomial.Laurent.Progressive
import Purelib.Polynomial.Clearance.Circle.LinearFactor
import Purelib.System.IO

/-!
# Regressions for rational symbols `P / Q` and progressively supplied Laurent symbols

Checks compile-time contracts and executable tests for general rational realizations,
common-factor domain extensions, explicit finite state-boundary normal forms,
progressive rational-enclosure channel certification, cross-reading index invariance,
and typed unresolved diagnostics (boundary contact and exceeded precision budget).
-/

public section

namespace TestPurelib.Polynomial.Laurent.RationalAndProgressive

open Purelib.Data
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.LinearFactor (linearFactor)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.Polynomial.Laurent.Matrix (InsideFactorization)
open Purelib.Polynomial.Laurent.RationalSymbol
open Purelib.Polynomial.Laurent.Progressive
open Purelib.Polynomial.Laurent.Crossing (CrossingInventory)

/-- Exact integer equality helper for runtime assertions. -/
local instance (priority := high) : BEq Int :=
  ⟨fun left right => @decide _ (Int.decEq left right)⟩

/-- Assert a Boolean condition with a descriptive error message. -/
private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [{label}]")

/-- Compile-time contract check for rational symbols `P / Q` and progressive Laurent certification. -/
theorem b4_rational_and_progressive_contracts
    {sym : Symbol} (state : ExplicitStateRealization sym)
    (coords : Vec Canonical state.kernelDim) (z : Canonical)
    {factor : CoefficientPolynomial} {hFactorNz : factor.isZero = false}
    (ext : CommonFactorExtension sym factor hFactorNz)
    {pSym : ProgressiveSymbol} {req : ProgressiveRequest}
    (cert : ProgressiveCertificate pSym req)
    (c : Fin (pSym.degree + 1) → Canonical) (hCompat : pSym.CompatibleCoeffs cert.stage c) :
    state.stateIndex = state.quotient.boundaryIndex ∧
    state.quotient.boundaryIndex = -state.quotient.quotientReading.winding ∧
    state.denSplit.outside.eval z * (state.kernelPoly coords).eval z =
      (state.kernelQuotient coords).eval z * state.numSplit.inside.eval z ∧
    ext.uncancelled.boundaryIndex = ext.cancelled.boundaryIndex ∧
    (cert.certifyReading c hCompat).toeplitz.index = cert.index :=
  ⟨(state.stateIndex_eq_quotient_boundaryIndex).1,
   state.quotient.boundaryIndex_eq_neg_quotientWinding,
   state.kernelPoly_divisible coords z,
   (ext.index_and_winding_preserved).1,
   (cert.compatible_index_eq c hCompat).1⟩

/-- Helper: normalized nonzero linear factor `z - a`. -/
private def mkLinearSym (num den : CoefficientPolynomial)
    (hNumNorm : num.normalize = num) (hDenNorm : den.normalize = den)
    (hNumNz : num.isZero = false) (hDenNz : den.isZero = false) : Symbol :=
  { num, den, num_norm := hNumNorm, den_norm := hDenNorm, num_nz := hNumNz, den_nz := hDenNz }

/-- Helper: shrinking dyadic box channel centered at `center` with half-width `1 / 2^(k + 1)`
on both real and imaginary axes. -/
private def dyadicBoxChannel (center : Canonical) : CoeffChannel :=
  let hw (k : Nat) : Rational := (1 : Rational) / ((2 : Rational) ^ (k + 1))
  CoeffChannel.ofBox
    (fun k => center.re - hw k)
    (fun k => center.re + hw k)
    (fun k => center.im - hw k)
    (fun k => center.im + hw k)

/-- Executable B4 regression suite covering rational symbols and progressive channels. -/
def run : IO Unit := do
  -- b4-1a: 1 / (z - 1/2) => inside(P)=0, inside(Q)=1 => boundaryIndex = +1, winding = -1
  let onePoly : CoefficientPolynomial := DensePolynomial.constant 1
  let halfFactor : CoefficientPolynomial := linearFactor ⟨1 / 2, 0⟩
  let twoFactor : CoefficientPolynomial := linearFactor ⟨2, 0⟩
  let thirdFactor : CoefficientPolynomial := linearFactor ⟨1 / 3, 0⟩
  let quarterFactor : CoefficientPolynomial := linearFactor ⟨1 / 4, 0⟩

  let sym1a : Symbol := mkLinearSym onePoly halfFactor
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let splitOne : InsideFactorization onePoly := InsideFactorization.const 1 (by decide)
  let splitHalf : InsideFactorization halfFactor :=
    InsideFactorization.linearInsideFactor ⟨1 / 2, 0⟩ (by decide)
  let splitTwo : InsideFactorization twoFactor :=
    InsideFactorization.linearOutsideFactor ⟨2, 0⟩ (by decide)
  let splitThird : InsideFactorization thirdFactor :=
    InsideFactorization.linearInsideFactor ⟨1 / 3, 0⟩ (by decide)

  let st1a := ExplicitStateRealization.prepare sym1a splitOne splitHalf
  assertTrue "b4-1a: stateIndex=+1" (st1a.stateIndex == 1)
  assertTrue "b4-1a: boundaryIndex=+1" (st1a.quotient.boundaryIndex == 1)
  assertTrue "b4-1a: winding=-1" (st1a.quotient.quotientReading.winding == -1)
  assertTrue "b4-1a: kerDim=1 cokerDim=0" (st1a.kernelDim == 1 && st1a.cokerDim == 0)
  let kCoords1a : Vec Canonical st1a.kernelDim := vectorOfFn fun _ => 1
  let zTest : Canonical := 3
  let lhs1a := st1a.denSplit.outside.eval zTest * (st1a.kernelPoly kCoords1a).eval zTest
  let rhs1a := (st1a.kernelQuotient kCoords1a).eval zTest * st1a.numSplit.inside.eval zTest
  assertTrue "b4-1a: kernelPoly divisibility at z=3" (decide (lhs1a = rhs1a))
  Purelib.System.IO.println
    s!"PASS [b4-1a]: 1/(z-1/2) idx={st1a.stateIndex} w={st1a.quotient.quotientReading.winding} ker={st1a.kernelDim}"

  -- b4-1b: (z - 1/2) / (z - 2) => inside(P)=1, inside(Q)=0 => boundaryIndex = -1, winding = +1
  let sym1b : Symbol := mkLinearSym halfFactor twoFactor
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let st1b := ExplicitStateRealization.prepare sym1b splitHalf splitTwo
  assertTrue "b4-1b: stateIndex=-1" (st1b.stateIndex == -1)
  assertTrue "b4-1b: boundaryIndex=-1" (st1b.quotient.boundaryIndex == -1)
  assertTrue "b4-1b: winding=+1" (st1b.quotient.quotientReading.winding == 1)
  assertTrue "b4-1b: kerDim=0 cokerDim=1" (st1b.kernelDim == 0 && st1b.cokerDim == 1)
  Purelib.System.IO.println
    s!"PASS [b4-1b]: (z-1/2)/(z-2) idx={st1b.stateIndex} w={st1b.quotient.quotientReading.winding}"

  -- b4-1c: (z - 1/2)^2 / (z - 1/3) => inside(P)=2, inside(Q)=1 => boundaryIndex = -1, winding = +1
  let halfSq : CoefficientPolynomial := halfFactor * halfFactor
  let sym1c : Symbol := mkLinearSym halfSq thirdFactor
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let certHalfSq : Certificate halfSq := splitHalf.toCertificate.product splitHalf.toCertificate
  let qr1c := QuotientRealization.prepare sym1c certHalfSq splitThird.toCertificate
  assertTrue "b4-1c: boundaryIndex=-1" (qr1c.boundaryIndex == -1)
  assertTrue "b4-1c: winding=+1" (qr1c.quotientReading.winding == 1)
  Purelib.System.IO.println
    s!"PASS [b4-1c]: (z-1/2)^2/(z-1/3) idx={qr1c.boundaryIndex} w={qr1c.quotientReading.winding}"

  -- b4-2a: Outside common-factor cancellation (z - 2) * P / ((z - 2) * Q) on 1/(z - 1/2)
  let ext2a := CommonFactorExtension.prepare st1a.quotient twoFactor (by decide +kernel)
    (Certificate.linearOutside ⟨2, 0⟩ (by decide))
  assertTrue "b4-2a: uncancelled idx = cancelled idx = +1"
    (ext2a.uncancelled.boundaryIndex == 1 && ext2a.cancelled.boundaryIndex == 1)
  assertTrue "b4-2a: winding preserved (-1)"
    (ext2a.uncancelled.quotientReading.winding == ext2a.cancelled.quotientReading.winding)
  let uncancelled2a := scaleCommonFactor sym1a twoFactor (by decide +kernel)
  assertTrue "b4-2a: z=2 excluded in uncancelled, admitted in cancelled"
    (decide (uncancelled2a.den.eval ⟨2, 0⟩ = 0) && !decide (sym1a.den.eval ⟨2, 0⟩ = 0))
  Purelib.System.IO.println
    s!"PASS [b4-2a]: outside common-factor extension (z-2) idx={ext2a.uncancelled.boundaryIndex}"

  -- b4-2b: Inside common-factor cancellation (z - 1/4) * P / ((z - 1/4) * Q) on (z - 1/2)/(z - 2)
  let ext2b := CommonFactorExtension.prepare st1b.quotient quarterFactor (by decide +kernel)
    (Certificate.linearInside ⟨1 / 4, 0⟩ (by decide))
  assertTrue "b4-2b: uncancelled idx = cancelled idx = -1"
    (ext2b.uncancelled.boundaryIndex == -1 && ext2b.cancelled.boundaryIndex == -1)
  let uncancelled2b := scaleCommonFactor sym1b quarterFactor (by decide +kernel)
  assertTrue "b4-2b: z=1/4 excluded in uncancelled, admitted in cancelled"
    (decide (uncancelled2b.den.eval ⟨1 / 4, 0⟩ = 0) && !decide (sym1b.den.eval ⟨1 / 4, 0⟩ = 0))
  Purelib.System.IO.println
    s!"PASS [b4-2b]: inside common-factor extension (z-1/4) idx={ext2b.uncancelled.boundaryIndex}"

  -- b4-3a: Progressive symbol z - 1/2 with shrinking dyadic box channels (poleOrder=0, degree=1)
  let pSym3a : ProgressiveSymbol :=
    { poleOrder := 0
      degree := 1
      channels := fun j =>
        match j.val with
        | 0 => dyadicBoxChannel ⟨-1 / 2, 0⟩
        | _ => dyadicBoxChannel 1 }
  let req3a : ProgressiveRequest := { maxPrecision := 8, circleDepth := 4 }
  match Purelib.Polynomial.Laurent.Progressive.prepare pSym3a req3a with
  | .certified cert =>
      assertTrue "b4-3a: certified index=-1" (cert.index == -1)
      assertTrue "b4-3a: certified winding=+1" (cert.winding == 1)
      -- Construct a concrete perturbed compatible reading at cert.stage and verify identical index
      let cPert : Fin 2 → Canonical := fun j => pSym3a.sampleCoeffs cert.stage j
      let rPert := cert.certifyReading cPert (fun j => (pSym3a.channels j).observe_compatible cert.stage)
      assertTrue "b4-3a: compatible reading index=-1" (rPert.toeplitz.index == -1)
      Purelib.System.IO.println
        s!"PASS [b4-3a]: progressive z-1/2 certified at stage={cert.stage} idx={cert.index}"
  | .unresolved _ =>
      throw (IO.userError "FAIL [b4-3a]: expected certified, got unresolved")

  -- b4-3b: Progressive symbol z^{-1} + 1/3 (poleOrder=1, degree=1) => index = +1, winding = -1
  let pSym3b : ProgressiveSymbol :=
    { poleOrder := 1
      degree := 1
      channels := fun j =>
        match j.val with
        | 0 => dyadicBoxChannel 1
        | _ => dyadicBoxChannel ⟨1 / 3, 0⟩ }
  let req3b : ProgressiveRequest := { maxPrecision := 8, circleDepth := 4 }
  match Purelib.Polynomial.Laurent.Progressive.prepare pSym3b req3b with
  | .certified cert =>
      assertTrue "b4-3b: certified index=+1" (cert.index == 1)
      assertTrue "b4-3b: certified winding=-1" (cert.winding == -1)
      Purelib.System.IO.println
        s!"PASS [b4-3b]: progressive z⁻¹+1/3 certified at stage={cert.stage} idx={cert.index}"
  | .unresolved _ =>
      throw (IO.userError "FAIL [b4-3b]: expected certified, got unresolved")

  -- b4-4a: Typed boundaryContact unresolved return on progressive symbol z - 1
  let pSym4a : ProgressiveSymbol :=
    { poleOrder := 0
      degree := 1
      channels := fun j =>
        match j.val with
        | 0 => CoeffChannel.ofExact (-1)
        | _ => CoeffChannel.ofExact 1 }
  let req4a : ProgressiveRequest := { maxPrecision := 2, circleDepth := 3 }
  match Purelib.Polynomial.Laurent.Progressive.prepare pSym4a req4a with
  | .unresolved (.boundaryContact stage _ pt _ _) =>
      assertTrue "b4-4a: boundaryContact at pt=1" (decide (pt = 1))
      Purelib.System.IO.println s!"PASS [b4-4a]: z-1 typed boundaryContact at stage={stage}"
  | .certified _ =>
      throw (IO.userError "FAIL [b4-4a]: expected boundaryContact, got certified")
  | .unresolved _ =>
      throw (IO.userError "FAIL [b4-4a]: expected boundaryContact, got other unresolved reason")

  -- b4-4b: Typed precisionExceeded unresolved return when channel radius stays too wide
  let wideChan (c : Canonical) : CoeffChannel :=
    { observe := fun _ => c, radSq := fun _ => 1, radSq_nonneg := fun _ => by decide }
  let pSym4b : ProgressiveSymbol :=
    { poleOrder := 0
      degree := 1
      channels := fun j =>
        match j.val with
        | 0 => wideChan ⟨-1 / 2, 0⟩
        | _ => wideChan 1 }
  let req4b : ProgressiveRequest := { maxPrecision := 2, circleDepth := 4 }
  match Purelib.Polynomial.Laurent.Progressive.prepare pSym4b req4b with
  | .unresolved (.precisionExceeded stage _ _ _ _ _) =>
      assertTrue "b4-4b: precisionExceeded at stage=2" (stage == 2)
      Purelib.System.IO.println s!"PASS [b4-4b]: wide-enclosure typed precisionExceeded at stage={stage}"
  | .certified _ =>
      throw (IO.userError "FAIL [b4-4b]: expected precisionExceeded, got certified")
  | .unresolved _ =>
      throw (IO.userError "FAIL [b4-4b]: expected precisionExceeded, got other unresolved reason")

end TestPurelib.Polynomial.Laurent.RationalAndProgressive
