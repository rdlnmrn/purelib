module

public import Purelib.Polynomial.Laurent.WienerHopf
import Purelib.Polynomial.Laurent.Toeplitz.Forced
import Purelib.System.IO

/-!
# Regressions for finite Wiener–Hopf factorization and forced scalar Toeplitz problems

Checks compile-time contracts and executable solves for constant, linear,
zero-root-compensated, repeated-root, zero-index, negative-index, and
positive-index (both compatible and obstructed) scalar Laurent symbols.
-/

public section

namespace TestPurelib.Polynomial.Laurent.WienerHopf

open Purelib.Data
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Laurent.Toeplitz (Comparison)
open Purelib.Polynomial.Laurent.WienerHopf
open Purelib.Polynomial.Laurent.Toeplitz.Forced
open Purelib.RationalFunctions.Curve.Canonical.Circle

/-- Exact integer equality helper for runtime assertions. -/
local instance (priority := high) : BEq Int :=
  ⟨fun left right => @decide _ (Int.decEq left right)⟩

/-- Assert a Boolean check with a descriptive diagnostic. -/
private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [{label}]")

/-- Compile-time contract check for Wiener–Hopf factorization and forced Toeplitz solver. -/
theorem b1_wiener_hopf_and_forced_contracts {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comp : Comparison normalized paths clearance) (z : Canonical) (hz : z ≠ 0) :
    let wh := factor comp
    wh.winding = -comp.index ∧
    wh.inside.degree = normalized.zeroMultiplicity + wh.inside.coreDegree ∧
    wh.outside.poly.eval 0 * wh.outside.constInv = 1 ∧
    wh.extension.embed (source.eval z) =
      wh.extension.embed (zPow wh.winding z) * wh.evalMinus z * wh.evalPlus z := by
  let wh := factor comp
  exact ⟨wh.winding_eq_neg_index, wh.inside.zero_compensation_deg, wh.outside.const_unit,
    wh.laurent_factor_eval hz⟩

/-- Helper to prepare a scalar `Toeplitz.Comparison` and check Wiener–Hopf factorization
plus a compatible forced solve. -/
private def checkCompatible (label : String) (source : LaurentPolynomial) (depth : Nat)
    (expectedWinding : Int) (expectedInDeg expectedZeroMult expectedKer expectedCoker : Nat)
    (forcing : List Canonical) : IO Unit := do
  match source.prepare with
  | .zero _ => throw (IO.userError s!"FAIL [{label}]: zero symbol")
  | .normalized norm =>
      let bdy := Boundary.prepare norm.polynomial depth
      match bdy.2 with
      | .clear clear =>
          let comp := Comparison.prepare norm bdy.1.paths clear
          let wh := factor comp
          assertTrue s!"{label}: winding={wh.winding} expected={expectedWinding}"
            (wh.winding == expectedWinding)
          assertTrue s!"{label}: insideDeg={wh.inside.degree} expected={expectedInDeg}"
            (wh.inside.degree == expectedInDeg)
          assertTrue s!"{label}: zeroMult={norm.zeroMultiplicity} expected={expectedZeroMult}"
            (norm.zeroMultiplicity == expectedZeroMult)
          -- Verify exact Wiener-Hopf factorization at sample nonzero point z = 3
          let zSample : Canonical := 3
          let lhs := wh.extension.embed (source.eval zSample)
          let rhs := wh.extension.embed (zPow wh.winding zSample) * wh.evalMinus zSample * wh.evalPlus zSample
          assertTrue s!"{label}: WH pointwise identity at z=3" (decide (lhs = rhs))
          match solve comp forcing with
          | @ForcedOutcome.compatible _ _ _ _ _ _ Scalar _ _ emb inPoly _ _ dims sol =>
              let kerDim := dims.kernelDim
              let cokerDim := dims.cokerDim
              let uSol := sol.particular
              let kerSeq := sol.kernelSeq
              assertTrue s!"{label}: kerDim={kerDim} expected={expectedKer}" (kerDim == expectedKer)
              assertTrue s!"{label}: cokerDim={cokerDim} expected={expectedCoker}" (cokerDim == expectedCoker)
              let mapped := Map.map emb norm.polynomial
              let kCoords : Vec Scalar kerDim := vectorOfFn fun i => emb (i.val + 1)
              for n in [0, 1, 2, 3, 4, 5] do
                let rSol := toeplitzRow mapped norm.poleOrder uSol n
                let rAff := toeplitzRow mapped norm.poleOrder (fun m => uSol m + kerSeq kCoords m) n
                let gVal := emb (Purelib.Data.List.getD forcing n 0)
                assertTrue s!"{label}: equation n={n}" (decide (rSol = gVal) && decide (rAff = gVal))
              let tailStart := forcing.length - norm.poleOrder
              for dt in [0, 1, 2] do
                let t := tailStart + dt
                let tailVal := applyPoly inPoly uSol t
                assertTrue s!"{label}: decaying tail t={t}" (decide (tailVal = 0))
              Purelib.System.IO.println
                s!"PASS [{label}]: w={wh.winding} inDeg={wh.inside.degree} ker={kerDim} coker={cokerDim}"
          | @ForcedOutcome.obstructed .. =>
              throw (IO.userError s!"FAIL [{label}]: expected compatible, got obstructed")
      | .contact .. => throw (IO.userError s!"FAIL [{label}]: unexpected unit-circle contact")
      | .inconclusive .. => throw (IO.userError s!"FAIL [{label}]: inconclusive circle clearance")

/-- Helper to check a certified compatibility obstruction (`cokerDim > 0`, nonzero complementary coords). -/
private def checkObstructed (label : String) (source : LaurentPolynomial) (depth : Nat)
    (expectedWinding : Int) (expectedKer expectedCoker : Nat)
    (forcing : List Canonical) : IO Unit := do
  match source.prepare with
  | .zero _ => throw (IO.userError s!"FAIL [{label}]: zero symbol")
  | .normalized norm =>
      let bdy := Boundary.prepare norm.polynomial depth
      match bdy.2 with
      | .clear clear =>
          let comp := Comparison.prepare norm bdy.1.paths clear
          let wh := factor comp
          assertTrue s!"{label}: winding={wh.winding} expected={expectedWinding}"
            (wh.winding == expectedWinding)
          match solve comp forcing with
          | @ForcedOutcome.obstructed _ _ _ _ _ _ Scalar _ _ _ _ kerDim cokerDim _ _ _ _ _ cokerCoords _ _ =>
              assertTrue s!"{label}: kerDim={kerDim} expected={expectedKer}" (kerDim == expectedKer)
              assertTrue s!"{label}: cokerDim={cokerDim} expected={expectedCoker}" (cokerDim == expectedCoker)
              assertTrue s!"{label}: cokerCoords nonzero" (!(@isZeroVec Scalar _ _ cokerDim cokerCoords))
              Purelib.System.IO.println
                s!"PASS [{label}]: obstructed w={wh.winding} ker={kerDim} coker={cokerDim}"
          | @ForcedOutcome.compatible .. =>
              throw (IO.userError s!"FAIL [{label}]: expected obstructed, got compatible")
      | .contact .. => throw (IO.userError s!"FAIL [{label}]: unexpected unit-circle contact")
      | .inconclusive .. => throw (IO.userError s!"FAIL [{label}]: inconclusive circle clearance")

/-- Run all Milestone B1 executable regression checks. -/
public def run : IO Unit := do
  -- 1. Constant positive-index symbol f(z) = 2 z⁻¹ (w = -1, index = +1, ker = 0, coker = 1)
  let symConstInv : LaurentPolynomial := ⟨[⟨2, .negative 0⟩]⟩
  checkCompatible "b1-1a-const-zinv-compat" symConstInv 0 (-1) 0 0 0 1 [0, 4, 6]
  checkObstructed "b1-1b-const-zinv-obstructed" symConstInv 0 (-1) 0 1 [1, 4]

  -- 2. Positive-degree positive-index symbol f(z) = 1 - 2 z⁻¹ = z⁻¹(z - 2) (w = -1, index = +1, ker = 0, coker = 1)
  -- For g = [-1, 2], backward solve gives uPart = [-1, 0, ...], matching startup row (T_f uPart)_0 = -1;
  -- for g = [1, 2], the startup compatibility condition fails with nonzero complementary coordinate.
  let symOutInv : LaurentPolynomial := ⟨[⟨1, .nonnegative 0⟩, ⟨-2, .negative 0⟩]⟩
  checkCompatible "b1-2a-outside-zinv-compat" symOutInv 5 (-1) 0 0 0 1 [-1, 2]
  checkObstructed "b1-2b-outside-zinv-obstructed" symOutInv 5 (-1) 0 1 [1, 2]

  -- 3. Negative-index symbol f(z) = z - 1/2 (pole = 0, w = +1, index = -1, ker = 1, coker = 0)
  let symInside : LaurentPolynomial := ⟨[⟨1, .nonnegative 1⟩, ⟨⟨-(1 : Rational) / 2, 0⟩, .nonnegative 0⟩]⟩
  checkCompatible "b1-3-inside-linear-ker1" symInside 5 1 1 0 1 0 [1, 2, 3]

  -- 4. Zero-root compensation symbol f(z) = z(z - 2) = z² - 2z (pole = 0, zeroMult = 1, w = +1, ker = 1, coker = 0)
  let symZeroComp : LaurentPolynomial := ⟨[⟨1, .nonnegative 2⟩, ⟨-2, .nonnegative 1⟩]⟩
  checkCompatible "b1-4-zero-root-compensation" symZeroComp 5 1 1 1 1 0 [3, -1, 4]

  -- 5. Zero-index symbol f(z) = z⁻¹(z - 1/2) = 1 - (1/2) z⁻¹ (pole = 1, inDeg = 1, w = 0, ker = 0, coker = 0)
  let symZeroIdx : LaurentPolynomial := ⟨[⟨1, .nonnegative 0⟩, ⟨⟨-(1 : Rational) / 2, 0⟩, .negative 0⟩]⟩
  checkCompatible "b1-5-zero-index-unique" symZeroIdx 5 0 1 0 0 0 [5, 2, -1]

  -- 6. Repeated-root nonzero-index symbol f(z) = z⁻¹(z - 1/2)² = z - 1 + (1/4) z⁻¹
  -- (pole = 1, inDeg = 2, w = +1, index = -1, ker = 1, coker = 0)
  let symRepRoot : LaurentPolynomial :=
    ⟨[⟨1, .nonnegative 1⟩, ⟨-1, .nonnegative 0⟩, ⟨⟨(1 : Rational) / 4, 0⟩, .negative 0⟩]⟩
  checkCompatible "b1-6-repeated-root-ker1" symRepRoot 6 1 2 0 1 0 [2, -1, 3]

  Purelib.System.IO.println "ALL B1 WIENER-HOPF AND FORCED TOEPLITZ CHECKS PASSED."

end TestPurelib.Polynomial.Laurent.WienerHopf

end
