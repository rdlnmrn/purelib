module

import Purelib.Dynamics.Rational.Discriminant
import Purelib.Dynamics.Rational.Stability

/-!
# Regressions for hyperbolic rational brackets, Sturm uniqueness, and persistence

Checks:
1. Quantified `HyperbolicBracket.cauchyIndex2_eq_two` and `HyperbolicBracket.unique_rat_root`.
2. Quantified `HyperbolicBracket.persist` preserving bracket, hyperbolic kind, and Sturm count.
3. Concrete verification on `logistic383_attracting3` and `logistic383_repelling3`.
-/

namespace TestPurelib.Dynamics.Rational.Stability

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Rational.BracketCycle (absDiff)
open Purelib.Dynamics.Rational.Covering (iterPoly)
open Purelib.Dynamics.Rational.Discriminant
  (logistic383_attracting3 logistic383_repelling3)
open Purelib.Dynamics.Rational.OrbitBracket (returnPoly)
open Purelib.Dynamics.Rational.Stability (HyperbolicBracket ratAbs)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic

/-- Quantified Sturm uniqueness contract for every `HyperbolicBracket P n`. -/
theorem hyperbolic_sturm_contract {P : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n) :
    Sturm.cauchyIndex2 (derivative (returnPoly P n)) (returnPoly P n)
      hb.orb.bracket.lower hb.orb.bracket.upper = 2 :=
  hb.cauchyIndex2_eq_two

/-- Quantified rational-root uniqueness inside any `HyperbolicBracket P n`. -/
theorem hyperbolic_unique_root_contract {P : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n) {x y : Rational}
    (hx : hb.orb.bracket.Contains x) (hy : hb.orb.bracket.Contains y)
    (hrx : (returnPoly P n).eval x = 0) (hry : (returnPoly P n).eval y = 0) :
    x = y :=
  hb.unique_rat_root hx hy hrx hry

/-- Quantified persistence contract preserving isolating bracket, stability kind,
clearance margin `gamma - deltaD`, and Sturm count `2` (directly against the endpoint
return magnitudes, with no auxiliary `cEnd` parameter). -/
theorem hyperbolic_persist_contract {P Ptilde : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n) (deltaD eta : Rational)
    (hDeltaLt : deltaD < hb.gamma)
    (hPertLo : absDiff ((iterPoly Ptilde n).eval hb.orb.bracket.lower)
      ((iterPoly P n).eval hb.orb.bracket.lower) <
      ratAbs ((returnPoly P n).eval hb.orb.bracket.lower))
    (hPertHi : absDiff ((iterPoly Ptilde n).eval hb.orb.bracket.upper)
      ((iterPoly P n).eval hb.orb.bracket.upper) <
      ratAbs ((returnPoly P n).eval hb.orb.bracket.upper))
    (hPertDeriv : ∀ x : Rational, hb.orb.bracket.Contains x →
      absDiff ((derivative (iterPoly Ptilde n)).eval x)
        ((derivative (iterPoly P n)).eval x) ≤ deltaD)
    (hLowerFloor : ∀ d : Nat, 0 < d → d < n → ∀ x : Rational, hb.orb.bracket.Contains x →
      eta ≤ ratAbs ((returnPoly P d).eval x))
    (hPertLower : ∀ d : Nat, 0 < d → d < n → ∀ x : Rational, hb.orb.bracket.Contains x →
      absDiff ((iterPoly Ptilde d).eval x) ((iterPoly P d).eval x) < eta) :
    let res := hb.persist deltaD eta hDeltaLt hPertLo hPertHi
      hPertDeriv hLowerFloor hPertLower
    res.1.orb.bracket = hb.orb.bracket ∧ res.1.kind = hb.kind ∧
      Sturm.cauchyIndex2 (derivative (returnPoly Ptilde n)) (returnPoly Ptilde n)
        res.1.orb.bracket.lower res.1.orb.bracket.upper = 2 := by
  intro res
  exact ⟨res.2.1, res.2.2.1, res.1.cauchyIndex2_eq_two⟩

/-- Runtime verification of hyperbolic kinds and disjointness on `logistic383`. -/
public def check : IO Unit := do
  let att := logistic383_attracting3
  let rep := logistic383_repelling3
  unless att.kind == .attracting do
    throw (IO.userError "logistic383_attracting3 expected kind .attracting")
  unless rep.kind == .posRepelling do
    throw (IO.userError "logistic383_repelling3 expected kind .posRepelling")
  unless att.orb.bracket.upper < rep.orb.bracket.lower do
    throw (IO.userError "logistic383 attracting and repelling brackets must be disjoint")

end TestPurelib.Dynamics.Rational.Stability
