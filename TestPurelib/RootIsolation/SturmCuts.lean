module

import Purelib.RootIsolation.Sturm.SignTable
import Purelib.Dynamics.Rational.PeriodicCuts
import Purelib.Dynamics.Rational.PeriodThree
import Purelib.Data.List.All
import Purelib.RootIsolation.Winding.BoxCut
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
import Purelib.Polynomial.Clearance.Box.Line.Elimination.Provider
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decision
import TestPurelib.Polynomial.Piecewise

/-! Native checks for irrational cut comparisons, simultaneous sign rows and periodic multipliers. -/

namespace TestPurelib.RootIsolation.SturmCuts

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex (RootSign)
open Purelib.RootIsolation.Sturm
open Purelib.Dynamics.Rational

private def unitToTwo : Interval.Proper.Cell := ⟨⟨1, 2, by decide⟩, by decide⟩

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def cut (p : CoordinatePolynomial) : IO Cut.SingletonCut := do
  let c := unitToTwo
  if h : p.eval c.interval.lower ≠ 0 ∧ p.eval c.interval.upper ≠ 0 ∧ Count.Basic.cellCount2 p c = 2 then
    return ⟨p, c, h.1, h.2.1, h.2.2⟩
  else throw (IO.userError "fixture did not isolate exactly one root")

private def compareCuts : IO Unit := do
  let square : CoordinatePolynomial := ⟨[1, 0, -2]⟩
  let a ← cut square
  let b ← cut ⟨[1, 0, 0, -3]⟩
  let c ← cut ⟨[1, -1, -1]⟩
  let d := Cut.SingletonCut.ofRational (3 / 2)
  check "sqrt(2) < cbrt(3)" (Cut.compare a b == .lt)
  check "cbrt(3) < 3/2" (Cut.compare b d == .lt)
  check "golden ratio > 3/2" (Cut.compare c d == .gt)
  let shifted ← cut (square * ⟨[1, -5]⟩)
  let quartic ← cut ⟨[1, 0, 0, 0, -4]⟩
  check "common sqrt(2) product factor" (Cut.compare a shifted == .eq)
  check "common sqrt(2) quartic factor" (Cut.compare quartic a == .eq)
  match a.bisectTo (ε := 1 / 8) (by decide +kernel) with
  | .exact _ _ _ => throw (IO.userError "irrational root returned as rational")
  | .cut sub _ _ _ =>
    check "refinement preserves the root" (decide (sub.cell.interval.width < 1 / 8) && Cut.compare a sub == .eq)
  match d.bisect with
  | .exact t _ _ => check "rational midpoint" (t == 3 / 2)
  | .cut .. => throw (IO.userError "missed rational midpoint")

private def signRows : IO Unit := do
  let ps : List CoordinatePolynomial := [⟨[1, 0, -2]⟩, ⟨[1, 0, -3]⟩, ⟨[2, -3]⟩]
  let cell := unitToTwo
  if lo : ps.all (fun p => decide (p.eval cell.interval.lower ≠ 0)) = true then
    if hi : ps.all (fun p => decide (p.eval cell.interval.upper ≠ 0)) = true then
      let table := buildSignTable ps cell
        (fun p m => of_decide_eq_true ((Purelib.Data.List.All.all_eq_true.mp lo) p m))
        (fun p m => of_decide_eq_true ((Purelib.Data.List.All.all_eq_true.mp hi) p m))
      let expected : List (List RootSign) :=
        [[.zero, .negative, .negative], [.positive, .negative, .zero], [.positive, .zero, .positive]]
      check "signs at all three product roots" (decide (table.cuts.map CutSample.signs = expected))
      check "signs in all four open gaps" (decide (table.firstSigns :: table.cuts.map CutSample.afterSigns =
        [[-1, -1, -1], [1, -1, -1], [1, -1, 1], [1, 1, 1]]))
    else throw (IO.userError "upper endpoint is singular")
  else throw (IO.userError "lower endpoint is singular")

private def feasible (eqs pos : List CoordinatePolynomial) : IO Bool := do
  let cell := unitToTwo
  let ps := eqs ++ pos
  if lo : ps.all (fun p => decide (p.eval cell.interval.lower ≠ 0)) = true then
    if hi : ps.all (fun p => decide (p.eval cell.interval.upper ≠ 0)) = true then
      let answer := decideSystem eqs pos cell
        (fun p m => of_decide_eq_true ((Purelib.Data.List.All.all_eq_true.mp lo) p m))
        (fun p m => of_decide_eq_true ((Purelib.Data.List.All.all_eq_true.mp hi) p m))
      return @decide _ answer
  throw (IO.userError "sign system fixture has a singular endpoint")

private def systems : IO Unit := do
  let above : CoordinatePolynomial := ⟨[1, 0, -2]⟩
  let below : CoordinatePolynomial := ⟨[-1, 0, 3]⟩
  check "strict inequalities between irrational cuts" (← feasible [] [above, below])
  check "strict inequalities with disjoint positive regions" (!(← feasible [] [-above, -below]))
  check "root of an equality obeys a strict inequality" (← feasible [above] [below])
  check "incompatible equalities" (!(← feasible [above, below] []))
  check "empty family is feasible inside a proper interval" (← feasible [] [])
  check "only the first outer gap is feasible" (← feasible [] [-above])
  check "only the last outer gap is feasible" (← feasible [] [-below])

private def logistic (r : Rational) (k : Nat) : IO (List (RootSign × Bool)) := do
  let f : CoordinatePolynomial := ⟨[-r, r, 0]⟩
  let cell : Interval.Proper.Cell := ⟨⟨-1, 2, by decide⟩, by decide⟩
  let p := OrbitBracket.returnPoly f k
  if ends : p.eval cell.interval.lower ≠ 0 ∧ p.eval cell.interval.upper ≠ 0 then
    let inv := PeriodicCuts.build f k cell ends.1 ends.2
    return inv.cuts.map fun c => (c.stability, c.exactPeriod)
  else throw (IO.userError "logistic return has a boundary zero")

open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Winding.BoxCut (SingletonBox)

private def complexBox (p : CoefficientPolynomial) (box : Box) (proper : box.Proper) (extraCopies : Nat) :
    IO SingletonBox := do
  if h : p.isZero = false ∧ 0 < p.natDegree then
    let elim := Elimination.Axis.Separated.separatedAxisEliminationCertificate p h.1 h.2
    let lines := Clearance.Box.Line.Elimination.Provider.AxisClearances.canonical elim
    if hz : elim.vertical.eval box.xLower ≠ 0 ∧ elim.vertical.eval box.xUpper ≠ 0 ∧
        elim.horizontal.eval box.yLower ≠ 0 ∧ elim.horizontal.eval box.yUpper ≠ 0 then
      let clear := Clearance.Box.Boundary.Lines.boundaryOfLines
        (lines.vertical box _ hz.1) (lines.vertical box _ hz.2.1)
        (lines.horizontal box _ hz.2.2.1) (lines.horizontal box _ hz.2.2.2)
      if one : Winding.Box.Basic.quadrupledBoxWinding p box = 4 then
        match Dense.Gaussian.Squarefree.Decision.squarefreeOutcome p h.1 with
        | .coprime sf => return SingletonBox.ofPower sf ⟨box, proper, clear, one⟩ extraCopies
        | .commonDivisor _ => throw (IO.userError "fixture radical has a repeated root")
      else throw (IO.userError "expected winding four for the fixture radical")
    else throw (IO.userError "fixture side crosses an axis eliminant root")
  else throw (IO.userError "expected nonconstant fixture polynomial")

private def complexRoots : IO Unit := do
  let quadratic : CoefficientPolynomial := ⟨[1, 0, 2]⟩
  let upper : Box := ⟨-1/2, 1/2, 1, 2, by decide +kernel, by decide⟩
  let lower : Box := ⟨-1/2, 1/2, -2, -1, by decide +kernel, by decide⟩
  let repeated ← complexBox quadratic upper ⟨by decide +kernel, by decide +kernel⟩ 1
  let conjugate ← complexBox quadratic lower ⟨by decide +kernel, by decide +kernel⟩ 1
  let mixedBox : Box := ⟨-1/3, 2/3, 1, 5/3, by decide +kernel, by decide +kernel⟩
  let mixed ← complexBox (quadratic * ⟨[1, -1]⟩) mixedBox ⟨by decide +kernel, by decide +kernel⟩ 0
  check "same non-real root of different polynomials" (decide (repeated.SameBox mixed))
  check "conjugate roots are distinct boxes" (!decide (conjugate.SameBox mixed))
  let first := SingletonBox.ofGaussian ⟨0, 0⟩
  let second := SingletonBox.ofGaussian ⟨1/2, 0⟩
  check "overlapping boxes around different Gaussian roots" (!decide (first.SameBox second))
  for c in [repeated, conjugate] do
    check "repeated quadratic raw winding" (decide (Winding.Box.Basic.quadrupledBoxWinding c.poly c.box = 8))
    check "repeated quadratic multiplicity" (c.multiplicity == 2)
    check "common factor at a non-real root" (c.isZeroAt (quadratic * ⟨[1, -1]⟩))
    check "unrelated polynomial at a non-real root" (!c.isZeroAt ⟨[1, -1]⟩)
  let (x, y) := Purelib.RootIsolation.Winding.BoxCut.toCoordinateCuts repeated
  let (_, negativeY) := Purelib.RootIsolation.Winding.BoxCut.toCoordinateCuts conjugate
  check "zero real part of a nonreal repeated root" (x.compareRat 0 == .eq)
  check "positive and negative square-root coordinates"
    (y.evalSign ⟨[1, 0, -2]⟩ == .zero && y.compareRat 0 == .gt &&
      negativeY.evalSign ⟨[1, 0, -2]⟩ == .zero && negativeY.compareRat 0 == .lt)
  match repeated.quadrisect with
  | .exact .. => throw (IO.userError "returned a Gaussian-rational square root of -2")
  | .narrowed step =>
    let sub := step.refined
    check "halved sides and preserved double root"
      (decide (sub.box.widthX ≤ upper.widthX / 2 ∧ sub.box.widthY ≤ upper.widthY / 2) && sub.multiplicity == 2)
  let sub := (repeated.refineTo (ε := 1/4) (by decide +kernel)).refined
  check "requested tolerance in both coordinates" (decide (sub.box.widthX < 1/4 ∧ sub.box.widthY < 1/4))
  let cubic : CoefficientPolynomial := ⟨[1, 0, 0, -2]⟩
  let top : Box := ⟨-1, -1/4, 1, 3/2, by decide +kernel, by decide +kernel⟩
  let bottom : Box := ⟨-1, -1/4, -3/2, -1, by decide +kernel, by decide +kernel⟩
  let a ← complexBox cubic top ⟨by decide +kernel, by decide +kernel⟩ 0
  let d ← complexBox cubic bottom ⟨by decide +kernel, by decide +kernel⟩ 0
  check "simple conjugate cube roots"
    (a.multiplicity == 1 && d.multiplicity == 1 && a.isZeroAt cubic && d.isZeroAt cubic)
  let point : Purelib.Data.Gaussian.Basic.Canonical := ⟨3/2, -1⟩
  match (SingletonBox.ofGaussian point).quadrisect with
  | .exact root .. => check "exact Gaussian midpoint" (decide (point = root))
  | .narrowed _ => throw (IO.userError "missed an exact Gaussian midpoint")

/-- Exercise the complete sign vectors and exact return-period classifications. -/
public def run : IO Unit := do
  compareCuts
  complexRoots
  signRows
  systems
  let fixed ← logistic (5 / 2) 1
  check "repelling and attracting fixed points" (decide (fixed = [(.positive, true), (.negative, true)]))
  let neutral ← logistic 3 1
  check "neutral fixed point" (decide (neutral = [(.positive, true), (.zero, true)]))
  let returns ← logistic (16 / 5) 2
  check "two attracting points of least period two"
    (decide (returns.filter Prod.snd = [(.negative, true), (.negative, true)]))
  check "all four second-iterate fixed points" (returns.length == 4)
  let orb4 := PeriodThree.quad29Over16_algebraicPeriod4
  check "quad29Over16 algebraic period-4 orbit is repelling"
    (decide (PeriodicCuts.orbitStability orb4 = .positive))
  check "quad29Over16 algebraic period-4 orbit has exact period 4"
    (PeriodicCuts.orbitExactPeriod orb4)
  TestPurelib.Polynomial.Piecewise.check

end TestPurelib.RootIsolation.SturmCuts

/-- Run the native Sturm-cut regressions. -/
public def main : IO Unit := TestPurelib.RootIsolation.SturmCuts.run
