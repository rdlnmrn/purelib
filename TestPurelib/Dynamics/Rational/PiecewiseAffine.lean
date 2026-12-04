module

import Purelib.Dynamics.Rational.PiecewiseAffine

/-!
# Regressions for piecewise-affine exact-`ℚ` dynamics (Route B)

Checks:
1. Quantified `connectThreeCycle_exactOrbit` and `connectThreeCycle_exactSharkovsky`
   contracts yielding exact literal `x ∈ ℚ` periodic orbits with minimal period.
2. Concrete `threeCycleMap` (`0 ↦ 1/2 ↦ 1 ↦ 0`) and `tentMap` exact rational orbits
   of periods `1, 2, 3, 4, 5, 6, 7`.
3. `sawtoothMap` literal-`ℚ` Fibonacci entropy (`fib (k + 2)`) and finite-horizon
   Li–Yorke pairs.
-/

namespace TestPurelib.Dynamics.Rational.PiecewiseAffine

open Purelib.Data.Function (iterateMap)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Interval.Entropy (fib)
open Purelib.Dynamics.Rational.BracketCycle (absDiff)
open Purelib.Dynamics.Rational.PiecewiseAffine (PiecewiseMap)
open Purelib.Dynamics.Rational.PiecewiseAffine.PiecewiseMap

/-- Quantified exact-`ℚ` Period-Three contract for arbitrary `a < b < c` in `ℚ`. -/
theorem connectThreeCycle_contract (a b c : Rational) (hab : a < b) (hbc : b < c)
    (n : Nat) (hn : 0 < n) :
    let orb := connectThreeCycle_exactOrbit a b c hab hbc n hn
    iterateMap (connectThreeCycle a b c hab hbc).eval n orb.point = orb.point ∧
      ∀ d : Nat, 0 < d → d < n →
        iterateMap (connectThreeCycle a b c hab hbc).eval d orb.point ≠ orb.point :=
  ⟨(connectThreeCycle_exactOrbit a b c hab hbc n hn).fixed,
   (connectThreeCycle_exactOrbit a b c hab hbc n hn).minimal⟩

/-- Quantified general exact-`ℚ` Period-Three contract for arbitrary disjoint piecewise-affine
maps (zero slope hypotheses). -/
theorem piecewise_periodThree_exact_contract (f : PiecewiseMap) (iA iB : Fin f.m)
    (gap : Rational) (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (n : Nat) (hn : 0 < n) :
    let orb := piecewise_periodThree_exact f iA iB gap hGap hDisj hAB hBA hBB n hn
    iterateMap f.eval n orb.point = orb.point ∧
      ∀ d : Nat, 0 < d → d < n → iterateMap f.eval d orb.point ≠ orb.point :=
  ⟨(piecewise_periodThree_exact f iA iB gap hGap hDisj hAB hBA hBB n hn).fixed,
   (piecewise_periodThree_exact f iA iB gap hGap hDisj hAB hBA hBB n hn).minimal⟩

/-- Concrete Fibonacci cardinality check for `sawtoothMap` at `k = 5` (`fib 7 = 13`). -/
theorem sawtoothMap_entropy_5 : (sawtoothMap_separatedFamily 5).points.length = 13 := by
  rw [sawtoothMap_separatedFamily_length 5]
  decide

/-- Runtime verification of exact rational orbits of periods `1..7` for `threeCycleMap`
and `tentMap`, plus `sawtoothMap` entropy and finite-horizon Li–Yorke pair. -/
public def check : IO Unit := do
  for n in [1, 2, 3, 4, 5, 6, 7] do
    if hn : 0 < n then
      let orb := threeCycleMap_orbit n hn
      unless iterateMap threeCycleMap.eval n orb.point = orb.point do
        throw (IO.userError s!"threeCycleMap period {n}: exact fixed-point equality failed")
      for d in List.range n do
        if 0 < d then
          if iterateMap threeCycleMap.eval d orb.point = orb.point then
            throw (IO.userError s!"threeCycleMap period {n}: non-minimal at d={d}")
      let torb := tentMap_orbit n hn
      unless iterateMap tentMap.eval n torb.point = torb.point do
        throw (IO.userError s!"tentMap period {n}: exact fixed-point equality failed")
      for d in List.range n do
        if 0 < d then
          if iterateMap tentMap.eval d torb.point = torb.point then
            throw (IO.userError s!"tentMap period {n}: non-minimal at d={d}")
  let fam := sawtoothMap_separatedFamily 4
  unless fam.points.length = fib 6 do
    throw (IO.userError "sawtoothMap separated family k=4 length mismatch")
  let ly := sawtoothMap_finiteHorizonLiYorke (1 / 10) (by decide) 2
  for s in [0, 1] do
    let da := absDiff (iterateMap sawtoothMap.eval (ly.approachTime s) ly.x)
      (iterateMap sawtoothMap.eval (ly.approachTime s) ly.y)
    let dd := absDiff (iterateMap sawtoothMap.eval (ly.divergeTime s) ly.x)
      (iterateMap sawtoothMap.eval (ly.divergeTime s) ly.y)
    unless da < 1 / 10 do
      throw (IO.userError s!"sawtoothMap Li-Yorke stage {s}: failed proximity")
    unless 1 / 3 ≤ dd do
      throw (IO.userError s!"sawtoothMap Li-Yorke stage {s}: failed separation")
  for n in [1, 2, 3, 4, 5] do
    if hn : 0 < n then
      let sorb := sawtoothMap_orbit n hn
      unless iterateMap sawtoothMap.eval n sorb.point = sorb.point do
        throw (IO.userError s!"sawtoothMap period {n}: exact fixed-point equality failed")
      for d in List.range n do
        if 0 < d then
          if iterateMap sawtoothMap.eval d sorb.point = sorb.point then
            throw (IO.userError s!"sawtoothMap period {n}: non-minimal at d={d}")

end TestPurelib.Dynamics.Rational.PiecewiseAffine
