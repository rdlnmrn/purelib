module

import Purelib.Examples.Dynamics.Interval.ThreeCycle.Validated
import Purelib.Examples.Dynamics.Interval.LogisticThreeCycle.Input
import Purelib.RootIsolation.Real.Bank
import Purelib.RootIsolation.Real.TotalBank
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Geometric.SignBracket
import Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket
import Purelib.Examples.Dynamics.Interval.ThreeCycle

/-!
# Executable acceptance regressions for constructive period three

Exercises raw-input invalidity certificates, computed quadratic/cubic/reflected-cubic/
logistic orbits, persistent joint and split CCL cursor requests, coarse-overlap vs.
derived-floor separation exposure, repeated-root multiplicity preservation, and
wrong-conjugate preimage rejection.
-/

namespace TestPurelib.Dynamics.Interval.PeriodThreeRuntime

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.RootIsolation.Real (TotalRealBank isolateTotal)
open Purelib.Dynamics.Interval
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Examples.Dynamics.Interval.LogisticThreeCycle

/-- Check whether `prefixWord` is a concrete prefix of `fullWord`. -/
private def isPrefixBool (prefixWord fullWord : List Bool) : Bool :=
  match prefixWord, fullWord with
  | [], _ => true
  | _ :: _, [] => false
  | a :: restA, b :: restB => a == b && isPrefixBool restA restB

/-- Verify that an `OrbitSeparation` has a positive gap and exposes `gap / 2` at its derived sampling floors. -/
private def verifySeparation {first second : CoherentNamed} (label : String)
    (sep : OrbitSeparation first second) : IO Unit := do
  unless 0 < sep.gap do
    throw (IO.userError s!"{label}: separation gap is not positive")
  unless 0 < sep.squaredAllowance do
    throw (IO.userError s!"{label}: squared allowance is not positive")
  unless 0 < sep.projectiveAccuracy 4 do
    throw (IO.userError s!"{label}: projective accuracy is not positive")
  match sep.order with
  | .inl strict =>
    let paid := Strict.paidReadings strict
    let s1 := (Name.Sampling.approximation first.name).sample paid.firstSide.floor
    let s2 := (Name.Sampling.approximation second.name).sample paid.secondSide.floor
    unless strict.gap / 2 ≤ s2.re - s1.re do
      throw (IO.userError s!"{label}: forward paid sampling floors did not expose half the gap")
  | .inr strict =>
    let paid := Strict.paidReadings strict
    let s1 := (Name.Sampling.approximation second.name).sample paid.firstSide.floor
    let s2 := (Name.Sampling.approximation first.name).sample paid.secondSide.floor
    unless strict.gap / 2 ≤ s2.re - s1.re do
      throw (IO.userError s!"{label}: reverse paid sampling floors did not expose half the gap")

/-- Verify repeated, looser, tighter, and split persistent CCL cursor requests on a saved `PeriodicOrbit`. -/
private def verifyPersistent {input : Input} {period : Nat} {positive : 0 < period}
    (label : String) (orbit : PeriodicOrbit input period positive) : IO Unit := do
  let s0 := OrbitCursor.initial orbit
  let s1 := s0.request 1 (by decide) 1
  let s2 := s1.request 1 (by decide) 1
  let s3 := s2.request 2 (by decide) 1
  let s4 := s3.request (1 / 2) (by decide) 1
  let s5 := s4.requestBase (1 / 2) (by decide) 1
  let s6 := s5.requestCoordinate ⟨0, Nat.zero_lt_succ period⟩ (1 / 2) (by decide) 1
  let w0 := s0.baseWord
  let w1 := s1.baseWord
  let w2 := s2.baseWord
  let w3 := s3.baseWord
  let w4 := s4.baseWord
  let w5 := s5.baseWord
  let w6 := s6.baseWord
  unless w0.length = 0 ∧ w1.length = 1 ∧ w2.length = 2 ∧ w3.length = 3 ∧ w4.length = 4 ∧
      w5.length = 5 ∧ w6.length = 5 do
    throw (IO.userError s!"{label}: unexpected base CCL word lengths")
  unless isPrefixBool w0 w1 && isPrefixBool w1 w2 && isPrefixBool w2 w3 &&
      isPrefixBool w3 w4 && isPrefixBool w4 w5 && w5 == w6 do
    throw (IO.userError s!"{label}: base CCL prefix was not preserved across requests")
  let c0 := s0.coordinateWord ⟨0, Nat.zero_lt_succ period⟩
  let c4 := s4.coordinateWord ⟨0, Nat.zero_lt_succ period⟩
  let c5 := s5.coordinateWord ⟨0, Nat.zero_lt_succ period⟩
  let c6 := s6.coordinateWord ⟨0, Nat.zero_lt_succ period⟩
  unless c0.length = 0 ∧ c4.length = 4 ∧ c5 == c4 ∧ c6.length = 5 ∧
      isPrefixBool c4 c6 do
    throw (IO.userError s!"{label}: coordinate 0 prefix/split persistence failed")
  let c1_4 := s4.coordinateWord ⟨1, Nat.succ_lt_succ positive⟩
  let c1_5 := s5.coordinateWord ⟨1, Nat.succ_lt_succ positive⟩
  let c1_6 := s6.coordinateWord ⟨1, Nat.succ_lt_succ positive⟩
  unless c1_4.length = 4 ∧ c1_5 == c1_4 ∧ c1_6 == c1_4 do
    throw (IO.userError s!"{label}: split request mutated an unrelated orbit coordinate")
  match BaseCursor.box? s1.baseCursor, BaseCursor.box? s4.baseCursor with
  | none, none => pure ()
  | some outer, some inner =>
    unless inner.diagonalSq ≤ (1 / 2 : Rational) ^ 2 &&
        outer.xLower ≤ inner.xLower && inner.xUpper ≤ outer.xUpper &&
        outer.yLower ≤ inner.yLower && inner.yUpper ≤ outer.yUpper do
      throw (IO.userError s!"{label}: nested winding box failed refinement or accuracy")
  | _, _ => throw (IO.userError s!"{label}: box presence changed across requests")

/-- Verify all raw-input invalidity certificates (`n = 0`, repeated cycle entries) and valid pass. -/
public def checkRawInvalidity : IO Unit := do
  match checkRaw 0 quadratic
      (exactChannel (-1)) (exactChannel 0) (exactChannel 1)
      (exactOwner (-1)) (exactOwner 0) (exactOwner 1)
      (exactReal (-1))
      (exactHornerStep quadratic (-1) 0 quadratic_cycle.1)
      (exactHornerStep quadratic 0 1 quadratic_cycle.2.1)
      (exactHornerStep quadratic 1 (-1) quadratic_cycle.2.2) with
  | .invalidPeriodZero _ => pure ()
  | _ => throw (IO.userError "checkRaw did not reject period 0 with invalidPeriodZero")
  let zeroPoly : Basic.CoefficientPolynomial := ⟨[0]⟩
  let zeroStep :
      NamedEquivalent (Horner.polynomialEval (gaussianTable zeroPoly) (exactChannel 0)).name (exactChannel 0).name :=
    exactHornerStep zeroPoly 0 0 (by decide)
  match checkRaw 2 zeroPoly (exactChannel 0) (exactChannel 0) (exactChannel 0)
      (exactOwner 0) (exactOwner 0) (exactOwner 0)
      (exactReal 0)
      zeroStep zeroStep zeroStep with
  | .repeatedFirstSecond _ => pure ()
  | _ => throw (IO.userError "checkRaw did not reject repeated purported three-cycle 0 -> 0 -> 0 -> 0")
  match checkRaw 2 quadratic
      (exactChannel (-1)) (exactChannel 0) (exactChannel 1)
      (exactOwner (-1)) (exactOwner 0) (exactOwner 1)
      (exactReal (-1))
      (exactHornerStep quadratic (-1) 0 quadratic_cycle.1)
      (exactHornerStep quadratic 0 1 quadratic_cycle.2.1)
      (exactHornerStep quadratic 1 (-1) quadratic_cycle.2.2) with
  | .valid _ _ => pure ()
  | _ => throw (IO.userError "checkRaw rejected valid quadratic input")

/-- Verify computed quadratic periods 1, 2, 3, persistent requests, and coarse-overlap vs. derived-floor separation. -/
public def checkQuadraticPeriods : IO Unit := do
  let orb1 := quadraticOrbit 1 (by decide)
  match orb1.admission.multiplicity? with
  | some m =>
    unless 1 ≤ m do
      throw (IO.userError "quadratic period 1 lost positive root multiplicity")
  | none => throw (IO.userError "quadratic period 1 did not use isolated root admission")
  verifyPersistent "quadratic-period-1" orb1

  let orb2 := quadraticOrbit 2 (by decide)
  match orb2.admission.multiplicity? with
  | some m =>
    unless 1 ≤ m do
      throw (IO.userError "quadratic period 2 lost positive root multiplicity")
  | none => throw (IO.userError "quadratic period 2 did not use isolated root admission")
  let sep2 := orb2.separation 1 (by decide) (by decide)
  verifySeparation "quadratic-period-2-step-1" sep2
  verifyPersistent "quadratic-period-2" orb2
  -- Demonstrate coarse overlapping reading radius followed by derived sufficient sampling accuracy.
  let coarse0 := (Name.Sampling.approximation (orb2.orbit.read ⟨0, by decide⟩).name).sample 0
  let coarse1 := (Name.Sampling.approximation (orb2.orbit.read ⟨1, by decide⟩).name).sample 0
  let coarseRadius : Rational := (coarse0.re - coarse1.re) * (coarse0.re - coarse1.re) + 2
  unless coarse0.re - coarseRadius < coarse1.re + coarseRadius ∧
      coarse1.re - coarseRadius < coarse0.re + coarseRadius do
    throw (IO.userError "coarse observation balls did not overlap as constructed")
  verifySeparation "quadratic-period-2-after-coarse-overlap" sep2

  let orb3 := quadraticOrbit 3 (by decide)
  match orb3.admission with
  | .cycleOwner _ _ => pure ()
  | _ => throw (IO.userError "quadratic period 3 did not reuse original three-cycle owner")
  verifySeparation "quadratic-period-3-step-1" (orb3.separation 1 (by decide) (by decide))
  verifySeparation "quadratic-period-3-step-2" (orb3.separation 2 (by decide) (by decide))
  verifyPersistent "quadratic-period-3" orb3

/-- Verify computed quadratic period 4 (`Q_4` has degree 16; itinerary `A B B B`). -/
public def checkQuadraticPeriodFour : IO Unit := do
  let orb4 := quadraticOrbit 4 (by decide)
  match orb4.admission.multiplicity? with
  | some m =>
    unless 1 ≤ m do
      throw (IO.userError "quadratic period 4 lost positive root multiplicity")
  | none => throw (IO.userError "quadratic period 4 did not use isolated root admission")
  verifySeparation "quadratic-period-4-step-1" (orb4.separation 1 (by decide) (by decide))
  verifySeparation "quadratic-period-4-step-2" (orb4.separation 2 (by decide) (by decide))
  verifySeparation "quadratic-period-4-step-3" (orb4.separation 3 (by decide) (by decide))
  verifySeparation "quadratic-period-4-pair-1-2" (orb4.pairwiseSeparation ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
  verifySeparation "quadratic-period-4-pair-1-3" (orb4.pairwiseSeparation ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
  verifySeparation "quadratic-period-4-pair-2-3" (orb4.pairwiseSeparation ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
  verifyPersistent "quadratic-period-4" orb4

/-- Verify cubic (forward, critical point touches upper boundary), reflected cubic (reverse), and logistic orbits. -/
public def checkCubicReflectedAndLogistic : IO Unit := do
  let c1 := cubicOrbit 1 (by decide)
  verifyPersistent "cubic-period-1" c1
  let c3 := cubicOrbit 3 (by decide)
  verifySeparation "cubic-period-3-step-1" (c3.separation 1 (by decide) (by decide))
  verifySeparation "cubic-period-3-step-2" (c3.separation 2 (by decide) (by decide))
  verifyPersistent "cubic-period-3" c3

  let r1 := reflectedCubicOrbit 1 (by decide)
  verifyPersistent "reflected-cubic-period-1" r1
  let r3 := reflectedCubicOrbit 3 (by decide)
  verifySeparation "reflected-cubic-period-3-step-1" (r3.separation 1 (by decide) (by decide))
  verifySeparation "reflected-cubic-period-3-step-2" (r3.separation 2 (by decide) (by decide))
  verifyPersistent "reflected-cubic-period-3" r3

  let l1 := logisticOrbit 1 (by decide)
  verifyPersistent "logistic-period-1" l1
  let l2 := logisticOrbit 2 (by decide)
  verifySeparation "logistic-period-2-step-1" (l2.separation 1 (by decide) (by decide))
  verifyPersistent "logistic-period-2" l2
  let l3 := logisticOrbit 3 (by decide)
  verifySeparation "logistic-period-3-step-1" (l3.separation 1 (by decide) (by decide))
  verifySeparation "logistic-period-3-step-2" (l3.separation 2 (by decide) (by decide))
  verifySeparation "logistic-period-3-pair-1-2" (l3.pairwiseSeparation ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
  verifyPersistent "logistic-period-3" l3

/-- Verify repeated-root multiplicity preservation on `(x² - 1)²` and wrong-conjugate rejection for `√2` in `x² - 2`. -/
public def checkRepeatedRootAndWrongConjugate : IO Unit := do
  -- 1. Repeated root: `(x^2 - 1)^2 = x^4 - 2x^2 + 1` on `[0, 2]`.
  let repeatedDense : Basic.CoordinatePolynomial := ⟨[1, 0, -2, 0, 1]⟩
  let repeatedGaussian := Map.Gaussian.gaussianPolynomial repeatedDense
  have repeatedNonzero : repeatedGaussian.isZero = false := by decide
  match Purelib.RootIsolation.Real.tryIsolate repeatedGaussian ⟨0, 2, by decide⟩ with
  | none => throw (IO.userError "1D real-root bank failed on (x^2-1)^2")
  | some bank =>
    match bank.sites with
    | [site] =>
      unless site.multiplicity = 2 do
        throw (IO.userError s!"1D real-root bank expected multiplicity 2 for (x^2-1)^2 at 1, got {site.multiplicity}")
    | other =>
      throw (IO.userError s!"1D real-root bank expected 1 site in [0, 2] for (x^2-1)^2, got {other.length}")
  let totalRepeated := isolateTotal repeatedGaussian repeatedNonzero ⟨0, 2, by decide⟩ none 2000
  match totalRepeated.sites with
  | [site] =>
    unless site.multiplicity = 2 do
      throw (IO.userError s!"TotalRealBank expected multiplicity 2 for (x^2-1)^2 at 1, got {site.multiplicity}")
  | other =>
    throw (IO.userError s!"TotalRealBank expected 1 site in [0, 2] for (x^2-1)^2, got {other.length}")

  -- 2. Wrong conjugate rejection: `A(x) = x^2 - 2`, target `t = +√2` in `[1, 2]`, scan `A(x)` on `[-2, 2]`.
  let quadDense : Basic.CoordinatePolynomial := ⟨[1, 0, -2]⟩
  let quadGaussian := Map.Gaussian.gaussianPolynomial quadDense
  have quadDegPos : 0 < quadGaussian.natDegree := by decide
  have quadNonzero : quadGaussian.isZero = false := by decide
  let sqrtTwoBracket : Rat.Interval.SignBracket.Bracket quadDense.eval :=
    ⟨⟨1, 2, by decide⟩, by decide, by decide⟩
  let sqrtTwoChannel := Geometric.SignBracket.channel sqrtTwoBracket
  let sqrtTwoRoot := Residual.SignBracket.rootOwner quadDense sqrtTwoBracket quadDegPos
  let sqrtTwoOwner : Sidecar sqrtTwoChannel := Sidecar.ofRoot sqrtTwoRoot
  let sqrtTwoReal := Geometric.SignBracket.real sqrtTwoBracket
  let totalQuad := isolateTotal quadGaussian quadNonzero ⟨-2, 2, by decide⟩ none 2000
  unless totalQuad.sites.length = 2 do
    throw (IO.userError s!"expected 2 conjugate sites in x^2 - 2 bank, got {totalQuad.sites.length}")
  let matched := totalQuad.sites.filter fun s =>
    match (Sidecar.compareOrder s.owner sqrtTwoOwner s.real sqrtTwoReal).order with
    | .inl _ => true
    | .inr _ => false
  match matched with
  | [selected] =>
    let sample := (Name.Sampling.approximation selected.channel.name).sample 1
    unless 0 < sample.re ∧ sample.re ≤ 2 do
      throw (IO.userError "accepted preimage of +sqrt(2) did not lie in (0, 2]")
  | other =>
    throw (IO.userError s!"expected wrong conjugate -sqrt(2) rejected (1 accepted), got {other.length}")

end TestPurelib.Dynamics.Interval.PeriodThreeRuntime
