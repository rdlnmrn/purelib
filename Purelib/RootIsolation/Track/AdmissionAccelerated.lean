module
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.GCD
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Newton.Basic
public import Purelib.Polynomial.Dense.Rational.Bezout.Basic
public import Purelib.RootIsolation.State.WindingOne.Admission
public import Purelib.RootIsolation.State.WindingOne.Basic
public import Purelib.RootIsolation.Track.Basic

/-!
# Admission-accelerated winding-one tracks

Progressive dyadic-rounded Newton iteration proposes small candidate boxes
around an isolated root, and direct Bézout side clearance (`Admission.check`)
certifies strict nesting, diagonal accuracy and winding four without computing
a bivariate axis-elimination resultant. Any inconclusive finite attempt
delegates to the original total track.
-/

namespace Purelib.RootIsolation.Track.AdmissionAccelerated

open Purelib.Data.Gaussian.Basic (Canonical value)
open Purelib.Data.Rat.Fraction (Rational normalize)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Polynomial.Dense.Basic (DensePolynomial RationalPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Newton.Basic (newtonCenter)
open Purelib.Polynomial.Dense.Rational.Bezout.Basic (Proposal)
open Purelib.RootIsolation.State.WindingOne
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

/-- Compute the positive power-of-two denominator `2^bits` in constant integer time. -/
public def dyadicDenomPos (bits : Nat) : { d : Nat // 0 < d } :=
  ⟨2 ^ bits, Nat.pow_pos (by decide)⟩

/-- Round a rational number to the nearest multiple of `1 / denom` using integer division. -/
public def roundToDenom (q : Rational) (denom : { d : Nat // 0 < d }) : Rational :=
  let numScaled : Int := q.num * (denom.val : Int)
  let denInt : Int := (q.den : Int)
  let rounded : Int := (2 * numScaled + denInt) / (2 * denInt)
  normalize ⟨rounded, denom.val, denom.property⟩

/-- Compute normalized Bézout cofactor proposals from the extended Euclidean algorithm. -/
public def proposedCofactors (p q : RationalPolynomial) : Proposal :=
  let result := Purelib.Polynomial.Dense.GCD.extendedGCD p q
  let inverse := result.gcd.leadingCoeff⁻¹
  ⟨DensePolynomial.scale inverse result.left, DensePolynomial.scale inverse result.right⟩

/-- Build four-side Bézout proposal data for `Admission.check` on a rational box. -/
public def admissionData (p : CoefficientPolynomial) (box : Box) : Admission.Data :=
  ⟨fun side => some (proposedCofactors (side.real p box) (side.imaginary p box)), []⟩

/-- Run fixed-precision Newton warmup steps starting from an initial Gaussian center. -/
private def newtonWarmup (p : CoefficientPolynomial) (denom : { d : Nat // 0 < d }) :
    Nat → Canonical → Canonical
  | 0, z => z
  | steps + 1, z =>
      let next := value (newtonCenter p z)
      newtonWarmup p denom steps ⟨roundToDenom next.re denom, roundToDenom next.im denom⟩

/-- Run quadratic-convergence Newton with progressive precision doubling up to `targetBits`. -/
private def newtonProgressive (p : CoefficientPolynomial) (targetBits : Nat) :
    Nat → Nat → Canonical → Canonical
  | 0, _, z => z
  | fuel + 1, currentBits, z =>
      let nextBits := min targetBits (2 * currentBits)
      let denom := dyadicDenomPos nextBits
      let first := value (newtonCenter p z)
      let roundedFirst : Canonical := ⟨roundToDenom first.re denom, roundToDenom first.im denom⟩
      let second := value (newtonCenter p roundedFirst)
      let roundedSecond : Canonical := ⟨roundToDenom second.re denom, roundToDenom second.im denom⟩
      if targetBits ≤ nextBits then roundedSecond
      else newtonProgressive p targetBits fuel nextBits roundedSecond

/-- Certify a concrete candidate box against strict interiority, diagonal bound and `Admission.check`. -/
private def checkCandidateBox (p : CoefficientPolynomial) (ambient : Box)
    (current : WindingOneState p ambient) (epsilon : Rational) (candidate : Box) :
    Option { state : WindingOneState p ambient //
      state.box.StrictInterior current.box ∧ state.box.diagonalSq ≤ epsilon ^ 2 } :=
  if hstrict : current.box.xLower < candidate.xLower ∧ candidate.xUpper < current.box.xUpper ∧
      current.box.yLower < candidate.yLower ∧ candidate.yUpper < current.box.yUpper then
    if hdiag : candidate.diagonalSq ≤ epsilon ^ 2 then
      match Admission.check p ambient candidate (admissionData p candidate) 10 with
      | .accepted accepted =>
          some ⟨accepted.state,
            by rw [accepted.box_eq]; exact ⟨hstrict.1, hstrict.2.1, hstrict.2.2.1, hstrict.2.2.2⟩,
            by rw [accepted.box_eq]; exact hdiag⟩
      | _ => none
    else none
  else none

/-- Attempt to construct a strictly interior accurate winding-one state via Newton and `Admission.check`.

Starts from the current box midpoint with fixed-precision warmup followed by progressive precision doubling, then
checks a small dyadic square around the resulting center. -/
public def tryFastRefine (p : CoefficientPolynomial) (ambient : Box)
    (current : WindingOneState p ambient) (epsilon : Rational) :
    Option { state : WindingOneState p ambient //
      state.box.StrictInterior current.box ∧ state.box.diagonalSq ≤ epsilon ^ 2 } :=
  let width := min (current.box.xUpper - current.box.xLower) (current.box.yUpper - current.box.yLower)
  let targetRadius := min (epsilon / 4) (width / 4)
  let bits := Nat.log2 targetRadius.den - Nat.log2 targetRadius.num.natAbs + 4
  let denom := dyadicDenomPos bits
  let centerDenom := dyadicDenomPos (bits + 2)
  let radius : Rational := normalize ⟨1, denom.val, denom.property⟩
  let midpoint : Canonical :=
    ⟨(current.box.xLower + current.box.xUpper) / 2, (current.box.yLower + current.box.yUpper) / 2⟩
  let warmed := newtonWarmup p (dyadicDenomPos 24) 8 midpoint
  let center := newtonProgressive p (bits + 8) 24 24 warmed
  let cx := roundToDenom center.re centerDenom
  let cy := roundToDenom center.im centerDenom
  if hx : cx - radius ≤ cx + radius then
    if hy : cy - radius ≤ cy + radius then
      checkCandidateBox p ambient current epsilon
        { xLower := cx - radius
          xUpper := cx + radius
          yLower := cy - radius
          yUpper := cy + radius
          x_valid := hx
          y_valid := hy }
    else none
  else none

/-- Wrap any `WindingOneTrack` with admission-accelerated Newton refinement and total fallback.

The initial state is retained unchanged, and every refinement request checks a Newton-proposed dyadic box via
`Admission.check` before falling back to the original total track. -/
@[expose] public def accelerateByAdmission {p : CoefficientPolynomial} {ambient : Box}
    (fallback : WindingOneTrack p ambient) : WindingOneTrack p ambient where
  initial := fallback.initial
  refine current epsilon positive :=
    match tryFastRefine p ambient current epsilon with
    | some found => found.val
    | none => fallback.refine current epsilon positive
  nested current epsilon positive := by
    cases h : tryFastRefine p ambient current epsilon with
    | some found => exact Refinement.StrictInterior.refines found.property.1
    | none => exact fallback.nested current epsilon positive
  strict current epsilon positive := by
    cases h : tryFastRefine p ambient current epsilon with
    | some found => exact found.property.1
    | none => exact fallback.strict current epsilon positive
  accurate current epsilon positive := by
    cases h : tryFastRefine p ambient current epsilon with
    | some found => exact found.property.2
    | none => exact fallback.accurate current epsilon positive

/-- The admission-accelerated track retains its fallback's exact initial state. -/
public theorem accelerateByAdmission_initial {p : CoefficientPolynomial} {ambient : Box}
    (fallback : WindingOneTrack p ambient) :
    (accelerateByAdmission fallback).initial = fallback.initial := rfl

end Purelib.RootIsolation.Track.AdmissionAccelerated
