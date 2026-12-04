module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.FTA.Squarefree.Input
public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Data.Rat.Interval.SignBracket
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.RootIsolation.Real.SlopeHorner
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
import Purelib.Polynomial.Clearance.Box.Line.Bezout
import Purelib.Polynomial.Clearance.Box.Line.Path
import Purelib.Polynomial.Dense.Gaussian.Path.Axis
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Rational.Bezout.GCD
import Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Geometry.Rational.Affine.Axis
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.RootIsolation.Track.Newton.Refinement
import Purelib.RootIsolation.FTA.Positive.Input
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Sign.Jump
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.Ring

/-!
# Fast real-axis winding-one tracks without global axis elimination

Constructs certified `WindingOneState` boxes and shrinking `WindingOneTrack`
refiners directly from 1D rational sign brackets using per-edge Euclidean GCD
clearances and raw box winding. Global separated-Sylvester elimination is only
referenced inside the unreachable fallback branch of `refine`, so it is never
evaluated at runtime on real roots of any degree.
-/

public section

namespace Purelib.RootIsolation.Real.WindingTrack

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.CoordinateTaylor (ofCoordinate)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct inv_mul_cancel mul_inv_cancel
  div_mul_cancel_of_ne mul_assoc mul_one_direct)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Gaussian.Path.Axis (verticalPathReal verticalPathImag
  horizontalPathReal horizontalPathImag)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Provenance

/-- Restrict a vertical line clearance from an ambient box to a refined subbox. -/
private def restrictVertical {p : CoefficientPolynomial} {ambient box : Box} {x : Rational}
    (refines : box.Refines ambient) (c : Line.Basic.VerticalLineClearance p ambient x) :
    Line.Basic.VerticalLineClearance p box x where
  bound := c.bound
  positive := c.positive
  lower := fun y hLo hHi => c.lower y (refines.2.2.1.trans hLo) (hHi.trans refines.2.2.2)

/-- Restrict a horizontal line clearance from an ambient box to a refined subbox. -/
private def restrictHorizontal {p : CoefficientPolynomial} {ambient box : Box} {y : Rational}
    (refines : box.Refines ambient) (c : Line.Basic.HorizontalLineClearance p ambient y) :
    Line.Basic.HorizontalLineClearance p box y where
  bound := c.bound
  positive := c.positive
  lower := fun x hLo hHi => c.lower x (refines.1.trans hLo) (hHi.trans refines.2.1)

/-- Try certifying vertical-line clearance at `x` via 1D Euclidean GCD. -/
def tryVerticalClearance (p : CoefficientPolynomial) (ambient : Box) (x : Rational) :
    Option (Line.Basic.VerticalLineClearance p ambient x) :=
  let pr := verticalPathReal p x
  let pi := verticalPathImag p x
  let g := Dense.GCD.extendedGCD pr pi
  if hNz : g.gcd.isZero = false then
    if hDeg : g.gcd.natDegree = 0 then
      some (Line.Bezout.verticalOfCoprime p ambient x
        (Dense.Rational.Bezout.certificateOfConstantGCD pr pi hNz hDeg))
    else none
  else none

/-- Try certifying horizontal-line clearance at `y` via 1D Euclidean GCD. -/
def tryHorizontalClearance (p : CoefficientPolynomial) (ambient : Box) (y : Rational) :
    Option (Line.Basic.HorizontalLineClearance p ambient y) :=
  let pr := horizontalPathReal p y
  let pi := horizontalPathImag p y
  let g := Dense.GCD.extendedGCD pr pi
  if hNz : g.gcd.isZero = false then
    if hDeg : g.gcd.natDegree = 0 then
      some (Line.Bezout.horizontalOfCoprime p ambient y
        (Dense.Rational.Bezout.certificateOfConstantGCD pr pi hNz hDeg))
    else none
  else none

/-- Square lower bound from a strictly positive or strictly negative rational interval enclosure. -/
private theorem sq_ge_of_pos_bound {a x : Rational} (hPos : 0 < a) (hLe : a ≤ x) :
    a * a ≤ x * x :=
  mul_le_mul_direct hLe hLe hPos.le (hPos.le.trans hLe)

/-- Square lower bound from a strictly negative upper bound `x ≤ a < 0`. -/
private theorem sq_ge_of_neg_bound {a x : Rational} (hNeg : a < 0) (hLe : x ≤ a) :
    a * a ≤ x * x := by
  have hPosA : 0 < -a := by
    have h := neg_lt_neg_direct hNeg
    have e : -(0 : Rational) = 0 := by decide
    rwa [e] at h
  have hLeNeg : -a ≤ -x := neg_le_neg_direct hLe
  have hSq := mul_le_mul_direct hLeNeg hLeNeg hPosA.le (hPosA.le.trans hLeNeg)
  have e1 : (-a) * (-a) = a * a := by ring1
  have e2 : (-x) * (-x) = x * x := by ring1
  rwa [e1, e2] at hSq

/-- Recursively certify pair clearance `bound ≤ R(t)^2 + S(t)^2` on `I` via `SlopeHorner.centeredEnclosure`
(zero `extendedGCD` calls). -/
private def trySegmentClearance (R S : CoordinatePolynomial) :
    Nat → (I : Bounds) → Option (Clearance.Pair.Basic.Certificate R S I)
  | depth, I =>
    let encR := SlopeHorner.centeredEnclosure R I
    if hRPos : 0 < encR.lower then
      some
        { bound := encR.lower * encR.lower
          positive := mul_pos_direct hRPos hRPos
          lower := fun t ht => by
            have hVal := (SlopeHorner.centeredEnclosure_contains R ht).1
            have hR2 : encR.lower * encR.lower ≤ R.eval t ^ 2 := by
              have e : R.eval t ^ 2 = R.eval t * R.eval t := by ring1
              rw [e]
              exact sq_ge_of_pos_bound hRPos hVal
            have hS2 : 0 ≤ S.eval t ^ 2 := sq_nonneg_direct (S.eval t)
            have hSum := add_le_add_direct hR2 hS2
            have e0 : encR.lower * encR.lower + 0 = encR.lower * encR.lower := by ring1
            rwa [e0] at hSum }
    else if hRNeg : encR.upper < 0 then
      some
        { bound := encR.upper * encR.upper
          positive := by
            have hPos : 0 < -encR.upper := by
              have h := neg_lt_neg_direct hRNeg
              have e : -(0 : Rational) = 0 := by decide
              rwa [e] at h
            have hSq := mul_pos_direct hPos hPos
            have e : (-encR.upper) * (-encR.upper) = encR.upper * encR.upper := by ring1
            rwa [e] at hSq
          lower := fun t ht => by
            have hVal := (SlopeHorner.centeredEnclosure_contains R ht).2
            have hR2 : encR.upper * encR.upper ≤ R.eval t ^ 2 := by
              have e : R.eval t ^ 2 = R.eval t * R.eval t := by ring1
              rw [e]
              exact sq_ge_of_neg_bound hRNeg hVal
            have hS2 : 0 ≤ S.eval t ^ 2 := sq_nonneg_direct (S.eval t)
            have hSum := add_le_add_direct hR2 hS2
            have e0 : encR.upper * encR.upper + 0 = encR.upper * encR.upper := by ring1
            rwa [e0] at hSum }
    else
      let encS := SlopeHorner.centeredEnclosure S I
      if hSPos : 0 < encS.lower then
        some
          { bound := encS.lower * encS.lower
            positive := mul_pos_direct hSPos hSPos
            lower := fun t ht => by
              have hVal := (SlopeHorner.centeredEnclosure_contains S ht).1
              have hS2 : encS.lower * encS.lower ≤ S.eval t ^ 2 := by
                have e : S.eval t ^ 2 = S.eval t * S.eval t := by ring1
                rw [e]
                exact sq_ge_of_pos_bound hSPos hVal
              have hR2 : 0 ≤ R.eval t ^ 2 := sq_nonneg_direct (R.eval t)
              have hSum := add_le_add_direct hR2 hS2
              have e0 : 0 + encS.lower * encS.lower = encS.lower * encS.lower := by ring1
              rwa [e0] at hSum }
      else if hSNeg : encS.upper < 0 then
        some
          { bound := encS.upper * encS.upper
            positive := by
              have hPos : 0 < -encS.upper := by
                have h := neg_lt_neg_direct hSNeg
                have e : -(0 : Rational) = 0 := by decide
                rwa [e] at h
              have hSq := mul_pos_direct hPos hPos
              have e : (-encS.upper) * (-encS.upper) = encS.upper * encS.upper := by ring1
              rwa [e] at hSq
            lower := fun t ht => by
              have hVal := (SlopeHorner.centeredEnclosure_contains S ht).2
              have hS2 : encS.upper * encS.upper ≤ S.eval t ^ 2 := by
                have e : S.eval t ^ 2 = S.eval t * S.eval t := by ring1
                rw [e]
                exact sq_ge_of_neg_bound hSNeg hVal
              have hR2 : 0 ≤ R.eval t ^ 2 := sq_nonneg_direct (R.eval t)
              have hSum := add_le_add_direct hR2 hS2
              have e0 : 0 + encS.upper * encS.upper = encS.upper * encS.upper := by ring1
              rwa [e0] at hSum }
      else
        match depth with
        | 0 => none
        | d + 1 =>
          let m := (I.lower + I.upper) / 2
          have hm := SlopeHorner.midpoint_mem I
          match trySegmentClearance R S d ⟨I.lower, m, hm.1⟩,
              trySegmentClearance R S d ⟨m, I.upper, hm.2⟩ with
          | some cL, some cR =>
            some
              { bound := min cL.bound cR.bound
                positive := Basic.lt_min cL.positive cR.positive
                lower := fun t ht => by
                  if hLe : t ≤ m then
                    exact (Basic.min_le_left cL.bound cR.bound).trans (cL.lower t ⟨ht.1, hLe⟩)
                  else
                    have hGe : m ≤ t := (lt_of_not_ge_direct hLe).le
                    exact (Basic.min_le_right cL.bound cR.bound).trans (cR.lower t ⟨hGe, ht.2⟩) }
          | _, _ => none

/-- Convert a pair clearance on `verticalPathReal`/`verticalPathImag` into a `VerticalLineClearance`. -/
private def verticalOfPairCert (p : CoefficientPolynomial) (ambient : Box) (x : Rational)
    (cert : Clearance.Pair.Basic.Certificate
      (verticalPathReal p x)
      (verticalPathImag p x)
      ⟨ambient.yLower, ambient.yUpper, ambient.y_valid⟩) :
    Line.Basic.VerticalLineClearance p ambient x where
  bound := cert.bound
  positive := cert.positive
  lower := fun y hLo hHi => by
    have h := cert.lower y ⟨hLo, hHi⟩
    simp only [verticalPathReal, verticalPathImag,
      Components.eval_pathReal, Components.eval_pathImag,
      Axis.line_vertical] at h
    have e : (p.eval (point x y)).re ^ 2 +
        (p.eval (point x y)).im ^ 2 =
        Canonical.normSq (p.eval (point x y)) := by
      unfold Canonical.normSq
      ring1
    rwa [e] at h

/-- Convert a pair clearance on `horizontalPathReal`/`horizontalPathImag` into a `HorizontalLineClearance`. -/
private def horizontalOfPairCert (p : CoefficientPolynomial) (ambient : Box) (y : Rational)
    (cert : Clearance.Pair.Basic.Certificate
      (horizontalPathReal p y)
      (horizontalPathImag p y)
      ⟨ambient.xLower, ambient.xUpper, ambient.x_valid⟩) :
    Line.Basic.HorizontalLineClearance p ambient y where
  bound := cert.bound
  positive := cert.positive
  lower := fun x hLo hHi => by
    have h := cert.lower x ⟨hLo, hHi⟩
    simp only [horizontalPathReal, horizontalPathImag,
      Components.eval_pathReal, Components.eval_pathImag,
      Axis.line_horizontal] at h
    have e : (p.eval (point x y)).re ^ 2 +
        (p.eval (point x y)).im ^ 2 =
        Canonical.normSq (p.eval (point x y)) := by
      unfold Canonical.normSq
      ring1
    rwa [e] at h

/-- Evaluate `signJump 1 (a * b)` for strictly positive or strictly negative factors. -/
private theorem signJump_one_of_pos {x : Rational} (hx : 0 < x) :
    (Data.Rat.Sign.Jump.signJump 1 x : Int) = 0 := by
  unfold Data.Rat.Sign.Jump.signJump
  rw [Data.Rat.Sign.Basic.sign_of_pos (by decide : (0 : Rational) < 1),
    Data.Rat.Sign.Basic.sign_of_pos hx]
  decide

/-- Evaluate `signJump 1 x` for strictly negative `x`. -/
private theorem signJump_one_of_neg {x : Rational} (hx : x < 0) :
    (Data.Rat.Sign.Jump.signJump 1 x : Int) = 2 := by
  unfold Data.Rat.Sign.Jump.signJump
  rw [Data.Rat.Sign.Basic.sign_of_pos (by decide : (0 : Rational) < 1),
    Data.Rat.Sign.Basic.sign_of_neg hx]
  decide

/-- Pure-`Prop` proof that `quadrupledBoxWinding p box = 4` from opposite vertical real signs and
opposite horizontal imaginary signs matching positive slope (`L < 0, R > 0, B < 0, T > 0`) or
negative slope (`L > 0, R < 0, B > 0, T < 0`). Zero runtime Sturm or GCD work! -/
private theorem quadrupledBoxWinding_eq_four_of_edgeSigns
    (p : CoefficientPolynomial) (box : Box) (proper : box.xLower < box.xUpper ∧ box.yLower < box.yUpper)
    (left : Line.Basic.VerticalLineClearance p box box.xLower)
    (right : Line.Basic.VerticalLineClearance p box box.xUpper)
    (bottom : Line.Basic.HorizontalLineClearance p box box.yLower)
    (top : Line.Basic.HorizontalLineClearance p box box.yUpper)
    (edgeSigns :
      ((∀ y, box.yLower ≤ y → y ≤ box.yUpper → (p.eval ⟨box.xLower, y⟩).re < 0) ∧
       (∀ y, box.yLower ≤ y → y ≤ box.yUpper → 0 < (p.eval ⟨box.xUpper, y⟩).re) ∧
       (∀ x, box.xLower ≤ x → x ≤ box.xUpper → (p.eval ⟨x, box.yLower⟩).im < 0) ∧
       (∀ x, box.xLower ≤ x → x ≤ box.xUpper → 0 < (p.eval ⟨x, box.yUpper⟩).im)) ∨
      ((∀ y, box.yLower ≤ y → y ≤ box.yUpper → 0 < (p.eval ⟨box.xLower, y⟩).re) ∧
       (∀ y, box.yLower ≤ y → y ≤ box.yUpper → (p.eval ⟨box.xUpper, y⟩).re < 0) ∧
       (∀ x, box.xLower ≤ x → x ≤ box.xUpper → 0 < (p.eval ⟨x, box.yLower⟩).im) ∧
       (∀ x, box.xLower ≤ x → x ≤ box.xUpper → (p.eval ⟨x, box.yUpper⟩).im < 0))) :
    Winding.Box.Basic.quadrupledBoxWinding p box = 4 := by
  have hBotC := bottom.toPathCertificate
  have hTopC := top.toPathCertificate
  have hRightC := right.toPathCertificate
  have hLeftC := left.toPathCertificate
  rw [Winding.Box.Basic.quadrupledBoxWinding_eq]
  simp only [Dense.Gaussian.Path.Box.Sides.horizontalEdge, Dense.Gaussian.Path.Box.Sides.verticalEdge,
    Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding,
    Dense.Rational.Pair.Path.Basic.PolynomialEdge.ofLine,
    Components.pathParts_eq]
  rcases edgeSigns with ⟨hL, hR, hB, hT⟩ | ⟨hL, hR, hB, hT⟩
  · have botZero := CauchyIndex.HalfPlane.zero_of_negative_imag hBotC proper.1 (fun x hx => by
      simp only [Components.eval_pathImag, Axis.line_horizontal]
      exact hB x hx.1 hx.2)
    have topIncZero := CauchyIndex.HalfPlane.zero_of_positive_imag hTopC proper.1 (fun x hx => by
      simp only [Components.eval_pathImag, Axis.line_horizontal]
      exact hT x hx.1 hx.2)
    dsimp only at botZero topIncZero
    have rightF := CauchyIndex.HalfPlane.formula_of_positive_real hRightC proper.2 (fun y hy => by
      simp only [Components.eval_pathReal, Axis.line_vertical]
      exact hR y hy.1 hy.2)
    have leftIncF := CauchyIndex.HalfPlane.formula_of_negative_real hLeftC proper.2 (fun y hy => by
      simp only [Components.eval_pathReal, Axis.line_vertical]
      exact hL y hy.1 hy.2)
    have leftF := leftIncF.reverse
    unfold CauchyIndex.HalfPlane.Formula at rightF leftF
    simp only [Components.eval_pathReal, Components.eval_pathImag,
      Axis.line_vertical] at rightF leftF
    have hRBotNeg : (p.eval (point box.xUpper box.yLower)).re * (p.eval (point box.xUpper box.yLower)).im < 0 :=
      mul_neg_of_pos_of_neg_direct (hR box.yLower le_rfl box.y_valid) (hB box.xUpper box.x_valid le_rfl)
    have hRTopPos : 0 < (p.eval (point box.xUpper box.yUpper)).re * (p.eval (point box.xUpper box.yUpper)).im :=
      mul_pos_direct (hR box.yUpper box.y_valid le_rfl) (hT box.xUpper box.x_valid le_rfl)
    have hLTopNeg : (p.eval (point box.xLower box.yUpper)).re * (p.eval (point box.xLower box.yUpper)).im < 0 :=
      mul_neg_of_neg_of_pos_direct (hL box.yUpper box.y_valid le_rfl) (hT box.xLower le_rfl box.x_valid)
    have hLBotPos : 0 < (p.eval (point box.xLower box.yLower)).re * (p.eval (point box.xLower box.yLower)).im := by
      have h1 : 0 < -(p.eval (point box.xLower box.yLower)).re := by
        have h := neg_lt_neg_direct (hL box.yLower le_rfl box.y_valid)
        have e : -(0 : Rational) = 0 := by decide
        rw [e] at h
        exact h
      have h2 : 0 < -(p.eval (point box.xLower box.yLower)).im := by
        have h := neg_lt_neg_direct (hB box.xLower le_rfl box.x_valid)
        have e : -(0 : Rational) = 0 := by decide
        rw [e] at h
        exact h
      have hp := mul_pos_direct h1 h2
      have e : (-(p.eval (point box.xLower box.yLower)).re) * (-(p.eval (point box.xLower box.yLower)).im) =
          (p.eval (point box.xLower box.yLower)).re * (p.eval (point box.xLower box.yLower)).im := by ring1
      rwa [e] at hp
    rw [botZero, rightF, CauchyIndex.Basic.cauchyIndex2_reverse _ _ box.xLower box.xUpper, topIncZero, leftF,
      signJump_one_of_neg hRBotNeg, signJump_one_of_pos hRTopPos,
      signJump_one_of_neg hLTopNeg, signJump_one_of_pos hLBotPos]
    rfl
  · have botZero := CauchyIndex.HalfPlane.zero_of_positive_imag hBotC proper.1 (fun x hx => by
      simp only [Components.eval_pathImag, Axis.line_horizontal]
      exact hB x hx.1 hx.2)
    have topIncZero := CauchyIndex.HalfPlane.zero_of_negative_imag hTopC proper.1 (fun x hx => by
      simp only [Components.eval_pathImag, Axis.line_horizontal]
      exact hT x hx.1 hx.2)
    dsimp only at botZero topIncZero
    have rightF := CauchyIndex.HalfPlane.formula_of_negative_real hRightC proper.2 (fun y hy => by
      simp only [Components.eval_pathReal, Axis.line_vertical]
      exact hR y hy.1 hy.2)
    have leftIncF := CauchyIndex.HalfPlane.formula_of_positive_real hLeftC proper.2 (fun y hy => by
      simp only [Components.eval_pathReal, Axis.line_vertical]
      exact hL y hy.1 hy.2)
    have leftF := leftIncF.reverse
    unfold CauchyIndex.HalfPlane.Formula at rightF leftF
    simp only [Components.eval_pathReal, Components.eval_pathImag,
      Axis.line_vertical] at rightF leftF
    have hRBotNeg : (p.eval (point box.xUpper box.yLower)).re * (p.eval (point box.xUpper box.yLower)).im < 0 :=
      mul_neg_of_neg_of_pos_direct (hR box.yLower le_rfl box.y_valid) (hB box.xUpper box.x_valid le_rfl)
    have hRTopPos : 0 < (p.eval (point box.xUpper box.yUpper)).re * (p.eval (point box.xUpper box.yUpper)).im := by
      have h1 : 0 < -(p.eval (point box.xUpper box.yUpper)).re := by
        have h := neg_lt_neg_direct (hR box.yUpper box.y_valid le_rfl)
        have e : -(0 : Rational) = 0 := by decide
        rw [e] at h
        exact h
      have h2 : 0 < -(p.eval (point box.xUpper box.yUpper)).im := by
        have h := neg_lt_neg_direct (hT box.xUpper box.x_valid le_rfl)
        have e : -(0 : Rational) = 0 := by decide
        rw [e] at h
        exact h
      have hp := mul_pos_direct h1 h2
      have e : (-(p.eval (point box.xUpper box.yUpper)).re) * (-(p.eval (point box.xUpper box.yUpper)).im) =
          (p.eval (point box.xUpper box.yUpper)).re * (p.eval (point box.xUpper box.yUpper)).im := by ring1
      rwa [e] at hp
    have hLTopNeg : (p.eval (point box.xLower box.yUpper)).re * (p.eval (point box.xLower box.yUpper)).im < 0 :=
      mul_neg_of_pos_of_neg_direct (hL box.yUpper box.y_valid le_rfl) (hT box.xLower le_rfl box.x_valid)
    have hLBotPos : 0 < (p.eval (point box.xLower box.yLower)).re * (p.eval (point box.xLower box.yLower)).im :=
      mul_pos_direct (hL box.yLower le_rfl box.y_valid) (hB box.xLower le_rfl box.x_valid)
    rw [botZero, rightF, CauchyIndex.Basic.cauchyIndex2_reverse _ _ box.xLower box.xUpper, topIncZero, leftF,
      signJump_one_of_neg hRBotNeg, signJump_one_of_pos hRTopPos,
      signJump_one_of_neg hLTopNeg, signJump_one_of_pos hLBotPos]
    rfl

/-- Fast GCD-free, Sturm-free `WindingOneState` certification using only `SlopeHorner.centeredEnclosure`. -/
def tryFastWindingOneState (p : CoefficientPolynomial) (ambient box : Box) (refines : box.Refines ambient)
    (proper : box.xLower < box.xUpper ∧ box.yLower < box.yUpper) :
    Option { st : WindingOneState p ambient // st.box = box } :=
  let xBox : Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
  let yBox : Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
  let xAmb : Bounds := ⟨ambient.xLower, ambient.xUpper, ambient.x_valid⟩
  let yAmb : Bounds := ⟨ambient.yLower, ambient.yUpper, ambient.y_valid⟩
  let encL := SlopeHorner.centeredEnclosure (verticalPathReal p box.xLower) yBox
  let encR := SlopeHorner.centeredEnclosure (verticalPathReal p box.xUpper) yBox
  let encB := SlopeHorner.centeredEnclosure (horizontalPathImag p box.yLower) xBox
  let encT := SlopeHorner.centeredEnclosure (horizontalPathImag p box.yUpper) xBox
  let mkState
      (edgeSigns :
        ((∀ y, box.yLower ≤ y → y ≤ box.yUpper → (p.eval ⟨box.xLower, y⟩).re < 0) ∧
         (∀ y, box.yLower ≤ y → y ≤ box.yUpper → 0 < (p.eval ⟨box.xUpper, y⟩).re) ∧
         (∀ x, box.xLower ≤ x → x ≤ box.xUpper → (p.eval ⟨x, box.yLower⟩).im < 0) ∧
         (∀ x, box.xLower ≤ x → x ≤ box.xUpper → 0 < (p.eval ⟨x, box.yUpper⟩).im)) ∨
        ((∀ y, box.yLower ≤ y → y ≤ box.yUpper → 0 < (p.eval ⟨box.xLower, y⟩).re) ∧
         (∀ y, box.yLower ≤ y → y ≤ box.yUpper → (p.eval ⟨box.xUpper, y⟩).re < 0) ∧
         (∀ x, box.xLower ≤ x → x ≤ box.xUpper → 0 < (p.eval ⟨x, box.yLower⟩).im) ∧
         (∀ x, box.xLower ≤ x → x ≤ box.xUpper → (p.eval ⟨x, box.yUpper⟩).im < 0))) :
      Option { st : WindingOneState p ambient // st.box = box } :=
    match trySegmentClearance (verticalPathReal p box.xLower)
            (verticalPathImag p box.xLower) 200 yAmb,
          trySegmentClearance (verticalPathReal p box.xUpper)
            (verticalPathImag p box.xUpper) 200 yAmb,
          trySegmentClearance (horizontalPathReal p box.yLower)
            (horizontalPathImag p box.yLower) 200 xAmb,
          trySegmentClearance (horizontalPathReal p box.yUpper)
            (horizontalPathImag p box.yUpper) 200 xAmb with
    | some cL, some cR, some cB, some cT =>
      let ambL := verticalOfPairCert p ambient box.xLower cL
      let ambR := verticalOfPairCert p ambient box.xUpper cR
      let ambB := horizontalOfPairCert p ambient box.yLower cB
      let ambT := horizontalOfPairCert p ambient box.yUpper cT
      let boxL := restrictVertical refines ambL
      let boxR := restrictVertical refines ambR
      let boxB := restrictHorizontal refines ambB
      let boxT := restrictHorizontal refines ambT
      let boundary := Boundary.Lines.boundaryOfLines boxL boxR boxB boxT
      have hWind : Winding.Box.Basic.quadrupledBoxWinding p box = 4 :=
        quadrupledBoxWinding_eq_four_of_edgeSigns p box proper boxL boxR boxB boxT edgeSigns
      some ⟨{ box := box
              refinesAmbient := refines
              proper := proper
              clearance := boundary
              rawWindingFour := hWind
              ambientLeftClearance := ambL
              ambientRightClearance := ambR
              ambientBottomClearance := ambB
              ambientTopClearance := ambT }, rfl⟩
    | _, _, _, _ => none
  if hPos : encL.upper < 0 ∧ 0 < encR.lower ∧ encB.upper < 0 ∧ 0 < encT.lower then
    mkState (Or.inl ⟨
      fun y h1 h2 => by
        have h := (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).2.trans_lt hPos.1
        simp only [verticalPathReal, Components.eval_pathReal,
          Axis.line_vertical] at h
        exact h,
      fun y h1 h2 => by
        have h := hPos.2.1.trans_le (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).1
        simp only [verticalPathReal, Components.eval_pathReal,
          Axis.line_vertical] at h
        exact h,
      fun x h1 h2 => by
        have h := (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).2.trans_lt hPos.2.2.1
        simp only [horizontalPathImag, Components.eval_pathImag,
          Axis.line_horizontal] at h
        exact h,
      fun x h1 h2 => by
        have h := hPos.2.2.2.trans_le (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).1
        simp only [horizontalPathImag, Components.eval_pathImag,
          Axis.line_horizontal] at h
        exact h⟩)
  else if hNeg : 0 < encL.lower ∧ encR.upper < 0 ∧ 0 < encB.lower ∧ encT.upper < 0 then
    mkState (Or.inr ⟨
      fun y h1 h2 => by
        have h := hNeg.1.trans_le (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).1
        simp only [verticalPathReal, Components.eval_pathReal,
          Axis.line_vertical] at h
        exact h,
      fun y h1 h2 => by
        have h := (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).2.trans_lt hNeg.2.1
        simp only [verticalPathReal, Components.eval_pathReal,
          Axis.line_vertical] at h
        exact h,
      fun x h1 h2 => by
        have h := hNeg.2.2.1.trans_le (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).1
        simp only [horizontalPathImag, Components.eval_pathImag,
          Axis.line_horizontal] at h
        exact h,
      fun x h1 h2 => by
        have h := (SlopeHorner.centeredEnclosure_contains _ ⟨h1, h2⟩).2.trans_lt hNeg.2.2.2
        simp only [horizontalPathImag, Components.eval_pathImag,
          Axis.line_horizontal] at h
        exact h⟩)
  else none

/-- Try certifying a `WindingOneState p ambient` on `box` using only four 1D edge GCDs and raw box winding. -/
def tryWindingOneState (p : CoefficientPolynomial) (ambient box : Box) (refines : box.Refines ambient) :
    Option { st : WindingOneState p ambient // st.box = box } :=
  if hProper : box.xLower < box.xUpper ∧ box.yLower < box.yUpper then
    match tryVerticalClearance p ambient box.xLower,
        tryVerticalClearance p ambient box.xUpper,
        tryHorizontalClearance p ambient box.yLower,
        tryHorizontalClearance p ambient box.yUpper with
    | some left, some right, some bottom, some top =>
      if hWind : Winding.Box.Basic.quadrupledBoxWinding p box = 4 then
        let boundary := Boundary.Lines.boundaryOfLines
          (restrictVertical refines left) (restrictVertical refines right)
          (restrictHorizontal refines bottom) (restrictHorizontal refines top)
        some ⟨{ box := box
                refinesAmbient := refines
                proper := hProper
                clearance := boundary
                rawWindingFour := hWind
                ambientLeftClearance := left
                ambientRightClearance := right
                ambientBottomClearance := bottom
                ambientTopClearance := top }, rfl⟩
      else none
    | _, _, _, _ => none
  else none

/-- Fast GCD-free, Sturm-free loop halving `yH` to build an initial `WindingOneState` straddling the real axis. -/
private def tryBuildInitialFast (p : CoefficientPolynomial) (xL xU : Rational) (xLt : xL < xU)
    (yH : Rational) (yPos : 0 < yH) :
    Nat → Option (Σ box : Box,
      PLift (box.xLower = xL ∧ box.xUpper = xU ∧ box.yLower < 0 ∧ 0 < box.yUpper) ×
        WindingOneState p box)
  | 0 => none
  | tries + 1 =>
    have negYLt : -yH < 0 := by
      have h := neg_lt_neg_direct yPos
      have e : -(0 : Rational) = 0 := by decide
      rwa [e] at h
    let box : Box := ⟨xL, xU, -yH, yH, xLt.le, (negYLt.trans yPos).le⟩
    match tryFastWindingOneState p box box (Box.refines_refl box) ⟨xLt, negYLt.trans yPos⟩ with
    | some st => some ⟨box, ⟨⟨rfl, rfl, negYLt, yPos⟩, st.val⟩⟩
    | none =>
      let yNext := yH / 2
      have yNextPos : 0 < yNext := div_pos_direct yPos (by decide)
      tryBuildInitialFast p xL xU xLt yNext yNextPos tries

/-- GCD/Sturm fallback loop halving `yH` to build an initial `WindingOneState` straddling the real axis. -/
private def tryBuildInitialGCD (p : CoefficientPolynomial) (xL xU : Rational) (xLt : xL < xU)
    (yH : Rational) (yPos : 0 < yH) :
    Nat → Option (Σ box : Box,
      PLift (box.xLower = xL ∧ box.xUpper = xU ∧ box.yLower < 0 ∧ 0 < box.yUpper) ×
        WindingOneState p box)
  | 0 => none
  | tries + 1 =>
    have negYLt : -yH < 0 := by
      have h := neg_lt_neg_direct yPos
      have e : -(0 : Rational) = 0 := by decide
      rwa [e] at h
    let box : Box := ⟨xL, xU, -yH, yH, xLt.le, (negYLt.trans yPos).le⟩
    match tryVerticalClearance p box xL, tryVerticalClearance p box xU with
    | some left, some right =>
      match tryHorizontalClearance p box (-yH), tryHorizontalClearance p box yH with
      | some bottom, some top =>
        if hWind : Winding.Box.Basic.quadrupledBoxWinding p box = 4 then
          have hProper : box.xLower < box.xUpper ∧ box.yLower < box.yUpper :=
            ⟨xLt, negYLt.trans yPos⟩
          let boundary := Boundary.Lines.boundaryOfLines left right bottom top
          let st : WindingOneState p box :=
            { box := box
              refinesAmbient := Box.refines_refl box
              proper := hProper
              clearance := boundary
              rawWindingFour := hWind
              ambientLeftClearance := left
              ambientRightClearance := right
              ambientBottomClearance := bottom
              ambientTopClearance := top }
          some ⟨box, ⟨⟨rfl, rfl, negYLt, yPos⟩, st⟩⟩
        else
          let yNext := yH / 2
          have yNextPos : 0 < yNext := div_pos_direct yPos (by decide)
          tryBuildInitialGCD p xL xU xLt yNext yNextPos tries
      | _, _ =>
        let yNext := yH / 2
        have yNextPos : 0 < yNext := div_pos_direct yPos (by decide)
        tryBuildInitialGCD p xL xU xLt yNext yNextPos tries
    | _, _ => none

/-- Try building an initial `WindingOneState` box straddling the real axis over `[xL, xU]` by halving `yH`. -/
def tryBuildInitial (p : CoefficientPolynomial) (xL xU : Rational) (xLt : xL < xU)
    (yH : Rational) (yPos : 0 < yH) (tries : Nat) :
    Option (Σ box : Box,
      PLift (box.xLower = xL ∧ box.xUpper = xU ∧ box.yLower < 0 ∧ 0 < box.yUpper) ×
        WindingOneState p box) :=
  match tryBuildInitialFast p xL xU xLt yH yPos tries with
  | some fast => some fast
  | none => tryBuildInitialGCD p xL xU xLt yH yPos tries

/-- Pure 1D rational bisection loop shrinking a sign bracket strictly inside `(xLo, xHi)` to `width^2 ≤ target`. -/
private def shrinkBracket {g : Rational → Rational} (xLo xHi target : Rational) :
    Nat → Bracket g → Option (Bracket g)
  | 0, b =>
    if xLo < b.interval.lower && b.interval.upper < xHi && b.interval.width ^ 2 ≤ target then
      some b
    else none
  | fuel + 1, b =>
    if xLo < b.interval.lower && b.interval.upper < xHi && b.interval.width ^ 2 ≤ target then
      some b
    else shrinkBracket xLo xHi target fuel b.bisect

/-- Inner `yH`-halving loop once vertical edge clearances at `xL` and `xU` are certified. -/
private def tryShrinkBoxY {p : CoefficientPolynomial} {ambient : Box}
    (current : WindingOneState p ambient) (xL xU eps : Rational)
    (xLt : xL < xU) (xLoLt : current.box.xLower < xL) (xHiLt : xU < current.box.xUpper)
    (left : Line.Basic.VerticalLineClearance p ambient xL)
    (right : Line.Basic.VerticalLineClearance p ambient xU) :
    Nat → (yH : Rational) → (0 < yH) →
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 }
  | 0, _, _ => none
  | tries + 1, yH, yPos =>
    have negYLt : -yH < 0 := by
      have h := neg_lt_neg_direct yPos
      have e : -(0 : Rational) = 0 := by decide
      rwa [e] at h
    let box : Box := ⟨xL, xU, -yH, yH, xLt.le, (negYLt.trans yPos).le⟩
    if hY : current.box.yLower < -yH ∧ yH < current.box.yUpper then
      if hDiag : box.diagonalSq ≤ eps ^ 2 then
        have hStrict : box.StrictInterior current.box := ⟨xLoLt, xHiLt, hY.1, hY.2⟩
        have hRef : box.Refines ambient :=
          (Box.Refinement.StrictInterior.refines hStrict).trans current.refinesAmbient
        match tryHorizontalClearance p ambient (-yH), tryHorizontalClearance p ambient yH with
        | some bottom, some top =>
          if hWind : Winding.Box.Basic.quadrupledBoxWinding p box = 4 then
            let boundary := Boundary.Lines.boundaryOfLines
              (restrictVertical hRef left) (restrictVertical hRef right)
              (restrictHorizontal hRef bottom) (restrictHorizontal hRef top)
            let next : WindingOneState p ambient :=
              { box := box
                refinesAmbient := hRef
                proper := ⟨xLt, negYLt.trans yPos⟩
                clearance := boundary
                rawWindingFour := hWind
                ambientLeftClearance := left
                ambientRightClearance := right
                ambientBottomClearance := bottom
                ambientTopClearance := top }
            some ⟨next, hStrict, hDiag⟩
          else
            tryShrinkBoxY current xL xU eps xLt xLoLt xHiLt left right tries (yH / 2)
              (div_pos_direct yPos (by decide))
        | _, _ =>
          tryShrinkBoxY current xL xU eps xLt xLoLt xHiLt left right tries (yH / 2)
            (div_pos_direct yPos (by decide))
      else
        tryShrinkBoxY current xL xU eps xLt xLoLt xHiLt left right tries (yH / 2)
          (div_pos_direct yPos (by decide))
    else
      tryShrinkBoxY current xL xU eps xLt xLoLt xHiLt left right tries (yH / 2)
        (div_pos_direct yPos (by decide))

/-- Fast GCD-free, Sturm-free `yH`-halving loop certifying a strict-interior subbox with `diagonalSq ≤ eps^2`. -/
private def tryShrinkBoxFast {p : CoefficientPolynomial} {ambient : Box}
    (current : WindingOneState p ambient) (xL xU eps : Rational)
    (xLt : xL < xU) (xLoLt : current.box.xLower < xL) (xHiLt : xU < current.box.xUpper) :
    Nat → (yH : Rational) → (0 < yH) →
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 }
  | 0, _, _ => none
  | tries + 1, yH, yPos =>
    have negYLt : -yH < 0 := by
      have h := neg_lt_neg_direct yPos
      have e : -(0 : Rational) = 0 := by decide
      rwa [e] at h
    let box : Box := ⟨xL, xU, -yH, yH, xLt.le, (negYLt.trans yPos).le⟩
    if hY : current.box.yLower < -yH ∧ yH < current.box.yUpper then
      if hDiag : box.diagonalSq ≤ eps ^ 2 then
        have hStrict : box.StrictInterior current.box := ⟨xLoLt, xHiLt, hY.1, hY.2⟩
        have hRef : box.Refines ambient :=
          (Box.Refinement.StrictInterior.refines hStrict).trans current.refinesAmbient
        match tryFastWindingOneState p ambient box hRef ⟨xLt, negYLt.trans yPos⟩ with
        | some next => some ⟨next.val, next.property.symm ▸ hStrict, next.property.symm ▸ hDiag⟩
        | none =>
          tryShrinkBoxFast current xL xU eps xLt xLoLt xHiLt tries (yH / 2)
            (div_pos_direct yPos (by decide))
      else
        tryShrinkBoxFast current xL xU eps xLt xLoLt xHiLt tries (yH / 2)
          (div_pos_direct yPos (by decide))
    else
      tryShrinkBoxFast current xL xU eps xLt xLoLt xHiLt tries (yH / 2)
        (div_pos_direct yPos (by decide))

/-- Try halving `yH` until `tryFastWindingOneState` (or GCD fallback) certifies a strict-interior subbox. -/
private def tryShrinkBox {p : CoefficientPolynomial} {ambient : Box}
    (current : WindingOneState p ambient) (xL xU eps : Rational)
    (xLt : xL < xU) (xLoLt : current.box.xLower < xL) (xHiLt : xU < current.box.xUpper)
    (tries : Nat) (yH : Rational) (yPos : 0 < yH) :
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 } :=
  match tryShrinkBoxFast current xL xU eps xLt xLoLt xHiLt tries yH yPos with
  | some fast => some fast
  | none =>
    match tryVerticalClearance p ambient xL, tryVerticalClearance p ambient xU with
    | some left, some right => tryShrinkBoxY current xL xU eps xLt xLoLt xHiLt left right tries yH yPos
    | _, _ => none

/-- Try shrinking a symmetric box `[r - δ, r + δ]` around an exact rational root `r` inside `current.box`. -/
private def tryShrinkSymmetric {p : CoefficientPolynomial} {ambient : Box}
    (current : WindingOneState p ambient) (r eps : Rational) (yInit : Rational) (yInitPos : 0 < yInit) :
    Nat → (delta : Rational) → (0 < delta) →
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 }
  | 0, _, _ => none
  | tries + 1, delta, deltaPos =>
    let xL := r - delta
    let xU := r + delta
    if hX : xL < xU ∧ current.box.xLower < xL ∧ xU < current.box.xUpper then
      match tryShrinkBox current xL xU eps hX.1 hX.2.1 hX.2.2 12 yInit yInitPos with
      | some next => some next
      | none =>
        tryShrinkSymmetric current r eps yInit yInitPos tries (delta / 2)
          (div_pos_direct deltaPos (by decide))
    else
      tryShrinkSymmetric current r eps yInit yInitPos tries (delta / 2)
        (div_pos_direct deltaPos (by decide))

/-- Try building a strict-interior subbox from a shrunk bracket, bisecting away root-midpoint endpoints if needed. -/
private def tryShrinkFromBracket {p : CoefficientPolynomial} {ambient : Box}
    {g : Rational → Rational} (current : WindingOneState p ambient)
    (eps yInit : Rational) (yInitPos : 0 < yInit) :
    Nat → Bracket g →
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 }
  | 0, _ => none
  | tries + 1, cur =>
    let xL := cur.interval.lower
    let xU := cur.interval.upper
    if g xL = 0 then
      tryShrinkSymmetric current xL eps yInit yInitPos 10 yInit yInitPos
    else if g xU = 0 then
      tryShrinkSymmetric current xU eps yInit yInitPos 10 yInit yInitPos
    else if hX : xL < xU ∧ current.box.xLower < xL ∧ xU < current.box.xUpper then
      match tryShrinkBox current xL xU eps hX.1 hX.2.1 hX.2.2 12 yInit yInitPos with
      | some next => some next
      | none => tryShrinkFromBracket current eps yInit yInitPos tries cur.bisect
    else none

/-- Fast 1D real-bracket refinement step for a `WindingOneState` straddling the real axis. -/
private def tryRefineReal {p : CoefficientPolynomial} {ambient : Box}
    (f : CoordinatePolynomial) (current : WindingOneState p ambient)
    (epsilon : Rational) (positive : 0 < epsilon) :
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ epsilon ^ 2 } :=
  let b0 := current.box
  if hYLo : b0.yLower < 0 then
    if hYHi : 0 < b0.yUpper then
      let vLo := f.eval b0.xLower
      let vHi := f.eval b0.xUpper
      let span : Bounds := ⟨b0.xLower, b0.xUpper, b0.x_valid⟩
      let target := epsilon ^ 2 / 4
      let yBound := min (-b0.yLower) b0.yUpper
      have negYLoPos : 0 < -b0.yLower := by
        have h := sub_pos_direct hYLo
        have e : (0 : Rational) - b0.yLower = -b0.yLower := by ring1
        rwa [e] at h
      have yBoundPos : 0 < yBound := Basic.lt_min negYLoPos hYHi
      let yInit := min (epsilon / 4) (yBound / 2)
      have yInitPos : 0 < yInit := Basic.lt_min
        (div_pos_direct positive (by decide))
        (div_pos_direct yBoundPos (by decide))
      if hFwd : vLo < 0 ∧ 0 < vHi then
        let br : Bracket f.eval := ⟨span, hFwd.1.le, hFwd.2.le⟩
        match shrinkBracket b0.xLower b0.xUpper target 80 br with
        | none => none
        | some cur => tryShrinkFromBracket current epsilon yInit yInitPos 10 cur
      else if hRev : 0 < vLo ∧ vHi < 0 then
        have eq0 : -(0 : Rational) = 0 := by decide
        have lLe : (-f).eval b0.xLower ≤ 0 := by
          rw [DensePolynomial.eval_neg]
          have h := neg_le_neg_direct hRev.1.le
          rwa [eq0] at h
        have rGe : 0 ≤ (-f).eval b0.xUpper := by
          rw [DensePolynomial.eval_neg]
          have h := neg_le_neg_direct hRev.2.le
          rwa [eq0] at h
        let br : Bracket (-f).eval := ⟨span, lLe, rGe⟩
        match shrinkBracket b0.xLower b0.xUpper target 80 br with
        | none => none
        | some cur => tryShrinkFromBracket current epsilon yInit yInitPos 10 cur
      else none
    else none
  else none

/-- Interval subtraction `I - J` built from `SlopeHorner.ivAdd`. -/
private def ivSub (I J : Bounds) : Bounds :=
  SlopeHorner.ivAdd I ⟨-J.upper, -J.lower, neg_le_neg_direct J.valid⟩

/-- Interval subtraction preserves membership. -/
private theorem ivSub_contains {I J : Bounds} {x y : Rational}
    (hx : I.Contains x) (hy : J.Contains y) : (ivSub I J).Contains (x - y) := by
  have hNeg : (⟨-J.upper, -J.lower, neg_le_neg_direct J.valid⟩ : Bounds).Contains (-y) :=
    ⟨neg_le_neg_direct hy.2, neg_le_neg_direct hy.1⟩
  have h := SlopeHorner.ivAdd_contains hx hNeg
  have e : x + -y = x - y := by ring1
  rwa [e] at h

/-- Complex slope-Horner interval recurrence over `X × Y`: computes `(valRe, sRe, sIm)` such that
`Re(p(x + iy)) = f(x) - y * b` and `Im(p(x + iy)) = y * a` with `a ∈ sRe, b ∈ sIm`. -/
private def complexSlopeFold (X Y : Bounds) :
    List Rational → (Bounds × Bounds × Bounds) → (Bounds × Bounds × Bounds)
  | [], st => st
  | c :: rest, (valRe, sRe, sIm) =>
    let sRe' := SlopeHorner.ivAdd (ivSub (SlopeHorner.ivMul sRe X) (SlopeHorner.ivMul sIm Y)) valRe
    let sIm' := SlopeHorner.ivAdd (SlopeHorner.ivMul sRe Y) (SlopeHorner.ivMul sIm X)
    let valRe' := SlopeHorner.ivAdd (SlopeHorner.ivMul valRe X) ⟨c, c, le_rfl⟩
    complexSlopeFold X Y rest (valRe', sRe', sIm')

/-- Exact point recurrence witnessing the algebraic identity `p(x + iy) - f(x) = (i y) * (a + i b)`. -/
private def exactComplexSlope (x y : Rational) :
    List Rational → (Rational × Rational × Rational) → (Rational × Rational × Rational)
  | [], st => st
  | c :: rest, (v, a, b) =>
    exactComplexSlope x y rest (v * x + c, a * x - b * y + v, a * y + b * x)

/-- Exact algebraic invariant of `exactComplexSlope` along the Gaussian Horner fold. -/
private theorem exactComplexSlope_spec (x y : Rational) :
    ∀ (cs : List Rational) (zAcc : Data.Gaussian.Basic.Canonical) (v a b : Rational),
      zAcc.re = v - y * b → zAcc.im = y * a →
      let zFin := (cs.map ofCoordinate).foldl
        (fun acc w => acc * point x y + w) zAcc
      let r := exactComplexSlope x y cs (v, a, b)
      r.1 = cs.foldl (fun acc c => acc * x + c) v ∧
      zFin.re = r.1 - y * r.2.2 ∧
      zFin.im = y * r.2.1
  | [], _, _, _, _, hRe, hIm => ⟨rfl, hRe, hIm⟩
  | c :: rest, zAcc, v, a, b, hRe, hIm => by
    have hNextRe : (zAcc * point x y + ofCoordinate c).re =
        (v * x + c) - y * (a * y + b * x) := by
      change zAcc.re * x - zAcc.im * y + c = (v * x + c) - y * (a * y + b * x)
      rw [hRe, hIm]
      ring1
    have hNextIm : (zAcc * point x y + ofCoordinate c).im =
        y * (a * x - b * y + v) := by
      change zAcc.re * y + zAcc.im * x + 0 = y * (a * x - b * y + v)
      rw [hRe, hIm]
      ring1
    exact exactComplexSlope_spec x y rest (zAcc * point x y + ofCoordinate c)
      (v * x + c) (a * x - b * y + v) (a * y + b * x) hNextRe hNextIm

/-- Interval containment invariant for `complexSlopeFold` against `exactComplexSlope`. -/
private theorem complexSlopeFold_contains {X Y : Bounds} {x y : Rational}
    (hx : X.Contains x) (hy : Y.Contains y) :
    ∀ (cs : List Rational) (vI aI bI : Bounds) (v a b : Rational),
      vI.Contains v → aI.Contains a → bI.Contains b →
      let ci := complexSlopeFold X Y cs (vI, aI, bI)
      let ex := exactComplexSlope x y cs (v, a, b)
      ci.1.Contains ex.1 ∧ ci.2.1.Contains ex.2.1 ∧ ci.2.2.Contains ex.2.2
  | [], _, _, _, _, _, _, hv, ha, hb => ⟨hv, ha, hb⟩
  | c :: rest, vI, aI, bI, v, a, b, hv, ha, hb =>
    complexSlopeFold_contains hx hy rest
      (SlopeHorner.ivAdd (SlopeHorner.ivMul vI X) ⟨c, c, le_rfl⟩)
      (SlopeHorner.ivAdd (ivSub (SlopeHorner.ivMul aI X) (SlopeHorner.ivMul bI Y)) vI)
      (SlopeHorner.ivAdd (SlopeHorner.ivMul aI Y) (SlopeHorner.ivMul bI X))
      (v * x + c) (a * x - b * y + v) (a * y + b * x)
      (SlopeHorner.ivAdd_contains (SlopeHorner.ivMul_contains hv hx) ⟨le_rfl, le_rfl⟩)
      (SlopeHorner.ivAdd_contains
        (ivSub_contains (SlopeHorner.ivMul_contains ha hx) (SlopeHorner.ivMul_contains hb hy)) hv)
      (SlopeHorner.ivAdd_contains (SlopeHorner.ivMul_contains ha hy) (SlopeHorner.ivMul_contains hb hx))

set_option genInjectivity false in
/-- Precomputed ambient complex-slope certificate enabling O(1)-clearance refinement at arbitrary precision. -/
private structure ComplexSlopeCert (f : CoordinatePolynomial) (ambient : Box) where
  slopePos : Bool
  cA : Rational
  cAPos : 0 < cA
  mB : Rational
  mBPos : 0 < mB
  spec : ∀ x y : Rational, ambient.xLower ≤ x → x ≤ ambient.xUpper → ambient.yLower ≤ y → y ≤ ambient.yUpper →
    ∃ a b : Rational,
      ((gaussianPolynomial f).eval (point x y)).re = f.eval x - y * b ∧
      ((gaussianPolynomial f).eval (point x y)).im = y * a ∧
      (if slopePos then cA ≤ a else a ≤ -cA) ∧
      -mB ≤ b ∧ b ≤ mB

/-- Try computing a `ComplexSlopeCert` once on `ambient` using O(d) interval Horner arithmetic. -/
private def tryComplexSlopeCert (f : CoordinatePolynomial) (ambient : Box) :
    Option (ComplexSlopeCert f ambient) :=
  let xAmb : Bounds := ⟨ambient.xLower, ambient.xUpper, ambient.x_valid⟩
  let yAmb : Bounds := ⟨ambient.yLower, ambient.yUpper, ambient.y_valid⟩
  let z0 : Bounds := ⟨0, 0, le_rfl⟩
  let res := complexSlopeFold xAmb yAmb f.coeffs (z0, z0, z0)
  let sRe := res.2.1
  let sIm := res.2.2
  let absB := max (max (-sIm.lower) sIm.upper) 0
  let mB := absB + 1
  have absBNonneg : 0 ≤ absB := Basic.le_max_right _ _
  have mBPos : 0 < mB := add_pos_of_nonneg_of_pos_direct absBNonneg (by decide : (0 : Rational) < 1)
  have bBound : ∀ b : Rational, sIm.Contains b → -mB ≤ b ∧ b ≤ mB := fun b hb => by
    have hAdd : absB ≤ absB + 1 := by
      have h := add_le_add_direct (le_refl absB) (by decide : (0 : Rational) ≤ 1)
      have e : absB + 0 = absB := by ring1
      rw [e] at h
      exact h
    have hUp : b ≤ mB := (hb.2.trans ((Basic.le_max_right _ _).trans (Basic.le_max_left _ _))).trans hAdd
    have hNegLo : -b ≤ mB :=
      ((neg_le_neg_direct hb.1).trans ((Basic.le_max_left _ _).trans (Basic.le_max_left _ _))).trans hAdd
    have hLo : -mB ≤ b := by
      have h := neg_le_neg_direct hNegLo
      have e : -(-b) = b := by ring1
      rw [e] at h
      exact h
    exact ⟨hLo, hUp⟩
  have baseSpec : ∀ x y : Rational, xAmb.Contains x → yAmb.Contains y →
      ∃ a b : Rational,
        ((gaussianPolynomial f).eval (point x y)).re = f.eval x - y * b ∧
        ((gaussianPolynomial f).eval (point x y)).im = y * a ∧
        sRe.Contains a ∧ sIm.Contains b := fun x y hx hy => by
    have hRe0 : (0 : Canonical).re = 0 - y * 0 := by change (0 : Rational) = 0 - y * 0; ring1
    have hIm0 : (0 : Canonical).im = y * 0 := by change (0 : Rational) = y * 0; ring1
    have hEx := exactComplexSlope_spec x y f.coeffs 0 0 0 0 hRe0 hIm0
    have hCi := complexSlopeFold_contains hx hy f.coeffs z0 z0 z0 0 0 0
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    let ex := exactComplexSlope x y f.coeffs (0, 0, 0)
    refine ⟨ex.2.1, ex.2.2, ?_, ?_, hCi.2.1, hCi.2.2⟩
    · change ((f.coeffs.map ofCoordinate).foldl
          (fun acc w => acc * point x y + w) 0).re = f.coeffs.foldl (fun acc c => acc * x + c) 0 - y * ex.2.2
      rw [← hEx.1]
      exact hEx.2.1
    · change ((f.coeffs.map ofCoordinate).foldl
          (fun acc w => acc * point x y + w) 0).im = y * ex.2.1
      exact hEx.2.2
  if hPos : 0 < sRe.lower then
    some
      { slopePos := true
        cA := sRe.lower
        cAPos := hPos
        mB := mB
        mBPos := mBPos
        spec := fun x y hx1 hx2 hy1 hy2 => by
          obtain ⟨a, b, hRe, hIm, ha, hb⟩ := baseSpec x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          exact ⟨a, b, hRe, hIm, ha.1, (bBound b hb).1, (bBound b hb).2⟩ }
  else if hNeg : sRe.upper < 0 then
    have cAPos : 0 < -sRe.upper := by
      have h := neg_lt_neg_direct hNeg
      have e : -(0 : Rational) = 0 := by decide
      rwa [e] at h
    some
      { slopePos := false
        cA := -sRe.upper
        cAPos := cAPos
        mB := mB
        mBPos := mBPos
        spec := fun x y hx1 hx2 hy1 hy2 => by
          obtain ⟨a, b, hRe, hIm, ha, hb⟩ := baseSpec x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          have haBound : a ≤ -(-sRe.upper) := by
            have e : -(-sRe.upper) = sRe.upper := by ring1
            rw [e]
            exact ha.2
          exact ⟨a, b, hRe, hIm, haBound, (bBound b hb).1, (bBound b hb).2⟩ }
  else none

/-- Scalar helper: `-(0 : Rational) = 0`. -/
private theorem neg_pos_of_neg {x : Rational} (hx : x < 0) : 0 < -x := by
  have h := neg_lt_neg_direct hx
  have e : -(0 : Rational) = 0 := by decide
  rw [e] at h
  exact h

/-- Scalar helper: `-x < 0` when `0 < x`. -/
private theorem neg_neg_of_pos {x : Rational} (hx : 0 < x) : -x < 0 := by
  have h := neg_lt_neg_direct hx
  have e : -(0 : Rational) = 0 := by decide
  rw [e] at h
  exact h

/-- Scalar helper: `y ≤ x` when `-x ≤ -y`. -/
private theorem le_neg_of_neg_le {a b : Rational} (h : a ≤ -b) : b ≤ -a := by
  have h1 := neg_le_neg_direct h
  have e : -(-b) = b := by ring1
  rw [e] at h1
  exact h1

/-- Scalar helper: `2 * (eps / 4) = eps / 2`. -/
private theorem two_mul_quarter (eps : Rational) : (2 : Rational) * (eps / 4) = eps / 2 := by
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
  have hinv : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
  calc 2 * (eps * 4⁻¹) = eps * (2 * 4⁻¹) := by ring1
    _ = eps * 2⁻¹ := by rw [hinv]

/-- Scalar helper: `box.diagonalSq ≤ eps^2` when `(xU - xL)^2 ≤ eps^2 / 4` and `0 < yH ≤ eps / 4`. -/
private theorem diagSq_le_of_quarter {xL xU yH eps : Rational} (xValid : xL ≤ xU) (yPos : 0 < yH)
    (yValid : -yH ≤ yH) (yLe : yH ≤ eps / 4) (wSq : (xU - xL) ^ 2 ≤ eps ^ 2 / 4) :
    (⟨xL, xU, -yH, yH, xValid, yValid⟩ : Box).diagonalSq ≤ eps ^ 2 := by
  have h2yLe : yH - (-yH) ≤ eps / 2 := by
    have h := mul_le_mul_of_nonneg_left_direct yLe (by decide : (0 : Rational) ≤ 2)
    have e1 : 2 * yH = yH - (-yH) := by ring1
    rw [e1, two_mul_quarter] at h
    exact h
  have h2yNonneg : 0 ≤ yH - (-yH) := by
    have h := add_le_add_direct yPos.le yPos.le
    have e1 : (0 : Rational) + 0 = 0 := by decide
    have e2 : yH + yH = yH - (-yH) := by ring1
    rw [e1, e2] at h
    exact h
  have hYSq : (yH - (-yH)) ^ 2 ≤ eps ^ 2 / 4 := by
    have h := mul_le_mul_direct h2yLe h2yLe h2yNonneg (h2yNonneg.trans h2yLe)
    have e1 : (yH - -yH) * (yH - -yH) = (yH - -yH) ^ 2 := by ring1
    have e2 : (eps / 2) * (eps / 2) = eps ^ 2 / 4 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hinv : (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
      calc (eps * 2⁻¹) * (eps * 2⁻¹) = eps ^ 2 * (2⁻¹ * 2⁻¹) := by ring1
        _ = eps ^ 2 * 4⁻¹ := by rw [hinv]
    rw [e1, e2] at h
    exact h
  have hSum : (xU - xL) ^ 2 + (yH - (-yH)) ^ 2 ≤ eps ^ 2 / 2 := by
    have h := add_le_add_direct wSq hYSq
    have e : eps ^ 2 / 4 + eps ^ 2 / 4 = eps ^ 2 / 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hinv : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      calc eps ^ 2 * 4⁻¹ + eps ^ 2 * 4⁻¹ = eps ^ 2 * (4⁻¹ + 4⁻¹) := by ring1
        _ = eps ^ 2 * 2⁻¹ := by rw [hinv]
    rw [e] at h
    exact h
  have hHalf : eps ^ 2 / 2 ≤ eps ^ 2 := by
    have h := mul_le_mul_of_nonneg_left_direct (by decide : (1 / 2 : Rational) ≤ 1) (sq_nonneg_direct eps)
    have e1 : eps ^ 2 * (1 / 2) = eps ^ 2 / 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
    have e2 : eps ^ 2 * 1 = eps ^ 2 := by ring1
    rw [e1, e2] at h
    exact h
  have hDiagEq : (⟨xL, xU, -yH, yH, xValid, yValid⟩ : Box).diagonalSq =
      (xU - xL) ^ 2 + (yH - (-yH)) ^ 2 :=
    Box.diagonalSq_eq_original _
  rw [hDiagEq]
  exact hSum.trans hHalf

/-- Scalar helper: `(fMin / (2 * mB)) * mB = fMin / 2` for `0 < mB`. -/
private theorem div_two_mul_cancel {fMin mB : Rational} (mBPos : 0 < mB) :
    (fMin / (2 * mB)) * mB = fMin / 2 := by
  have twoMBPos : 0 < 2 * mB := mul_pos_direct (by decide : (0 : Rational) < 2) mBPos
  have hNe : (2 * mB) ≠ 0 := ne_of_gt twoMBPos
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
  have hMul : (fMin * (2 * mB)⁻¹ * mB) * 2 = fMin := by
    calc (fMin * (2 * mB)⁻¹ * mB) * 2
        = fMin * ((2 * mB)⁻¹ * (2 * mB)) := by ring1
      _ = fMin * 1 := by rw [inv_mul_cancel _ hNe]
      _ = fMin := by ring1
  calc fMin * (2 * mB)⁻¹ * mB
      = fMin * (2 * mB)⁻¹ * mB * 1 := by ring1
    _ = fMin * (2 * mB)⁻¹ * mB * (2 * 2⁻¹) := by rw [mul_inv_cancel 2 (by decide)]
    _ = (fMin * (2 * mB)⁻¹ * mB * 2) * 2⁻¹ := by ring1
    _ = fMin * 2⁻¹ := by rw [hMul]

/-- Scalar helper: `|y * b| ≤ yH * mB` when `-yH ≤ y ≤ yH` and `-mB ≤ b ≤ mB` with `0 < yH, mB`. -/
private theorem symmetric_mul_bound {y b yH mB : Rational} (yPos : 0 < yH) (mBPos : 0 < mB)
    (hy1 : -yH ≤ y) (hy2 : y ≤ yH) (hb1 : -mB ≤ b) (hb2 : b ≤ mB) :
    -(yH * mB) ≤ y * b ∧ y * b ≤ yH * mB := by
  have hYValid : -yH ≤ yH := (neg_neg_of_pos yPos).le.trans yPos.le
  have hBValid : -mB ≤ mB := (neg_neg_of_pos mBPos).le.trans mBPos.le
  have hBnd := SlopeHorner.ivMul_contains (a := ⟨-yH, yH, hYValid⟩) (b := ⟨-mB, mB, hBValid⟩)
    ⟨hy1, hy2⟩ ⟨hb1, hb2⟩
  have hNegLe : -(yH * mB) ≤ yH * mB :=
    (neg_neg_of_pos (mul_pos_direct yPos mBPos)).le.trans (mul_pos_direct yPos mBPos).le
  have e1 : (-yH) * (-mB) = yH * mB := by ring1
  have e2 : (-yH) * mB = -(yH * mB) := by ring1
  have e3 : yH * (-mB) = -(yH * mB) := by ring1
  have hUp : (SlopeHorner.ivMul ⟨-yH, yH, hYValid⟩ ⟨-mB, mB, hBValid⟩).upper ≤ yH * mB := by
    unfold SlopeHorner.ivMul
    exact Basic.max_le (Basic.max_le (e1 ▸ le_rfl) (e2 ▸ hNegLe)) (Basic.max_le (e3 ▸ hNegLe) le_rfl)
  have hLo : -(yH * mB) ≤ (SlopeHorner.ivMul ⟨-yH, yH, hYValid⟩ ⟨-mB, mB, hBValid⟩).lower := by
    unfold SlopeHorner.ivMul
    exact Basic.le_min (Basic.le_min (e1 ▸ hNegLe) (e2 ▸ le_rfl)) (Basic.le_min (e3 ▸ le_rfl) hNegLe)
  exact ⟨hLo.trans hBnd.1, hBnd.2.trans hUp⟩

/-- Scalar helper: `fMin - fMin / 2 = fMin / 2`. -/
private theorem sub_half_eq_half (x : Rational) : x - x / 2 = x / 2 := by
  rw [div_eq_mul_inv_direct]
  have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
  calc x - x * 2⁻¹ = x * (1 - 2⁻¹) := by ring1
    _ = x * 2⁻¹ := by rw [h2]

/-- Scalar helper: `-fMin - -(fMin / 2) = -(fMin / 2)`. -/
private theorem neg_sub_neg_half (x : Rational) : -x - -(x / 2) = -(x / 2) := by
  have h := sub_half_eq_half x
  calc -x - -(x / 2) = -(x - x / 2) := by ring1
    _ = -(x / 2) := by rw [h]

/-- Scalar helper: `z.im * z.im ≤ z.normSq`. -/
private theorem im_sq_le_normSq (z : Canonical) : z.im * z.im ≤ z.normSq := by
  unfold Canonical.normSq
  have hReSq : 0 ≤ z.re * z.re := by
    have e : z.re * z.re = z.re ^ 2 := by ring1
    rw [e]; exact sq_nonneg_direct z.re
  have h := add_le_add_direct hReSq (le_refl (z.im * z.im))
  have e : 0 + z.im * z.im = z.im * z.im := by ring1
  rw [e] at h
  exact h

/-- Scalar helper: `z.re * z.re ≤ z.normSq`. -/
private theorem re_sq_le_normSq (z : Canonical) : z.re * z.re ≤ z.normSq := by
  unfold Canonical.normSq
  have hImSq : 0 ≤ z.im * z.im := by
    have e : z.im * z.im = z.im ^ 2 := by ring1
    rw [e]; exact sq_nonneg_direct z.im
  have h := add_le_add_direct (le_refl (z.re * z.re)) hImSq
  have e : z.re * z.re + 0 = z.re * z.re := by ring1
  rw [e] at h
  exact h

/-- Scalar helper: `(yH * cA)^2 ≤ (y * a)^2` when `0 < yH, cA`, `|y| ≥ yH`, and `|a| ≥ cA`. -/
private theorem prod_sq_ge_of_abs {y a yH cA : Rational} (yPos : 0 < yH) (cAPos : 0 < cA)
    (hyOut : yH ≤ y ∨ y ≤ -yH) (haOut : cA ≤ a ∨ a ≤ -cA) :
    (yH * cA) * (yH * cA) ≤ (y * a) * (y * a) := by
  have hProdPos : 0 < yH * cA := mul_pos_direct yPos cAPos
  rcases hyOut with hYGe | hYLe <;> rcases haOut with hAGe | hALe
  · exact sq_ge_of_pos_bound hProdPos (mul_le_mul_direct hYGe hAGe cAPos.le (yPos.le.trans hYGe))
  · have hNegA := le_neg_of_neg_le hALe
    have h := sq_ge_of_pos_bound hProdPos (mul_le_mul_direct hYGe hNegA cAPos.le (yPos.le.trans hYGe))
    have e : (y * -a) * (y * -a) = (y * a) * (y * a) := by ring1
    rw [e] at h; exact h
  · have hNegY := le_neg_of_neg_le hYLe
    have h := sq_ge_of_pos_bound hProdPos (mul_le_mul_direct hNegY hAGe cAPos.le (yPos.le.trans hNegY))
    have e : (-y * a) * (-y * a) = (y * a) * (y * a) := by ring1
    rw [e] at h; exact h
  · have hNegY := le_neg_of_neg_le hYLe
    have hNegA := le_neg_of_neg_le hALe
    have h := sq_ge_of_pos_bound hProdPos (mul_le_mul_direct hNegY hNegA cAPos.le (yPos.le.trans hNegY))
    have e : (-y * -a) * (-y * -a) = (y * a) * (y * a) := by ring1
    rw [e] at h; exact h

/-- Imaginary-part quadrance clearance whenever `|y| ≥ yH` inside `ambient`. -/
private theorem certified_imClear {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    {yH : Rational} (yPos : 0 < yH) {x y : Rational}
    (hx1 : ambient.xLower ≤ x) (hx2 : x ≤ ambient.xUpper)
    (hy1 : ambient.yLower ≤ y) (hy2 : y ≤ ambient.yUpper) (hyOut : yH ≤ y ∨ y ≤ -yH) :
    (yH * cert.cA) * (yH * cert.cA) ≤ Canonical.normSq (p.eval (point x y)) := by
  obtain ⟨a, _, _, hIm, ha, _, _⟩ := cert.spec x y hx1 hx2 hy1 hy2
  rw [hEq]
  refine (?_ : (yH * cert.cA) * (yH * cert.cA) ≤ ((gaussianPolynomial f).eval (point x y)).im *
    ((gaussianPolynomial f).eval (point x y)).im).trans (im_sq_le_normSq _)
  rw [hIm]
  cases hSp : cert.slopePos with
  | true => rw [hSp] at ha; exact prod_sq_ge_of_abs yPos cert.cAPos hyOut (Or.inl ha)
  | false => rw [hSp] at ha; exact prod_sq_ge_of_abs yPos cert.cAPos hyOut (Or.inr ha)

/-- Real-part negative upper bound on `[-yH, yH]` when `f(x) ≤ -fMin` and `yH * mB ≤ fMin / 2`. -/
private theorem certified_reNeg {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    {yH fMin : Rational} (yPos : 0 < yH) (hYmB : yH * cert.mB ≤ fMin / 2)
    {x y : Rational} (hx1 : ambient.xLower ≤ x) (hx2 : x ≤ ambient.xUpper)
    (hyAmb1 : ambient.yLower ≤ y) (hyAmb2 : y ≤ ambient.yUpper)
    (hy1 : -yH ≤ y) (hy2 : y ≤ yH) (hfNeg : fMin ≤ -(f.eval x)) :
    (p.eval (point x y)).re ≤ -(fMin / 2) := by
  obtain ⟨_, b, hRe, _, _, hb1, hb2⟩ := cert.spec x y hx1 hx2 hyAmb1 hyAmb2
  have hYb := (neg_le_neg_direct hYmB).trans (symmetric_mul_bound yPos cert.mBPos hy1 hy2 hb1 hb2).1
  have hF : f.eval x ≤ -fMin := by
    have h := neg_le_neg_direct hfNeg
    have e : -(-(f.eval x)) = f.eval x := by ring1
    rw [e] at h
    exact h
  rw [hEq, hRe]
  have hSub := sub_le_sub_direct hF hYb
  rw [neg_sub_neg_half fMin] at hSub
  exact hSub

/-- Real-part positive lower bound on `[-yH, yH]` when `fMin ≤ f(x)` and `yH * mB ≤ fMin / 2`. -/
private theorem certified_rePos {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    {yH fMin : Rational} (yPos : 0 < yH) (hYmB : yH * cert.mB ≤ fMin / 2)
    {x y : Rational} (hx1 : ambient.xLower ≤ x) (hx2 : x ≤ ambient.xUpper)
    (hyAmb1 : ambient.yLower ≤ y) (hyAmb2 : y ≤ ambient.yUpper)
    (hy1 : -yH ≤ y) (hy2 : y ≤ yH) (hfPos : fMin ≤ f.eval x) :
    fMin / 2 ≤ (p.eval (point x y)).re := by
  obtain ⟨_, b, hRe, _, _, hb1, hb2⟩ := cert.spec x y hx1 hx2 hyAmb1 hyAmb2
  have hYb := (symmetric_mul_bound yPos cert.mBPos hy1 hy2 hb1 hb2).2.trans hYmB
  rw [hEq, hRe]
  have hSub := sub_le_sub_direct hfPos hYb
  rw [sub_half_eq_half fMin] at hSub
  exact hSub

/-- O(1) vertical ambient clearance from `ComplexSlopeCert`. -/
private def certifiedVertical {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    (yH fMin : Rational) (yPos : 0 < yH) (fMinPos : 0 < fMin) (hYmB : yH * cert.mB ≤ fMin / 2)
    (x : Rational) (hx1 : ambient.xLower ≤ x) (hx2 : x ≤ ambient.xUpper)
    (hfSide : fMin ≤ -(f.eval x) ∨ fMin ≤ f.eval x) :
    Line.Basic.VerticalLineClearance p ambient x :=
  have hHalfPos : 0 < fMin / 2 := div_pos_direct fMinPos (by decide : (0 : Rational) < 2)
  have hReHalfPos : 0 < (fMin / 2) * (fMin / 2) := mul_pos_direct hHalfPos hHalfPos
  have hImBoundPos : 0 < (yH * cert.cA) * (yH * cert.cA) :=
    mul_pos_direct (mul_pos_direct yPos cert.cAPos) (mul_pos_direct yPos cert.cAPos)
  { bound := min ((fMin / 2) * (fMin / 2)) ((yH * cert.cA) * (yH * cert.cA))
    positive := Basic.lt_min hReHalfPos hImBoundPos
    lower := fun y hy1 hy2 => by
      if hOut : yH ≤ y ∨ y ≤ -yH then
        exact (Basic.min_le_right _ _).trans (certified_imClear hEq cert yPos hx1 hx2 hy1 hy2 hOut)
      else
        have hyIn1 : -yH ≤ y := (lt_of_not_ge_direct (fun h => hOut (Or.inr h))).le
        have hyIn2 : y ≤ yH := (lt_of_not_ge_direct (fun h => hOut (Or.inl h))).le
        refine (Basic.min_le_left _ _).trans ((?_ : (fMin / 2) * (fMin / 2) ≤ _).trans (re_sq_le_normSq _))
        rcases hfSide with hfN | hfP
        · have hSq := sq_ge_of_neg_bound (neg_neg_of_pos hHalfPos)
            (certified_reNeg hEq cert yPos hYmB hx1 hx2 hy1 hy2 hyIn1 hyIn2 hfN)
          have e : (-(fMin / 2)) * (-(fMin / 2)) = (fMin / 2) * (fMin / 2) := by ring1
          rw [e] at hSq; exact hSq
        · exact sq_ge_of_pos_bound hHalfPos
            (certified_rePos hEq cert yPos hYmB hx1 hx2 hy1 hy2 hyIn1 hyIn2 hfP) }

/-- Assemble a `WindingOneState` from explicit `xL, xU, yH, fMin` parameters with zero `let`-unfolding overhead. -/
private def assembleCertifiedState {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    (current : WindingOneState p ambient) (xL xU yH fMin eps : Rational)
    (xLt : xL < xU) (yPos : 0 < yH) (fMinPos : 0 < fMin)
    (hYmB : yH * cert.mB ≤ fMin / 2)
    (hStrict : (⟨xL, xU, -yH, yH, xLt.le, ((neg_neg_of_pos yPos).trans yPos).le⟩ : Box).StrictInterior current.box)
    (hDiag : (⟨xL, xU, -yH, yH, xLt.le, ((neg_neg_of_pos yPos).trans yPos).le⟩ : Box).diagonalSq ≤ eps ^ 2)
    (signBound : (cert.slopePos = true ∧ fMin ≤ -(f.eval xL) ∧ fMin ≤ f.eval xU) ∨
      (cert.slopePos = false ∧ fMin ≤ f.eval xL ∧ fMin ≤ -(f.eval xU))) :
    { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 } :=
  let negYLt : -yH < 0 := neg_neg_of_pos yPos
  let box : Box := ⟨xL, xU, -yH, yH, xLt.le, (negYLt.trans yPos).le⟩
  have hRef : box.Refines ambient :=
    (Box.Refinement.StrictInterior.refines hStrict).trans current.refinesAmbient
  let hBound := (yH * cert.cA) * (yH * cert.cA)
  have hImBoundPos : 0 < hBound :=
    mul_pos_direct (mul_pos_direct yPos cert.cAPos) (mul_pos_direct yPos cert.cAPos)
  let ambL := certifiedVertical hEq cert yH fMin yPos fMinPos hYmB xL hRef.1 (xLt.le.trans hRef.2.1)
    (signBound.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1))
  let ambR := certifiedVertical hEq cert yH fMin yPos fMinPos hYmB xU (hRef.1.trans xLt.le) hRef.2.1
    (signBound.elim (fun h => Or.inr h.2.2) (fun h => Or.inl h.2.2))
  let ambB : Line.Basic.HorizontalLineClearance p ambient (-yH) :=
    { bound := hBound
      positive := hImBoundPos
      lower := fun x hx1 hx2 => certified_imClear hEq cert yPos hx1 hx2 hRef.2.2.1
        ((negYLt.trans yPos).le.trans hRef.2.2.2) (Or.inr le_rfl) }
  let ambT : Line.Basic.HorizontalLineClearance p ambient yH :=
    { bound := hBound
      positive := hImBoundPos
      lower := fun x hx1 hx2 => certified_imClear hEq cert yPos hx1 hx2
        (hRef.2.2.1.trans (negYLt.trans yPos).le) hRef.2.2.2 (Or.inl le_rfl) }
  let boxL := restrictVertical hRef ambL
  let boxR := restrictVertical hRef ambR
  let boxB := restrictHorizontal hRef ambB
  let boxT := restrictHorizontal hRef ambT
  let boundary := Boundary.Lines.boundaryOfLines boxL boxR boxB boxT
  have hHalfPos : 0 < fMin / 2 := div_pos_direct fMinPos (by decide : (0 : Rational) < 2)
  have hNegHalf : -(fMin / 2) < 0 := neg_neg_of_pos hHalfPos
  have hWind : Winding.Box.Basic.quadrupledBoxWinding p box = 4 := by
    apply quadrupledBoxWinding_eq_four_of_edgeSigns p box ⟨xLt, negYLt.trans yPos⟩ boxL boxR boxB boxT
    rcases signBound with ⟨hp, hFL, hFU⟩ | ⟨hn, hFL, hFU⟩
    · left
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy1 hy2
        exact (certified_reNeg hEq cert yPos hYmB hRef.1 (xLt.le.trans hRef.2.1)
          (hRef.2.2.1.trans hy1) (hy2.trans hRef.2.2.2) hy1 hy2 hFL).trans_lt hNegHalf
      · intro y hy1 hy2
        exact hHalfPos.trans_le (certified_rePos hEq cert yPos hYmB (hRef.1.trans xLt.le) hRef.2.1
          (hRef.2.2.1.trans hy1) (hy2.trans hRef.2.2.2) hy1 hy2 hFU)
      · intro x hx1 hx2
        obtain ⟨a, _, _, hIm, ha, _, _⟩ := cert.spec x (-yH) (hRef.1.trans hx1) (hx2.trans hRef.2.1)
          hRef.2.2.1 ((negYLt.trans yPos).le.trans hRef.2.2.2)
        rw [hp] at ha
        change (p.eval (point x (-yH))).im < 0
        rw [hEq, hIm]
        exact mul_neg_of_neg_of_pos_direct negYLt (cert.cAPos.trans_le ha)
      · intro x hx1 hx2
        obtain ⟨a, _, _, hIm, ha, _, _⟩ := cert.spec x yH (hRef.1.trans hx1) (hx2.trans hRef.2.1)
          (hRef.2.2.1.trans (negYLt.trans yPos).le) hRef.2.2.2
        rw [hp] at ha
        change 0 < (p.eval (point x yH)).im
        rw [hEq, hIm]
        exact mul_pos_direct yPos (cert.cAPos.trans_le ha)
    · right
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy1 hy2
        exact hHalfPos.trans_le (certified_rePos hEq cert yPos hYmB hRef.1 (xLt.le.trans hRef.2.1)
          (hRef.2.2.1.trans hy1) (hy2.trans hRef.2.2.2) hy1 hy2 hFL)
      · intro y hy1 hy2
        exact (certified_reNeg hEq cert yPos hYmB (hRef.1.trans xLt.le) hRef.2.1
          (hRef.2.2.1.trans hy1) (hy2.trans hRef.2.2.2) hy1 hy2 hFU).trans_lt hNegHalf
      · intro x hx1 hx2
        obtain ⟨a, _, _, hIm, ha, _, _⟩ := cert.spec x (-yH) (hRef.1.trans hx1) (hx2.trans hRef.2.1)
          hRef.2.2.1 ((negYLt.trans yPos).le.trans hRef.2.2.2)
        rw [hn] at ha
        change 0 < (p.eval (point x (-yH))).im
        rw [hEq, hIm]
        have hNegA := neg_pos_of_neg (ha.trans_lt (neg_neg_of_pos cert.cAPos))
        have hp2 := mul_pos_direct yPos hNegA
        have e : yH * (-a) = (-yH) * a := by ring1
        rw [e] at hp2; exact hp2
      · intro x hx1 hx2
        obtain ⟨a, _, _, hIm, ha, _, _⟩ := cert.spec x yH (hRef.1.trans hx1) (hx2.trans hRef.2.1)
          (hRef.2.2.1.trans (negYLt.trans yPos).le) hRef.2.2.2
        rw [hn] at ha
        change (p.eval (point x yH)).im < 0
        rw [hEq, hIm]
        exact mul_neg_of_pos_of_neg_direct yPos (ha.trans_lt (neg_neg_of_pos cert.cAPos))
  ⟨{ box := box
     refinesAmbient := hRef
     proper := ⟨xLt, negYLt.trans yPos⟩
     clearance := boundary
     rawWindingFour := hWind
     ambientLeftClearance := ambL
     ambientRightClearance := ambR
     ambientBottomClearance := ambB
     ambientTopClearance := ambT }, hStrict, hDiag⟩

/-- Build a certified `WindingOneState` in O(1) from a precomputed `ComplexSlopeCert` and strict bracket `[xL, xU]`. -/
private def buildCertifiedState {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    (current : WindingOneState p ambient) (xL xU eps : Rational)
    (xLt : xL < xU) (xLoLt : current.box.xLower < xL) (xHiLt : xU < current.box.xUpper)
    (yBound : Rational) (yBoundPos : 0 < yBound)
    (yBoundLeL : current.box.yLower < -(yBound / 2)) (yBoundLeU : yBound / 2 < current.box.yUpper)
    (epsPos : 0 < eps) (widthSqLe : (xU - xL) ^ 2 ≤ eps ^ 2 / 4)
    (signCond : (cert.slopePos = true ∧ f.eval xL < 0 ∧ 0 < f.eval xU) ∨
      (cert.slopePos = false ∧ 0 < f.eval xL ∧ f.eval xU < 0)) :
    { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ eps ^ 2 } :=
  let absL : Rational := match cert.slopePos with | true => -(f.eval xL) | false => f.eval xL
  let absU : Rational := match cert.slopePos with | true => f.eval xU | false => -(f.eval xU)
  have absLPos : 0 < absL := by
    rcases signCond with ⟨hp, hL, _⟩ | ⟨hn, hL, _⟩
    · dsimp only [absL]; rw [hp]; exact neg_pos_of_neg hL
    · dsimp only [absL]; rw [hn]; exact hL
  have absUPos : 0 < absU := by
    rcases signCond with ⟨hp, _, hU⟩ | ⟨hn, _, hU⟩
    · dsimp only [absU]; rw [hp]; exact hU
    · dsimp only [absU]; rw [hn]; exact neg_pos_of_neg hU
  let fMin := min absL absU
  have fMinPos : 0 < fMin := Basic.lt_min absLPos absUPos
  have twoMBPos : 0 < 2 * cert.mB := mul_pos_direct (by decide : (0 : Rational) < 2) cert.mBPos
  let ySafe := fMin / (2 * cert.mB)
  have ySafePos : 0 < ySafe := div_pos_direct fMinPos twoMBPos
  let yCap := min (eps / 4) (yBound / 2)
  have yCapPos : 0 < yCap := Basic.lt_min (div_pos_direct epsPos (by decide)) (div_pos_direct yBoundPos (by decide))
  let yH := min yCap ySafe
  have yPos : 0 < yH := Basic.lt_min yCapPos ySafePos
  have yLeEps4 : yH ≤ eps / 4 := (Basic.min_le_left _ _).trans (Basic.min_le_left _ _)
  have yLeYBound2 : yH ≤ yBound / 2 := (Basic.min_le_left _ _).trans (Basic.min_le_right _ _)
  have hStrict : (⟨xL, xU, -yH, yH, xLt.le, ((neg_neg_of_pos yPos).trans yPos).le⟩ : Box).StrictInterior current.box :=
    ⟨xLoLt, xHiLt, yBoundLeL.trans_le (neg_le_neg_direct yLeYBound2), yLeYBound2.trans_lt yBoundLeU⟩
  have hDiag : (⟨xL, xU, -yH, yH, xLt.le, ((neg_neg_of_pos yPos).trans yPos).le⟩ : Box).diagonalSq ≤ eps ^ 2 :=
    diagSq_le_of_quarter xLt.le yPos ((neg_neg_of_pos yPos).trans yPos).le yLeEps4 widthSqLe
  have hYmB : yH * cert.mB ≤ fMin / 2 := by
    have h := mul_le_mul_of_nonneg_right_direct (Basic.min_le_right yCap ySafe) cert.mBPos.le
    rw [div_two_mul_cancel cert.mBPos] at h
    exact h
  have signBound : (cert.slopePos = true ∧ fMin ≤ -(f.eval xL) ∧ fMin ≤ f.eval xU) ∨
      (cert.slopePos = false ∧ fMin ≤ f.eval xL ∧ fMin ≤ -(f.eval xU)) := by
    rcases signCond with ⟨hp, _, _⟩ | ⟨hn, _, _⟩
    · left
      refine ⟨hp, (Basic.min_le_left absL absU).trans ?_, (Basic.min_le_right absL absU).trans ?_⟩
      · dsimp only [absL]; rw [hp]
      · dsimp only [absU]; rw [hp]
    · right
      refine ⟨hn, (Basic.min_le_left absL absU).trans ?_, (Basic.min_le_right absL absU).trans ?_⟩
      · dsimp only [absL]; rw [hn]
      · dsimp only [absU]; rw [hn]
  assembleCertifiedState hEq cert current xL xU yH fMin eps xLt yPos fMinPos hYmB hStrict hDiag signBound

/-- O(1)-clearance fast refinement using a precomputed `ComplexSlopeCert` on `ambient`. -/
private def tryRefineCertified {f : CoordinatePolynomial} {p : CoefficientPolynomial} {ambient : Box}
    (hEq : p = gaussianPolynomial f) (cert : ComplexSlopeCert f ambient)
    (current : WindingOneState p ambient) (epsilon : Rational) (positive : 0 < epsilon) :
    Option { next : WindingOneState p ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ epsilon ^ 2 } :=
  let b0 := current.box
  if hYLo : b0.yLower < 0 then
    if hYHi : 0 < b0.yUpper then
      let vLo := f.eval b0.xLower
      let vHi := f.eval b0.xUpper
      let span : Bounds := ⟨b0.xLower, b0.xUpper, b0.x_valid⟩
      let target := epsilon ^ 2 / 4
      let yBound := min (-b0.yLower) b0.yUpper
      have negYLoPos : 0 < -b0.yLower := by
        have h := sub_pos_direct hYLo
        have e : (0 : Rational) - b0.yLower = -b0.yLower := by ring1
        rwa [e] at h
      have yBoundPos : 0 < yBound := Basic.lt_min negYLoPos hYHi
      have yBoundHalfLt : yBound / 2 < yBound := by
        have h := mul_lt_mul_of_pos_right_direct (by decide : (1 / 2 : Rational) < 1) yBoundPos
        have e1 : (1 / 2 : Rational) * yBound = yBound / 2 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
        have e2 : (1 : Rational) * yBound = yBound := by ring1
        rwa [e1, e2] at h
      have yBoundLeU : yBound / 2 < b0.yUpper :=
        yBoundHalfLt.trans_le (Basic.min_le_right _ _)
      have yBoundLeL : b0.yLower < -(yBound / 2) := by
        have h1 : yBound / 2 < -b0.yLower :=
          yBoundHalfLt.trans_le (Basic.min_le_left _ _)
        have h2 := neg_lt_neg_direct h1
        have e : -(-b0.yLower) = b0.yLower := by ring1
        rwa [e] at h2
      match hSp : cert.slopePos with
      | true =>
        if hFwd : vLo < 0 ∧ 0 < vHi then
          let br : Bracket f.eval := ⟨span, hFwd.1.le, hFwd.2.le⟩
          match shrinkBracket b0.xLower b0.xUpper target 160 br with
          | none => none
          | some cur =>
            let xL := cur.interval.lower
            let xU := cur.interval.upper
            if hCond : xL < xU ∧ b0.xLower < xL ∧ xU < b0.xUpper ∧
                (xU - xL) ^ 2 ≤ target ∧ f.eval xL < 0 ∧ 0 < f.eval xU then
              some (buildCertifiedState hEq cert current xL xU epsilon hCond.1 hCond.2.1 hCond.2.2.1
                yBound yBoundPos yBoundLeL yBoundLeU positive hCond.2.2.2.1
                (Or.inl ⟨hSp, hCond.2.2.2.2.1, hCond.2.2.2.2.2⟩))
            else none
        else none
      | false =>
        if hRev : 0 < vLo ∧ vHi < 0 then
          have eq0 : -(0 : Rational) = 0 := by decide
          have lLe : (-f).eval b0.xLower ≤ 0 := by
            rw [DensePolynomial.eval_neg]; have h := neg_le_neg_direct hRev.1.le; rwa [eq0] at h
          have rGe : 0 ≤ (-f).eval b0.xUpper := by
            rw [DensePolynomial.eval_neg]; have h := neg_le_neg_direct hRev.2.le; rwa [eq0] at h
          let br : Bracket (-f).eval := ⟨span, lLe, rGe⟩
          match shrinkBracket b0.xLower b0.xUpper target 160 br with
          | none => none
          | some cur =>
            let xL := cur.interval.lower
            let xU := cur.interval.upper
            if hCond : xL < xU ∧ b0.xLower < xL ∧ xU < b0.xUpper ∧
                (xU - xL) ^ 2 ≤ target ∧ 0 < f.eval xL ∧ f.eval xU < 0 then
              some (buildCertifiedState hEq cert current xL xU epsilon hCond.1 hCond.2.1 hCond.2.2.1
                yBound yBoundPos yBoundLeL yBoundLeU positive hCond.2.2.2.1
                (Or.inr ⟨hSp, hCond.2.2.2.2.1, hCond.2.2.2.2.2⟩))
            else none
        else none
    else none
  else none

/-- Construct a shrinking `WindingOneTrack` using precomputed O(1)-clearance complex slope-Horner refinement,
with interval and lazy Newton fallbacks. -/
def ofInitial (f : CoordinatePolynomial) {p : CoefficientPolynomial}
    (degGe2 : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    {ambient : Box} (initial : WindingOneState p ambient) :
    WindingOneTrack p ambient :=
  have degPos : 0 < p.natDegree := (by decide : 0 < 2).trans_le degGe2
  have nonzero : p.isZero = false := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos degPos
  let fastRefiner : (current : WindingOneState p ambient) → (epsilon : Rational) → (0 < epsilon) →
      Option { next : WindingOneState p ambient //
        next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ epsilon ^ 2 } :=
    if hEq : p = gaussianPolynomial f then
      match tryComplexSlopeCert f ambient with
      | some cert => fun cur eps pos =>
        match tryRefineCertified hEq cert cur eps pos with
        | some fast => some fast
        | none => tryRefineReal f cur eps pos
      | none => fun cur eps pos => tryRefineReal f cur eps pos
    else fun cur eps pos => tryRefineReal f cur eps pos
  let step (current : WindingOneState p ambient) (epsilon : Rational) (positive : 0 < epsilon) :
      { next : WindingOneState p ambient //
        next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ epsilon ^ 2 } :=
    match fastRefiner current epsilon positive with
    | some fast => fast
    | none =>
      let elim := Elimination.Axis.Separated.separatedAxisEliminationCertificate p nonzero degPos
      let next := Track.Newton.Refinement.refineState degGe2 squarefree elim current epsilon positive
      ⟨next,
        Track.Newton.Refinement.refineState_strict degGe2 squarefree elim current epsilon positive,
        Track.Newton.Refinement.refineState_accurate degGe2 squarefree elim current epsilon positive⟩
  { initial := initial
    refine := fun current epsilon positive => (step current epsilon positive).val
    nested := fun current epsilon positive =>
      Box.Refinement.StrictInterior.refines (step current epsilon positive).property.1
    strict := fun current epsilon positive => (step current epsilon positive).property.1
    accurate := fun current epsilon positive => (step current epsilon positive).property.2 }

/-- The initial winding-one state of `ofInitial` is the supplied state. -/
theorem ofInitial_initial (f : CoordinatePolynomial) {p : CoefficientPolynomial}
    (degGe2 : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    {ambient : Box} (initial : WindingOneState p ambient) :
    (ofInitial f degGe2 squarefree initial).initial = initial := by
  unfold ofInitial
  rfl

/-- Package a real-axis `WindingOneTrack` directly as an `Algebraic.Sidecar` via `Owner.isolated`. -/
def toSidecar (f : CoordinatePolynomial) {p : CoefficientPolynomial}
    (degGe2 : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    {ambient : Box} (initial : WindingOneState p ambient) :
    Σ channel : Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed, Algebraic.Sidecar channel := by
  let track := ofInitial f degGe2 squarefree initial
  let sqInput : FTA.Squarefree.Input p := ⟨squarefree, degGe2⟩
  let root := CoherentRoot.certifiedName track sqInput.degreePositive
  let sidecar := Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root sqInput.toPositive)
  exact ⟨root.value, sidecar⟩

end Purelib.RootIsolation.Real.WindingTrack
end
