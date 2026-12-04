module

public import Purelib.Geometry.Rational.Box.Polynomial.Green
public import Purelib.Geometry.Rational.Box.Subdivision.Boundary
public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Exact directed polynomial boundary readings under a coordinate cut -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {horizontal vertical : Sparse Rational 2}

/-- Read the exact original interval integral on one directed side occurrence. -/
@[expose] public def sideIntegral (boundary : PolynomialBoundary box horizontal vertical) (side : Fin 4) : Canonical :=
  Fin.cases (Integral.definiteIntegral boundary.bottom ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩)
    (Fin.cases (Integral.definiteIntegral boundary.right ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩)
      (Fin.cases (Integral.definiteIntegral boundary.top ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩)
        (Fin.cases (Integral.definiteIntegral boundary.left ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩) Fin.elim0))) side

/-- The original exterior side integral is the sum over its actual ordered child occurrences.

The same component polynomials supply the original and child side
restrictions. The exact interval concatenation follows the original signed
clock, including the opposite ordering on the upper and left edges.
-/
public theorem cut_exterior
    (cut : CoordinateCut box) (original : PolynomialBoundary box horizontal vertical)
    (children : (index : Fin 2) → PolynomialBoundary (cut.child index) horizontal vertical) (side : Fin 4) :
    original.sideIntegral side =
      ((cut.exterior side).map (fun piece => (children piece.1).sideIntegral piece.2)).sum := by
  cases cut with
  | vertical coordinate inside =>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
    · show Integral.definiteIntegral original.bottom _ _ =
        Integral.definiteIntegral (children 0).bottom _ _ + (Integral.definiteIntegral (children 1).bottom _ _ + 0)
      rw [original.bottom_eq, (children 0).bottom_eq, (children 1).bottom_eq, add_zero]
      exact Integral.definiteIntegral_concat _ _ ⟨coordinate, 0⟩ _
    · show Integral.definiteIntegral original.right _ _ = Integral.definiteIntegral (children 1).right _ _ + 0
      rw [original.right_eq, (children 1).right_eq, add_zero]
      rfl
    · show Integral.definiteIntegral original.top _ _ =
        Integral.definiteIntegral (children 1).top _ _ + (Integral.definiteIntegral (children 0).top _ _ + 0)
      rw [original.top_eq, (children 1).top_eq, (children 0).top_eq, add_zero]
      exact Integral.definiteIntegral_concat _ _ ⟨coordinate, 0⟩ _
    · show Integral.definiteIntegral original.left _ _ = Integral.definiteIntegral (children 0).left _ _ + 0
      rw [original.left_eq, (children 0).left_eq, add_zero]
      rfl
  | horizontal coordinate inside =>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
    · show Integral.definiteIntegral original.bottom _ _ = Integral.definiteIntegral (children 0).bottom _ _ + 0
      rw [original.bottom_eq, (children 0).bottom_eq, add_zero]
      rfl
    · show Integral.definiteIntegral original.right _ _ =
        Integral.definiteIntegral (children 0).right _ _ + (Integral.definiteIntegral (children 1).right _ _ + 0)
      rw [original.right_eq, (children 0).right_eq, (children 1).right_eq, add_zero]
      exact Integral.definiteIntegral_concat _ _ ⟨coordinate, 0⟩ _
    · show Integral.definiteIntegral original.top _ _ = Integral.definiteIntegral (children 1).top _ _ + 0
      rw [original.top_eq, (children 1).top_eq, add_zero]
      rfl
    · show Integral.definiteIntegral original.left _ _ =
        Integral.definiteIntegral (children 1).left _ _ + (Integral.definiteIntegral (children 0).left _ _ + 0)
      rw [original.left_eq, (children 1).left_eq, (children 0).left_eq, add_zero]
      exact Integral.definiteIntegral_concat _ _ ⟨coordinate, 0⟩ _

/-- The exact integrals on the actual paired interior banks have opposite signs. -/
public theorem cut_bank (cut : CoordinateCut box)
    (children : (index : Fin 2) → PolynomialBoundary (cut.child index) horizontal vertical) :
    (children 1).sideIntegral (cut.bank 1) = -(children 0).sideIntegral (cut.bank 0) := by
  cases cut with
  | vertical coordinate inside =>
    show Integral.definiteIntegral (children 1).left ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩ =
      -Integral.definiteIntegral (children 0).right ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩
    rw [(children 1).left_eq, (children 0).right_eq]
    exact Integral.definiteIntegral_reverse _ _ _
  | horizontal coordinate inside =>
    show Integral.definiteIntegral (children 1).bottom ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩ =
      -Integral.definiteIntegral (children 0).top ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩
    rw [(children 1).bottom_eq, (children 0).top_eq]
    exact Integral.definiteIntegral_reverse _ _ _

/-- Regroup the actual four original directed readings without changing their order. -/
private theorem integral_eq_sideIntegral (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.integral =
      boundary.sideIntegral 0 + boundary.sideIntegral 1 + boundary.sideIntegral 2 + boundary.sideIntegral 3 := by
  rfl

/-- The exact original directed perimeter reading equals the total of the two child perimeters.

Each original side is reassembled in its directed order and the two signed
interior occurrences cancel using their same retained side readings.
-/
public theorem cut_integral (cut : CoordinateCut box) (original : PolynomialBoundary box horizontal vertical)
    (children : (index : Fin 2) → PolynomialBoundary (cut.child index) horizontal vertical) :
    original.integral = (children 0).integral + (children 1).integral := by
  rw [integral_eq_sideIntegral, integral_eq_sideIntegral, integral_eq_sideIntegral]
  have bottom := cut_exterior cut original children 0
  have right := cut_exterior cut original children 1
  have top := cut_exterior cut original children 2
  have left := cut_exterior cut original children 3
  have bank := cut_bank cut children
  cases cut with
  | vertical coordinate inside =>
    change (children 1).sideIntegral 3 = -(children 0).sideIntegral 1 at bank
    rw [bottom, right, top, left]
    change (children 0).sideIntegral 0 + ((children 1).sideIntegral 0 + 0) +
      ((children 1).sideIntegral 1 + 0) + ((children 1).sideIntegral 2 + ((children 0).sideIntegral 2 + 0)) +
        ((children 0).sideIntegral 3 + 0) = _
    rw [bank]
    ring1
  | horizontal coordinate inside =>
    change (children 1).sideIntegral 0 = -(children 0).sideIntegral 2 at bank
    rw [bottom, right, top, left]
    change ((children 0).sideIntegral 0 + 0) +
      ((children 0).sideIntegral 1 + ((children 1).sideIntegral 1 + 0)) + ((children 1).sideIntegral 2 + 0) +
        ((children 1).sideIntegral 3 + ((children 0).sideIntegral 3 + 0)) = _
    rw [bank]
    ring1

end Purelib.Geometry.Rational.Box.PolynomialBoundary
