module

public import Purelib.Geometry.Rational.Box.Polynomial.Green
public import Purelib.Integration.Partition.Interval
public import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Tactic.Ring

/-! # Exact Green integrals along a horizontal interval chain -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Partition (Interval)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Multivariate (Sparse)

/-- An original left-to-right coordinate increment includes the two directed horizontal readings and a seam value. -/
private def verticalPrimitive (horizontal vertical : Sparse Rational 2) (bottom top x : Rational) : Canonical :=
  Integral.definiteIntegral (horizontal.horizontal bottom) 0 ⟨x, 0⟩ -
    Integral.definiteIntegral (horizontal.horizontal top) 0 ⟨x, 0⟩ +
      Integral.definiteIntegral (vertical.vertical x) ⟨bottom, 0⟩ ⟨top, 0⟩

/-- The original directed perimeter is its endpoint increment, with actual right and left seam values.

The top and left clocks read the corresponding negative integrals.
Identical seam coordinates therefore have identical seam values on both
incident original boxes.
-/
private theorem integral_increment {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.integral =
      verticalPrimitive horizontal vertical box.yLower box.yUpper box.xUpper -
        verticalPrimitive horizontal vertical box.yLower box.yUpper box.xLower := by
  let lower : Canonical := ⟨box.xLower, 0⟩
  let upper : Canonical := ⟨box.xUpper, 0⟩
  have bottom := Integral.definiteIntegral_concat (horizontal.horizontal box.yLower) 0 lower upper
  have top := Integral.definiteIntegral_concat (horizontal.horizontal box.yUpper) 0 lower upper
  unfold integral verticalPrimitive
  rw [boundary.bottom_eq, boundary.right_eq, boundary.top_eq, boundary.left_eq,
    Integral.definiteIntegral_reverse (horizontal.horizontal box.yUpper) lower upper,
    Integral.definiteIntegral_reverse (vertical.vertical box.xLower) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩]
  change _ =
    (Integral.definiteIntegral (horizontal.horizontal box.yLower) 0 upper -
      Integral.definiteIntegral (horizontal.horizontal box.yUpper) 0 upper +
      Integral.definiteIntegral (vertical.vertical box.xUpper) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩) -
    (Integral.definiteIntegral (horizontal.horizontal box.yLower) 0 lower -
      Integral.definiteIntegral (horizontal.horizontal box.yUpper) 0 lower +
      Integral.definiteIntegral (vertical.vertical box.xLower) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩)
  rw [bottom, top]
  ring1

/-- The retained chain cancels each shared actual endpoint in the ordered sum of increments. -/
private theorem chain_increments (value : Rational → Canonical) {start finish : Rational} {intervals : List Interval}
    (chain : Interval.Chain start finish intervals) :
    gaussianSum (intervals.map fun interval => value interval.finish - value interval.start) =
      value finish - value start := by
  induction chain with
  | nil point =>
      exact (Purelib.Data.Gaussian.Basic.sub_self (value point)).symm
  | @cons start middle finish tail _ retained =>
      change (value middle - value start) +
        gaussianSum (tail.map fun interval => value interval.finish - value interval.start) =
        value finish - value start
      rw [retained]
      ring1

/-- The sum of the exact generated perimeters is the original box perimeter.

Each child retains the original lower and upper heights and the actual
successive horizontal endpoints. Interior vertical readings cancel
pairwise with their orientation. The two horizontal sides concatenate
through the very same endpoints.
-/
theorem integral_verticalChain {box : Box} {horizontal vertical : Sparse Rational 2}
    (parent : PolynomialBoundary box horizontal vertical) {intervals : List Interval}
    (chain : Interval.Chain box.xLower box.xUpper intervals) (children : Fin intervals.length → Box)
    (xLower : ∀ i, (children i).xLower = (intervals[i.val]'i.isLt).start)
    (xUpper : ∀ i, (children i).xUpper = (intervals[i.val]'i.isLt).finish)
    (yLower : ∀ i, (children i).yLower = box.yLower)
    (yUpper : ∀ i, (children i).yUpper = box.yUpper)
    (boundary : ∀ i, PolynomialBoundary (children i) horizontal vertical) :
    parent.integral = gaussianSum (List.ofFn fun index => (boundary index).integral) := by
  let value := verticalPrimitive horizontal vertical box.yLower box.yUpper
  have child (index : Fin intervals.length) : (boundary index).integral =
      value (intervals[index.val]'index.isLt).finish - value (intervals[index.val]'index.isLt).start := by
    rw [integral_increment, yLower, yUpper, xLower, xUpper]
  rw [integral_increment]
  have word := Purelib.Data.List.OfFn.Basic.ofFn_congr child
  rw [word]
  have table := Purelib.Data.List.OfFn.Basic.ofFn_map_cast intervals rfl
    (fun interval => value interval.finish - value interval.start)
  exact (chain_increments value chain).symm.trans (congrArg gaussianSum table.symm)

end Purelib.Geometry.Rational.Box.PolynomialBoundary
