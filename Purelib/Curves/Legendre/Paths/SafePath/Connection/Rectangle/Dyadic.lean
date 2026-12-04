module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Square
public import Purelib.Data.Rat.AccuracyRequest
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat (AccuracyRequest)
/-! # Finite tolerance selection on the original Legendre boundary Euler routes -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Approximation.Rational
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian

variable {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)

/-- The original square-grid bound before dyadic refinement of the supplied positive base multiplier. -/
def boundaryScale (multiplier : Nat) (initial : Vec Canonical 2) : Rational :=
  endpointAllowance zero one initial * width (refinedCount zero one multiplier) ^ 2

/-- The base bound is nonnegative because it bounds the original squared endpoint difference. -/
private theorem boundaryScale_nonnegative (multiplier : Nat) (positive : 0 < multiplier)
    (initial : Vec Canonical 2) : 0 ≤ boundaryScale zero one multiplier initial :=
  (Norm.vector_nonnegative _).trans (boundary_difference_le zero one multiplier positive initial)

/-- The square of the original reciprocal dyadic count gives the exact quarter power. -/
private theorem dyadic_width_sq (depth : Nat) : width (2 ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := by
  induction depth with
  | zero => decide +kernel
  | succ depth prior =>
      calc
        _ = width (2 ^ depth) ^ 2 * width 2 ^ 2 := by
          rewrite [Nat.pow_succ, width_refine]
          ring1
        _ = _ := by rw [prior, show width 2 ^ 2 = (1 / 4 : Rational) by decide +kernel, pow_succ]

/-- At each actual dyadic refinement, the original square-grid allowance equals the exact search radius.

The positive base multiplier stays inside the same original whole-axis
count, so the scalar search pays the grid that both boundary traces use.
-/
theorem boundaryScale_dyadic (multiplier depth : Nat) (initial : Vec Canonical 2) :
    endpointAllowance zero one initial * width (refinedCount zero one (multiplier * 2 ^ depth)) ^ 2 =
      quarterRadius (boundaryScale zero one multiplier initial) depth := by
  have count : refinedCount zero one (multiplier * 2 ^ depth) =
      refinedCount zero one multiplier * 2 ^ depth := (Nat.mul_assoc _ _ _).symm
  rewrite [count, width_refine, quarterRadius_eq_mul_pow, ← dyadic_width_sq]
  unfold boundaryScale
  ring1

/-- The original finite quarter-radius search at the exact retained rectangle's base scale. -/
abbrev BoundarySelection (multiplier depthFloor : Nat) (initial : Vec Canonical 2) (request : AccuracyRequest) :=
  Geometric.Search.Selection (boundaryScale zero one multiplier initial) depthFloor request.tolerance

/-- Choose one paid dyadic depth after the supplied preparation floor and positive base multiplier.

The original geometric search retains its computed finite fuel, stage and
strict allowance. It makes no Euler calls while selecting the grid.
-/
def selectBoundary (multiplier : Nat) (positive : 0 < multiplier) (depthFloor : Nat)
    (initial : Vec Canonical 2) (request : AccuracyRequest) :
    BoundarySelection zero one multiplier depthFloor initial request :=
  Geometric.Search.Selection.build (boundaryScale zero one multiplier initial)
    (boundaryScale_nonnegative zero one multiplier positive initial) depthFloor request.tolerance request.positive

namespace BoundarySelection

variable {zero one} {multiplier depthFloor : Nat} {initial : Vec Canonical 2} {request : AccuracyRequest}

/-- The common refinement multiplies the originally supplied base by the search's actual power of two. -/
@[expose] def refinement (selected : BoundarySelection zero one multiplier depthFloor initial request) : Nat :=
  multiplier * 2 ^ selected.stage

/-- A positive original multiplier gives a positive actual selected refinement. -/
theorem refinement_positive (selected : BoundarySelection zero one multiplier depthFloor initial request)
    (positive : 0 < multiplier) : 0 < selected.refinement :=
  Nat.mul_pos positive (Nat.pow_pos (by decide +kernel))

/-- Execute the two original boundary routes on the same selected count.

Both traces use the original box and initial vector. The pair keeps the
horizontal-first route first and the vertical-first route second.
-/
def values (selected : BoundarySelection zero one multiplier depthFloor initial request) :
    Vec Canonical 2 × Vec Canonical 2 :=
  let steps := refinedCount zero one selected.refinement
  ⟨endpoint box (0 : Fin (steps * steps + 1)) initial, endpoint box (Fin.last (steps * steps)) initial⟩

/-- The first retained reading is the original horizontal-first boundary Euler endpoint. -/
theorem values_horizontal (selected : BoundarySelection zero one multiplier depthFloor initial request) :
    let steps := refinedCount zero one selected.refinement
    selected.values.1 = endpoint box (0 : Fin (steps * steps + 1)) initial := (rfl)

/-- The second retained reading is the original vertical-first boundary Euler endpoint. -/
theorem values_vertical (selected : BoundarySelection zero one multiplier depthFloor initial request) :
    let steps := refinedCount zero one selected.refinement
    selected.values.2 = endpoint box (Fin.last (steps * steps)) initial := (rfl)

/-- The retained allowance bounds the actual squared difference of the two selected original boundary readings. -/
theorem values_difference_le (selected : BoundarySelection zero one multiplier depthFloor initial request)
    (positive : 0 < multiplier) :
    Norm.vector (zipWith (· - ·) selected.values.1 selected.values.2) ≤ selected.allowance := by
  have paid := boundary_difference_le zero one selected.refinement (selected.refinement_positive positive) initial
  rw [selected.allowance_eq]
  exact paid.trans_eq (boundaryScale_dyadic zero one multiplier selected.stage initial)

/-- The actual selected boundary readings meet the original strict squared-error request. -/
theorem values_accurate (selected : BoundarySelection zero one multiplier depthFloor initial request)
    (positive : 0 < multiplier) :
    Norm.vector (zipWith (· - ·) selected.values.1 selected.values.2) < request.tolerance :=
  (selected.values_difference_le positive).trans_lt selected.accurate

end BoundarySelection

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
