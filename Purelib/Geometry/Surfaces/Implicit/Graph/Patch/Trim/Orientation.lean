module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Geodesic
import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Original tangent orientation of the boundary of a trimmed implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}

/-- Read the retained sign as one orientation choice. -/
public def positive {range : Bounds} : StrictSign range → Bool
  | .positive _ => true
  | .negative _ => false

/-- A contained value is positive precisely when the original retained interval has positive sign. -/
public theorem positive_iff {range : Bounds} (sign : StrictSign range) {value : Rational}
    (inside : range.Contains value) : positive sign = true ↔ 0 < value := by
  cases sign with
  | positive margin => exact ⟨fun _ => margin.trans_le inside.1, fun _ => rfl⟩
  | negative margin =>
    exact ⟨fun falsePositive => Bool.noConfusion falsePositive, fun strict =>
      (lt_irrefl _ (strict.trans (inside.2.trans_lt margin))).elim⟩

/-- Direction along the remaining clock for the boundary of the original retained `trim ≤ 0` side.

The normal points along the original equation gradient. In cyclic base
order a positive trim derivative on the first axis points the boundary
toward the second. Reversing either signed derivative reverses that choice.
-/
public def clockAscending (patch : Patch equation box normal) (axis : Fin 3)
    {range : Bounds} (direction : StrictSign range) : Bool :=
  let parity := positive patch.orientation == positive direction
  if axis = (graphAxes normal).t then parity else !parity

/-- The ambient directed clock includes the original normal sign of the positive-chart turning clock. -/
public theorem clockAscending_eq_boundaryForward (patch : Patch equation box normal) (clock : Bool)
    {range : Bounds} (direction : StrictSign range) :
    clockAscending patch (solvingAxis normal clock) direction =
      if positive patch.orientation then Differential.boundaryForward clock direction
      else !(Differential.boundaryForward clock direction) := by
  have chartRead : Differential.boundaryForward clock direction = if positive direction then !clock else clock := by
    cases direction with
    | positive signed =>
      rw [Differential.boundaryForward_positive clock signed]
      rfl
    | negative signed =>
      rw [Differential.boundaryForward_negative clock signed]
      rfl
  rw [chartRead]
  unfold clockAscending
  cases clock
  · have solved : solvingAxis normal false = (graphAxes normal).t := (rfl)
    rw [solved, ite_eq_left rfl]
    generalize readNormal : positive patch.orientation = forward
    generalize readSolve : positive direction = ascending
    cases forward <;> cases ascending <;> rfl
  · have solved : solvingAxis normal true = (graphAxes normal).r := (rfl)
    rw [solved, ite_eq_right (graphAxes_distinct normal).1.symm]
    generalize readNormal : positive patch.orientation = forward
    generalize readSolve : positive direction = ascending
    cases forward <;> cases ascending <;> rfl

/-- The raw oriented rate is the chart-normalized rate multiplied by the original normal sign. -/
public theorem directed_clockAscending (patch : Patch equation box normal) (clock : Bool)
    {range : Bounds} (direction : StrictSign range) (rate : Rational) :
    Differential.directed (clockAscending patch (solvingAxis normal clock) direction) rate =
      Differential.directed (positive patch.orientation)
        (Differential.directed (Differential.boundaryForward clock direction) rate) := by
  rw [clockAscending_eq_boundaryForward]
  generalize readNormal : positive patch.orientation = forward
  generalize readClock : Differential.boundaryForward clock direction = ascending
  cases forward <;> cases ascending <;> first | rfl | exact (neg_neg rate).symm

/-- The checked determinant orientation of two strict source intervals gives the sign of their product. -/
private theorem productSign {left right : Bounds} (first : StrictSign left) (last : StrictSign right)
    {x y : Rational} (inLeft : left.Contains x) (inRight : right.Contains y) :
    if positive first == positive last then 0 < x * y else x * y < 0 := by
  cases first <;> cases last
  · exact Arithmetic.mul_pos_direct (‹0 < left.lower›.trans_le inLeft.1) (‹0 < right.lower›.trans_le inRight.1)
  · exact Arithmetic.mul_neg_of_pos_of_neg_direct (‹0 < left.lower›.trans_le inLeft.1)
      (inRight.2.trans_lt ‹right.upper < 0›)
  · exact Arithmetic.mul_neg_of_neg_of_pos_direct (inLeft.2.trans_lt ‹left.upper < 0›)
      (‹0 < right.lower›.trans_le inRight.1)
  · exact Arithmetic.mul_pos_of_neg_of_neg_direct (inLeft.2.trans_lt ‹left.upper < 0›)
      (inRight.2.trans_lt ‹right.upper < 0›)

/-- Drop the normal component of the original two-polynomial ambient cross product in cyclic graph coordinates. -/
public def projectedTangent (equation trim : Sparse Rational 3) (normal : Fin 3)
    (point : Fin 3 → Rational) : Canonical :=
  let axes := graphAxes normal
  let f := fun i => (equation.coordinateDerivative i).eval point
  let g := fun i => (trim.coordinateDerivative i).eval point
  let cross := Vector3.cross (⟨f axes.t, f axes.r, f normal⟩ : Vector3 Rational) ⟨g axes.t, g axes.r, g normal⟩
  ⟨cross.t, cross.r⟩

/-- Read the two projected components of the original ambient polynomial cross product. -/
public theorem projectedTangent_read (equation trim : Sparse Rational 3) (normal : Fin 3)
    (point : Fin 3 → Rational) :
    let axes := graphAxes normal
    let f := fun i => (equation.coordinateDerivative i).eval point
    let g := fun i => (trim.coordinateDerivative i).eval point
    let cross := Vector3.cross (⟨f axes.t, f axes.r, f normal⟩ : Vector3 Rational) ⟨g axes.t, g axes.r, g normal⟩
    projectedTangent equation trim normal point = ⟨cross.t, cross.r⟩ := (rfl)

/-- The literal component of the same original projected tangent along the remaining graph clock. -/
public def clockTangent (equation trim : Sparse Rational 3) (normal axis : Fin 3)
    (point : Fin 3 → Rational) : Rational :=
  let tangent := projectedTangent equation trim normal point
  if axis = (graphAxes normal).t then tangent.im else tangent.re

/-- Read the original remaining-clock component from the projected ambient tangent. -/
public theorem clockTangent_eq (equation trim : Sparse Rational 3) (normal axis : Fin 3)
    (point : Fin 3 → Rational) :
    clockTangent equation trim normal axis point =
      if axis = (graphAxes normal).t then (projectedTangent equation trim normal point).im
      else (projectedTangent equation trim normal point).re := (rfl)

/-- The selected clock orientation is exactly the strict sign of the original ambient tangent.

The tangent is the original equation gradient crossed with the original
trim gradient. The retained slope range comes from their actual minor,
and the original normal secant gives the sign of the divisor.
-/
public theorem clockTangent_signed (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) (direction : StrictSign (patch.trimSlopeRange ranges axis))
    {point : Fin 3 → Rational} (inside : box.Contains point) :
    if clockAscending patch axis direction then 0 < clockTangent equation trim normal axis point
    else clockTangent equation trim normal axis point < 0 := by
  let f := fun i => (equation.coordinateDerivative i).eval point
  let g := fun i => (trim.coordinateDerivative i).eval point
  let minor := g axis * f normal - f axis * g normal
  let slope := minor / f normal
  have normalRange := (patch.tests.secants normal).derivative_contains inside
  have slopeRange := patch.trimSlopeRange_contains_derivative ranges axis inside
  have signed := productSign patch.orientation direction normalRange slopeRange
  change (if positive patch.orientation == positive direction then 0 < f normal * slope
    else f normal * slope < 0) at signed
  have product : f normal * slope = minor := by
    change f normal * (minor / f normal) = minor
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne minor _ (patch.orientation.ne_zero normalRange)
  rw [product] at signed
  have zero : -(0 : Rational) = 0 := by decide +kernel
  unfold clockAscending
  by_cases first : axis = (graphAxes normal).t
  · have tangentRead : clockTangent equation trim normal axis point = minor := by
      unfold clockTangent
      rw [ite_eq_left first]
      change f normal * g (graphAxes normal).t - g normal * f (graphAxes normal).t = minor
      rw [← first]
      unfold minor
      ring1
    rw [tangentRead, ite_eq_left first]
    exact signed
  · have last : axis = (graphAxes normal).r := by
      rcases graphAxes_complete normal axis with h | h | h
      · exact (first h).elim
      · exact h
      · exact (transverse h).elim
    have tangentRead : clockTangent equation trim normal axis point = -minor := by
      unfold clockTangent
      rw [ite_eq_right first]
      change f (graphAxes normal).r * g normal - g (graphAxes normal).r * f normal = -minor
      rw [← last]
      unfold minor
      ring1
    rw [tangentRead, ite_eq_right first]
    generalize parity : (positive patch.orientation == positive direction) = selected at signed ⊢
    cases selected
    · rw [Bool.not_false, ite_eq_left (Eq.refl true)]
      rw [ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] at signed
      exact zero.symm.trans_lt (Arithmetic.neg_lt_neg_direct signed)
    · rw [ite_eq_right (by decide +kernel : ¬ (!true) = true)]
      rw [ite_eq_left (rfl : true = true)] at signed
      exact (Arithmetic.neg_lt_neg_direct signed).trans_eq zero

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation
