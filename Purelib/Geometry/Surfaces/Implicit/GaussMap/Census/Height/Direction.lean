module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Height.Samples
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Data.Rat.Interval.Avoid
import Purelib.Tactic.Ring

/-! # Choose a rational chart direction separating original physical heights -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.HeightDirection

open Purelib.Data
open List.FilterMap (mem_filterMap)
open List.OfFn.Basic (mem_ofFn)
open Rat
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {count : Nat}

/-- The finite Cartesian enumeration of the original vertex occurrences. -/
private def pairs (count : Nat) : List (Fin count × Fin count) :=
  (List.ofFn fun first : Fin count => List.ofFn fun last : Fin count => (first, last)).flatten

/-- Every original pair occurs in the exact finite enumeration. -/
private theorem pair_mem (first last : Fin count) : (first, last) ∈ pairs count :=
  Purelib.Data.List.mem_flatten_of_mem (mem_ofFn.mpr ⟨first, rfl⟩) (mem_ofFn.mpr ⟨last, rfl⟩)

/-- The forbidden second coordinate for a pair that shares its first physical coordinate. -/
private def forbiddenY (points : Fin count → Vector3 Rational) (pair : Fin count × Fin count) : Option Rational :=
  let first := points pair.1
  let last := points pair.2
  if first.t = last.t ∧ first.r ≠ last.r then
    some (-(first.s - last.s) / (first.r - last.r))
  else none

/-- The forbidden first coordinate at the selected second coordinate for a pair with different first coordinates. -/
private def forbiddenX (points : Fin count → Vector3 Rational) (y : Rational)
    (pair : Fin count × Fin count) : Option Rational :=
  let first := points pair.1
  let last := points pair.2
  if first.t ≠ last.t then some (-(y * (first.r - last.r) + (first.s - last.s)) / (first.t - last.t))
  else none

/-- A vanishing rational coordinate difference identifies the two original coordinates. -/
private theorem eq_of_sub_zero {first last : Rational} (zero : first - last = 0) : first = last := by
  calc
    first = (first - last) + last := by ring1
    _ = last := by rw [zero]; ring1

/-- Solving an affine equality for its original nonzero coefficient. -/
private theorem solve {coefficient value offset : Rational} (nonzero : coefficient ≠ 0)
    (zero : value * coefficient + offset = 0) : value = -offset / coefficient := by
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  calc
    value * coefficient = (value * coefficient + offset) - offset := by ring1
    _ = -offset := by rw [zero]; ring1

set_option genInjectivity false in
/-- A strictly interior rational direction separates the actual original physical height samples. -/
public structure Selected (target : Box) (points : Fin count → Vector3 Rational) where
  /-- The selected actual direction in the original projective chart. -/
  ray : Point Rational
  /-- Both rational coordinates lie strictly inside the supplied original rectangle. -/
  inside : target.StrictContains ⟨ray.x, ray.y⟩
  /-- Each original physical height is distinct at this exact direction. -/
  strict : Function.Injective (fun vertex => ray.x * (points vertex).t + ray.y * (points vertex).r + (points vertex).s)

/-- The retained direction separates the actual height of every original polynomial with this ray. -/
public theorem Selected.height_injective {target : Box} {points : Fin count → Vector3 Rational}
    (selected : Selected target points) (equation : Sparse Rational 3) :
    Function.Injective (fun vertex => (NormalEquations.build equation selected.ray).height (points vertex)) := by
  intro first last equal
  change (NormalEquations.build equation selected.ray).height (points first) =
    (NormalEquations.build equation selected.ray).height (points last) at equal
  rw [NormalEquations.height_eq, NormalEquations.height_eq] at equal
  exact selected.strict equal

set_option genInjectivity false in
/-- Direction selection certifies physical separation or records an exact original obstruction. -/
public inductive Inspection (target : Box) (points : Fin count → Vector3 Rational) where
  /-- One original interval has zero width, so there is no strictly interior chart direction. -/
  | degenerate (failed : ¬ target.Proper)
  /-- Two distinct original vertices have identical three-coordinate samples. -/
  | coincident (first last : Fin count) (different : first ≠ last) (equal : points first = points last)
  /-- This actual original rectangle has a rational direction with strictly distinct heights. -/
  | separated (selected : Selected target points)

/-- Find a checked strictly interior direction by selecting its second and then its first coordinate.

First separate pairs sharing their first coordinate. Their heights stay
different during the first-coordinate selection. The remaining pairs
each supply one forbidden first-coordinate value at that same second
coordinate. Coincident samples retain both original occurrences.
-/
public def inspect (target : Box) (points : Fin count → Vector3 Rational) : Inspection target points := by
  letI : Decidable target.Proper := inferInstanceAs (Decidable
    (target.xLower < target.xUpper ∧ target.yLower < target.yUpper))
  if proper : target.Proper then
    let original := pairs count
    let duplicate (pair : Fin count × Fin count) : Bool :=
      decide (pair.1 ≠ pair.2 ∧ points pair.1 = points pair.2)
    cases located : original.find? duplicate with
    | some pair =>
      have accepted : duplicate pair = true :=
        List.Search.find?_eq_some_accepts_certificate located
      have checked : pair.1 ≠ pair.2 ∧ points pair.1 = points pair.2 := of_decide_eq_true accepted
      exact .coincident pair.1 pair.2 checked.1 checked.2
    | none =>
      have distinct : Function.Injective points := by
        intro first last equal
        if same : first = last then exact same
        else
          have rejected := List.Search.find?_eq_none.mp located (first, last) (pair_mem first last)
          have accepted : duplicate (first, last) = true := decide_eq_true ⟨same, equal⟩
          rw [accepted] at rejected
          cases rejected
      let vertical : Interval.Bounds := ⟨target.yLower, target.yUpper, target.y_valid⟩
      let y := vertical.avoid proper.2 (original.filterMap (forbiddenY points))
      let horizontal : Interval.Bounds := ⟨target.xLower, target.xUpper, target.x_valid⟩
      let x := horizontal.avoid proper.1 (original.filterMap (forbiddenX points y.val))
      refine .separated ⟨⟨x.val, y.val⟩, ⟨x.property.1, x.property.2.1, y.property.1, y.property.2.1⟩, ?_⟩
      intro i j height
      let first := points i
      let last := points j
      change x.val * first.t + y.val * first.r + first.s =
        x.val * last.t + y.val * last.r + last.s at height
      have balance : x.val * (first.t - last.t) + (y.val * (first.r - last.r) + (first.s - last.s)) = 0 := by
        calc
          _ = (x.val * first.t + y.val * first.r + first.s) -
              (x.val * last.t + y.val * last.r + last.s) := by ring1
          _ = 0 := by rw [height]; ring1
      if horizontalEqual : first.t = last.t then
        have remaining : y.val * (first.r - last.r) + (first.s - last.s) = 0 := by
          rw [horizontalEqual, sub_self, Fraction.Field.mul_zero_direct, zero_add] at balance
          exact balance
        if verticalEqual : first.r = last.r then
          have lastEqual : first.s = last.s := by
            rw [verticalEqual, sub_self, Fraction.Field.mul_zero_direct, zero_add] at remaining
            exact eq_of_sub_zero remaining
          exact distinct (Vector3.ext horizontalEqual verticalEqual lastEqual)
        else
          have member : -(first.s - last.s) / (first.r - last.r) ∈ original.filterMap (forbiddenY points) :=
            mem_filterMap.mpr ⟨(i, j), pair_mem i j, by
              unfold forbiddenY
              rw [ite_eq_left (show (points i).t = (points j).t ∧ (points i).r ≠ (points j).r from
                ⟨horizontalEqual, verticalEqual⟩)]⟩
          exact False.elim (y.property.2.2 _ member (solve (fun zero => verticalEqual (eq_of_sub_zero zero)) remaining))
      else
        have member : -(y.val * (first.r - last.r) + (first.s - last.s)) / (first.t - last.t) ∈
            original.filterMap (forbiddenX points y.val) :=
          mem_filterMap.mpr ⟨(i, j), pair_mem i j, by
            unfold forbiddenX
            rw [ite_eq_left (show (points i).t ≠ (points j).t from horizontalEqual)]⟩
        exact False.elim (x.property.2.2 _ member (solve (fun zero => horizontalEqual (eq_of_sub_zero zero)) balance))
  else exact .degenerate proper

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.HeightDirection
