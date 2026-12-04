module

import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Order.Square
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

/-!
# Rational images of two original atlas cells

The original cells use the same parameter box but different quadratic first
coordinates. Their rational images are separated despite overlapping real
coordinate intervals. The two selected images have a rational midpoint whose
first coordinate has no rational preimage under either map.

The region is the actual union of the original bounded cell images. Coverage
computes a cell and preimage by inspecting both rational square inputs and
checking the two signs and the original bounds. The regression supplies no
boundary-cover certificate, `FaceInputs`, paid boundary batch, general atlas
failure, or independent integral.
-/

namespace TestPurelib.Geometry.AtlasRationalImageSeparation

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational
open Purelib.Geometry.Surfaces.Atlas (CellPreimage)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The shared original parameter box. -/
private def box : Box := ⟨1 / 4, 5 / 8, 0, 1, by decide, by decide⟩

/-- The original first and second quadratic map coordinates. -/
private def maps (cell : Fin 2) : RationalMap :=
  ⟨RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant (if cell.val = 0 then 1 else 2))
    (Sparse.mul (Sparse.atom 0) (Sparse.atom 0))), RationalFunction.ofPolynomial (Sparse.atom 1)⟩

/-- Both original cells are assigned to the only face. -/
private def cellFace (_ : Fin 2) : Fin 1 := 0

/-- Both cells retain the same original box. -/
private def boxes (_ : Fin 2) : Box := box

/-- The original finite cell word. -/
private def word : List (Fin 2) := [0, 1]

/-- The original physical position is the identity. -/
private def position (_ : Fin 1) (p : Point Rational) : Point Rational := p

/-- The first original parameter and its actual image. -/
private def firstParameter : Point Rational := ⟨1 / 2, 7 / 16⟩
/-- The first physical endpoint. -/
private def firstImage : Point Rational := ⟨1 / 4, 7 / 16⟩

/-- The second original parameter and its actual image. -/
private def secondParameter : Point Rational := ⟨3 / 8, 15 / 32⟩
/-- The second physical endpoint. -/
private def secondImage : Point Rational := ⟨9 / 32, 15 / 32⟩

/-- Both polynomial-coordinate maps are defined at every rational parameter. -/
private theorem maps_defined (cell : Fin 2) (p : Point Rational) : (maps cell).Defined p :=
  ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩

/-- The actual first coordinate of each map reads its original quadratic formula. -/
private theorem maps_x (cell : Fin 2) (p : Point Rational) :
    ((maps cell).eval p).x = (if cell.val = 0 then 1 else 2) * (p.x * p.x) := by
  change (RationalFunction.ofPolynomial _).eval (Point.environment p) = _
  rw [RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_constant,
    Sparse.eval_mul, Sparse.eval_atom, Point.environment_zero]

/-- The actual second coordinate of each map is the original second parameter. -/
private theorem maps_y (cell : Fin 2) (p : Point Rational) : ((maps cell).eval p).y = p.y := by
  change (RationalFunction.ofPolynomial _).eval (Point.environment p) = _
  rw [RationalFunction.eval_ofPolynomial, Sparse.eval_atom, Point.environment_one]

/-- The retained first endpoint is an actual preimage in the original cell word. -/
private def firstPreimage : CellPreimage position cellFace boxes maps word 0 firstImage :=
  ⟨0, firstParameter, List.Mem.head _, by decide, by decide, by decide, by decide⟩

/-- The retained second endpoint is an actual preimage in the original cell word. -/
private def secondPreimage : CellPreimage position cellFace boxes maps word 0 secondImage :=
  ⟨1, secondParameter, List.Mem.tail _ (List.Mem.head _), by decide, by decide, by decide, by decide⟩

/-- Both original preimages are strictly inside their parameter boxes. -/
theorem endpoints_strict :
    (boxes firstPreimage.1).StrictContains ⟨firstPreimage.2.val.x, firstPreimage.2.val.y⟩ ∧
    (boxes secondPreimage.1).StrictContains ⟨secondPreimage.2.val.x, secondPreimage.2.val.y⟩ := by
  change box.StrictContains ⟨1 / 2, 7 / 16⟩ ∧ box.StrictContains ⟨3 / 8, 15 / 32⟩
  unfold Box.StrictContains box
  constructor <;> decide

/-- The endpoint first coordinates have midpoint 17/64. -/
theorem midpoint_coordinate : (firstImage.x + secondImage.x) / 2 = 17 / 64 := by
  change ((1 / 4 : Rational) + 9 / 32) / 2 = 17 / 64
  decide +kernel

/-- The checked rational inspection rules out a first-map midpoint preimage. -/
theorem midpoint_not_square : ∀ u : Rational, u * u ≠ 17 / 64 :=
  (Square.inspect (17 / 64 : Rational)).not_square_of_missing (by decide +kernel)

/-- The checked rational inspection rules out a second-map midpoint preimage. -/
theorem midpoint_not_double_square : ∀ u : Rational, u * u ≠ 17 / 128 :=
  (Square.inspect (17 / 128 : Rational)).not_square_of_missing (by decide +kernel)

/-- Each original cell is injective on its original open parameter box. -/
theorem cell_injective :
    Purelib.Geometry.Surfaces.Atlas.CellInjective position cellFace boxes maps word := by
  intro cell _ first last firstInside _ lastInside _ same
  have firstPositive : 0 < first.x := (show (0 : Rational) < 1 / 4 by decide).trans firstInside.1
  have lastPositive : 0 < last.x := (show (0 : Rational) < 1 / 4 by decide).trans lastInside.1
  have xeq := congrArg Point.x same
  change ((maps cell).eval first).x = ((maps cell).eval last).x at xeq
  rw [maps_x, maps_x] at xeq
  have coefficient : (if cell.val = 0 then (1 : Rational) else 2) ≠ 0 := by
    split <;> decide
  have squares := Fraction.mul_left_cancel_of_nonzero coefficient xeq
  have equalX : first.x = last.x := by
    rcases lt_trichotomy first.x last.x with less | equal | greater
    · have strict := Fraction.Order.Square.square_lt_square_of_nonneg_of_lt
        firstPositive.le less
      have contradiction : first.x * first.x < last.x * last.x := by simpa only [pow_two] using strict
      exact False.elim ((ne_of_lt contradiction) squares)
    · exact equal
    · have strict := Fraction.Order.Square.square_lt_square_of_nonneg_of_lt
        lastPositive.le greater
      have contradiction : last.x * last.x < first.x * first.x := by simpa only [pow_two] using strict
      exact False.elim ((ne_of_lt contradiction) squares.symm)
  have yeq := congrArg Point.y same
  change ((maps cell).eval first).y = ((maps cell).eval last).y at yeq
  rw [maps_y, maps_y] at yeq
  exact Point.ext equalX yeq

/-- A nonzero rational denominator cannot relate two rational squares by a factor of two. -/
private theorem square_separation (u v : Rational) (vNonzero : v ≠ 0) :
    u * u ≠ 2 * (v * v) := by
  intro equal
  have inverse : v * v⁻¹ = 1 := Fraction.Field.mul_inv_cancel v vNonzero
  have impossible : (u * v⁻¹) * (u * v⁻¹) = 2 := by
    calc
      _ = (u * u) * (v⁻¹ * v⁻¹) := by ring1
      _ = (2 * (v * v)) * (v⁻¹ * v⁻¹) := by rw [equal]
      _ = 2 * (v * v⁻¹) * (v * v⁻¹) := by ring1
      _ = 2 := by rw [inverse]; ring1
  exact (Square.inspect (2 : Rational)).not_square_of_missing (by decide +kernel) _ impossible

/-- Distinct original cells have disjoint rational images on their open boxes. -/
theorem cell_disjoint :
    Purelib.Geometry.Surfaces.Atlas.CellDisjoint position cellFace boxes maps word := by
  intro first _ last _ different _ p pInside _ q qInside _ same
  have pNonzero : p.x ≠ 0 := ne_of_gt ((show (0 : Rational) < 1 / 4 by decide).trans pInside.1)
  have qNonzero : q.x ≠ 0 := ne_of_gt ((show (0 : Rational) < 1 / 4 by decide).trans qInside.1)
  have equal := congrArg Point.x same
  change ((maps first).eval p).x = ((maps last).eval q).x at equal
  rw [maps_x, maps_x] at equal
  by_cases f : first.val = 0
  · by_cases l : last.val = 0
    · exact different (Fin.ext (f.trans l.symm))
    · rw [ite_eq_left f, ite_eq_right l, _root_.one_mul] at equal
      exact square_separation p.x q.x qNonzero equal
  · by_cases l : last.val = 0
    · rw [ite_eq_right f, ite_eq_left l, _root_.one_mul] at equal
      exact square_separation q.x p.x pNonzero equal.symm
    · have fv : first.val = 1 := by have h := first.isLt; omega0
      have lv : last.val = 1 := by have h := last.isLt; omega0
      exact different (Fin.ext (fv.trans lv.symm))

/-- The original determinant reads twice the positive parameter times its cell coefficient. -/
private theorem determinant_value (cell : Fin 2) (p : Point Rational) :
    (RationalMap.Expressions.ofMap (maps cell)).determinant.eval (Point.environment p) =
      (if cell.val = 0 then 1 else 2) * (2 * p.x) := by
  let bank := RationalMap.Expressions.ofMap (maps cell)
  have atomPartial (index direction : Fin 2) :
      (Sparse.derivative direction (Sparse.atom index : Sparse Rational 2)).eval (Point.environment p) =
        if index = direction then 1 else 0 := by
    exact (RationalFunction.derivative_eval_ofPolynomial direction (Point.environment p) _).symm.trans
      (RationalFunction.derivative_eval_coordinate (Point.environment p) index direction)
  have firstPartial (direction : Fin 2) :
      (RationalFunction.derivative direction (maps cell).x).eval (Point.environment p) =
        (if cell.val = 0 then 1 else 2) *
          ((if (0 : Fin 2) = direction then 1 else 0) * p.x +
            p.x * (if (0 : Fin 2) = direction then 1 else 0)) := by
    change (RationalFunction.derivative direction (RationalFunction.ofPolynomial _)).eval _ = _
    rw [RationalFunction.derivative_eval_ofPolynomial, Sparse.eval_partial_mul,
      Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_partial_mul,
      Sparse.eval_atom, atomPartial, Point.environment_zero]
    ring1
  have secondPartial (direction : Fin 2) :
      (RationalFunction.derivative direction (maps cell).y).eval (Point.environment p) =
        if (1 : Fin 2) = direction then 1 else 0 :=
    RationalFunction.derivative_eval_coordinate (Point.environment p) 1 direction
  have jacobian : Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
      (Point.environment p) bank.jacobian = ⟨(if cell.val = 0 then 1 else 2) * (2 * p.x), 0, 0, 1⟩ := by
    rw [bank.jacobian_eq]
    apply Purelib.LinearAlgebra.Coordinates2.Matrix.ext
    · change (RationalFunction.derivative 0 (maps cell).x).eval _ = _
      rw [firstPartial]
      change (if cell.val = 0 then 1 else 2) * (1 * p.x + p.x * 1) = _
      ring1
    · change (RationalFunction.derivative 1 (maps cell).x).eval _ = _
      rw [firstPartial]
      change (if cell.val = 0 then 1 else 2) * (0 * p.x + p.x * 0) = _
      ring1
    · change (RationalFunction.derivative 0 (maps cell).y).eval _ = _
      rw [secondPartial]
      change (if (1 : Fin 2) = 0 then (1 : Rational) else 0) = 0
      decide
    · change (RationalFunction.derivative 1 (maps cell).y).eval _ = _
      rw [secondPartial]
      change (if (1 : Fin 2) = 1 then (1 : Rational) else 0) = 1
      decide
  rw [bank.determinant_eval p (maps_defined cell p), jacobian]
  change (if cell.val = 0 then 1 else 2) * (2 * p.x) * 1 - 0 * 0 = _
  ring1

/-- Each actual original determinant is positive throughout its original closed parameter box. -/
theorem jacobians_positive (cell : Fin 2) (p : Point Rational)
    (inside : (boxes cell).Contains ⟨p.x, p.y⟩) :
    0 < (RationalMap.Expressions.ofMap (maps cell)).determinant.eval (Point.environment p) := by
  rw [determinant_value]
  have positive : 0 < p.x := (show (0 : Rational) < 1 / 4 by decide).trans_le inside.1
  apply Fraction.Order.Arithmetic.mul_pos_direct
  · split <;> decide
  · exact Fraction.Order.Arithmetic.mul_pos_direct (by decide) positive

/-- The original depth-four unit mesh sample at horizontal index four and vertical index seven. -/
private def sample :=
  Box.PolynomialBoundary.Tagged.Mesh.gridSample Box.unit 4
    ⟨4, by decide⟩ ⟨7, by decide⟩ (fun _ => 0)

/-- The original mesh sample is a leaf of the actual uniform tree. -/
theorem sample_mem : sample ∈
    (Box.PolynomialBoundary.Tagged.Mesh.uniform Box.unit 4).samples (fun _ => 0) :=
  Box.PolynomialBoundary.Tagged.Mesh.gridSample_mem _ _ _ _ _

/-- The actual selected mesh leaf has the stated dyadic coordinate bounds. -/
theorem sample_bounds : sample.box.xLower = 1 / 4 ∧ sample.box.xUpper = 5 / 16 ∧
    sample.box.yLower = 7 / 16 ∧ sample.box.yUpper = 1 / 2 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The actual retained tag is the lower-left corner of the same mesh leaf. -/
theorem sample_tag : sample.tag.point = ⟨1 / 4, 7 / 16⟩ := by decide +kernel

/-- Both actual physical endpoints belong to the selected original mesh leaf. -/
theorem endpoints_in_sample : sample.box.Contains ⟨firstImage.x, firstImage.y⟩ ∧
    sample.box.Contains ⟨secondImage.x, secondImage.y⟩ := by
  constructor <;> decide +kernel

/-- Every point of every original closed parameter-box side maps outside the saved leaf.

The boundary predicate retains the original closed box and all four sides. The
proof uses the actual two quadratic maps and the exact leaf coordinate bounds.
-/
theorem boundary_image_outside_sample (cell : Fin 2) (p : Point Rational)
    (boundary : Box.Boundary.OnBoxBoundary
      (boxes cell) ⟨p.x, p.y⟩) :
    ¬ sample.box.Contains ⟨((maps cell).eval p).x, ((maps cell).eval p).y⟩ := by
  intro inside
  have xLower := inside.1
  have xUpper := inside.2.1
  have yLower := inside.2.2.1
  have yUpper := inside.2.2.2
  rw [sample_bounds.1, maps_x] at xLower
  rw [sample_bounds.2.1, maps_x] at xUpper
  rw [sample_bounds.2.2.1, maps_y] at yLower
  rw [sample_bounds.2.2.2, maps_y] at yUpper
  rcases boundary.2 with left | right | bottom | top
  · change p.x = 1 / 4 at left
    rw [left] at xLower
    by_cases first : cell.val = 0
    · rw [ite_eq_left first] at xLower
      exact (show ¬ (1 / 4 : Rational) ≤ 1 * (1 / 4 * (1 / 4)) by decide) xLower
    · rw [ite_eq_right first] at xLower
      exact (show ¬ (1 / 4 : Rational) ≤ 2 * (1 / 4 * (1 / 4)) by decide) xLower
  · change p.x = 5 / 8 at right
    rw [right] at xUpper
    by_cases first : cell.val = 0
    · rw [ite_eq_left first] at xUpper
      exact (show ¬ (1 : Rational) * (5 / 8 * (5 / 8)) ≤ 5 / 16 by decide) xUpper
    · rw [ite_eq_right first] at xUpper
      exact (show ¬ (2 : Rational) * (5 / 8 * (5 / 8)) ≤ 5 / 16 by decide) xUpper
  · change p.y = 0 at bottom
    rw [bottom] at yLower
    exact (show ¬ (7 / 16 : Rational) ≤ 0 by decide) yLower
  · change p.y = 1 at top
    rw [top] at yUpper
    exact (show ¬ (1 : Rational) ≤ 1 / 2 by decide) yUpper

/-- The actual retained Jacobian determinants are positive at both endpoint preimages. -/
theorem endpoint_jacobians_positive :
    0 < ((RationalMap.Expressions.ofMap (maps 0)).determinant.eval (Point.environment firstParameter)) ∧
    0 < ((RationalMap.Expressions.ofMap (maps 1)).determinant.eval (Point.environment secondParameter)) := by
  constructor <;> decide +kernel

/-- No original mapped parameter has the midpoint's first coordinate.

The proof reads the actual polynomial maps and consumes the checked missing-root
results for both original coefficients. It does not assume box membership.
-/
theorem midpoint_not_image (cell : Fin 2) (p : Point Rational) :
    ((maps cell).eval p).x ≠ 17 / 64 := by
  intro image
  rw [maps_x] at image
  by_cases first : cell.val = 0
  · rw [ite_eq_left first, _root_.one_mul] at image
    exact midpoint_not_square p.x image
  · rw [ite_eq_right first] at image
    have half : (2 : Rational) * (1 / 2) = 1 := by decide
    have scalar : (17 / 64 : Rational) * (1 / 2) = 17 / 128 := by decide +kernel
    apply midpoint_not_double_square p.x
    calc
      p.x * p.x = (2 * (1 / 2 : Rational)) * (p.x * p.x) := by rw [half]; exact (_root_.one_mul _).symm
      _ = (2 * (p.x * p.x)) * (1 / 2) := by ring1
      _ = 17 / 128 := (congrArg (fun x : Rational => x * (1 / 2)) image).trans scalar

/-- The midpoint of the two physical endpoints in both coordinates. -/
private def midpoint : Point Rational := ⟨17 / 64, 29 / 64⟩

/-- The midpoint uses the actual two endpoint readings. -/
theorem midpoint_values : midpoint.x = (firstImage.x + secondImage.x) / 2 ∧
    midpoint.y = (firstImage.y + secondImage.y) / 2 := by
  constructor <;> decide +kernel

/-- The original atlas preimage type has no inhabitant at the endpoint midpoint. -/
theorem midpoint_has_no_preimage :
    ¬ Nonempty (CellPreimage position cellFace boxes maps word 0 midpoint) := by
  intro ⟨saved⟩
  have same := congrArg Point.x saved.2.property.2.2.2.2
  change ((maps saved.1).eval saved.2.val).x = 17 / 64 at same
  exact midpoint_not_image saved.1 saved.2.val same

/-- Equal rational squares differ by at most their signs. -/
private theorem same_square (a b : Rational) (same : a * a = b * b) : a = b ∨ a = -b := by
  by_cases equal : a = b
  · exact Or.inl equal
  · have nonzero : a - b ≠ 0 := by
      intro zero
      apply equal
      calc
        a = (a - b) + b := by ring1
        _ = b := by rw [zero]; ring1
    have product : (a - b) * (a + b) = 0 := by
      calc
        _ = a * a - b * b := by ring1
        _ = 0 := by rw [same]; ring1
    have sum : a + b = 0 := Fraction.mul_left_cancel_of_nonzero nonzero (by
      calc
        (a - b) * (a + b) = 0 := product
        _ = (a - b) * 0 := by ring1)
    right
    calc
      a = (a + b) - b := by ring1
      _ = -b := by rw [sum]; ring1

/-- Test one computed root against the original closed parameter box and actual map. -/
private def tryRoot (cell : Fin 2) (active : cell ∈ word) (point : Point Rational)
    (root : Rational) : Option (CellPreimage position cellFace boxes maps word 0 point) :=
  let parameter : Point Rational := ⟨root, point.y⟩
  if inside : (boxes cell).Contains ⟨parameter.x, parameter.y⟩ then
    if image : (maps cell).eval parameter = point then
      some ⟨cell, parameter, active, rfl, inside, maps_defined cell parameter, image⟩
    else none
  else none

/-- The inspected square input corresponding to an original cell and image. -/
private def rootInput (cell : Fin 2) (point : Point Rational) : Rational :=
  if cell.val = 0 then point.x else point.x * (1 / 2)

/-- Inspect the actual square input and test both signs of its retained root. -/
private def scanCell (cell : Fin 2) (active : cell ∈ word) (point : Point Rational) :
    Option (CellPreimage position cellFace boxes maps word 0 point) :=
  match (Square.inspect (rootInput cell point)).root? with
  | none => none
  | some root =>
    match tryRoot cell active point root with
    | some found => some found
    | none => tryRoot cell active point (-root)

/-- An original image gives the corresponding square equation for inspection. -/
private theorem rootInput_image (cell : Fin 2) (parameter point : Point Rational)
    (image : (maps cell).eval parameter = point) :
    parameter.x * parameter.x = rootInput cell point := by
  have x := congrArg Point.x image
  rw [maps_x] at x
  unfold rootInput
  by_cases first : cell.val = 0
  · rw [ite_eq_left first, _root_.one_mul] at x
    rw [ite_eq_left first]
    exact x
  · rw [ite_eq_right first] at x
    rw [ite_eq_right first, ← x]
    have half : (2 : Rational) * (1 / 2) = 1 := by decide
    calc
      parameter.x * parameter.x = (2 * (1 / 2 : Rational)) * (parameter.x * parameter.x) := by
        rw [half]; exact (_root_.one_mul _).symm
      _ = (2 * (parameter.x * parameter.x)) * (1 / 2) := by ring1

/-- A tested original parameter cannot be rejected by the bounded root test. -/
private theorem tryRoot_present (cell : Fin 2) (active : cell ∈ word) (point parameter : Point Rational)
    (inside : (boxes cell).Contains ⟨parameter.x, parameter.y⟩)
    (image : (maps cell).eval parameter = point) :
    tryRoot cell active point parameter.x ≠ none := by
  have y := congrArg Point.y image
  rw [maps_y] at y
  have same : (⟨parameter.x, point.y⟩ : Point Rational) = parameter :=
    Point.ext rfl y.symm
  have inside' : (boxes cell).Contains ⟨parameter.x, point.y⟩ := same.symm ▸ inside
  have image' : (maps cell).eval ⟨parameter.x, point.y⟩ = point := same.symm ▸ image
  unfold tryRoot
  dsimp only
  rw [dite_eq_left inside', dite_eq_left image']
  intro impossible
  cases impossible

/-- A bounded original image makes its cell's finite signed-root scan succeed. -/
private theorem scanCell_present (cell : Fin 2) (active : cell ∈ word) (point parameter : Point Rational)
    (inside : (boxes cell).Contains ⟨parameter.x, parameter.y⟩)
    (image : (maps cell).eval parameter = point) : (scanCell cell active point).isSome := by
  unfold scanCell
  cases selected : (Square.inspect (rootInput cell point)).root? with
  | none =>
      exact False.elim ((Square.inspect (rootInput cell point)).not_square_of_missing selected
        parameter.x (rootInput_image cell parameter point image))
  | some root =>
      have square := (Square.inspect (rootInput cell point)).square_of_root root selected
      have signs := same_square parameter.x root ((rootInput_image cell parameter point image).trans square.symm)
      change (match tryRoot cell active point root with
        | some found => some found
        | none => tryRoot cell active point (-root)).isSome = true
      cases tested : tryRoot cell active point root with
      | some result => rfl
      | none =>
          rcases signs with equal | negative
          · exact False.elim (tryRoot_present cell active point parameter inside image (equal ▸ tested))
          · cases opposite : tryRoot cell active point (-root) with
            | some result => rfl
            | none => exact False.elim (tryRoot_present cell active point parameter inside image (negative ▸ opposite))

/-- The actual union of bounded original cell images on the sole face. -/
private def regions (face : Fin 1) (point : Point Rational) : Prop :=
  Nonempty (CellPreimage position cellFace boxes maps word face point)

/-- The region is exactly the union of the original bounded map images. -/
theorem region_iff_original (face : Fin 1) (point : Point Rational) :
    regions face point ↔ ∃ cell, cell ∈ word ∧ cellFace cell = face ∧
      ∃ parameter : Point Rational, (boxes cell).Contains ⟨parameter.x, parameter.y⟩ ∧
        (maps cell).Defined parameter ∧ position face ((maps cell).eval parameter) = point := by
  constructor
  · intro ⟨⟨cell, parameter, active, owner, inside, defined, image⟩⟩
    exact ⟨cell, active, owner, parameter, inside, defined, image⟩
  · intro ⟨cell, active, owner, parameter, inside, defined, image⟩
    exact ⟨⟨cell, parameter, active, owner, inside, defined, image⟩⟩

/-- Search both original cells for a computed bounded preimage. -/
private def search (point : Point Rational) : Option (CellPreimage position cellFace boxes maps word 0 point) :=
  match scanCell 0 (List.Mem.head _) point with
  | some found => some found
  | none => scanCell 1 (List.Mem.tail _ (List.Mem.head _)) point

/-- Any point in the original region makes the two-cell scan succeed. -/
private theorem search_present (point : Point Rational) (member : regions 0 point) :
    (search point).isSome := by
  rcases member with ⟨⟨cell, parameter, active, owner, inside, defined, image⟩⟩
  have image' : (maps cell).eval parameter = point := image
  have cases : cell = 0 ∨ cell = 1 := by
    by_cases first : cell.val = 0
    · exact Or.inl (Fin.ext first)
    · right
      apply Fin.ext
      have bound := cell.isLt
      omega0
  unfold search
  cases selected : scanCell 0 (List.Mem.head _) point with
  | some found => rfl
  | none =>
      rcases cases with first | second
      · subst cell
        have present := scanCell_present 0 active point parameter inside image'
        rw [selected] at present
        cases present
      · subst cell
        exact scanCell_present 1 (List.Mem.tail _ (List.Mem.head _)) point parameter inside image'

/-- Compute an original bounded cell and rational parameter for each region point. -/
private def coverage : Purelib.Geometry.Surfaces.Atlas.CellCoverage position regions cellFace boxes maps word := by
  intro face point member
  have faceZero : face = 0 := by
    apply Fin.ext
    have bound := face.isLt
    omega0
  subst face
  cases selected : search point with
  | some found => exact found
  | none =>
      have present := search_present point member
      rw [selected] at present
      cases present

/-- Every original bounded cell image lies in that same original region. -/
theorem cell_images : Purelib.Geometry.Surfaces.Atlas.CellImages position regions cellFace boxes maps word := by
  intro cell active parameter inside
  exact ⟨maps_defined cell parameter, ⟨⟨cell, parameter, active, rfl, inside,
    maps_defined cell parameter, rfl⟩⟩⟩

/-- One original image and the nonimage midpoint lie in the same boundary-avoiding leaf. -/
theorem same_leaf_contrast :
    regions 0 firstImage ∧ ¬ regions 0 midpoint ∧
    sample.box.Contains ⟨firstImage.x, firstImage.y⟩ ∧
    sample.box.Contains ⟨midpoint.x, midpoint.y⟩ ∧
    (∀ cell p, Box.Boundary.OnBoxBoundary (boxes cell) ⟨p.x, p.y⟩ →
      ¬ sample.box.Contains ⟨((maps cell).eval p).x, ((maps cell).eval p).y⟩) := by
  refine ⟨⟨firstPreimage⟩, midpoint_has_no_preimage, endpoints_in_sample.1, ?_, boundary_image_outside_sample⟩
  decide +kernel

/-- Coverage computes the original endpoint cells and their actual rational parameters. -/
theorem coverage_endpoint_readbacks :
    (coverage 0 firstImage ⟨firstPreimage⟩).1 = 0 ∧
    (coverage 0 firstImage ⟨firstPreimage⟩).2.val = firstParameter ∧
    (coverage 0 secondImage ⟨secondPreimage⟩).1 = 1 ∧
    (coverage 0 secondImage ⟨secondPreimage⟩).2.val = secondParameter := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Opposite classifications in this original leaf do not force an original boundary image into it. -/
theorem classification_does_not_force_boundary :
    ¬ (regions 0 firstImage → ¬ regions 0 midpoint →
      sample.box.Contains ⟨firstImage.x, firstImage.y⟩ →
      sample.box.Contains ⟨midpoint.x, midpoint.y⟩ →
      ∃ cell p, Box.Boundary.OnBoxBoundary (boxes cell) ⟨p.x, p.y⟩ ∧
        sample.box.Contains ⟨((maps cell).eval p).x, ((maps cell).eval p).y⟩) := by
  intro implication
  rcases implication same_leaf_contrast.1 same_leaf_contrast.2.1 same_leaf_contrast.2.2.1
    same_leaf_contrast.2.2.2.1 with ⟨cell, p, boundary, inside⟩
  exact boundary_image_outside_sample cell p boundary inside

end TestPurelib.Geometry.AtlasRationalImageSeparation
