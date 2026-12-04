module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Sign.Products
import Purelib.Tactic.Ring

/-! # Affine ray segments in a shared strict coordinate half-plane -/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Path.Segment
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor cyclicSuccessor)

variable {parameter : Rational}

/-- The ray segment reads the original affine interpolation of both supplied endpoint rays. -/
public theorem raySegment_value (first last : Pair Rational parameter) (time : Rational) :
    value (raySegment first last) parameter time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
  let source : Canonical := ⟨first.re, first.im⟩
  let target : Canonical := ⟨last.re, last.im⟩
  have real : (raySegment first last).realPart.eval time = first.re + time * (last.re - first.re) :=
    coordinate_real source target time
  have imaginary : (raySegment first last).imagPart.eval time = first.im + time * (last.im - first.im) :=
    coordinate_imaginary source target time
  change (⟨(raySegment first last).realPart.eval time, (raySegment first last).imagPart.eval time⟩ :
    Pair Rational parameter) = _
  exact congrArg₂ (fun x y : Rational => (⟨x, y⟩ : Pair Rational parameter)) real imaginary

/-- A ray segment's two exact parameters are zero and one. -/
public theorem raySegment_unit (first last : Pair Rational parameter) :
    (raySegment first last).start = 0 ∧ (raySegment first last).stop = 1 :=
  coordinate_parameters ⟨first.re, first.im⟩ ⟨last.re, last.im⟩

/-- The selected coordinate of an original ray in the fixed coordinate basis. -/
private def read (imaginary : Bool) (ray : Pair Rational parameter) : Rational :=
  if imaginary then ray.im else ray.re

/-- The original retained endpoint rays supply the affine coordinate and its chosen sign. -/
private theorem affine (first last : Pair Rational parameter) (imaginary : Bool) (time : Rational) :
    (if imaginary then (raySegment first last).imagPart else (raySegment first last).realPart).eval time =
      (1 - time) * read imaginary first + time * read imaginary last := by
  let source : Canonical := ⟨first.re, first.im⟩
  let target : Canonical := ⟨last.re, last.im⟩
  cases imaginary with
  | false =>
    change (raySegment first last).realPart.eval time = (1 - time) * first.re + time * last.re
    exact (coordinate_real source target time).trans
      (show first.re + time * (last.re - first.re) = _ by ring1)
  | true =>
    change (raySegment first last).imagPart.eval time = (1 - time) * first.im + time * last.im
    exact (coordinate_imaginary source target time).trans
      (show first.im + time * (last.im - first.im) = _ by ring1)

/-- A pivot of the same strict sign at both endpoints pays the complete affine segment coordinate. -/
public theorem raySegment_coordinate_pos (first last : Pair Rational parameter) (imaginary : Bool)
    (pivot : Rational) (initial : 0 < pivot * (if imaginary then first.im else first.re))
    (terminal : 0 < pivot * (if imaginary then last.im else last.re))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < pivot *
      (if imaginary then (raySegment first last).imagPart else (raySegment first last).realPart).eval time := by
  change 0 < pivot * read imaginary first at initial
  change 0 < pivot * read imaginary last at terminal
  rw [affine, show pivot * ((1 - time) * read imaginary first + time * read imaginary last) =
    (1 - time) * (pivot * read imaginary first) + time * (pivot * read imaginary last) by ring1]
  by_cases atEnd : time = 1
  · rw [atEnd]
    exact terminal.trans_eq (by ring1)
  · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct (lt_of_le_of_ne upper atEnd)) initial)
      (Arithmetic.mul_nonneg_direct lower terminal.le)

/-- A shared strict coordinate derives an independent scan of the exact original affine ray segment. -/
public def ofRayPivot (positive : 0 < parameter) (first last : Pair Rational parameter)
    (imaginary : Bool) (pivot : Rational)
    (initial : 0 < pivot * (if imaginary then first.im else first.re))
    (terminal : 0 < pivot * (if imaginary then last.im else last.re)) :
    Comparison (raySegment first last) parameter := by
  let a := read imaginary first
  let b := read imaginary last
  have aNonzero : a ≠ 0 := fun zero => (show 0 < pivot * a from initial).not_ge
    ((congrArg (pivot * ·) zero).trans (mul_zero pivot)).le
  have bNonzero : b ≠ 0 := fun zero => (show 0 < pivot * b from terminal).not_ge
    ((congrArg (pivot * ·) zero).trans (mul_zero pivot)).le
  let floor := min (a ^ 2) (b ^ 2)
  have floorPositive := Basic.lt_min (Arithmetic.exact_rational_sq_pos aNonzero)
    (Arithmetic.exact_rational_sq_pos bNonzero)
  have same : 0 < a * b := Purelib.Data.Rat.Sign.Products.product_pos_of_two_same
    (initial.trans_eq (mul_comm _ _)) (terminal.trans_eq (mul_comm _ _))
  exact ofSegmentPivot positive (raySegment first last) ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ rfl imaginary
    floor floorPositive (Basic.min_le_left _ _) (Basic.min_le_right _ _) same.le

/-- Read the start point of the actual unit ray segment. -/
public theorem raySegment_start_value (first last : Pair Rational parameter) :
    value (raySegment first last) parameter 0 = first := by
  apply Pair.ext
  · have known := congrArg Pair.re (raySegment_value first last 0)
    exact known.trans (by dsimp only; ring1)
  · have known := congrArg Pair.im (raySegment_value first last 0)
    exact known.trans (by dsimp only; ring1)

/-- Read the final point of the actual unit ray segment. -/
public theorem raySegment_finish_value (first last : Pair Rational parameter) :
    value (raySegment first last) parameter 1 = last := by
  apply Pair.ext
  · have known := congrArg Pair.re (raySegment_value first last 1)
    exact known.trans (by dsimp only; ring1)
  · have known := congrArg Pair.im (raySegment_value first last 1)
    exact known.trans (by dsimp only; ring1)

/-- The four actual boundary segments in two directed rows and two transverse connectors. -/
private def squareEdges (a b c d : Pair Rational parameter) : Fin 4 → PolynomialEdge :=
  fun index => ([raySegment a b, raySegment b d, raySegment c d, raySegment a c][index.val]'index.isLt)

/-- The closed word follows the top row and the incoming connector in reverse. -/
private def squareBackward (index : Fin 4) : Bool := decide (2 ≤ index.val)

/-- The four endpoint identities fix the original scan's unit clock. -/
private theorem squareUnit (a b c d : Pair Rational parameter) (index : Fin 4) :
    (squareEdges a b c d index).start = 0 ∧ (squareEdges a b c d index).stop = 1 := by
  have positions : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  rcases positions index with rfl | rfl | rfl | rfl
  · exact raySegment_unit a b
  · exact raySegment_unit b d
  · exact raySegment_unit c d
  · exact raySegment_unit a c

/-- An affine quadrilateral in a single genuine coordinate half-plane preserves its signed connector identity.

Both rows and both connectors keep their original independently retained
scans. The four strict coordinate tests prove all the required whole-cell
signs; the exact side meetings cancel the closed sum, including cut carry.
-/
public theorem raySegment_square_turn (positive : 0 < parameter) (a b c d : Pair Rational parameter)
    (bottom : Comparison (raySegment a b) parameter) (top : Comparison (raySegment c d) parameter)
    (entry : Comparison (raySegment a c) parameter) (exit : Comparison (raySegment b d) parameter)
    (imaginary : Bool) (pivot : Rational)
    (aPos : 0 < pivot * (if imaginary then a.im else a.re))
    (bPos : 0 < pivot * (if imaginary then b.im else b.re))
    (cPos : 0 < pivot * (if imaginary then c.im else c.re))
    (dPos : 0 < pivot * (if imaginary then d.im else d.re)) :
    Lifted.compose entry.traversal.turn top.traversal.turn =
      Lifted.compose bottom.traversal.turn exit.traversal.turn := by
  let edges := squareEdges a b c d
  let scans : ∀ index, Comparison (edges index) parameter := fun index =>
    Fin.cases bottom (Fin.cases exit (Fin.cases top (Fin.cases entry (fun impossible => Fin.elim0 impossible)))) index
  let pairing : Bijection 4 4 :=
    ⟨cyclicPredecessor (by decide +kernel), cyclicSuccessor (by decide +kernel),
      fun index => Purelib.Data.Fin.Cyclic.Predecessor.cyclicSuccessor_predecessor (by decide +kernel) index,
      fun index => Purelib.Data.Fin.Cyclic.Predecessor.cyclicPredecessor_successor (by decide +kernel) index⟩
  have positions : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  have start (index : Fin 4) : (scans index).interval.lower = 0 :=
    (scans index).start_eq.trans (squareUnit a b c d index).1
  have finish (index : Fin 4) : (scans index).interval.upper = 1 :=
    (scans index).stop_eq.trans (squareUnit a b c d index).2
  have signs (index : Fin 4) (time : Rational) (inside : (scans index).interval.Contains time) :
      0 < pivot * (if imaginary then (edges index).imagPart else (edges index).realPart).eval time := by
    have lower : 0 ≤ time := (start index).symm.trans_le inside.1
    have upper : time ≤ 1 := inside.2.trans_eq (finish index)
    rcases positions index with rfl | rfl | rfl | rfl
    · exact raySegment_coordinate_pos a b imaginary pivot aPos bPos time lower upper
    · exact raySegment_coordinate_pos b d imaginary pivot bPos dPos time lower upper
    · exact raySegment_coordinate_pos c d imaginary pivot cPos dPos time lower upper
    · exact raySegment_coordinate_pos a c imaginary pivot aPos cPos time lower upper
  have meetings (index : Fin 4) :
      (if squareBackward index then value (edges index) parameter (scans index).interval.upper
        else value (edges index) parameter (scans index).interval.lower) =
      (if squareBackward (pairing.forward index) then
        value (edges (pairing.forward index)) parameter (scans (pairing.forward index)).interval.lower
        else value (edges (pairing.forward index)) parameter (scans (pairing.forward index)).interval.upper) := by
    rcases positions index with rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by decide +kernel : ¬ squareBackward (0 : Fin 4) = true), start]
      rw [ite_eq_left (by decide +kernel : squareBackward (pairing.forward 0) = true), start]
      exact (raySegment_start_value a b).trans (raySegment_start_value a c).symm
    · rw [ite_eq_right (by decide +kernel : ¬ squareBackward (1 : Fin 4) = true), start]
      rw [ite_eq_right (by decide +kernel : ¬ squareBackward (pairing.forward 1) = true), finish]
      exact (raySegment_start_value b d).trans (raySegment_finish_value a b).symm
    · rw [ite_eq_left (by decide +kernel : squareBackward (2 : Fin 4) = true), finish]
      rw [ite_eq_right (by decide +kernel : ¬ squareBackward (pairing.forward 2) = true), finish]
      exact (raySegment_finish_value c d).trans (raySegment_finish_value b d).symm
    · rw [ite_eq_left (by decide +kernel : squareBackward (3 : Fin 4) = true), finish]
      rw [ite_eq_left (by decide +kernel : squareBackward (pairing.forward 3) = true), start]
      exact (raySegment_finish_value a c).trans (raySegment_start_value c d).symm
  have cancelled := sum_signed_turns_eq_zero_of_coordinate_products positive edges scans squareBackward
    imaginary pivot signs pairing meetings
  let topSide := top.traversal.turn
  let bottomSide := bottom.traversal.turn
  let incoming := entry.traversal.turn
  let outgoing := exit.traversal.turn
  change Lifted.compose bottomSide (Lifted.compose outgoing (Lifted.compose topSide.inverse
    (Lifted.compose incoming.inverse (Lifted.zero positive)))) = Lifted.zero positive at cancelled
  rw [Lifted.compose_zero, ← Lifted.inverse_compose_eq, ← Lifted.compose_assoc] at cancelled
  apply Lifted.compose_left_cancel (Lifted.compose topSide incoming).inverse
  change Lifted.compose (Lifted.compose topSide incoming).inverse (Lifted.compose incoming topSide) =
    Lifted.compose (Lifted.compose topSide incoming).inverse (Lifted.compose bottomSide outgoing)
  rw [Lifted.compose_comm incoming topSide, Lifted.inverse_compose]
  exact ((Lifted.compose_comm _ _).trans cancelled).symm

section
attribute [local irreducible] raySegment

set_option genInjectivity false in
/-- The complete four affine side scans and their same original strict coordinate. -/
public structure RaySquare (a b c d : Pair Rational parameter) : Type where
  /-- The complete originally scanned lower row. -/
  raw : Comparison (raySegment a b) parameter
  /-- The complete originally scanned upper row. -/
  framed : Comparison (raySegment c d) parameter
  /-- The complete originally scanned connector at the first parameter. -/
  entry : Comparison (raySegment a c) parameter
  /-- The complete originally scanned connector at the final parameter. -/
  exit : Comparison (raySegment b d) parameter
  /-- Whether the shared strict coordinate is the imaginary component. -/
  imaginary : Bool
  /-- The nonzero pivot signing the selected coordinate positively at all four corners. -/
  pivot : Rational
  /-- The first lower corner is strictly positive under the pivot. -/
  aPos : 0 < pivot * (if imaginary then a.im else a.re)
  /-- The second lower corner is strictly positive under the pivot. -/
  bPos : 0 < pivot * (if imaginary then b.im else b.re)
  /-- The first upper corner is strictly positive under the pivot. -/
  cPos : 0 < pivot * (if imaginary then c.im else c.re)
  /-- The second upper corner is strictly positive under the pivot. -/
  dPos : 0 < pivot * (if imaginary then d.im else d.re)

end

namespace RaySquare

variable {a b c d : Pair Rational parameter} (actual : RaySquare a b c d)

/-- The retained upper and lower rows have the same turn with their actual endpoint connectors. -/
public theorem turn_eq :
    Lifted.compose actual.entry.traversal.turn actual.framed.traversal.turn =
      Lifted.compose actual.raw.traversal.turn actual.exit.traversal.turn :=
  raySegment_square_turn actual.raw.traversal.positive a b c d actual.raw actual.framed
    actual.entry actual.exit actual.imaginary actual.pivot actual.aPos actual.bPos
    actual.cPos actual.dPos

end RaySquare

/-- Scan all original sides from one actual strict coordinate and construct the signed connector identity. -/
public def RaySquare.ofPivot (positive : 0 < parameter) (a b c d : Pair Rational parameter)
    (imaginary : Bool) (pivot : Rational)
    (aPos : 0 < pivot * (if imaginary then a.im else a.re))
    (bPos : 0 < pivot * (if imaginary then b.im else b.re))
    (cPos : 0 < pivot * (if imaginary then c.im else c.re))
    (dPos : 0 < pivot * (if imaginary then d.im else d.re)) : RaySquare a b c d :=
  let raw := ofRayPivot positive a b imaginary pivot aPos bPos
  let framed := ofRayPivot positive c d imaginary pivot cPos dPos
  let entry := ofRayPivot positive a c imaginary pivot aPos cPos
  let exit := ofRayPivot positive b d imaginary pivot bPos dPos
  ⟨raw, framed, entry, exit, imaginary, pivot, aPos, bPos, cPos, dPos⟩

/-- Three actual endpoint rays in one strict coordinate half-plane give the exact directed triangle telescope. -/
public theorem raySegment_turn_trans (positive : 0 < parameter) (a b c : Pair Rational parameter)
    (first : Comparison (raySegment a b) parameter) (last : Comparison (raySegment b c) parameter)
    (whole : Comparison (raySegment a c) parameter) (imaginary : Bool) (pivot : Rational)
    (aPos : 0 < pivot * (if imaginary then a.im else a.re))
    (bPos : 0 < pivot * (if imaginary then b.im else b.re))
    (cPos : 0 < pivot * (if imaginary then c.im else c.re)) :
    Lifted.compose first.traversal.turn last.traversal.turn = whole.traversal.turn := by
  let rest := ofRayPivot positive c c imaginary pivot cPos cPos
  have restStart := rest.start_eq.trans (raySegment_unit c c).1
  have restFinish := rest.stop_eq.trans (raySegment_unit c c).2
  have stationary : rest.traversal.terminal.direction = rest.traversal.initial.direction := by
    apply Sample.direction_eq_of_source_eq
    rw [restStart, restFinish]
    exact (raySegment_finish_value c c).trans (raySegment_start_value c c).symm
  have stay : CoordinateProducts rest imaginary := by
    intro time _
    rw [restStart, affine, affine]
    have same (time : Rational) : (1 - time) * read imaginary c + time * read imaginary c = read imaginary c := by ring1
    rw [same, same]
    exact Purelib.Data.Rat.Sign.Products.product_pos_of_two_same
      (cPos.trans_eq (mul_comm _ _)) (cPos.trans_eq (mul_comm _ _))
  have zero := rest.turn_eq_zero_of_coordinate_products imaginary stay stationary
  have actual := raySegment_square_turn positive a c b c whole last first rest imaginary pivot aPos cPos bPos cPos
  rw [zero, Lifted.compose_zero] at actual
  exact actual

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
