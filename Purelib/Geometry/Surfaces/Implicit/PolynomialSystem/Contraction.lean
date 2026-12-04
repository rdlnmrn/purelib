module

public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Secants
public import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Composition
import Purelib.Tactic.Ring

/-! # Certified rational contractions of original polynomial systems -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Arithmetic
  (abs_nonneg_direct add_le_add_direct mul_le_mul_of_nonneg_left_direct
    mul_le_mul_of_nonneg_right_direct mul_nonneg_direct neg_le_neg_direct le_of_not_gt_direct)
open Interval (Bounds)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

local notation "Polynomials" => Vector3 (Sparse Rational 3)

/-- Compute the original residual once and apply the rational correction in ambient coordinates. -/
public def step (system : Polynomials) (correction : Matrix3 Rational) (point : Vector3 Rational) :
    Vector3 Rational :=
  point.sub (correction.rowMul (evaluate system point))

/-- The executable step subtracts the original residual row multiplied by the retained correction. -/
public theorem step_eq (system : Polynomials) (correction : Matrix3 Rational) (point : Vector3 Rational) :
    step system correction point = point.sub (correction.rowMul (evaluate system point)) := (rfl)

/-- The same correction step realized by sparse polynomials, with exact coefficient cancellation. -/
public def stepSystem (system : Polynomials) (correction : Matrix3 Rational) : Polynomials :=
  let scaled (coefficient : Rational) (polynomial : Sparse Rational 3) := (Sparse.constant coefficient).mul polynomial
  let read (axis : Fin 3) (x y z : Rational) :=
    (Sparse.atom axis).sub (((scaled x system.t).add (scaled y system.r)).add (scaled z system.s))
  ⟨read 0 correction.tt correction.rt correction.st, read 1 correction.tr correction.rr correction.sr,
    read 2 correction.ts correction.rs correction.ss⟩

/-- The step enclosure's polynomials read the original residual and the same rational matrix. -/
public theorem stepSystem_eval (system : Polynomials) (correction : Matrix3 Rational) (point : Vector3 Rational) :
    evaluate (stepSystem system correction) point = step system correction point := by
  rw [step, evaluate_eq, evaluate_eq, stepSystem]
  simp only [-eq_self, -iff_self, Sparse.eval_sub, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant,
    Sparse.eval_atom, Matrix3.rowMul, Vector3.sub]
  apply Vector3.ext
  · rw [show spatialCoordinate point 0 = point.t by rfl]; ring1
  · rw [show spatialCoordinate point 1 = point.r by rfl]; ring1
  · rw [show spatialCoordinate point 2 = point.s by rfl]; ring1

/-- Isolate the original polynomial in one coordinate of an ordered bank. -/
private def atAxis (system : Polynomials) : Fin 3 → Sparse Rational 3 :=
  Fin.cases system.t (Fin.cases system.r (Fin.cases system.s Fin.elim0))

/-- Read the retained secants of the original equation at the selected axis. -/
private def coordinateSecants {system : Polynomials} {box : Box} (saved : Secants system box) :
    (axis : Fin 3) → SecantRanges (atAxis system axis) box :=
  Fin.cases saved.first (Fin.cases saved.second (Fin.cases saved.third (fun impossible => Fin.elim0 impossible)))

/-- Coordinate selection reads the same original evaluated polynomial. -/
private theorem coordinate_eval (system : Polynomials) (point : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (evaluate system point) axis = (atAxis system axis).eval (spatialCoordinate point) := by
  rw [evaluate_eq]
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl

set_option genInjectivity false in
/-- The retained choice of correction, original seed and secants of the exact step on the original box. -/
public structure Attempt (system : Polynomials) (box : Box) where
  /-- The proposed rational inverse correction in original coordinates. -/
  correction : Matrix3 Rational
  /-- A rational seed inside the unchanged original box. -/
  seed : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}
  /-- The original three step polynomials' coordinate secants on the unchanged box. -/
  secants : Secants (stepSystem system correction) box
  /-- The actual correction applied once at the original seed. -/
  seedImage : Vector3 Rational
  /-- The retained seed image is the exact original correction step. -/
  seedImage_eq : seedImage = step system correction seed.val

namespace Attempt

variable {system : Polynomials} {box : Box}

/-- Read the original sparse correction's secants once and retain the original first step. -/
public def build (system : Polynomials) (box : Box) (correction : Matrix3 Rational)
    (seed : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) : Attempt system box :=
  ⟨correction, seed, Secants.build (stepSystem system correction) box, step system correction seed.val, rfl⟩

/-- The checked original attempt retains the supplied correction matrix. -/
public theorem build_correction (system : Polynomials) (box : Box) (correction : Matrix3 Rational)
    (seed : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) :
    (build system box correction seed).correction = correction := (rfl)

/-- Magnitude of one step secant from the original input coordinate to the original output coordinate. -/
private def magnitude (saved : Attempt system box) (out input : Fin 3) : Rational :=
  ((coordinateSecants saved.secants out input).range).magnitude

/-- The original retained secant magnitude is nonnegative. -/
private theorem magnitude_nonneg (saved : Attempt system box) (out input : Fin 3) :
    0 ≤ saved.magnitude out input :=
  (coordinateSecants saved.secants out input).range.magnitude_nonneg

local notation "pair" => SecantRanges.coordinatePairing

/-- Each output coordinate changes by at most the sum of its original secant magnitudes times input changes. -/
private theorem step_change_le (saved : Attempt system box) {first last : Vector3 Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last)) (out : Fin 3) :
    Fraction.abs (spatialCoordinate (step system saved.correction last) out -
      spatialCoordinate (step system saved.correction first) out) ≤
      pair (fun axis => Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis))
        (saved.magnitude out) := by
  rw [← stepSystem_eval, ← stepSystem_eval, coordinate_eval, coordinate_eval]
  exact (coordinateSecants saved.secants out).abs_eval_sub_le firstIn lastIn

/-- The sum of one original output coordinate's three input magnitudes. -/
private def rowBound (saved : Attempt system box) (out : Fin 3) : Rational :=
  saved.magnitude out 0 + saved.magnitude out 1 + saved.magnitude out 2

/-- The common contraction rate retained by the three original output secant bounds. -/
public def rate (saved : Attempt system box) : Rational :=
  max (saved.rowBound 0) (max (saved.rowBound 1) (saved.rowBound 2))

/-- Each output's sum of secant magnitudes is at most the retained common rate. -/
private theorem rowBound_le_rate (saved : Attempt system box) (out : Fin 3) : saved.rowBound out ≤ saved.rate := by
  rcases Purelib.Data.Fin.Cases.three out with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The retained contraction rate is nonnegative. -/
public theorem rate_nonneg (saved : Attempt system box) : 0 ≤ saved.rate :=
  (add_le_add_direct (add_le_add_direct (saved.magnitude_nonneg 0 0) (saved.magnitude_nonneg 0 1))
    (saved.magnitude_nonneg 0 2)).trans (saved.rowBound_le_rate 0)

/-- The maximum possible displacement of one output from the original seed image. -/
private def reach (saved : Attempt system box) (out : Fin 3) : Rational :=
  pair (fun input => (box.axis input).width) (saved.magnitude out)

/-- The displacement bound from the original seed is nonnegative. -/
private theorem reach_nonneg (saved : Attempt system box) (out : Fin 3) : 0 ≤ saved.reach out := by
  have product (axis : Fin 3) : 0 ≤ (box.axis axis).width * saved.magnitude out axis :=
    mul_nonneg_direct (box.axis axis).width_nonneg (saved.magnitude_nonneg out axis)
  exact add_le_add_direct (add_le_add_direct (product 0) (product 1)) (product 2)

/-- The original correction sends the whole box into the seed image plus this certified coordinate reach. -/
private def coarseImage (saved : Attempt system box) (out : Fin 3) : Bounds :=
  let center := spatialCoordinate saved.seedImage out
  let reach := saved.reach out
  ⟨center - reach, center + reach, by
    have negative := neg_le_neg_direct (saved.reach_nonneg out)
    rw [show -(0 : Rational) = 0 by ring1] at negative
    calc
      center - reach = -reach + center := by ring1
      _ ≤ reach + center := Arithmetic.add_le_add_right_direct (negative.trans (saved.reach_nonneg out)) center
      _ = center + reach := by ring1⟩

/-- Every original step image is in its retained coordinate interval. -/
private theorem coarseImage_contains (saved : Attempt system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) (out : Fin 3) :
    (saved.coarseImage out).Contains (spatialCoordinate (step system saved.correction point) out) := by
  let atPoint := spatialCoordinate (step system saved.correction point) out
  let center := spatialCoordinate saved.seedImage out
  have changeBound := saved.step_change_le saved.seed.property inside out
  have product (axis : Fin 3) : Fraction.abs (spatialCoordinate point axis -
      spatialCoordinate saved.seed.val axis) * saved.magnitude out axis ≤
        (box.axis axis).width * saved.magnitude out axis :=
    mul_le_mul_of_nonneg_right_direct ((box.axis axis).abs_sub_le_width (inside axis) (saved.seed.property axis))
      (saved.magnitude_nonneg out axis)
  have absBound : Fraction.abs (atPoint - center) ≤ saved.reach out := by
    unfold center
    rw [saved.seedImage_eq]
    exact changeBound.trans (add_le_add_direct (add_le_add_direct (product 0) (product 1)) (product 2))
  change center - saved.reach out ≤ atPoint ∧ atPoint ≤ center + saved.reach out
  have forward : atPoint - center ≤ saved.reach out := (Basic.le_max_left _ _).trans absBound
  have backwards : -(atPoint - center) ≤ saved.reach out := (Basic.le_max_right _ _).trans absBound
  exact ⟨(Arithmetic.sub_le_iff_le_add_direct).mpr (by
    have ordered := (Arithmetic.sub_le_iff_le_add_direct).mp (show center - atPoint ≤ saved.reach out from by
      rw [show center - atPoint = -(atPoint - center) by ring1]; exact backwards)
    exact ordered.trans_eq (by ring1)),
    ((Arithmetic.sub_le_iff_le_add_direct).mp forward).trans_eq (by ring1)⟩

/-- Translate shifted coordinates back through the same original seed. -/
private def shiftedCoordinates (saved : Attempt system box) (axis : Fin 3) : Sparse Rational 3 :=
  (Sparse.atom axis).add (Sparse.constant (spatialCoordinate saved.seed.val axis))

/-- The exact corrected output polynomial expressed about the actual original seed. -/
private def shiftedStep (saved : Attempt system box) (out : Fin 3) : Sparse Rational 3 :=
  (atAxis (stepSystem system saved.correction) out).compose saved.shiftedCoordinates

/-- The original coordinate intervals translated by the same seed. -/
private def shiftedBox (saved : Attempt system box) (axis : Fin 3) : Bounds :=
  Interval.Arithmetic.addConstant (box.axis axis) (-spatialCoordinate saved.seed.val axis)

/-- Enclose the exact correction polynomial about the actual original seed. -/
private def centeredImage (saved : Attempt system box) (out : Fin 3) : Bounds :=
  (saved.shiftedStep out).enclose saved.shiftedBox

/-- The centered image encloses the exact original corrected point on the full original box. -/
private theorem centeredImage_contains (saved : Attempt system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) (out : Fin 3) :
    (saved.centeredImage out).Contains (spatialCoordinate (step system saved.correction point) out) := by
  let shiftedPoint (axis : Fin 3) := spatialCoordinate point axis + -spatialCoordinate saved.seed.val axis
  have shiftedInside (axis : Fin 3) : (saved.shiftedBox axis).Contains (shiftedPoint axis) :=
    Interval.Arithmetic.addConstant_contains _ _ (inside axis)
  have reconstructed (axis : Fin 3) : (saved.shiftedCoordinates axis).eval shiftedPoint =
      spatialCoordinate point axis := by
    rw [shiftedCoordinates, Sparse.eval_add, Sparse.eval_atom, Sparse.eval_constant]
    dsimp only [shiftedPoint]
    ring1
  have corrected : (saved.shiftedStep out).eval shiftedPoint =
      spatialCoordinate (step system saved.correction point) out :=
    calc
      _ = (atAxis (stepSystem system saved.correction) out).eval
          (fun axis => (saved.shiftedCoordinates axis).eval shiftedPoint) := Sparse.eval_compose _ _ _
      _ = (atAxis (stepSystem system saved.correction) out).eval (spatialCoordinate point) :=
        Sparse.eval_congr _ _ _ reconstructed
      _ = _ := (coordinate_eval (stepSystem system saved.correction) point out).symm.trans
        (congrArg (fun value => spatialCoordinate value out) (stepSystem_eval system saved.correction point))
  exact corrected ▸ (saved.shiftedStep out).eval_mem_enclose saved.shiftedBox shiftedPoint shiftedInside

/-- Enclose the exact correction image, refining an inconclusive coarse enclosure about its seed.

An inward coarse interval is used directly. Otherwise the two sound
enclosures are intersected at the same original seed image, sharpening
the finite check without invalidating previously certified enclosure bounds.
-/
public def image (saved : Attempt system box) (out : Fin 3) : Bounds :=
  let coarse := saved.coarseImage out
  let target := box.axis out
  if target.lower < coarse.lower ∧ coarse.upper < target.upper then coarse else
    let tight := saved.centeredImage out
    have first := saved.coarseImage_contains saved.seed.property out
    have last := saved.centeredImage_contains saved.seed.property out
    ⟨max coarse.lower tight.lower, min coarse.upper tight.upper,
      (Basic.max_le first.1 last.1).trans (Basic.le_min first.2 last.2)⟩

/-- Both original image branches contain the actual corrected point on its complete original box. -/
public theorem image_contains (saved : Attempt system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) (out : Fin 3) :
    (saved.image out).Contains (spatialCoordinate (step system saved.correction point) out) := by
  dsimp only [image]
  split
  · exact saved.coarseImage_contains inside out
  · have first := saved.coarseImage_contains inside out
    have last := saved.centeredImage_contains inside out
    exact ⟨Basic.max_le first.1 last.1, Basic.le_min first.2 last.2⟩

/-- A positive bound on all original input coordinate differences bounds the corrected differences. -/
public theorem step_contracts (saved : Attempt system box) {first last : Vector3 Rational} {distance : Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    (nonnegative : 0 ≤ distance)
    (bound : ∀ axis, Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis) ≤ distance)
    (out : Fin 3) :
    Fraction.abs (spatialCoordinate (step system saved.correction last) out -
      spatialCoordinate (step system saved.correction first) out) ≤ saved.rate * distance := by
  have product (axis : Fin 3) := mul_le_mul_of_nonneg_right_direct (bound axis) (saved.magnitude_nonneg out axis)
  calc
    _ ≤ pair (fun axis => Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis))
          (saved.magnitude out) := saved.step_change_le firstIn lastIn out
    _ ≤ pair (fun _ => distance) (saved.magnitude out) :=
      add_le_add_direct (add_le_add_direct (product 0) (product 1)) (product 2)
    _ = saved.rowBound out * distance := by dsimp only [SecantRanges.coordinatePairing, rowBound]; ring1
    _ ≤ _ := mul_le_mul_of_nonneg_right_direct (saved.rowBound_le_rate out) nonnegative

end Attempt

set_option genInjectivity false in
/-- The retained correction is invertible, strictly contracting and maps the original box to itself. -/
public structure Certificate {system : Polynomials} {box : Box} (saved : Attempt system box) where
  /-- A nonzero determinant makes small corrected displacements pay the original residual. -/
  correctionNonzero : saved.correction.determinant ≠ 0
  /-- The finite secant enclosure verifies strict contraction. -/
  contracts : saved.rate < 1
  /-- Every original output coordinate enclosure is contained in its original interval. -/
  invariant : ∀ axis, (saved.image axis).Refines (box.axis axis)

set_option genInjectivity false in
/-- The original finite contraction attempt succeeds or retains the precise failed check. -/
public inductive Check {system : Polynomials} {box : Box} (saved : Attempt system box) where
  /-- All original contraction and invariance checks were certified. -/
  | admitted (certificate : Certificate saved)
  /-- The proposed correction has zero exact determinant. -/
  | singular (zero : saved.correction.determinant = 0)
  /-- The retained secant majorant does not certify a strict contraction. -/
  | wide (above : 1 ≤ saved.rate)
  /-- This coordinate enclosure has not been proved to lie inside its original interval. -/
  | image (axis : Fin 3) (fails : ¬ (saved.image axis).Refines (box.axis axis))

/-- Check an original contraction attempt without assuming a root or the success of its correction. -/
public def Attempt.check {system : Polynomials} {box : Box} (saved : Attempt system box) : Check saved :=
  if zero : saved.correction.determinant = 0 then .singular zero
  else if small : saved.rate < 1 then
    match FiniteCheck.check (fun axis => (saved.image axis).Refines (box.axis axis)) with
    | .valid invariant => .admitted ⟨zero, small, invariant⟩
    | .invalid axis fails => .image axis fails
  else .wide (le_of_not_gt_direct small)

/-- The actual original corrected point stays inside the same certified box. -/
public theorem Certificate.step_inside {system : Polynomials} {box : Box} {saved : Attempt system box}
    (certificate : Certificate saved) {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point)) :
    box.Contains (spatialCoordinate (step system saved.correction point)) := by
  intro axis
  have nested := certificate.invariant axis
  have member := saved.image_contains inside axis
  exact ⟨nested.1.trans member.1, member.2.trans nested.2⟩

end Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction
