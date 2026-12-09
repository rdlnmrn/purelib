module
import Purelib.Data.Fin.Check

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages
public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Reading
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Checked finite names of signed original normal-map preimages -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Arithmetic (add_le_add_direct mul_pos_direct mul_pos_of_neg_of_neg_direct
  mul_neg_of_neg_of_pos_direct mul_neg_of_pos_of_neg_direct)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

/-- The actual correction encloses its image strictly inside every original box axis. -/
@[expose] public def InteriorImage (attempt : Contraction.Attempt system.rows box) (axis : Fin 3) : Prop :=
  (box.axis axis).lower < (attempt.image axis).lower ∧ (attempt.image axis).upper < (box.axis axis).upper

/-- A signed preimage given by a finite rational name inside its original box.

The original correction approaches a common zero to any positive rational
request. Its image is in the box interior. The actual third partial and the
actual cleared-system Jacobian have strict signs throughout the same box.
-/
public structure NamedPreimage (system : NormalEquations equation ray) (box : Box) where
  /-- The original correction and retained finite step enclosure. -/
  attempt : Contraction.Attempt system.rows box
  /-- The original correction is invertible, strictly contracting and box-invariant. -/
  certificate : Contraction.Certificate attempt
  /-- The entire original correction image lies strictly inside the box. -/
  interior : ∀ axis, InteriorImage attempt axis
  /-- The exact original third partial's value interval throughout the same box. -/
  pivot : ValueRange system.pivot box
  /-- A single original ray applies throughout the box. -/
  pivotSign : StrictSign pivot.range
  /-- The retained secants of the original cleared polynomial system. -/
  secants : PolynomialSystem.Secants system.rows box
  /-- A uniform sign for the original cleared-system Jacobian determinant. -/
  determinantSign : StrictSign secants.determinantRange

namespace NamedPreimage

/-- The chosen orientation points along the ray with positive third component. -/
public def positiveRay (saved : NamedPreimage system box) : Bool :=
  match saved.pivotSign with
  | .positive _ => true
  | .negative _ => false

/-- The sign of the local normal map, with the original hemisphere correction. -/
public def orientationPositive (saved : NamedPreimage system box) : Bool :=
  match saved.pivotSign, saved.determinantSign with
  | .positive _, .positive _ => true
  | .negative _, .negative _ => true
  | .positive _, .negative _ => false
  | .negative _, .positive _ => false

/-- At any contained original point, the exact third derivative reads the same retained hemisphere. -/
public theorem positiveRay_eq (saved : NamedPreimage system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    saved.positiveRay = decide (0 < system.pivot.eval (spatialCoordinate point)) := by
  have contained := saved.pivot.contains inside
  unfold positiveRay
  cases saved.pivotSign with
  | positive side => exact (decide_eq_true (side.trans_le contained.1)).symm
  | negative side => exact (decide_eq_false (not_lt_of_ge (contained.2.trans_lt side).le)).symm

/-- The original pivot times the cleared Jacobian reads the retained sign throughout the box. -/
public theorem orientationPositive_eq (saved : NamedPreimage system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    saved.orientationPositive = decide
      (0 < system.pivot.eval (spatialCoordinate point) *
        (PolynomialSystem.jacobian system.rows point).determinant) := by
  have pivotIn := saved.pivot.contains inside
  have determinantIn := saved.secants.jacobian_mem inside
  unfold orientationPositive
  cases saved.pivotSign with
  | positive before =>
    cases saved.determinantSign with
    | positive after =>
      exact (decide_eq_true (mul_pos_direct (before.trans_le pivotIn.1) (after.trans_le determinantIn.1))).symm
    | negative after =>
      have negative := mul_neg_of_pos_of_neg_direct (before.trans_le pivotIn.1) (determinantIn.2.trans_lt after)
      exact (decide_eq_false (not_lt_of_ge negative.le)).symm
  | negative before =>
    cases saved.determinantSign with
    | positive after =>
      have negative := mul_neg_of_neg_of_pos_direct (pivotIn.2.trans_lt before) (after.trans_le determinantIn.1)
      exact (decide_eq_false (not_lt_of_ge negative.le)).symm
    | negative after =>
      exact (decide_eq_true (mul_pos_of_neg_of_neg_direct (pivotIn.2.trans_lt before)
        (determinantIn.2.trans_lt after))).symm

/-- Count the isolating original box only on its actual ray. -/
public def contribution (saved : NamedPreimage system box) (positive : Bool) : Int :=
  if saved.positiveRay = positive then
    if saved.orientationPositive then 1 else -1
  else 0

/-- Read the signed occurrence directly from the retained original hemisphere and orientation. -/
public theorem contribution_eq_signs (saved : NamedPreimage system box) (positive : Bool) :
    saved.contribution positive =
      (if saved.positiveRay = positive then if saved.orientationPositive then 1 else -1 else 0) := (rfl)

/-- The two opposite rays count the original named orientation exactly once. -/
public theorem contribution_both (saved : NamedPreimage system box) :
    saved.contribution true + saved.contribution false =
      if saved.orientationPositive then 1 else -1 := by
  unfold contribution
  cases side : saved.positiveRay <;> cases orientation : saved.orientationPositive <;> rfl

/-- Two isolations that share an original point have identical signed contributions on either ray. -/
public theorem contribution_eq_of_common_point {otherBox : Box} (first : NamedPreimage system box)
    (last : NamedPreimage system otherBox) {point : Vector3 Rational} (firstIn : box.Contains (spatialCoordinate point))
    (lastIn : otherBox.Contains (spatialCoordinate point)) (positive : Bool) :
    first.contribution positive = last.contribution positive := by
  unfold contribution
  rw [first.positiveRay_eq firstIn, last.positiveRay_eq lastIn,
    first.orientationPositive_eq firstIn, last.orientationPositive_eq lastIn]

/-- The named orientation is the sign of the original Gaussian cofactor at any exact representative. -/
public theorem orientation_at_root (saved : NamedPreimage system box) {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point))
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) :
    if saved.orientationPositive then 0 < NormalEquations.cofactor jet point
    else NormalEquations.cofactor jet point < 0 := by
  have pivotIn := saved.pivot.contains inside
  have determinantIn := saved.secants.jacobian_mem inside
  rw [system.cofactor_eq_pivot_mul_jacobian jet zero]
  unfold orientationPositive
  cases saved.pivotSign with
  | positive before =>
    cases saved.determinantSign with
    | positive after =>
      exact mul_pos_direct (before.trans_le pivotIn.1) (after.trans_le determinantIn.1)
    | negative after =>
      exact mul_neg_of_pos_of_neg_direct (before.trans_le pivotIn.1) (determinantIn.2.trans_lt after)
  | negative before =>
    cases saved.determinantSign with
    | positive after =>
      exact mul_neg_of_neg_of_pos_direct (pivotIn.2.trans_lt before) (after.trans_le determinantIn.1)
    | negative after =>
      exact mul_pos_of_neg_of_neg_direct (pivotIn.2.trans_lt before) (determinantIn.2.trans_lt after)

/-- Attach a known exact rational zero to its original checked finite normal-preimage name.

The signed root retains the original name's secant bank and determinant
proof. Its hemisphere comes from the same named pivot range. Only the
actual ambient derivative and Hessian owners for the exact point are built.
-/
public def exactRoot (saved : NamedPreimage system box) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point))
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) : SignedPreimage system box :=
  let first := DerivativeRanges.ofEquation equation box
  let jet := PolynomialJet.ofRanges first
  have pivot := saved.pivot.contains inside
  have side : StrictSign (Interval.Arithmetic.constant (system.pivot.eval (spatialCoordinate point))) :=
    match saved.pivotSign with
    | .positive margin => .positive (margin.trans_le pivot.1)
    | .negative margin => .negative (pivot.2.trans_lt margin)
  have chosen := saved.orientation_at_root jet inside zero
  let orientation : StrictSign (Interval.Arithmetic.constant (NormalEquations.cofactor jet point)) := by
    cases signRead : saved.orientationPositive
    · rw [signRead] at chosen
      exact .negative chosen
    · rw [signRead] at chosen
      exact .positive chosen
  ⟨point, inside, zero, side, first, jet, orientation, saved.secants, saved.determinantSign⟩

/-- The named exact root stores the actual supplied rational point. -/
public theorem exactRoot_point (saved : NamedPreimage system box) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point))
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) :
    (saved.exactRoot point inside zero).point = point := (rfl)

/-- Retain the full original normal-equation reading so later coordinate or residual requests resume at this point. -/
@[expose] public def reading (saved : NamedPreimage system box) (tolerance : Rational) :
    saved.certificate.toMap.Reading :=
  let depth := saved.certificate.requestDepth tolerance + 1
  ⟨depth, saved.certificate.iterate saved.attempt.seed depth,
    ⟨saved.attempt.seed, saved.certificate.iterate_toMap saved.attempt.seed depth⟩⟩

/-- Read the actual retained rational point at a finite depth sufficient for the positive request. -/
public def read (saved : NamedPreimage system box) (tolerance : Rational) :
    {point : Vector3 Rational // box.Contains (spatialCoordinate point)} :=
  (saved.reading tolerance).point

/-- The requested point belongs to the actual inward image interval of every axis. -/
public theorem read_image_contains (saved : NamedPreimage system box) (tolerance : Rational) (axis : Fin 3) :
    (saved.attempt.image axis).Contains (spatialCoordinate (saved.read tolerance).val axis) := by
  let previous := saved.certificate.iterate saved.attempt.seed (saved.certificate.requestDepth tolerance)
  have reading : (saved.read tolerance).val = Contraction.step system.rows saved.attempt.correction previous.val :=
    saved.certificate.iterate_next _ _
  rw [reading]
  exact saved.attempt.image_contains previous.property axis

/-- Every original coordinate of the requested point is strictly inside its actual source box. -/
public theorem read_strictInside (saved : NamedPreimage system box) (tolerance : Rational) :
    box.StrictContains (spatialCoordinate (saved.read tolerance).val) := by
  intro axis
  have inside := saved.read_image_contains tolerance axis
  have strict := saved.interior axis
  exact ⟨strict.1.trans_le inside.1, inside.2.trans_lt strict.2⟩

/-- The one requested point pays every original normal-equation residual. -/
public theorem read_residual (saved : NamedPreimage system box) {tolerance : Rational} (positive : 0 < tolerance)
    (axis : Fin 3) : Fraction.abs (spatialCoordinate (PolynomialSystem.evaluate system.rows
      (saved.read tolerance).val) axis) ≤ tolerance :=
  (saved.reading tolerance).residual positive
    ((saved.certificate.requestDepth_toMap tolerance).trans_le (Nat.le_succ _)) axis

/-- Independently checked names in the same original box agree to an explicit multiple of their residual budgets. -/
public theorem read_close (first last : NamedPreimage system box) {firstRequest lastRequest : Rational}
    (firstPositive : 0 < firstRequest) (lastPositive : 0 < lastRequest) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (last.read lastRequest).val axis -
      spatialCoordinate (first.read firstRequest).val axis) ≤
      Contraction.Certificate.correctionMagnitude first.attempt * (lastRequest + firstRequest) /
        (1 - first.attempt.rate) := by
  apply first.certificate.abs_sub_le_of_residuals (first.read firstRequest).property (last.read lastRequest).property
    (add_le_add_direct lastPositive.le firstPositive.le) _ axis
  intro out
  let new := spatialCoordinate (PolynomialSystem.evaluate system.rows (last.read lastRequest).val) out
  let old := spatialCoordinate (PolynomialSystem.evaluate system.rows (first.read firstRequest).val) out
  change Fraction.abs (new - old) ≤ lastRequest + firstRequest
  calc
    _ = Fraction.abs (new + -old) := congrArg Fraction.abs (by ring1)
    _ ≤ Fraction.abs new + Fraction.abs (-old) := abs_add_le_direct _ _
    _ = Fraction.abs new + Fraction.abs old := by rw [abs_neg_direct]
    _ ≤ _ := add_le_add_direct (last.read_residual lastPositive out) (first.read_residual firstPositive out)

end NamedPreimage

/-- A contraction check has failed when it records one of its original precise failure cases. -/
@[expose] public def ContractionFailed {attempt : Contraction.Attempt system.rows box} :
    Contraction.Check attempt → Prop
  | .admitted _ => False
  | .singular _ => True
  | .wide _ => True
  | .image _ _ => True

/-- The fixed attempt either proves a signed preimage name or keeps its original obstruction. -/
public inductive NamedCheck (attempt : Contraction.Attempt system.rows box) where
  /-- The name retains the same certified original correction attempt. -/
  | admitted (name : NamedPreimage system box) (same : name.attempt = attempt)
  /-- The exact original contraction or closed-box inclusion check failed. -/
  | contraction (result : Contraction.Check attempt) (failed : ContractionFailed result)
  /-- The image enclosure does not verify strict isolation away from the given box boundary. -/
  | boundary (certificate : Contraction.Certificate attempt) (axis : Fin 3) (possible : ¬ InteriorImage attempt axis)
  /-- The original pivot interval allows zero, so the ray is unresolved. -/
  | pivot (certificate : Contraction.Certificate attempt) (range : ValueRange system.pivot box)
      (possible : range.range.Contains 0)
  /-- The original Jacobian determinant's enclosure allows zero. -/
  | determinant (certificate : Contraction.Certificate attempt) (pivot : ValueRange system.pivot box)
      (pivotSign : StrictSign pivot.range) (secants : PolynomialSystem.Secants system.rows box)
      (possible : secants.determinantRange.Contains 0)

/-- Check strict interior isolation and both signs for the same original normal equations. -/
public def NamedCheck.check (attempt : Contraction.Attempt system.rows box) : NamedCheck attempt :=
  match attempt.check with
  | .singular zero => .contraction (.singular zero) True.intro
  | .wide above => .contraction (.wide above) True.intro
  | .image axis fails => .contraction (.image axis fails) True.intro
  | .admitted certificate =>
    let interior := fun axis => InteriorImage attempt axis
    let decidableAxis : DecidablePred interior := fun axis => inferInstanceAs (Decidable
      ((box.axis axis).lower < (attempt.image axis).lower ∧ (attempt.image axis).upper < (box.axis axis).upper))
    match @FiniteCheck.check 3 interior decidableAxis with
    | .invalid axis possible => .boundary certificate axis possible
    | .valid strict =>
      let pivot := ValueRange.ofEquation system.pivot box
      match StrictSign.check pivot.range with
      | .possible possible => .pivot certificate pivot possible
      | .signed side =>
        let secants := PolynomialSystem.Secants.build system.rows box
        match StrictSign.check secants.determinantRange with
        | .possible possible => .determinant certificate pivot side secants possible
        | .signed sign => .admitted ⟨attempt, certificate, strict, pivot, side, secants, sign⟩ rfl

end Purelib.Geometry.Surfaces.Implicit.GaussMap
