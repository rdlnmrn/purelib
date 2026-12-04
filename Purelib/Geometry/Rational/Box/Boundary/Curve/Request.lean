module

public import Purelib.Geometry.Rational.Box.Boundary.Curve.Cover
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Secant
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Interval.Radius
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Data.Rat.Interval.Bisection

/-!
# Paid requests for mapped curve covers

The paid requests retain the original curve attempts, ordered box covers and
their payments. Classifier batches also retain each unresolved interval and
support directed coordinate brackets on the same boxes and intervals.
-/

public section

namespace Purelib.Geometry.Rational.Box.Boundary.Curve

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Sign.Interval
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

variable {curve : RationalCurve} {start stop : Rational}
  {prepared : Prepared curve start stop} {outer : RationalMap}

set_option genInjectivity false in
/-- The depth, intervals and ordered boxes for one paid subdivision. -/
private structure PaidSubdivision (depth : Nat) (interval : Bounds) (boxOf : Bounds → Box)
    (point : Rational → Canonical) (scale : Rational) where
  /-- The retained dyadic subdivision depth. -/
  actualDepth : Nat
  /-- The retained depth equals the requested subdivision depth. -/
  depth_eq : actualDepth = depth
  /-- The ordered dyadic parameter intervals at the retained depth. -/
  intervals : List Bounds
  /-- The retained intervals equal the dyadic parts at the retained depth. -/
  intervals_eq : intervals = parts actualDepth interval
  /-- The ordered image boxes mapped from the retained intervals. -/
  boxes : List Box
  /-- The retained boxes equal the mapped intervals. -/
  boxes_eq : boxes = intervals.map boxOf
  /-- Every point on the curve over the interval lies in some retained box. -/
  covered : ∀ time, interval.Contains time → ∃ box ∈ boxes, box.Contains (point time)
  /-- The total content of the retained boxes is bounded by the requested scale. -/
  paid : (boxes.map Content.boxContent).sum ≤ scale

/-- Package an already computed subdivision and its exact box certificates. -/
private def paidSubdivision (depth : Nat) (interval : Bounds) (boxOf : Bounds → Box)
    (point : Rational → Canonical) (scale : Rational) (intervals : List Bounds) (boxes : List Box)
    (intervalOrder : intervals = parts depth interval)
    (boxOrder : boxes = intervals.map boxOf)
    (covered : ∀ time, interval.Contains time → ∃ box ∈ boxes, box.Contains (point time))
    (paid : (boxes.map Content.boxContent).sum ≤ scale) :
    PaidSubdivision depth interval boxOf point scale :=
  ⟨depth, Eq.refl depth, intervals, intervalOrder, boxes, boxOrder, covered, paid⟩

/-- A floor-paid cover retains its actual original attempts, both floors and ordered dyadic boxes.

The floor proofs concern those same attempt denominator tables; the original
classifier outcomes remain in the retained attempts and are not reclassified.
-/
def paidCoverOfFloors (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (firstFloor secondFloor : Rational) (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor)
    (firstLower : ∀ time, interval.Contains time → firstFloor ≤ attempts.1.denominator.val.eval time ^ 2)
    (secondLower : ∀ time, interval.Contains time → secondFloor ≤ attempts.2.denominator.val.eval time ^ 2)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) :
    (saved : {value : Attempts image interval // value = attempts}) ×
    (_first : {value : Rational // value = firstFloor ∧ 0 < value ∧
      ∀ time, interval.Contains time → value ≤ saved.val.1.denominator.val.eval time ^ 2}) ×
    (_second : {value : Rational // value = secondFloor ∧ 0 < value ∧
      ∀ time, interval.Contains time → value ≤ saved.val.2.denominator.val.eval time ^ 2}) ×
    (depth : {value : Nat // value = floorDepth image interval saved.val firstFloor secondFloor scale}) ×
    (intervals : {value : List Bounds // value = parts depth.val interval}) ×
    {boxes : List Box //
      boxes = intervals.val.map
        (floorImageBox image interval saved.val firstFloor secondFloor firstPositive secondPositive) ∧
      (∀ time, interval.Contains time → ∃ box ∈ boxes, box.Contains (image.target.curve.point time)) ∧
      (boxes.map Content.boxContent).sum ≤ scale} := by
  let saved : {value : Attempts image interval // value = attempts} := ⟨attempts, Eq.refl attempts⟩
  let first : {value : Rational // value = firstFloor ∧ 0 < value ∧
      ∀ time, interval.Contains time → value ≤ saved.val.1.denominator.val.eval time ^ 2} :=
    ⟨firstFloor, And.intro (Eq.refl firstFloor) (And.intro firstPositive firstLower)⟩
  let second : {value : Rational // value = secondFloor ∧ 0 < value ∧
      ∀ time, interval.Contains time → value ≤ saved.val.2.denominator.val.eval time ^ 2} :=
    ⟨secondFloor, And.intro (Eq.refl secondFloor) (And.intro secondPositive secondLower)⟩
  let depth := floorDepth image interval attempts firstFloor secondFloor scale
  let intervals := parts depth interval
  let boxOf : Bounds → Box := floorImageBox image interval attempts firstFloor secondFloor firstPositive secondPositive
  let boxes := floorImageBoxes image interval attempts firstFloor secondFloor firstPositive secondPositive depth
  have order : boxes = intervals.map boxOf := Eq.refl boxes
  have covered : ∀ time, interval.Contains time → ∃ box ∈ boxes, box.Contains (image.target.curve.point time) := by
    intro time inside
    exact floorImageBoxes_cover image interval attempts firstFloor secondFloor firstPositive secondPositive
      firstLower secondLower depth defined (time := time) inside
  have paid : (boxes.map Content.boxContent).sum ≤ scale :=
    floorImageBoxes_requested image interval attempts firstFloor secondFloor firstPositive secondPositive scale positive
  let tail := paidSubdivision depth interval boxOf image.target.curve.point scale intervals boxes
    (Eq.refl intervals) order covered paid
  exact ⟨saved, first, second, ⟨tail.actualDepth, tail.depth_eq⟩, ⟨tail.intervals, tail.intervals_eq⟩,
    ⟨tail.boxes, tail.boxes_eq, tail.covered, tail.paid⟩⟩

set_option genInjectivity false in
/-- A successful pair of original denominator attempts pays the exact requested box cover. -/
structure Paid (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (scale : Rational) where
  /-- The retained dyadic subdivision depth. -/
  depth : Nat
  /-- The retained depth equals the requested depth for the two certificates. -/
  depth_eq : depth = requestedDepth image interval attempts first second scale
  /-- The ordered dyadic parameter intervals at the retained depth. -/
  intervals : List Bounds
  /-- The retained intervals equal the dyadic parts at the retained depth. -/
  intervals_eq : intervals = parts depth interval
  /-- The ordered image boxes mapped from the retained intervals. -/
  boxes : List Box
  /-- The retained boxes equal the image boxes of the retained intervals. -/
  boxes_eq : boxes = intervals.map (imageBox image interval attempts first second)
  /-- Every curve point over the interval lies in some retained image box. -/
  covered : ∀ time, interval.Contains time → ∃ box ∈ boxes, box.Contains (image.target.curve.point time)
  /-- The total box content stays within the requested scale. -/
  paid : (boxes.map Content.boxContent).sum ≤ scale

/-- A certificate returned by the original endpoint classifier. -/
@[expose] def Found {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) : Type :=
  {certificate : Certificate attempt.denominator.val interval //
    Prepare.certificate? attempt.denominator.val interval = some certificate}

/-- An original endpoint classifier's unresolved strict margin. -/
@[expose] def Missing {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) : Type :=
  {_actual : PUnit.{1} // Prepare.certificate? attempt.denominator.val interval = none ∧
    ¬ attempt.allowance.val < attempt.sampleValue.val ^ 2}

set_option genInjectivity false in
/-- A bounded original-coordinate request retains its attempts and either a paid cover or an unresolved margin.

Both original classifier outcomes remain in the retained attempts. A failed
strict margin asserts neither a pole nor failure of any other subdivision.
-/
inductive Request (image : prepared.Composition outer) (interval : Bounds) (scale : Rational) where
  /-- Both original classifiers succeeded and their same certificates pay the cover. -/
  | paid (attempts : Attempts image interval) (first : Found attempts.1) (second : Found attempts.2)
      (payment : Paid image interval attempts first.val second.val scale) : Request image interval scale
  /-- The original attempt retains its requested scale, zero subdivision depth and unresolved margin. -/
  | inconclusive (attempts : Attempts image interval) (requested : {value : Rational // value = scale})
      (depth : {value : Nat // value = 0}) (missing : Missing attempts.1 ⊕ Missing attempts.2) :
      Request image interval scale

/-- Build the paid cover from the same two successful original certificates. -/
def paidCover (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) : Paid image interval attempts first second scale := by
  let depth := requestedDepth image interval attempts first second scale
  let intervals := parts depth interval
  let boxOf : Bounds → Box := imageBox image interval attempts first second
  let boxes := intervals.map boxOf
  have order : boxes = intervals.map boxOf := Eq.refl boxes
  have covered : ∀ time, interval.Contains time →
      ∃ box ∈ boxes, box.Contains (image.target.curve.point time) := by
    intro time inside
    exact imageBoxes_cover image interval attempts first second depth defined (time := time) inside
  have paid : (boxes.map Content.boxContent).sum ≤ scale :=
    imageBoxes_requested image interval attempts first second scale positive
  let tail := paidSubdivision depth interval boxOf image.target.curve.point scale intervals boxes
    (Eq.refl intervals) order covered paid
  exact ⟨tail.actualDepth, tail.depth_eq, tail.intervals, tail.intervals_eq,
    tail.boxes, tail.boxes_eq, tail.covered, tail.paid⟩

/-- Continue an original attempt after its first coordinate classifier succeeds. -/
private def requestWithFirst (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Found attempts.1)
    (last : Found attempts.2 ⊕ Missing attempts.2)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) : Request image interval scale := by
  match last with
  | .inl second =>
      exact .paid attempts first second (paidCover image interval attempts first.val second.val defined scale positive)
  | .inr unresolved => exact .inconclusive attempts ⟨scale, rfl⟩ ⟨0, rfl⟩ (.inr unresolved)

/-- Continue from the named first original classifier outcome. -/
private def requestWithOutcome (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Found attempts.1 ⊕ Missing attempts.1)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) : Request image interval scale := by
  match first with
  | .inl found => exact requestWithFirst image interval attempts found attempts.2.classification defined scale positive
  | .inr unresolved => exact .inconclusive attempts ⟨scale, rfl⟩ ⟨0, rfl⟩ (.inl unresolved)

/-- Adopt the original coordinate attempts and pay a positive request when both succeed.

The result retains the original attempts in both branches. A successful
branch uses their exact returned certificates and finite contraction depth;
an inconclusive branch retains each actual failed margin in those attempts.
-/
def requestOfAttempts (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) : Request image interval scale :=
  requestWithOutcome image interval attempts attempts.1.classification defined scale positive

/-- Prepare and classify the same original image coordinate restrictions for one finite request. -/
def request (image : prepared.Composition outer) (interval : Bounds)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) : Request image interval scale :=
  requestOfAttempts image interval (prepare image interval) defined scale positive

/-- Read the same original coordinate-attempt pair from either request outcome. -/
def Request.attempts {image : prepared.Composition outer} {interval : Bounds} {scale : Rational} :
    Request image interval scale → Attempts image interval
  | .paid attempts _ _ _ => attempts
  | .inconclusive attempts _ _ _ => attempts

/-- A named second classifier outcome retains the original attempt pair. -/
private theorem requestWithFirst_original (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Found attempts.1) (last : Found attempts.2 ⊕ Missing attempts.2)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) :
    (requestWithFirst image interval attempts first last defined scale positive).attempts = attempts := by
  cases last <;> rfl

/-- A named first classifier outcome retains the original attempt pair. -/
private theorem requestWithOutcome_original (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Found attempts.1 ⊕ Missing attempts.1)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) :
    (requestWithOutcome image interval attempts first defined scale positive).attempts = attempts := by
  cases first with
  | inl found =>
      exact requestWithFirst_original image interval attempts found attempts.2.classification defined scale positive
  | inr _ => rfl

/-- Adopting original attempts retains the same pair in either result branch. -/
theorem requestOfAttempts_original (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) :
    (requestOfAttempts image interval attempts defined scale positive).attempts = attempts :=
  requestWithOutcome_original image interval attempts attempts.1.classification defined scale positive

/-- Preparation and classification retain the exact two attempts computed from the original image restrictions. -/
theorem request_original (image : prepared.Composition outer) (interval : Bounds)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) :
    (request image interval defined scale positive).attempts = prepare image interval :=
  requestOfAttempts_original image interval (prepare image interval) defined scale positive

set_option genInjectivity false in
/-- A bounded ordered dyadic family of original-coordinate image requests.

Each leaf retains its own actual attempts and either a paid image cover or an
unresolved original margin. A split divides the requested content between
the two ordered halves; it does not assert that either classifier succeeds.
-/
inductive Batch (image : prepared.Composition outer) : Bounds → Nat → Rational → Type where
  /-- Keep the request for one original dyadic interval. -/
  | leaf {interval : Bounds} {scale : Rational} (result : Request image interval scale) :
      Batch image interval 0 scale
  /-- Keep both original halves, each with half of the parent content budget. -/
  | split {interval : Bounds} {depth : Nat} {scale : Rational}
      (left : Batch image (leftHalf interval) depth (scale / 2))
      (right : Batch image (rightHalf interval) depth (scale / 2)) :
      Batch image interval (depth + 1) scale

/-- Attempt both coordinates on every part of the requested dyadic depth.

The original image domain is restricted to each half. Each successful leaf
reuses its own coefficient and denominator caches to compute its image boxes;
all unsuccessful leaves retain their actual finite classifier outcomes.
-/
def requestBatch (image : prepared.Composition outer) :
    (interval : Bounds) → (depth : Nat) →
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0) →
    (scale : Rational) → (positive : 0 < scale) → Batch image interval depth scale
  | interval, 0, defined, scale, positive => .leaf (request image interval defined scale positive)
  | interval, depth + 1, defined, scale, positive =>
      let halfPositive := Fraction.Order.Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
      .split
        (requestBatch image (leftHalf interval) depth (fun time inside => defined time (leftHalf_subset inside))
          (scale / 2) halfPositive)
        (requestBatch image (rightHalf interval) depth (fun time inside => defined time (rightHalf_subset inside))
          (scale / 2) halfPositive)

/-- Read the boxes paid by one request, or none for its unresolved attempt. -/
def Request.boxes {image : prepared.Composition outer} {interval : Bounds} {scale : Rational} :
    Request image interval scale → List Box
  | .paid _ _ _ payment => payment.boxes
  | .inconclusive .. => []

/-- Read the unresolved interval of one request, if its classifier did not succeed. -/
def Request.unresolved {image : prepared.Composition outer} {interval : Bounds} {scale : Rational} :
    Request image interval scale → List Bounds
  | .paid .. => []
  | .inconclusive .. => [interval]

/-- Read all successful leaves' image boxes in their original left-to-right order. -/
def Batch.boxes {image : prepared.Composition outer} {interval : Bounds} {depth : Nat} {scale : Rational} :
    Batch image interval depth scale → List Box
  | .leaf result => result.boxes
  | .split left right => left.boxes ++ right.boxes

/-- Read every unresolved original dyadic interval in left-to-right order. -/
def Batch.unresolved {image : prepared.Composition outer} {interval : Bounds} {depth : Nat} {scale : Rational} :
    Batch image interval depth scale → List Bounds
  | .leaf result => result.unresolved
  | .split left right => left.unresolved ++ right.unresolved

/-- Read every original leaf interval in its retained left-to-right order. -/
def Batch.intervals {image : prepared.Composition outer} {interval : Bounds} {depth : Nat} {scale : Rational} :
    Batch image interval depth scale → List Bounds
  | .leaf _ => [interval]
  | .split left right => left.intervals ++ right.intervals

/-- An exclusive sum retaining a left witness has its left branch selected. -/
private theorem sum_select_left {α β : Type} (outcome : α ⊕ β) (witness : α)
    (exclusive : α → β → False) : ∃ selected, outcome = .inl selected := by
  cases outcome with
  | inl selected => exact ⟨selected, rfl⟩
  | inr other => exact (exclusive witness other).elim

/-- An exclusive sum retaining a right witness has its right branch selected. -/
private theorem sum_select_right {α β : Type} (outcome : α ⊕ β) (witness : β)
    (exclusive : α → β → False) : ∃ selected, outcome = .inr selected := by
  cases outcome with
  | inl other => exact (exclusive other witness).elim
  | inr selected => exact ⟨selected, rfl⟩

/-- A classifier cannot simultaneously retain success and failure. -/
private theorem found_missing_exclusive {expression : RationalPolynomial} {interval : Bounds}
    {attempt : RationalPolynomial.SecantAttempt expression interval}
    (found : Found attempt) (missing : Missing attempt) : False := by
  have impossible := found.property.symm.trans missing.property.1
  cases impossible

/-- A successful classifier witness selects the original successful branch. -/
private theorem found_classification {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (found : Found attempt) :
    ∃ selected, attempt.classification = .inl selected :=
  sum_select_left attempt.classification found found_missing_exclusive

/-- A failed classifier witness selects the original failed branch. -/
private theorem missing_classification {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (missing : Missing attempt) :
    ∃ selected, attempt.classification = .inr selected :=
  sum_select_right attempt.classification missing found_missing_exclusive

/-- A request with both original classifier certificates has no unresolved interval.

Both certificates are the actual classifier results for the supplied attempts;
the request retains those attempts and its original paid subdivision.
-/
theorem requestOfAttempts_unresolved_of_found (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) (first : Found attempts.1) (second : Found attempts.2) :
    (requestOfAttempts image interval attempts defined scale positive).unresolved = [] := by
  obtain ⟨selectedFirst, firstOriginal⟩ := found_classification attempts.1 first
  obtain ⟨selectedSecond, secondOriginal⟩ := found_classification attempts.2 second
  change (requestWithOutcome image interval attempts attempts.1.classification defined scale positive).unresolved = []
  rw [firstOriginal]
  change (requestWithFirst image interval attempts selectedFirst attempts.2.classification
    defined scale positive).unresolved = []
  rw [secondOriginal]
  rfl

/-- A request whose first original classifier fails retains exactly its original interval.

The supplied missing witness is the failed classifier and strict-margin
evidence belonging to the same first coordinate attempt.
-/
theorem requestOfAttempts_unresolved_of_firstMissing (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) (missing : Missing attempts.1) :
    (requestOfAttempts image interval attempts defined scale positive).unresolved = [interval] := by
  obtain ⟨selected, original⟩ := missing_classification attempts.1 missing
  change (requestWithOutcome image interval attempts attempts.1.classification defined scale positive).unresolved = _
  rw [original]
  rfl

/-- A zero-depth batch reads the unresolved outcome of its original request. -/
theorem requestBatch_zero_unresolved (image : prepared.Composition outer) (interval : Bounds)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) :
    (requestBatch image interval 0 defined scale positive).unresolved =
      (request image interval defined scale positive).unresolved := by
  rfl

/-- Both original classifier certificates complete the actual zero-depth batch. -/
theorem requestBatch_zero_unresolved_of_found (image : prepared.Composition outer) (interval : Bounds)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale)
    (first : Found (prepare image interval).1) (second : Found (prepare image interval).2) :
    (requestBatch image interval 0 defined scale positive).unresolved = [] := by
  rw [requestBatch_zero_unresolved]
  exact requestOfAttempts_unresolved_of_found image interval (prepare image interval)
    defined scale positive first second

/-- A failed original first-coordinate classifier leaves the actual zero-depth batch unresolved. -/
theorem requestBatch_zero_unresolved_of_firstMissing (image : prepared.Composition outer) (interval : Bounds)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (scale : Rational) (positive : 0 < scale) (missing : Missing (prepare image interval).1) :
    (requestBatch image interval 0 defined scale positive).unresolved = [interval] := by
  rw [requestBatch_zero_unresolved]
  exact requestOfAttempts_unresolved_of_firstMissing image interval (prepare image interval)
    defined scale positive missing

/-- Successful classifiers for each ordered part complete the exact requested batch.

Both witnesses concern the original prepared expression of that part.
The batch uses its own original requests and content allowances.
-/
theorem requestBatch_unresolved_of_parts_found (image : prepared.Composition outer) (depth : Nat) :
    ∀ (interval : Bounds)
      (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
      (scale : Rational) (positive : 0 < scale),
      (∀ part ∈ parts depth interval, Found (prepare image part).1 × Found (prepare image part).2) →
      (requestBatch image interval depth defined scale positive).unresolved = [] := by
  induction depth with
  | zero =>
      intro interval defined scale positive found
      have witnesses := found interval (List.Mem.head [])
      exact requestBatch_zero_unresolved_of_found image interval defined scale positive witnesses.1 witnesses.2
  | succ depth smaller =>
      intro interval defined scale positive found
      let leftDefined (time : Rational) (inside : (leftHalf interval).Contains time) :=
        defined time (leftHalf_subset inside)
      let rightDefined (time : Rational) (inside : (rightHalf interval).Contains time) :=
        defined time (rightHalf_subset inside)
      have halfPositive := Fraction.Order.Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
      have left := smaller (leftHalf interval) leftDefined (scale / 2) halfPositive (by
        intro part member
        apply found part
        rewrite [parts_split]
        exact Membership.mem_append.mpr (Or.inl member))
      have right := smaller (rightHalf interval) rightDefined (scale / 2) halfPositive (by
        intro part member
        apply found part
        rewrite [parts_split]
        exact Membership.mem_append.mpr (Or.inr member))
      change (requestBatch image (leftHalf interval) depth leftDefined (scale / 2) halfPositive).unresolved ++
        (requestBatch image (rightHalf interval) depth rightDefined (scale / 2) halfPositive).unresolved = []
      rewrite [left, right]
      rfl

open Purelib.Polynomial.Ascending.Rational.Dense (toDense)

/-- The retained dense denominator is the original expression's dense table. -/
private theorem secant_denominator_eq {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) :
    attempt.denominator.val = toDense expression.denominator :=
  attempt.denominator.property.trans
    (congrArg (fun source : RationalPolynomial => toDense source.denominator) attempt.original.property)

/-- Both actual coordinate denominators share this root-interval slope ceiling. -/
private def batchSlope (image : prepared.Composition outer) (interval : Bounds) : Rational :=
  max (Lipschitz.denseEvalSqLipschitzBound (toDense image.target.first.denominator) interval)
    (Lipschitz.denseEvalSqLipschitzBound (toDense image.target.second.denominator) interval)

/-- Schedule the original classifier batch from one common squared denominator floor.

The root-interval slope ceiling bounds both original dense coordinate tables.
At the computed depth each squared leaf width places its tested allowance
below half the supplied floor.
-/
def batchDepthOfFloor (image : prepared.Composition outer) (interval : Bounds) (floor : Rational) : Nat :=
  Purelib.Data.Rat.Geometric.Depth.rateDepth (1 / 4)
    (batchSlope image interval * interval.width ^ 2) (floor / 2)

/-- A sufficiently small part makes the original cached classifier succeed.

Both attempts concern the same expression. The root slope controls the
part's actual tested margin, and the floor compares with its actual lower
endpoint sample.
-/
private def foundOfPaidWidth {expression : RationalPolynomial} {interval part : Bounds}
    (original : RationalPolynomial.SecantAttempt expression interval)
    (attempt : RationalPolynomial.SecantAttempt expression part) (slope floor : Rational)
    (rootSlope : Lipschitz.denseEvalSqLipschitzBound original.denominator.val interval ≤ slope)
    (refines : part.Refines interval) (partPaid : slope * part.width ^ 2 ≤ floor / 2)
    (floorPositive : 0 < floor) (lower : floor ≤ original.denominator.val.eval part.lower ^ 2) : Found attempt := by
  have same := (secant_denominator_eq attempt).trans (secant_denominator_eq original).symm
  have slopeBound : Lipschitz.denseEvalSqLipschitzBound attempt.denominator.val part ≤ slope := by
    rewrite [same]
    exact (Lipschitz.denseEvalSqLipschitzBound_le_of_refines original.denominator.val refines).trans rootSlope
  have originalLower : floor ≤ attempt.denominator.val.eval part.lower ^ 2 := by
    rewrite [same]
    exact lower
  have margin : Lipschitz.denseEvalSqLipschitzBound attempt.denominator.val part *
      Interval.Radius.sampleRadiusSq part part.lower < attempt.denominator.val.eval part.lower ^ 2 := by
    have radius : Interval.Radius.sampleRadiusSq part part.lower = part.width ^ 2 :=
      Interval.Radius.sampleRadiusSq_lower_eq_widthSq part
    let actualSlope := Lipschitz.denseEvalSqLipschitzBound attempt.denominator.val part
    have paid : actualSlope * part.width ^ 2 ≤ floor / 2 :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound
      (Arithmetic.sq_nonneg_direct part.width)).trans partPaid
    have allowancePaid := (congrArg (fun width : Rational => actualSlope * width) radius).trans_le paid
    exact (allowancePaid.trans_lt (Fraction.Order.Field.half_lt_self floorPositive)).trans_le originalLower
  exact ⟨Prepare.certificateOfMargin attempt.denominator.val part margin, by
    unfold Prepare.certificate?
    exact dite_eq_left margin⟩

/-- Genuine floors complete the original classifier batch at any sufficient depth.

The floors are read on the same dense denominator tables retained by
the original attempts. Every depth at or above the floor schedule certifies
that the exact requested batch has no unresolved intervals.
-/
theorem requestBatch_unresolved_of_floorDepth_le (image : prepared.Composition outer) (interval : Bounds)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (floor : Rational) (floorPositive : 0 < floor)
    (firstFloor : ∀ time, interval.Contains time → floor ≤ (prepare image interval).1.denominator.val.eval time ^ 2)
    (secondFloor : ∀ time, interval.Contains time → floor ≤ (prepare image interval).2.denominator.val.eval time ^ 2)
    (depth : Nat) (sufficient : batchDepthOfFloor image interval floor ≤ depth)
    (scale : Rational) (positive : 0 < scale) :
    (requestBatch image interval depth defined scale positive).unresolved = [] := by
  let slope := batchSlope image interval
  let original := prepare image interval
  have slopeNonnegative : 0 ≤ slope :=
    (Lipschitz.denseHornerSqBounds_nonneg (toDense image.target.first.denominator) interval).2.trans
      (Basic.le_max_left _ _)
  have paid : (1 / 4 : Rational) ^ depth * (slope * interval.width ^ 2) ≤ floor / 2 :=
    Purelib.Data.Rat.Geometric.Depth.rateDepth_tail (by decide) (by decide)
      (Arithmetic.mul_nonneg_direct slopeNonnegative (Arithmetic.sq_nonneg_direct interval.width))
      (Fraction.Order.Field.div_pos_direct floorPositive (by decide)) depth sufficient
  have firstSlope : Lipschitz.denseEvalSqLipschitzBound original.1.denominator.val interval ≤ slope := by
    rewrite [secant_denominator_eq original.1]
    exact Basic.le_max_left _ _
  have secondSlope : Lipschitz.denseEvalSqLipschitzBound original.2.denominator.val interval ≤ slope := by
    rewrite [secant_denominator_eq original.2]
    exact Basic.le_max_right _ _
  apply requestBatch_unresolved_of_parts_found image depth interval defined scale positive
  intro part member
  have partLower : part.Contains part.lower := ⟨Basic.le_refl _, part.valid⟩
  have partUpper : part.Contains part.upper := ⟨part.valid, Basic.le_refl _⟩
  have inside := parts_subset depth interval member partLower
  have refines : part.Refines interval := ⟨inside.1, (parts_subset depth interval member partUpper).2⟩
  have halfPower : ((1 / 2 : Rational) ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := calc
    _ = (1 / 2 : Rational) ^ depth * (1 / 2 : Rational) ^ depth := pow_two _
    _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ depth := (Fraction.Field.mul_pow_direct _ _ _).symm
    _ = _ := congrArg (fun scale : Rational => scale ^ depth) (by decide)
  have partPaid : slope * part.width ^ 2 ≤ floor / 2 := by
    rewrite [parts_width depth interval member, Fraction.Field.mul_pow_direct, halfPower]
    exact (by ring1 : slope * (interval.width ^ 2 * (1 / 4 : Rational) ^ depth) =
      (1 / 4 : Rational) ^ depth * (slope * interval.width ^ 2)).le.trans paid
  exact ⟨foundOfPaidWidth original.1 (prepare image part).1 slope floor
      firstSlope refines partPaid floorPositive (firstFloor part.lower inside),
    foundOfPaidWidth original.2 (prepare image part).2 slope floor
      secondSlope refines partPaid floorPositive (secondFloor part.lower inside)⟩

/-- The retained leaf intervals are exactly the requested ordered dyadic parts. -/
theorem Batch.intervals_original {image : prepared.Composition outer} {interval : Bounds}
    {depth : Nat} {scale : Rational} (batch : Batch image interval depth scale) :
    batch.intervals = parts depth interval := by
  induction batch with
  | leaf _ => rfl
  | split left right leftIH rightIH =>
      change left.intervals ++ right.intervals = _
      rewrite [leftIH, rightIH, parts_split]
      rfl

/-- Every original image point is covered or lies in an explicitly unresolved part. -/
theorem Batch.cover_or_unresolved {image : prepared.Composition outer} {interval : Bounds}
    {depth : Nat} {scale : Rational} (batch : Batch image interval depth scale)
    {time : Rational} (inside : interval.Contains time) :
    (∃ box ∈ batch.boxes, box.Contains (image.target.curve.point time)) ∨
      (∃ part ∈ batch.unresolved, part.Contains time) := by
  induction batch with
  | leaf result =>
      cases result with
      | paid _ _ _ payment => exact Or.inl (payment.covered time inside)
      | inconclusive _ _ _ _ => exact Or.inr ⟨_, List.Mem.head [], inside⟩
  | split left right leftIH rightIH =>
      rcases inside_half inside with inLeft | inRight
      · rcases leftIH inLeft with covered | unresolved
        · obtain ⟨box, member, contains⟩ := covered
          exact Or.inl ⟨box, Membership.mem_append.mpr (Or.inl member), contains⟩
        · obtain ⟨part, member, contains⟩ := unresolved
          exact Or.inr ⟨part, Membership.mem_append.mpr (Or.inl member), contains⟩
      · rcases rightIH inRight with covered | unresolved
        · obtain ⟨box, member, contains⟩ := covered
          exact Or.inl ⟨box, Membership.mem_append.mpr (Or.inr member), contains⟩
        · obtain ⟨part, member, contains⟩ := unresolved
          exact Or.inr ⟨part, Membership.mem_append.mpr (Or.inr member), contains⟩

/-- An attempt with no unresolved part covers every point of the original image. -/
theorem Batch.cover {image : prepared.Composition outer} {interval : Bounds} {depth : Nat} {scale : Rational}
    (batch : Batch image interval depth scale) (complete : batch.unresolved = [])
    {time : Rational} (inside : interval.Contains time) :
    ∃ box ∈ batch.boxes, box.Contains (image.target.curve.point time) := by
  rcases batch.cover_or_unresolved inside with covered | unresolved
  · exact covered
  · obtain ⟨part, member, _⟩ := unresolved
    rewrite [complete] at member
    exact nomatch member

/-- The successful leaves' total box content stays within the original positive request. -/
theorem Batch.content_le {image : prepared.Composition outer} {interval : Bounds}
    {depth : Nat} {scale : Rational} (batch : Batch image interval depth scale) (positive : 0 < scale) :
    (batch.boxes.map Content.boxContent).sum ≤ scale := by
  induction batch with
  | leaf result =>
      cases result with
      | paid _ _ _ payment => exact payment.paid
      | inconclusive _ _ _ _ => exact le_of_lt positive
  | split left right leftIH rightIH =>
      have halfPositive := Fraction.Order.Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
      change (((left.boxes ++ right.boxes).map Content.boxContent).sum) ≤ _
      rewrite [Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Fraction.zero_add Fraction.add_assoc]
      have sumBound := Arithmetic.add_le_add_direct (leftIH halfPositive) (rightIH halfPositive)
      apply sumBound.trans_eq
      calc
        _ = (_ / 2) * 2 := by ring1
        _ = _ := Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)

/-- A coordinate of the original chart-composed curve. -/
inductive Axis where
  /-- The first coordinate. -/
  | x
  /-- The second coordinate. -/
  | y

/-- Read the chosen coordinate of a point. -/
@[expose] def Axis.read (axis : Axis) (point : Canonical) : Rational :=
  match axis with
  | .x => point.re
  | .y => point.im

/-- Replace the chosen coordinate and retain the other coordinate. -/
@[expose] def Axis.replace (axis : Axis) (point : Canonical) (target : Rational) : Canonical :=
  match axis with
  | .x => ⟨target, point.im⟩
  | .y => ⟨point.re, target⟩

/-- The complementary coordinate. -/
@[expose] def Axis.other (axis : Axis) : Axis :=
  match axis with
  | .x => .y
  | .y => .x

/-- The box's lower bound in the chosen coordinate. -/
@[expose] def Axis.lower (axis : Axis) (box : Purelib.Geometry.Rational.Box) : Rational :=
  match axis with
  | .x => box.xLower
  | .y => box.yLower

/-- The box's upper bound in the chosen coordinate. -/
@[expose] def Axis.upper (axis : Axis) (box : Purelib.Geometry.Rational.Box) : Rational :=
  match axis with
  | .x => box.xUpper
  | .y => box.yUpper

/-- The order in which the two endpoint readings bracket a target. -/
inductive Direction where
  /-- The first endpoint is at most the target. -/
  | increasing
  /-- The last endpoint is at most the target. -/
  | decreasing

/-- The indicated endpoint order brackets the target, including equality. -/
@[expose] def Direction.brackets (direction : Direction) (first target last : Rational) : Prop :=
  match direction with
  | .increasing => first ≤ target ∧ target ≤ last
  | .decreasing => last ≤ target ∧ target ≤ first

/-- One half retains an endpoint bracket in the original direction. -/
private theorem half_straddling (reading : Rational → Rational) (target : Rational)
    (direction : Direction) (interval : Bounds)
    (bracket : direction.brackets (reading interval.lower) target (reading interval.upper)) :
    direction.brackets (reading (leftHalf interval).lower) target (reading (leftHalf interval).upper) ∨
    direction.brackets (reading (rightHalf interval).lower) target (reading (rightHalf interval).upper) := by
  cases direction with
  | increasing =>
      by_cases middle : reading (Interval.Bisection.midpoint interval) ≤ target
      · exact Or.inr ⟨middle, bracket.2⟩
      · exact Or.inl ⟨bracket.1, le_of_not_ge middle⟩
  | decreasing =>
      by_cases middle : target ≤ reading (Interval.Bisection.midpoint interval)
      · exact Or.inr ⟨bracket.1, middle⟩
      · exact Or.inl ⟨le_of_not_ge middle, bracket.2⟩

/-- Clip a bracket to one of the two original midpoint halves.

The clipped interval refines both the supplied bracket and the selected half;
its endpoint readings retain the same directed bracket, including ties.
-/
private theorem clip_straddling (reading : Rational → Rational) (target : Rational)
    (direction : Direction) (parent segment : Bounds) (inside : segment.Refines parent)
    (bracket : direction.brackets (reading segment.lower) target (reading segment.upper)) :
    ∃ clipped : Bounds, clipped.Refines segment ∧
      ((clipped.Refines (leftHalf parent)) ∨ (clipped.Refines (rightHalf parent))) ∧
      direction.brackets (reading clipped.lower) target (reading clipped.upper) := by
  by_cases before : segment.upper ≤ Interval.Bisection.midpoint parent
  · exact ⟨segment, ⟨le_rfl, le_rfl⟩, Or.inl ⟨inside.1, before⟩, bracket⟩
  · by_cases after : Interval.Bisection.midpoint parent ≤ segment.lower
    · exact ⟨segment, ⟨le_rfl, le_rfl⟩, Or.inr ⟨after, inside.2⟩, bracket⟩
    · have low : segment.lower ≤ Interval.Bisection.midpoint parent := le_of_not_ge after
      have high : Interval.Bisection.midpoint parent ≤ segment.upper := le_of_not_ge before
      let left : Bounds := ⟨segment.lower, Interval.Bisection.midpoint parent, low⟩
      let right : Bounds := ⟨Interval.Bisection.midpoint parent, segment.upper, high⟩
      have select : direction.brackets (reading left.lower) target (reading left.upper) ∨
          direction.brackets (reading right.lower) target (reading right.upper) := by
        cases direction with
        | increasing =>
            by_cases middle : reading (Interval.Bisection.midpoint parent) ≤ target
            · exact Or.inr ⟨middle, bracket.2⟩
            · exact Or.inl ⟨bracket.1, le_of_not_ge middle⟩
        | decreasing =>
            by_cases middle : target ≤ reading (Interval.Bisection.midpoint parent)
            · exact Or.inr ⟨bracket.1, middle⟩
            · exact Or.inl ⟨le_of_not_ge middle, bracket.2⟩
      rcases select with leftBracket | rightBracket
      · exact ⟨left, ⟨le_rfl, high⟩, Or.inl ⟨inside.1, le_rfl⟩, leftBracket⟩
      · exact ⟨right, ⟨low, le_rfl⟩, Or.inr ⟨le_rfl, inside.2⟩, rightBracket⟩

/-- Select an original dyadic part containing a clipped directed bracket. -/
private theorem parts_clip_straddling (reading : Rational → Rational) (target : Rational)
    (direction : Direction) (depth : Nat) (parent segment : Bounds) (inside : segment.Refines parent)
    (bracket : direction.brackets (reading segment.lower) target (reading segment.upper)) :
    ∃ part ∈ parts depth parent, ∃ clipped : Bounds,
      clipped.Refines segment ∧ clipped.Refines part ∧
      direction.brackets (reading clipped.lower) target (reading clipped.upper) := by
  induction depth generalizing parent segment with
  | zero => exact ⟨parent, List.Mem.head [], segment, ⟨le_rfl, le_rfl⟩, inside, bracket⟩
  | succ depth ih =>
      obtain ⟨clipped, refines, half, retained⟩ :=
        clip_straddling reading target direction parent segment inside bracket
      rcases half with left | right
      · obtain ⟨part, member, sub, subLocal, subPart, subBracket⟩ :=
          ih (leftHalf parent) clipped left retained
        exact ⟨part, by rw [parts_split]; exact Membership.mem_append.mpr (Or.inl member),
          sub, ⟨refines.1.trans subLocal.1, subLocal.2.trans refines.2⟩, subPart, subBracket⟩
      · obtain ⟨part, member, sub, subLocal, subPart, subBracket⟩ :=
          ih (rightHalf parent) clipped right retained
        exact ⟨part, by rw [parts_split]; exact Membership.mem_append.mpr (Or.inr member),
          sub, ⟨refines.1.trans subLocal.1, subLocal.2.trans refines.2⟩, subPart, subBracket⟩

/-- Endpoint readings select a dyadic part retaining the same directed bracket. -/
private theorem parts_straddling (reading : Rational → Rational) (target : Rational)
    (direction : Direction) (depth : Nat) (interval : Bounds)
    (bracket : direction.brackets (reading interval.lower) target (reading interval.upper)) :
    ∃ part ∈ parts depth interval, direction.brackets (reading part.lower) target (reading part.upper) := by
  induction depth generalizing interval with
  | zero => exact ⟨interval, List.Mem.head [], bracket⟩
  | succ depth ih =>
      rcases half_straddling reading target direction interval bracket with left | right
      · obtain ⟨part, member, retained⟩ := ih (leftHalf interval) left
        exact ⟨part, by rw [parts_split]; exact Membership.mem_append.mpr (Or.inl member), retained⟩
      · obtain ⟨part, member, retained⟩ := ih (rightHalf interval) right
        exact ⟨part, by rw [parts_split]; exact Membership.mem_append.mpr (Or.inr member), retained⟩

/-- A paid image-box family encloses a directed coordinate crossing without a rational root.

One actual dyadic part retains the endpoint bracket. Its paid box contains the
target coordinate paired with the other coordinate at that part's lower endpoint.
-/
theorem imageBoxes_straddling (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (depth : Nat)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (axis : Axis) (direction : Direction) (target : Rational)
    (bracket : direction.brackets (axis.read (image.target.curve.point interval.lower)) target
      (axis.read (image.target.curve.point interval.upper))) :
    ∃ part ∈ parts depth interval, ∃ box ∈ imageBoxes image interval attempts first second depth,
      interval.Contains part.lower ∧ box.Contains (axis.replace (image.target.curve.point part.lower) target) := by
  obtain ⟨part, member, retained⟩ :=
    parts_straddling (fun time => axis.read (image.target.curve.point time)) target direction depth interval bracket
  have low := parts_subset depth interval member (show part.Contains part.lower from ⟨le_rfl, part.valid⟩)
  have high := parts_subset depth interval member (show part.Contains part.upper from ⟨part.valid, le_rfl⟩)
  have refines : part.Refines interval := ⟨low.1, high.2⟩
  have firstInside := imageBox_contains image interval attempts first second part refines defined
    (show part.Contains part.lower from ⟨le_rfl, part.valid⟩)
  have lastInside := imageBox_contains image interval attempts first second part refines defined
    (show part.Contains part.upper from ⟨part.valid, le_rfl⟩)
  refine ⟨part, member, imageBox image interval attempts first second part, ?_, low, ?_⟩
  · exact Purelib.Data.List.Map.mem_map_of_mem member
  · cases axis <;> cases direction
    · exact ⟨firstInside.1.trans retained.1, retained.2.trans lastInside.2.1, firstInside.2.2⟩
    · exact ⟨lastInside.1.trans retained.1, retained.2.trans firstInside.2.1, firstInside.2.2⟩
    · exact ⟨firstInside.1, firstInside.2.1, firstInside.2.2.1.trans retained.1,
        retained.2.trans lastInside.2.2.2⟩
    · exact ⟨firstInside.1, firstInside.2.1, lastInside.2.2.1.trans retained.1,
        retained.2.trans firstInside.2.2.2⟩

/-- An original request either encloses a directed crossing or retains its unresolved interval.

The paid branch uses its saved dyadic parts and image boxes; an inconclusive
classifier retains the original directed bracket and its unresolved interval.
-/
theorem Request.straddling {image : prepared.Composition outer} {interval : Bounds} {scale : Rational}
    (request : Request image interval scale)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (axis : Axis) (direction : Direction) (target : Rational)
    (bracket : direction.brackets (axis.read (image.target.curve.point interval.lower)) target
      (axis.read (image.target.curve.point interval.upper))) :
    (∃ time, interval.Contains time ∧ ∃ box ∈ request.boxes,
      box.Contains (axis.replace (image.target.curve.point time) target)) ∨
    (∃ part ∈ request.unresolved,
      direction.brackets (axis.read (image.target.curve.point part.lower)) target
        (axis.read (image.target.curve.point part.upper))) := by
  cases request with
  | paid attempts first second payment =>
      obtain ⟨part, _member, box, boxMember, inside, contains⟩ :=
        imageBoxes_straddling image interval attempts first.val second.val payment.depth defined
          axis direction target bracket
      apply Or.inl
      refine ⟨part.lower, inside, box, ?_, contains⟩
      change box ∈ payment.boxes
      rw [payment.boxes_eq, payment.intervals_eq]
      exact boxMember
  | inconclusive _ _ _ _ => exact Or.inr ⟨interval, List.Mem.head [], bracket⟩

/-- A paid dyadic image-box family encloses a local directed bracket. -/
private theorem imageBoxes_straddling_subinterval (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (depth : Nat)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (segment : Bounds) (inside : segment.Refines interval)
    (axis : Axis) (direction : Direction) (target : Rational)
    (bracket : direction.brackets (axis.read (image.target.curve.point segment.lower)) target
      (axis.read (image.target.curve.point segment.upper))) :
    ∃ time, segment.Contains time ∧ ∃ box ∈ imageBoxes image interval attempts first second depth,
      box.Contains (axis.replace (image.target.curve.point time) target) := by
  obtain ⟨part, member, clipped, subSegment, subPart, retained⟩ :=
    parts_clip_straddling (fun time => axis.read (image.target.curve.point time)) target direction
      depth interval segment inside bracket
  have low := parts_subset depth interval member (show part.Contains part.lower from ⟨le_rfl, part.valid⟩)
  have high := parts_subset depth interval member (show part.Contains part.upper from ⟨part.valid, le_rfl⟩)
  have refines : part.Refines interval := ⟨low.1, high.2⟩
  have firstInside := imageBox_contains image interval attempts first second part refines defined
    (show part.Contains clipped.lower from ⟨subPart.1, clipped.valid.trans subPart.2⟩)
  have lastInside := imageBox_contains image interval attempts first second part refines defined
    (show part.Contains clipped.upper from ⟨subPart.1.trans clipped.valid, subPart.2⟩)
  refine ⟨clipped.lower, ⟨subSegment.1, clipped.valid.trans subSegment.2⟩,
    imageBox image interval attempts first second part, ?_, ?_⟩
  · exact Purelib.Data.List.Map.mem_map_of_mem member
  · cases axis <;> cases direction
    · exact ⟨firstInside.1.trans retained.1, retained.2.trans lastInside.2.1, firstInside.2.2⟩
    · exact ⟨lastInside.1.trans retained.1, retained.2.trans firstInside.2.1, firstInside.2.2⟩
    · exact ⟨firstInside.1, firstInside.2.1, firstInside.2.2.1.trans retained.1,
        retained.2.trans lastInside.2.2.2⟩
    · exact ⟨firstInside.1, firstInside.2.1, lastInside.2.2.1.trans retained.1,
        retained.2.trans firstInside.2.2.2⟩

/-- A local bracket selects a saved request box or an unresolved overlapping interval.

The successful witness uses the original paid subdivision. The unresolved
alternative keeps the clipped bracket and its refinement of both intervals.
-/
theorem Request.straddling_subinterval {image : prepared.Composition outer} {interval : Bounds} {scale : Rational}
    (request : Request image interval scale)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    (segment : Bounds) (inside : segment.Refines interval)
    (axis : Axis) (direction : Direction) (target : Rational)
    (bracket : direction.brackets (axis.read (image.target.curve.point segment.lower)) target
      (axis.read (image.target.curve.point segment.upper))) :
    (∃ time, segment.Contains time ∧ ∃ box ∈ request.boxes,
      box.Contains (axis.replace (image.target.curve.point time) target)) ∨
    (∃ part ∈ request.unresolved, ∃ clipped : Bounds,
      clipped.Refines segment ∧ clipped.Refines part ∧
      direction.brackets (axis.read (image.target.curve.point clipped.lower)) target
        (axis.read (image.target.curve.point clipped.upper))) := by
  cases request with
  | paid attempts first second payment =>
      obtain ⟨time, inside, box, boxMember, contains⟩ :=
        imageBoxes_straddling_subinterval image interval attempts first.val second.val payment.depth
          defined segment inside axis direction target bracket
      apply Or.inl
      refine ⟨time, inside, box, ?_, contains⟩
      change box ∈ payment.boxes
      rw [payment.boxes_eq, payment.intervals_eq]
      exact boxMember
  | inconclusive _ _ _ _ =>
      exact Or.inr ⟨interval, List.Mem.head [], segment, ⟨le_rfl, le_rfl⟩, inside, bracket⟩

/-- A local directed bracket is enclosed by the original batch or retained in an unresolved part.

The same clipped interval refines the supplied segment and the actual unresolved
leaf. Successful witnesses retain their time and a box from the supplied batch.
-/
theorem Batch.straddling_subinterval {image : prepared.Composition outer} {interval : Bounds}
    {depth : Nat} {scale : Rational} (batch : Batch image interval depth scale) :
    ∀ (_defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
      (segment : Bounds), segment.Refines interval →
      ∀ (axis : Axis) (direction : Direction) (target : Rational),
      direction.brackets (axis.read (image.target.curve.point segment.lower)) target
        (axis.read (image.target.curve.point segment.upper)) →
    (∃ time, segment.Contains time ∧ ∃ box ∈ batch.boxes,
      box.Contains (axis.replace (image.target.curve.point time) target)) ∨
    (∃ part ∈ batch.unresolved, ∃ clipped : Bounds,
      clipped.Refines segment ∧ clipped.Refines part ∧
      direction.brackets (axis.read (image.target.curve.point clipped.lower)) target
        (axis.read (image.target.curve.point clipped.upper))) := by
  induction batch with
  | leaf result =>
      intro defined segment inside axis direction target bracket
      exact result.straddling_subinterval defined segment inside axis direction target bracket
  | @split parent _ _ left right leftIH rightIH =>
      intro defined segment inside axis direction target bracket
      obtain ⟨clipped, subSegment, half, retained⟩ :=
        clip_straddling (fun time => axis.read (image.target.curve.point time)) target direction
          parent segment inside bracket
      rcases half with inLeft | inRight
      · rcases leftIH (fun time inside => defined time (leftHalf_subset inside))
          clipped inLeft axis direction target retained with covered | unresolved
        · obtain ⟨time, inside, box, member, contains⟩ := covered
          exact Or.inl ⟨time, ⟨subSegment.1.trans inside.1, inside.2.trans subSegment.2⟩,
            box, Membership.mem_append.mpr (Or.inl member), contains⟩
        · obtain ⟨part, member, sub, subClipped, subPart, subBracket⟩ := unresolved
          exact Or.inr ⟨part, Membership.mem_append.mpr (Or.inl member), sub,
            ⟨subSegment.1.trans subClipped.1, subClipped.2.trans subSegment.2⟩, subPart, subBracket⟩
      · rcases rightIH (fun time inside => defined time (rightHalf_subset inside))
          clipped inRight axis direction target retained with covered | unresolved
        · obtain ⟨time, inside, box, member, contains⟩ := covered
          exact Or.inl ⟨time, ⟨subSegment.1.trans inside.1, inside.2.trans subSegment.2⟩,
            box, Membership.mem_append.mpr (Or.inr member), contains⟩
        · obtain ⟨part, member, sub, subClipped, subPart, subBracket⟩ := unresolved
          exact Or.inr ⟨part, Membership.mem_append.mpr (Or.inr member), sub,
            ⟨subSegment.1.trans subClipped.1, subClipped.2.trans subSegment.2⟩, subPart, subBracket⟩

/-- An ordered image batch encloses a crossing or retains its original unresolved part.

The actual midpoint reading selects a part retaining the same directed bracket.
Successful boxes and unresolved intervals come from the supplied batch.
-/
theorem Batch.straddling {image : prepared.Composition outer} {interval : Bounds}
    {depth : Nat} {scale : Rational} (batch : Batch image interval depth scale) :
    ∀ (_defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
      (axis : Axis) (direction : Direction) (target : Rational)
      (_bracket : direction.brackets (axis.read (image.target.curve.point interval.lower)) target
        (axis.read (image.target.curve.point interval.upper))),
    (∃ time, interval.Contains time ∧ ∃ box ∈ batch.boxes,
      box.Contains (axis.replace (image.target.curve.point time) target)) ∨
    (∃ part ∈ batch.unresolved,
      direction.brackets (axis.read (image.target.curve.point part.lower)) target
        (axis.read (image.target.curve.point part.upper))) := by
  induction batch with
  | leaf result =>
      intro defined axis direction target bracket
      exact result.straddling defined axis direction target bracket
  | @split parent _ _ left right leftIH rightIH =>
      intro defined axis direction target bracket
      rcases half_straddling (fun time => axis.read (image.target.curve.point time))
          target direction parent bracket with leftBracket | rightBracket
      · rcases leftIH (fun time inside => defined time (leftHalf_subset inside)) axis direction target leftBracket with
          covered | unresolved
        · obtain ⟨time, inside, box, member, contains⟩ := covered
          exact Or.inl ⟨time, leftHalf_subset inside, box, Membership.mem_append.mpr (Or.inl member), contains⟩
        · obtain ⟨part, member, retained⟩ := unresolved
          exact Or.inr ⟨part, Membership.mem_append.mpr (Or.inl member), retained⟩
      · rcases rightIH (fun time inside => defined time (rightHalf_subset inside))
          axis direction target rightBracket with covered | unresolved
        · obtain ⟨time, inside, box, member, contains⟩ := covered
          exact Or.inl ⟨time, rightHalf_subset inside, box, Membership.mem_append.mpr (Or.inr member), contains⟩
        · obtain ⟨part, member, retained⟩ := unresolved
          exact Or.inr ⟨part, Membership.mem_append.mpr (Or.inr member), retained⟩

end Purelib.Geometry.Rational.Box.Boundary.Curve
