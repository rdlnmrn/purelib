module

public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Geometry.Space.Sphere.Implicit
public import Purelib.Geometry.Space.Box.Partition.Segment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Ordered anchors on the original sphere trace on the plane z = −1/2 -/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere (environment equation)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The four original ambient lines supporting successive crossings on the exterior side. -/
@[expose] public def anchorPoint (anchor : Fin 4) (parameter : Rational) : Vector3 Rational :=
  Fin.cases ⟨-1 / 2, parameter, -1 / 2⟩
    (Fin.cases ⟨parameter, 13 + 20 * parameter, -1 / 2⟩
      (Fin.cases ⟨-5 / 8, parameter, -1 / 2⟩ (fun _ => ⟨-parameter, 1 / 2, -1 / 2⟩))) anchor

/-- The affine parameter on the specified original ambient line. -/
@[expose] public def anchorParameter (anchor : Fin 4) (point : Vector3 Rational) : Rational :=
  Fin.cases point.r (Fin.cases point.t (Fin.cases point.r (fun _ => -point.t))) anchor

/-- All four anchor clocks evaluate the same original sparse polynomial. -/
@[expose] public def anchorLevel (anchor : Fin 4) (parameter : Rational) : Rational :=
  equation.eval (environment (anchorPoint anchor parameter))

/-- The signed parameter interval of each respective ambient line. -/
@[expose] public def anchorBounds : Fin 4 → Bounds :=
  Fin.cases ⟨7 / 10, 71 / 100, by decide +kernel⟩
    (Fin.cases ⟨-31 / 50, -619 / 1000, by decide +kernel⟩
      (Fin.cases ⟨19 / 32, 3 / 5, by decide +kernel⟩ (fun _ => ⟨7 / 10, 71 / 100, by decide +kernel⟩)))

/-- Four exact original polynomial crossings retained by rational signs on their own ambient lines. -/
public def anchorBracket (anchor : Fin 4) : Bracket (anchorLevel anchor) 0 := by
  have positions : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
  refine Bracket.ofInterval _ 0 (anchorBounds anchor) ?_ ?_
  · rcases positions anchor with rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases positions anchor with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The retained sign observations keep their original displayed parameter interval. -/
public theorem anchorBracket_interval (anchor : Fin 4) : (anchorBracket anchor).interval = anchorBounds anchor := by
  unfold anchorBracket Bracket.ofInterval Bracket.ofValues
  rfl

/-- The increasing exterior coordinate is the negative of the original ambient first coordinate. -/
@[expose] public def boundaryClock (axisPoint : Vector3 Rational) : Rational := -axisPoint.t

/-- The original exterior clock band of each retained crossing. -/
@[expose] public def clockBand : Fin 4 → Bounds :=
  Fin.cases ⟨1 / 2, 1 / 2, le_refl _⟩
    (Fin.cases ⟨619 / 1000, 31 / 50, by decide +kernel⟩
      (Fin.cases ⟨5 / 8, 5 / 8, le_refl _⟩ (fun _ => anchorBounds 3)))

/-- Every observation in its original root bracket stays within the corresponding exterior clock band. -/
public theorem anchor_clockBand (anchor : Fin 4) (parameter : Rational)
    (within : (anchorBounds anchor).Contains parameter) :
    (clockBand anchor).Contains (boundaryClock (anchorPoint anchor parameter)) := by
  have positions : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
  rcases positions anchor with rfl | rfl | rfl | rfl
  · change (1 / 2 : Rational) ≤ -(-1 / 2) ∧ -(-1 / 2 : Rational) ≤ 1 / 2
    decide +kernel
  · change (-31 / 50 : Rational) ≤ parameter ∧ parameter ≤ -619 / 1000 at within
    change (619 / 1000 : Rational) ≤ -parameter ∧ -parameter ≤ (31 / 50 : Rational)
    rw [← show -(-619 / 1000 : Rational) = 619 / 1000 by decide +kernel,
      ← show -(-31 / 50 : Rational) = 31 / 50 by decide +kernel]
    exact ⟨Arithmetic.neg_le_neg_direct within.2, Arithmetic.neg_le_neg_direct within.1⟩
  · change (5 / 8 : Rational) ≤ -(-5 / 8) ∧ -(-5 / 8 : Rational) ≤ 5 / 8
    decide +kernel
  · change (7 / 10 : Rational) ≤ parameter ∧ parameter ≤ 71 / 100 at within
    change (7 / 10 : Rational) ≤ -(-parameter) ∧ -(-parameter) ≤ 71 / 100
    rw [neg_neg]
    exact within

/-- Every retained anchor bracket is strictly before the following anchor in the original exterior direction. -/
public theorem clockBands_ordered (segment : Fin 3) :
    (clockBand segment.castSucc).upper < (clockBand segment.succ).lower := by
  have positions : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
  rcases positions segment with rfl | rfl | rfl <;> decide +kernel

/-- Any observations in successive original brackets retain the same strict directed order. -/
public theorem anchor_ordered (segment : Fin 3) {first last : Rational}
    (firstFits : (anchorBounds segment.castSucc).Contains first)
    (lastFits : (anchorBounds segment.succ).Contains last) :
    boundaryClock (anchorPoint segment.castSucc first) < boundaryClock (anchorPoint segment.succ last) :=
  (anchor_clockBand _ _ firstFits).2.trans_lt
    ((clockBands_ordered segment).trans_le (anchor_clockBand _ _ lastFits).1)

/-- Both original endpoints of one edge carry this anchor's full rational bracket on its ambient line.

The endpoint evaluations of the original mesh key stay separate. The
same anchor can therefore be carried by a coarse edge and a strictly
shorter refined edge.
-/
@[expose] public def Carries (anchor : Fin 4) (first last : Vector3 Rational) : Prop :=
  let start := anchorParameter anchor first
  let finish := anchorParameter anchor last
  first = anchorPoint anchor start ∧ last = anchorPoint anchor finish ∧ start < finish ∧
    start ≤ (anchorBounds anchor).lower ∧ (anchorBounds anchor).upper ≤ finish

/-- Check the exact original line and placement at both retained mesh key endpoints. -/
public instance (anchor : Fin 4) (first last : Vector3 Rational) : Decidable (Carries anchor first last) := by
  unfold Carries
  infer_instance

/-- Affine interpolation of each original line is pointwise in the same polynomial coordinates. -/
public theorem anchor_affine (anchor : Fin 4) (start finish time : Rational) (axis : Fin 3) :
    Box.segmentPoint (environment (anchorPoint anchor start)) (environment (anchorPoint anchor finish)) time axis =
      environment (anchorPoint anchor (start + (finish - start) * time)) axis := by
  have anchors : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
  have axes : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
  rcases anchors anchor with rfl | rfl | rfl | rfl
  · rcases axes axis with rfl | rfl | rfl
    · change (-1 / 2) + ((-1 / 2) - (-1 / 2)) * time = -1 / 2
      ring1
    · change (start) + ((finish) - (start)) * time = (start + (finish - start) * time)
      ring1
    · change (-1 / 2) + ((-1 / 2) - (-1 / 2)) * time = -1 / 2
      ring1
  · rcases axes axis with rfl | rfl | rfl
    · change (start) + ((finish) - (start)) * time = (start + (finish - start) * time)
      ring1
    · change (13 + 20 * start) + ((13 + 20 * finish) - (13 + 20 * start)) * time =
        13 + 20 * (start + (finish - start) * time)
      ring1
    · change (-1 / 2) + ((-1 / 2) - (-1 / 2)) * time = -1 / 2
      ring1
  · rcases axes axis with rfl | rfl | rfl
    · change (-5 / 8) + ((-5 / 8) - (-5 / 8)) * time = -5 / 8
      ring1
    · change (start) + ((finish) - (start)) * time = (start + (finish - start) * time)
      ring1
    · change (-1 / 2) + ((-1 / 2) - (-1 / 2)) * time = -1 / 2
      ring1
  · rcases axes axis with rfl | rfl | rfl
    · change (-start) + ((-finish) - (-start)) * time = -(start + (finish - start) * time)
      ring1
    · change (1 / 2) + ((1 / 2) - (1 / 2)) * time = 1 / 2
      ring1
    · change (-1 / 2) + ((-1 / 2) - (-1 / 2)) * time = -1 / 2
      ring1

/-- An affine line point inside a parameter interval lies on the segment of its two endpoint points. -/
public theorem locateAffine (point : Rational → Vector3 Rational)
    (affine : ∀ start finish time axis,
      Box.segmentPoint (environment (point start)) (environment (point finish)) time axis =
        environment (point (start + (finish - start) * time)) axis)
    (start finish parameter : Rational) (strict : start < finish) (below : start ≤ parameter)
    (above : parameter ≤ finish) :
    let time := (parameter - start) / (finish - start)
    (0 ≤ time ∧ time ≤ 1) ∧ ∀ axis,
      Box.segmentPoint (environment (point start)) (environment (point finish)) time axis =
        environment (point parameter) axis := by
  let time := (parameter - start) / (finish - start)
  have gap := Arithmetic.sub_pos_direct strict
  have lower := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct below) gap.le
  have upper : time ≤ 1 := by
    apply (Field.div_le_iff_pos gap).2
    rw [one_mul]
    exact Arithmetic.sub_le_sub_right_direct above start
  have read : start + (finish - start) * time = parameter := by
    unfold time
    rw [mul_comm (finish - start), Fraction.Field.div_mul_cancel_of_ne _ _ gap.ne']
    ring1
  exact ⟨⟨lower, upper⟩, fun axis =>
    (affine start finish time axis).trans (congrArg (fun clock => environment (point clock) axis) read)⟩

/-- Any parameter retained by the common anchor bracket reads a point on the same original edge.

The output clock uses that edge's own negative-to-positive orientation.
The geometric coordinates themselves stay in the common original line.
-/
public theorem Carries.locate {anchor : Fin 4} {first last : Vector3 Rational} (fit : Carries anchor first last)
    {parameter : Rational} (within : (anchorBounds anchor).Contains parameter) :
    let start := anchorParameter anchor first
    let finish := anchorParameter anchor last
    let time := (parameter - start) / (finish - start)
    (0 ≤ time ∧ time ≤ 1) ∧ ∀ axis,
      Box.segmentPoint (environment first) (environment last) time axis =
        environment (anchorPoint anchor parameter) axis := by
  let start := anchorParameter anchor first
  let finish := anchorParameter anchor last
  let time := (parameter - start) / (finish - start)
  have placed := locateAffine (anchorPoint anchor) (anchor_affine anchor) start finish parameter fit.2.2.1
    (fit.2.2.2.1.trans within.1) (within.2.trans fit.2.2.2.2)
  exact ⟨placed.1, fun axis =>
    (congrArg₂ (fun a b => Box.segmentPoint (environment a) (environment b) time axis) fit.1 fit.2.1).trans
      (placed.2 axis)⟩

/-- The original sphere level on the affected plane in the increasing exterior clock. -/
@[expose] public def traceLevel (clock ordinate : Rational) : Rational := clock ^ 2 + ordinate ^ 2 - 3 / 4

/-- The scalar trace reads the same sparse polynomial on the actual original plane. -/
public theorem traceLevel_eq (clock ordinate : Rational) :
    equation.eval (environment ⟨-clock, ordinate, -1 / 2⟩) = traceLevel clock ordinate := by
  rw [Sphere.equation_eval]
  change (-clock) * (-clock) + ordinate * ordinate + (-1 / 2) * (-1 / 2) - 1 = _
  unfold traceLevel
  have quarter : (-1 / 2 : Rational) * (-1 / 2) - 1 = -(3 / 4 : Rational) := by decide +kernel
  calc
    _ = clock ^ 2 + ordinate ^ 2 + ((-1 / 2) * (-1 / 2) - 1) := by ring1
    _ = _ := by rw [quarter]; ring1

/-- Every retained anchor is read by the original planar trace in the shared directed coordinates. -/
public theorem anchor_onTrace (anchor : Fin 4) (parameter : Rational) :
    anchorLevel anchor parameter =
      traceLevel (boundaryClock (anchorPoint anchor parameter)) (anchorPoint anchor parameter).r := by
  unfold anchorLevel
  let point := anchorPoint anchor parameter
  have plane : point.s = -1 / 2 := by
    have all : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
    rcases all anchor with rfl | rfl | rfl | rfl <;> rfl
  have same : point = ⟨-boundaryClock point, point.r, -1 / 2⟩ :=
    Vector3.ext (neg_neg point.t).symm rfl plane
  exact (congrArg (fun p => equation.eval (environment p)) same).trans
    (traceLevel_eq (boundaryClock point) point.r)

/-- The positive branch of the original trace has its own finite signed bracket at every admitted clock.

The squared clock lies between the actual two corner constraints.
The bracket keeps the positive ordinate on the same original plane.
-/
public def traceBracket (clock : Rational) (within : (1 / 4 : Rational) ≤ clock ^ 2 ∧ clock ^ 2 ≤ 1 / 2) :
    Bracket (traceLevel clock) 0 := by
  let ordinates : Bounds := ⟨1 / 2, 1, by decide +kernel⟩
  refine Bracket.ofInterval _ 0 ordinates ?_ ?_
  · change clock ^ 2 + (1 / 2 : Rational) ^ 2 - 3 / 4 ≤ 0
    have small := Arithmetic.add_le_add_right_direct within.2 ((1 / 2 : Rational) ^ 2 - 3 / 4)
    have endSign : (1 / 2 : Rational) + ((1 / 2 : Rational) ^ 2 - 3 / 4) = 0 := by decide +kernel
    rw [endSign] at small
    exact (show clock ^ 2 + (1 / 2 : Rational) ^ 2 - 3 / 4 =
      clock ^ 2 + ((1 / 2 : Rational) ^ 2 - 3 / 4) by ring1).trans_le small
  · change 0 ≤ clock ^ 2 + (1 : Rational) ^ 2 - 3 / 4
    have lower := Arithmetic.add_le_add_right_direct within.1 ((1 : Rational) ^ 2 - 3 / 4)
    have endSign : (0 : Rational) ≤ 1 / 4 + ((1 : Rational) ^ 2 - 3 / 4) := by decide +kernel
    exact (endSign.trans lower).trans_eq (by ring1)

/-- The ordinate bracket has a strictly increasing original polynomial on the positive branch. -/
public theorem traceLevel_increasing {clock first last : Rational} (positive : 0 < first) (ordered : first < last) :
    traceLevel clock first < traceLevel clock last := by
  apply Arithmetic.lt_of_sub_pos_direct
  have sumPositive := Arithmetic.add_lt_add_direct positive (positive.trans ordered)
  rw [zero_add] at sumPositive
  have product := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) sumPositive
  exact product.trans_eq (by unfold traceLevel; ring1)

/-- The original diagonal restriction is strictly increasing throughout its retained parameter bracket. -/
public theorem diagonal_increasing {first last : Rational} (firstWithin : (anchorBounds 1).Contains first)
    (ordered : first < last) : anchorLevel 1 first < anchorLevel 1 last := by
  rw [anchor_onTrace, anchor_onTrace]
  change traceLevel (-first) (13 + 20 * first) < traceLevel (-last) (13 + 20 * last)
  apply Arithmetic.lt_of_sub_pos_direct
  have lower : (-31 / 50 : Rational) ≤ first := firstWithin.1
  have both := Arithmetic.add_le_add_direct lower (lower.trans ordered.le)
  have slopeLower := Arithmetic.mul_le_mul_of_nonneg_left_direct both (by decide +kernel : (0 : Rational) ≤ 401)
  have raised := Arithmetic.add_le_add_right_direct slopeLower (520 : Rational)
  have firstSign : 0 < (401 : Rational) * (-31 / 50 + (-31 / 50)) + 520 := by decide +kernel
  have product := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) (firstSign.trans_le raised)
  exact product.trans_eq (by unfold traceLevel; ring1)

/-- At a positive-branch trace point, the diagonal's level tests exactly which side contains the point. -/
public theorem trace_diagonal {clock ordinate : Rational} (positive : 0 ≤ ordinate)
    (diagonalNonnegative : 0 ≤ 13 - 20 * clock) (zero : traceLevel clock ordinate = 0) :
    ordinate ≤ 13 - 20 * clock ↔ 0 ≤ traceLevel clock (13 - 20 * clock) := by
  have eq : traceLevel clock (13 - 20 * clock) = (13 - 20 * clock) ^ 2 - ordinate ^ 2 := by
    calc
      _ = traceLevel clock ordinate + ((13 - 20 * clock) ^ 2 - ordinate ^ 2) := by
        unfold traceLevel
        ring1
      _ = _ := by rw [zero, zero_add]
  rw [eq]
  exact ⟨fun below => Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct positive below 2),
    fun sign => Arithmetic.nonnegative_le_of_sq_le_sq diagonalNonnegative (Arithmetic.le_of_sub_nonneg_direct sign)⟩

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
