module

public import Purelib.Geometry.Projective.Chordal.Enclosure.Basic
public import Purelib.Geometry.Space.Sphere.Stereographic.Projective
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Chart
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Coordinates.Frame
import Purelib.Data.Rat.List.Minimum
public import Purelib.Data.Rat.SmallWidth
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Oriented Gauss-map chart membership and overlap from retained chordal enclosures of the sphere. -/

public section
namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.Chart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin (Check)
open Purelib.Geometry.Projective
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Polynomial.Multivariate (Sparse)

/-- An oriented cyclic pivot and the rectangle of normalized normal directions in that chart. -/
structure Window where
  /-- The physical pivot axis. -/
  axis : Fin 3
  /-- The sign of that pivot on the chosen sheet. -/
  positive : Bool
  /-- The target rectangle in the two remaining cyclic coordinates. -/
  target : RayBox

constructive_injectivity Window

/-- Retain the axis, hemisphere and actual continuation rectangle of an existing signed census. -/
@[expose] def window {equation : Sparse Rational 3} {box : Space.Box} {partition : box.Partition}
    (chart : Chart equation partition) : Window := ⟨chart.axis, chart.positive, chart.continued.target⟩

namespace Window

/-- The inward plane normals for the left, right, bottom and top edges before orienting the pivot. -/
@[expose] def wall (target : RayBox) (edge : Fin 4) : Vector3 Rational :=
  if edge.val = 0 then ⟨1, 0, -target.xLower⟩ else if edge.val = 1 then ⟨-1, 0, target.xUpper⟩
  else if edge.val = 2 then ⟨0, 1, -target.yLower⟩ else ⟨0, -1, target.yUpper⟩

/-- The same inward plane in the original physical coordinates, with the selected hemisphere orientation. -/
@[expose] def inward (w : Window) (edge : Fin 4) : Vector3 Rational :=
  let normal := ambientPoint w.axis (wall w.target edge)
  if w.positive then normal else normal.neg

private def oriented (positive : Bool) (v : Vector3 Rational) : Vector3 Rational :=
  if positive then v else v.neg

private theorem inward_dot (w : Window) (edge : Fin 4) (v : Vector3 Rational) :
    (w.inward edge).dot v = (wall w.target edge).dot (oriented w.positive (chartPoint w.axis v)) := by
  have eq := (chartPoint_dot w.axis (ambientPoint w.axis (wall w.target edge)) v).symm
  rw [chartPoint_ambientPoint] at eq
  unfold inward oriented
  cases side : w.positive with
  | true => exact eq
  | false => exact (Vector3.dot_neg_left _ _).trans ((congrArg Neg.neg eq).trans (Vector3.dot_neg_right _ _).symm)

/-- The signed pivot and the actual normalized ray both belong to the original chart window. -/
structure Admits (w : Window) (v : Vector3 Rational) : Prop where
  /-- The selected physical pivot can be used as a denominator. -/
  pivot : (chartPoint w.axis v).s ≠ 0
  /-- The pivot sign agrees with the original census orientation. -/
  side : decide (0 < (chartPoint w.axis v).s) = w.positive
  /-- The two normalized readings lie inside the retained target. -/
  member : w.target.Contains ⟨(project w.axis v).x, (project w.axis v).y⟩

private theorem positive_coordinates (target : RayBox) (v : Vector3 Rational)
    (inside : ∀ edge, 0 < (wall target edge).dot v) :
    0 < v.s ∧ target.Contains ⟨v.t / v.s, v.r / v.s⟩ := by
  have left : target.xLower * v.s < v.t := by
    apply Arithmetic.lt_of_sub_pos_direct
    exact (inside 0).trans_eq (by change 1 * v.t + 0 * v.r + -target.xLower * v.s = _; ring1)
  have right : v.t < target.xUpper * v.s := by
    apply Arithmetic.lt_of_sub_pos_direct
    exact (inside 1).trans_eq (by change -1 * v.t + 0 * v.r + target.xUpper * v.s = _; ring1)
  have lower : target.yLower * v.s < v.r := by
    apply Arithmetic.lt_of_sub_pos_direct
    exact (inside 2).trans_eq (by change 0 * v.t + 1 * v.r + -target.yLower * v.s = _; ring1)
  have upper : v.r < target.yUpper * v.s := by
    apply Arithmetic.lt_of_sub_pos_direct
    exact (inside 3).trans_eq (by change 0 * v.t + -1 * v.r + target.yUpper * v.s = _; ring1)
  have width : 0 < (target.xUpper - target.xLower) * v.s := (Arithmetic.sub_pos_direct
    (left.trans right)).trans_eq (by ring1)
  have pivot := Arithmetic.pos_of_mul_pos_right_direct width (Arithmetic.sub_nonneg_direct target.x_valid)
  exact ⟨pivot, ((Field.lt_div_iff_pos pivot).mpr left).le, ((Field.div_lt_iff_pos pivot).mpr right).le,
    ((Field.lt_div_iff_pos pivot).mpr lower).le, ((Field.div_lt_iff_pos pivot).mpr upper).le⟩

/-- Four strict inward inequalities certify the hemisphere as well as both quotient coordinates.
The opposing horizontal inequalities force the oriented pivot to be strictly positive. -/
theorem admits_of_inward (w : Window) (v : Vector3 Rational) (inside : ∀ i, 0 < (w.inward i).dot v) :
    w.Admits v := by
  let c := chartPoint w.axis v
  have obs := positive_coordinates w.target (oriented w.positive c)
    (fun i => (inside i).trans_eq (inward_dot w i v))
  cases side : w.positive with
  | true =>
    rw [side] at obs
    change 0 < c.s ∧ w.target.Contains ⟨c.t / c.s, c.r / c.s⟩ at obs
    exact ⟨obs.1.ne', (decide_eq_true obs.1).trans side.symm, obs.2⟩
  | false =>
    rw [side] at obs
    change 0 < -c.s ∧ w.target.Contains ⟨-c.t / -c.s, -c.r / -c.s⟩ at obs
    have south : c.s < 0 := by
      have h := Arithmetic.neg_lt_neg_direct obs.1
      rwa [neg_neg, neg_zero] at h
    have div (a : Rational) : -a / -c.s = a / c.s := by
      apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne (show -c.s ≠ 0 from obs.1.ne')
      rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ obs.1.ne']
      calc -a = -(a / c.s * c.s) := congrArg Neg.neg
                (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ south.ne).symm
        _ = _ := by ring1
    rw [div, div] at obs
    exact ⟨south.ne, (decide_eq_false (not_lt_of_ge south.le)).trans side.symm, obs.2⟩

/-- A strictly positive signed centre score pays for this complete wall exactly when its square exceeds
the squared-chordal sensitivity budget. -/
@[expose] def Paid (normal center : Vector3 Rational) (radiusSq : Rational) : Prop :=
  0 < normal.dot center ∧ 4 * normal.quadrance * radiusSq < (normal.dot center) ^ 2

instance (normal center : Vector3 Rational) (radiusSq : Rational) : Decidable (Paid normal center radiusSq) := by
  unfold Paid
  infer_instance

variable {Candidate : Line.GaussianLine → Sort u}

open Purelib.Data.Rat.SmallWidth (shrinkingWidth shrinkingWidth_pos coefficient_mul_shrinkingWidth_lt)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)

/-- The four oriented half-margins determine one positive squared-chordal refinement target at an interior direction.
A sufficiently narrow enclosure may have a different centre from the original direction. -/
@[expose] def requestRadius (w : Window) (direction : Vector3 Rational) : Rational :=
  positiveMinimum (List.ofFn fun i =>
    let a := w.inward i
    shrinkingWidth (4 * a.quadrance) ((a.dot direction / 2) ^ 2))

private theorem coefficient_nonnegative (a : Vector3 Rational) : 0 ≤ 4 * a.quadrance :=
  Arithmetic.mul_nonneg_direct (by decide) (Vector3.Rational.quadrance_nonneg a)

/-- Every strictly interior witness has a positive request radius. -/
theorem requestRadius_pos (w : Window) (direction : Vector3 Rational)
    (interior : ∀ i, 0 < (w.inward i).dot direction) : 0 < w.requestRadius direction := by
  apply positiveMinimum_pos
  intro value member
  obtain ⟨i, rfl⟩ := mem_ofFn.mp member
  exact shrinkingWidth_pos (coefficient_nonnegative _) (Arithmetic.pow_pos_direct
    (Field.div_pos_direct (interior i) (by decide : (0 : Rational) < 2)) 2)

/-- When an original candidate lies strictly inside the chart, a request at its explicit radius
pays every wall test at the enclosure's own centre, even if that centre moved during refinement. -/
theorem paid_of_request (w : Window) (enclosure : Chordal.Enclosure Candidate)
    {point : Line.GaussianLine} (reading : Candidate point)
    (interior : ∀ i, 0 < (w.inward i).dot (projectivePosition point))
    (accurate : enclosure.radiusSq ≤ w.requestRadius (projectivePosition point)) (i : Fin 4) :
    Paid (w.inward i) (projectivePosition enclosure.center) enclosure.radiusSq := by
  let a := w.inward i
  let score := a.dot (projectivePosition point)
  have half : 0 < score / 2 := Field.div_pos_direct (interior i) (by decide)
  have allowance : w.requestRadius (projectivePosition point) ≤ shrinkingWidth (4 * a.quadrance) ((score / 2) ^ 2) :=
    positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨i, rfl⟩)
  have budget := (Arithmetic.mul_le_mul_of_nonneg_left_direct (accurate.trans allowance)
    (coefficient_nonnegative a)).trans_lt (coefficient_mul_shrinkingWidth_lt (coefficient_nonnegative a)
      (Arithmetic.pow_pos_direct half 2))
  have near := enclosure.near reading
  rw [Chordal.Basic.chordalSq_comm] at near
  have gap : score - score / 2 = score / 2 := by
    calc score - score / 2 = (score / 2 + score / 2) - score / 2 :=
           congrArg (· - score / 2) (Purelib.Data.Rat.Fraction.Field.two_halves score).symm
         _ = _ := by ring1
  have separated := projectivePosition_dot_gt_of_chordalSq_le a (score / 2) (enclosure.valid reading)
    enclosure.centerValid near (Field.half_lt_self (interior i)) (by change _ < (score - score / 2) ^ 2; rwa [gap])
  exact ⟨half.trans separated, budget.trans_le (Arithmetic.pow_le_pow_direct half.le separated.le 2)⟩

/-- The whole enclosure lies in the signed chart, or a specific wall failed its positive-margin test. -/
inductive Inspection (w : Window) (enclosure : Chordal.Enclosure Candidate) where
  /-- All original candidates are admitted by this chart. -/
  | inside (certified : ∀ {point}, Candidate point → w.Admits (projectivePosition point))
  /-- The indicated original wall did not separate the centre from the cylinder error. -/
  | unresolved (edge : Fin 4)
      (unpaid : ¬ Paid (w.inward edge) (projectivePosition enclosure.center) enclosure.radiusSq)

constructive_injectivity Inspection

/-- Check the four homogeneous wall inequalities on one shared sphere reading of the enclosure centre. -/
@[expose] def inspectAt (w : Window) (enclosure : Chordal.Enclosure Candidate) (center : Vector3 Rational)
    (original : center = projectivePosition enclosure.center) : Inspection w enclosure := by
  cases Check.check (fun edge => Paid (w.inward edge) center enclosure.radiusSq) with
  | invalid edge unpaid => exact .unresolved edge (original ▸ unpaid)
  | valid checked =>
    refine .inside (fun {point} h => w.admits_of_inward _ fun i => ?_)
    let a := w.inward i
    have evidence := checked i
    rw [original] at evidence
    exact projectivePosition_dot_gt_of_chordalSq_le a 0 enclosure.centerValid (enclosure.valid h)
      (enclosure.near h) evidence.1 (evidence.2.trans_eq (by ring1))

/-- Certify the full window from a completed-prefix or cached productive chordal enclosure. -/
@[expose] def inspect (w : Window) (enclosure : Chordal.Enclosure Candidate) : Inspection w enclosure :=
  inspectAt w enclosure (projectivePosition enclosure.center) rfl

end Window

/-- Two oriented windows certified on the same projective reading give the actual shared direction
for the original leaf-by-leaf signed contribution comparison. -/
@[expose] def Overlap.ofProjective {equation : Sparse Rational 3} {box : Space.Box} {partition : box.Partition}
    {first last : Chart equation partition} (point : Line.GaussianLine)
    (a : first.window.Admits (projectivePosition point)) (b : last.window.Admits (projectivePosition point)) :
    Overlap first last :=
  ⟨projectivePosition point, a.pivot, b.pivot, a.side, b.side, a.member, b.member⟩

namespace Overlap

variable {equation : Sparse Rational 3} {box : Space.Box} {partition : box.Partition}
variable {Candidate : Line.GaussianLine → Sort u}

/-- Every candidate supplies a common physical chart direction, or an original chart wall remains unpaid. -/
inductive Inspection (first last : Chart equation partition) (enclosure : Chordal.Enclosure Candidate) where
  /-- Each candidate gives a chart overlap with that candidate's exact physical direction. -/
  | admitted (shared : ∀ {point}, Candidate point → {o : Overlap first last // o.direction = projectivePosition point})
  /-- One edge of the first chart failed its signed squared-margin comparison. -/
  | firstUnresolved (edge : Fin 4) (unpaid : ¬ Window.Paid (first.window.inward edge)
      (projectivePosition enclosure.center) enclosure.radiusSq)
  /-- One edge of the last chart failed its signed squared-margin comparison. -/
  | lastUnresolved (edge : Fin 4) (unpaid : ¬ Window.Paid (last.window.inward edge)
      (projectivePosition enclosure.center) enclosure.radiusSq)

constructive_injectivity Inspection

/-- Compare two actual continuation windows on the same saved centre and chordal budget.
Success provides the original oriented-census overlap for every represented direction. -/
@[expose] def inspectEnclosure (first last : Chart equation partition) (enclosure : Chordal.Enclosure Candidate) :
    Inspection first last enclosure := by
  let center := projectivePosition enclosure.center
  cases Window.inspectAt first.window enclosure center rfl with
  | unresolved edge unpaid => exact .firstUnresolved edge unpaid
  | inside a =>
    cases Window.inspectAt last.window enclosure center rfl with
    | unresolved edge unpaid => exact .lastUnresolved edge unpaid
    | inside b => exact .admitted fun {point} h => ⟨ofProjective point (a h) (b h), rfl⟩

end Overlap

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.Chart
