module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootBounds
public import Purelib.Polynomial.Dense.Bivariate.Specialization.Movement
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Paid affine root continuation steps

The original leg's displacement scale and a retained boundary floor select
one executable dyadic depth. The original midpoint parts at that depth
form an exact endpoint chain, and movement from each part's start to every
parameter of that same part costs less than the boundary floor.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}

/-- The whole-leg scale for the actual affine squared motion. -/
@[expose] public def displacementScale (direction : Canonical) (interval : Interval.Bounds) : Rational :=
  normSq direction * interval.width ^ 2

set_option genInjectivity false in
/-- An exact paid dyadic chain on one original affine leg.

One retained quarter-radius selection pays the shared original movement
budget at the given boundary floor. The ordered parts are the actual
midpoint endpoint chain on the original scalar interval.
-/
public structure RootSchedule (bounds : data.RootBounds)
    (movement : Specialization.Movement family bounds.parameterBox bounds.fibreBox) (floor : Rational) where
  /-- The original bounded quarter-radius choice for the requested boundary floor. -/
  selection : Selection (displacementScale direction interval) 0 (movement.stepSq floor)
  /-- The retained ordered endpoint pairs at the computed depth. -/
  parts : List Partition.Interval
  /-- Each retained part comes from the original dyadic bisections in order. -/
  parts_eq : parts = Partition.Interval.dyadic interval selection.stage

constructive_injectivity RootSchedule

namespace RootSchedule

variable {bounds : data.RootBounds} {movement : Specialization.Movement family bounds.parameterBox bounds.fibreBox}
  {floor : Rational}

/-- Compute and retain the original finite dyadic chain from the supplied positive boundary floor. -/
public def build (movement : Specialization.Movement family bounds.parameterBox bounds.fibreBox)
    (floor : Rational) (positive : 0 < floor) : RootSchedule bounds movement floor :=
  let scale := displacementScale direction interval
  have scaleNonnegative : 0 ≤ scale := mul_nonneg_direct (normSq_nonneg _) (sq_nonneg_direct _)
  let selection := Selection.build scale scaleNonnegative 0 (movement.stepSq floor)
    (movement.stepSq_positive positive)
  ⟨selection, Partition.Interval.dyadic interval selection.stage, rfl⟩

/-- The retained parts connect the literal original endpoints in order. -/
public theorem chain (schedule : RootSchedule bounds movement floor) :
    Partition.Interval.Chain interval.lower interval.upper schedule.parts := by
  rw [schedule.parts_eq]
  exact Partition.Interval.dyadic_chain interval schedule.selection.stage

/-- Every member of the retained list has ordered scalar endpoints. -/
public theorem ordered (schedule : RootSchedule bounds movement floor)
    {part : Partition.Interval} (member : part ∈ schedule.parts) : part.start ≤ part.finish := by
  rw [schedule.parts_eq] at member
  exact Partition.Interval.dyadic_ordered interval schedule.selection.stage part member

/-- An original retained part and its original rational bisection interval have identical endpoints. -/
private theorem partSource (schedule : RootSchedule bounds movement floor)
    {part : Partition.Interval} (member : part ∈ schedule.parts) :
    ∃ span ∈ Interval.Bisection.parts schedule.selection.stage interval,
      span.lower = part.start ∧ span.upper = part.finish := by
  rw [schedule.parts_eq] at member
  obtain ⟨span, retained, equal⟩ := Purelib.Data.List.Map.mem_map.mp member
  exact ⟨span, retained, congrArg Partition.Interval.start equal, congrArg Partition.Interval.finish equal⟩

/-- The original recursively bisected parts cover their entire closed interval. -/
private theorem coverParts (depth : Nat) (span : Interval.Bounds) {parameter : Rational}
    (contained : span.Contains parameter) :
    ∃ part ∈ Interval.Bisection.parts depth span, part.Contains parameter := by
  induction depth generalizing span with
  | zero =>
    exact ⟨span, Purelib.Data.List.Membership.mem_singleton.mpr rfl, contained⟩
  | succ depth inductionHypothesis =>
    rw [Interval.Bisection.parts_split]
    rcases Interval.Bisection.inside_half contained with left | right
    · obtain ⟨part, member, exactPoint⟩ := inductionHypothesis _ left
      exact ⟨part, Purelib.Data.List.Membership.mem_append.mpr (.inl member), exactPoint⟩
    · obtain ⟨part, member, exactPoint⟩ := inductionHypothesis _ right
      exact ⟨part, Purelib.Data.List.Membership.mem_append.mpr (.inr member), exactPoint⟩

/-- Every point of the original affine interval lies in a retained paid part. -/
public theorem covers (schedule : RootSchedule bounds movement floor) {parameter : Rational}
    (contained : interval.Contains parameter) :
    ∃ part ∈ schedule.parts, part.start ≤ parameter ∧ parameter ≤ part.finish := by
  obtain ⟨span, member, exactPoint⟩ := coverParts schedule.selection.stage interval contained
  refine ⟨⟨span.lower, span.upper⟩, ?_, exactPoint⟩
  rw [schedule.parts_eq]
  exact Purelib.Data.List.Map.mem_map.mpr ⟨span, member, rfl⟩

/-- Every point in a retained part belongs to the original affine interval. -/
public theorem inside (schedule : RootSchedule bounds movement floor)
    {part : Partition.Interval} (member : part ∈ schedule.parts) {parameter : Rational}
    (contained : part.start ≤ parameter ∧ parameter ≤ part.finish) : interval.Contains parameter := by
  obtain ⟨span, retained, first, last⟩ := schedule.partSource member
  exact Interval.Bisection.parts_subset _ _ retained ⟨first.trans_le contained.1, contained.2.trans_eq last.symm⟩

/-- The squared displacement from a retained part's first point pays the exact common step request. -/
public theorem displacement_le (schedule : RootSchedule bounds movement floor)
    {part : Partition.Interval} (member : part ∈ schedule.parts) {parameter : Rational}
    (contained : part.start ≤ parameter ∧ parameter ≤ part.finish) :
    normSq (Affine.line origin direction parameter - Affine.line origin direction part.start) ≤
      movement.stepSq floor := by
  obtain ⟨span, retained, first, last⟩ := schedule.partSource member
  have pointInside : span.Contains parameter := ⟨first.trans_le contained.1, contained.2.trans_eq last.symm⟩
  have startInside : span.Contains span.lower := ⟨le_rfl, span.valid⟩
  have scaled := mul_le_mul_of_nonneg_left_direct
    (Interval.parameter_sub_sq_le_width_sq span pointInside startInside) (normSq_nonneg direction)
  have paidWidth : normSq direction * span.width ^ 2 =
      quarterRadius (displacementScale direction interval) schedule.selection.stage := by
    rw [Interval.Bisection.parts_width _ _ retained, quarterRadius_eq_mul_pow]
    change _ = (normSq direction * interval.width ^ 2) * (1 / 4 : Rational) ^ schedule.selection.stage
    have decay : ((1 / 2 : Rational) ^ schedule.selection.stage) ^ 2 =
        (1 / 4 : Rational) ^ schedule.selection.stage := by
      calc
        _ = ((1 / 2 : Rational) ^ 2) ^ schedule.selection.stage := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm schedule.selection.stage 2]
        _ = _ := by rw [show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide +kernel]
    have distributed :
        (interval.width * (1 / 2 : Rational) ^ schedule.selection.stage) ^ 2 =
          interval.width ^ 2 * ((1 / 2 : Rational) ^ schedule.selection.stage) ^ 2 := by ring1
    rw [distributed, decay]
    ring1
  rw [Affine.normSq_line_sub, ← first]
  exact (scaled.trans_eq (paidWidth.trans schedule.selection.allowance_eq.symm)).trans
    schedule.selection.accurate.le

/-- The actual affine movement on a retained part is strictly below the same positive boundary floor. -/
public theorem paid (schedule : RootSchedule bounds movement floor) (positive : 0 < floor)
    {part : Partition.Interval} (member : part ∈ schedule.parts) {parameter : Rational}
    (contained : part.start ≤ parameter ∧ parameter ≤ part.finish) :
    movement.cost * normSq (Affine.line origin direction parameter - Affine.line origin direction part.start) <
      floor :=
  movement.stepSq_paid positive (schedule.displacement_le member contained)

/-- Each retained part's actual length and movement budget pay its exact terminal bridge. -/
public theorem endpointPaid (schedule : RootSchedule bounds movement floor) (positive : 0 < floor)
    {part : Partition.Interval} (member : part ∈ schedule.parts) :
    movement.cost * normSq (Affine.line origin direction part.finish - Affine.line origin direction part.start) <
      floor :=
  schedule.paid positive member ⟨schedule.ordered member, le_rfl⟩

end RootSchedule

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
