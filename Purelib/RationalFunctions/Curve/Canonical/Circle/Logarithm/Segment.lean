module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Anchored
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Signed finite Cayley source segments

The original rational parameter segment from zero to an arbitrary endpoint
is partitioned into finitely many actual restoring windows. Their relative
parameters retain both signs and have proved reduced-disk and whole-cell
denominator guards. Original anchored charts and primitive source paths
supply their actual source programs and endpoint meaning.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitiveEdge PrimitivePath)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Choose one more than the actual natural ceiling of three times the endpoint magnitude. -/
@[expose] def count (endpoint : Rational) : Nat := Rounding.Floor.ceilNat (3 * Fraction.abs endpoint) + 1

/-- The original finite segment count is positive, including at endpoint zero. -/
theorem count_pos (endpoint : Rational) : 0 < count endpoint := Nat.zero_lt_succ _

/-- Read the signed step from the original endpoint and supplied finite count. -/
@[expose] def width (endpoint : Rational) (parts : Nat) : Rational := endpoint / (parts : Rational)

/-- Read the actual original parameter at one retained natural occurrence. -/
@[expose] def parameter (step : Rational) (index : Nat) : Rational := (index : Rational) * step

/-- The actual finite terminal parameter recovers the supplied endpoint without a radial or inverse assumption. -/
theorem parameter_finish (endpoint : Rational) (parts : Nat) (positive : 0 < parts) :
    parameter (width endpoint parts) parts = endpoint := by
  dsimp only [parameter, width]
  rewrite [Fraction.Field.mul_comm]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Cast.Order.natCast_pos_direct positive).ne'

/-- Read the relative Cayley parameter between the two actual consecutive original parameters. -/
@[expose] def increment (step : Rational) (index : Nat) : Rational :=
  step / (1 + parameter step index * parameter step (index + 1))

/-- Consecutive original parameters differ by their same signed step. -/
theorem parameter_step (step : Rational) (index : Nat) :
    parameter step (index + 1) - parameter step index = step := by
  dsimp only [parameter]
  rewrite [Fraction.Cast.natCast_add_direct, show ((1 : Nat) : Rational) = 1 by decide]
  ring1

/-- The actual relative parameter uses the difference of its original consecutive endpoints. -/
theorem increment_eq (step : Rational) (index : Nat) :
    increment step index = (parameter step (index + 1) - parameter step index) /
      (1 + parameter step index * parameter step (index + 1)) := by
  rewrite [parameter_step]
  rfl

/-- Consecutive parameters have a nonnegative product for either sign of the same original step. -/
theorem parameter_product_nonneg (step : Rational) (index : Nat) :
    0 ≤ parameter step index * parameter step (index + 1) := by
  have first : (0 : Rational) ≤ (index : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := index) (Nat.zero_le index)
  have last : (0 : Rational) ≤ ((index + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := index + 1) (Nat.zero_le (index + 1))
  exact (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct first last)
    (Arithmetic.sq_nonneg_direct step)).trans_eq (by dsimp only [parameter]; ring1)

/-- The original relative denominator has its genuine whole-segment lower bound one. -/
theorem denominator_lower (step : Rational) (index : Nat) :
    1 ≤ 1 + parameter step index * parameter step (index + 1) :=
  (show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) (parameter_product_nonneg step index))

/-- The actual original relative denominator is strictly positive. -/
theorem denominator_pos (step : Rational) (index : Nat) :
    0 < 1 + parameter step index * parameter step (index + 1) :=
  (by decide : (0 : Rational) < 1).trans_le (denominator_lower step index)

/-- The actual relative Cayley parameter cannot increase the squared original signed step. -/
theorem increment_square_le (step : Rational) (index : Nat) : (increment step index) ^ 2 ≤ step ^ 2 := by
  have lower := denominator_lower step index
  have positive := denominator_pos step index
  have squared : 1 ≤ (1 + parameter step index * parameter step (index + 1)) ^ 2 := by
    exact ((Arithmetic.mul_le_mul_direct lower lower (by decide) positive.le)).trans_eq (by ring1)
  have actual := Field.divide_le_self (Arithmetic.sq_nonneg_direct step) squared
  change (step / (1 + parameter step index * parameter step (index + 1))) ^ 2 ≤ _
  rewrite [show (step / (1 + parameter step index * parameter step (index + 1))) ^ 2 =
    (step / (1 + parameter step index * parameter step (index + 1))) *
      (step / (1 + parameter step index * parameter step (index + 1))) by ring1,
    Fraction.Field.div_mul_div_direct]
  exact (show step * step / ((1 + parameter step index * parameter step (index + 1)) *
      (1 + parameter step index * parameter step (index + 1))) =
    step ^ 2 / ((1 + parameter step index * parameter step (index + 1)) ^ 2) from
      congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
        (by ring1) (by ring1)).trans_le actual

/-- The actual anchor times its relative step is nonnegative for both endpoint signs. -/
theorem anchor_increment_nonneg (step : Rational) (index : Nat) :
    0 ≤ parameter step index * increment step index := by
  have numerator := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := index) (Nat.zero_le index))
    (Arithmetic.sq_nonneg_direct step)
  have actual := Field.div_nonneg_direct numerator (denominator_pos step index).le
  apply actual.trans_eq
  dsimp only [parameter, increment]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Restoring the actual consecutive relative parameter recovers the same original endpoint. -/
theorem restore_increment (step : Rational) (index : Nat) :
    (parameter step index + increment step index) /
      (1 - parameter step index * increment step index) = parameter step (index + 1) := by
  have actual := Parameter.restore_relative_scalar (parameter step index) (parameter step (index + 1))
    (denominator_pos step index).ne'
  rewrite [← increment_eq] at actual
  exact actual.2

/-- The actual endpoint restoring denominator is a quotient of two genuine positive original denominators. -/
theorem restore_denominator_eq (step : Rational) (index : Nat) :
    1 - parameter step index * increment step index =
      (1 + (parameter step index) ^ 2) / (1 + parameter step index * parameter step (index + 1)) := by
  have cancel := Fraction.Field.div_mul_cancel_of_ne step
    (1 + parameter step index * parameter step (index + 1)) (denominator_pos step index).ne'
  apply Fraction.Field.mul_right_cancel_of_ne (denominator_pos step index).ne'
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (denominator_pos step index).ne']
  have difference := parameter_step step index
  calc
    _ = 1 + parameter step index * parameter step (index + 1) -
      parameter step index * (increment step index *
        (1 + parameter step index * parameter step (index + 1))) := by ring1
    _ = 1 + parameter step index * parameter step (index + 1) - parameter step index * step := by
      rewrite [show increment step index * (1 + parameter step index * parameter step (index + 1)) = step
        from cancel]
      rfl
    _ = 1 + parameter step index * parameter step (index + 1) -
        parameter step index * (parameter step (index + 1) - parameter step index) :=
      congrArg (fun value => 1 + parameter step index * parameter step (index + 1) -
        parameter step index * value) difference.symm
    _ = _ := by ring1

/-- Every actual unit source point has a strictly positive restoring denominator, including signed and zero windows. -/
theorem restore_denominator_pos (step : Rational) (index : Nat) (time : Rational)
    (_lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < 1 - parameter step index * (time * increment step index) := by
  have endpoint : 0 < 1 - parameter step index * increment step index := by
    rewrite [restore_denominator_eq]
    exact Field.div_pos_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
      (denominator_pos step index)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct upper (anchor_increment_nonneg step index)
  have comparison := Arithmetic.sub_le_sub_left_direct scaled (1 : Rational)
  have ordered : 1 - parameter step index * increment step index ≤
      1 - parameter step index * (time * increment step index) :=
    (show 1 - parameter step index * increment step index =
      1 - 1 * (parameter step index * increment step index) by ring1).trans_le
        (comparison.trans_eq (by ring1))
  exact endpoint.trans_le ordered

/-- The actual ceiling count bounds three times the same original endpoint magnitude. -/
theorem count_bounds (endpoint : Rational) : 3 * Fraction.abs endpoint ≤ (count endpoint : Rational) := by
  have bounded := Rounding.Floor.le_natCast_ceilNat_of_nonneg
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) (Arithmetic.abs_nonneg_direct endpoint))
  let ceiling : Rational := ((Rounding.Floor.ceilNat (3 * Fraction.abs endpoint) : Nat) : Rational)
  have increased : ceiling ≤ ceiling + 1 :=
    (show ceiling = ceiling + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl ceiling) (by decide : (0 : Rational) ≤ 1))
  have original : (count endpoint : Rational) = ceiling + 1 := by
    change ((Rounding.Floor.ceilNat (3 * Fraction.abs endpoint) + 1 : Nat) : Rational) = _
    rewrite [Fraction.Cast.natCast_add_direct, show ((1 : Nat) : Rational) = 1 by decide]
    rfl
  exact bounded.trans (increased.trans_eq original.symm)

/-- The chosen actual finite count gives a genuinely guarded squared step for any rational endpoint. -/
theorem width_square_le (endpoint : Rational) : (width endpoint (count endpoint)) ^ 2 ≤ 1 / 9 := by
  have positive := Fraction.Cast.Order.natCast_pos_direct (count_pos endpoint)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct (count_bounds endpoint)
    (by decide : (0 : Rational) ≤ 1 / 3)
  have numerator : Fraction.abs endpoint ≤ (1 / 3 : Rational) * (count endpoint : Rational) :=
    (show Fraction.abs endpoint = (3 * Fraction.abs endpoint) * (1 / 3) by
      rewrite [show (3 * Fraction.abs endpoint) * (1 / 3) =
        Fraction.abs endpoint * ((3 : Rational) * (1 / 3)) by ring1,
        show (3 : Rational) * (1 / 3) = 1 by decide, Fraction.Field.mul_one_direct]
      rfl).trans_le
      (scaled.trans_eq (by ring1))
  have upper : Fraction.abs endpoint / (count endpoint : Rational) ≤ 1 / 3 :=
    (Field.div_le_iff_pos positive).mpr numerator
  have actual := Arithmetic.pow_le_pow_direct
    (Field.div_nonneg_direct (Arithmetic.abs_nonneg_direct endpoint) positive.le) upper 2
  have same : (width endpoint (count endpoint)) ^ 2 =
      (Fraction.abs endpoint / (count endpoint : Rational)) ^ 2 := by
    dsimp only [width]
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      show (Fraction.abs endpoint * (count endpoint : Rational)⁻¹) ^ 2 =
        Fraction.abs endpoint ^ 2 * ((count endpoint : Rational)⁻¹) ^ 2 by ring1,
      Bounds.Abs.abs_sq_direct]
    ring1
  exact same.trans_le (actual.trans_eq (by decide))

/-- Retain the actual final point, original anchored chart and original primitive path over their same endpoint.

The point cache has an exact readback to the supplied physical target.
The separately retained original output prevents implicit path endpoints
from reconstructing the same chart reading at every join. Both caches
carry exact original-owner equations; no chart, program or primitive owner
is copied into a new nominal record.
-/
abbrev Realization (source : CoherentNamed) (target : Canonical) : Type 2 :=
  (point : {value : Canonical // value = target}) ×
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact point.val)) ×
      (output : {value : CoherentNamed // value = terminal.output}) × PrimitivePath source output.val

namespace Realization

/-- Read the same actual retained final circle point. -/
@[expose] def point {source : CoherentNamed} {target : Canonical} (retained : Realization source target) : Canonical :=
  retained.1.val

/-- The retained physical point is the original supplied target. -/
theorem point_eq {source : CoherentNamed} {target : Canonical} (retained : Realization source target) :
    retained.point = target := retained.1.property

/-- Read the original anchored terminal chart at the same retained actual point cache. -/
@[expose] def terminal {source : CoherentNamed} {target : Canonical} (retained : Realization source target) :
    Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact retained.point) := retained.2.1

/-- Read the same cached original terminal output. -/
@[expose] def output {source : CoherentNamed} {target : Canonical} (retained : Realization source target) :
    CoherentNamed := retained.2.2.1.val

/-- The retained output is that of the same actual original terminal chart. -/
theorem output_eq {source : CoherentNamed} {target : Canonical} (retained : Realization source target) :
    retained.output = retained.terminal.output := retained.2.2.1.property

/-- Read the exact retained original primitive path without rebuilding its source edges or programs. -/
@[expose] def path {source : CoherentNamed} {target : Canonical} (retained : Realization source target) :
    PrimitivePath source retained.output := retained.2.2.2

/-- Read the actual ordered original programs without elaborating a fresh endpoint-dependent path view. -/
@[expose] def programs {source : CoherentNamed} {target : Canonical} (retained : Realization source target) :
    List RefinementProgram := retained.2.2.2.programs

/-- Adopt the same actual point, chart and primitive path at an equal original target.

Only the erased physical-point readback changes. Every retained runtime
cache stays that of the supplied original realization.
-/
def castTarget {source : CoherentNamed} {first last : Canonical}
    (retained : Realization source first) (same : first = last) : Realization source last :=
  ⟨⟨retained.1.val, retained.1.property.trans same⟩, retained.2.1, retained.2.2⟩

/-- Equal-target adoption preserves all actual original source-program occurrences. -/
theorem castTarget_programs {source : CoherentNamed} {first last : Canonical}
    (retained : Realization source first) (same : first = last) :
    (retained.castTarget same).programs = retained.programs :=
  Eq.trans (Eq.refl _) (Eq.refl _)

end Realization

/-- Exact cache tuple for one original primitive edge and its actual target point and chart. -/
private abbrev TargetEdge (source : CoherentNamed) (target : Canonical) : Type 1 :=
  (point : {value : Canonical // value = target}) ×
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact point.val)) ×
      (output : {value : CoherentNamed // value = terminal.output}) × PrimitiveEdge source output.val

/-- Prepend the supplied original edge to its exact endpoint-compatible retained continuation. -/
private def prepend {source : CoherentNamed} {middle finish : Canonical}
    (edge : TargetEdge source middle) (later : Realization edge.2.2.1.val finish) :
    Realization source finish :=
  ⟨later.1, later.2.1, later.2.2.1,
    .cons (start := source) (middle := edge.2.2.1.val) (finish := later.output) edge.2.2.2 later.2.2.2⟩

/-- The supplied original edge contributes exactly its same program before the retained continuation. -/
private theorem prepend_programs {source : CoherentNamed} {middle finish : Canonical}
    (edge : TargetEdge source middle) (later : Realization edge.2.2.1.val finish) :
    (prepend edge later).programs = edge.2.2.2.program :: later.programs := rfl

/-- Retain the actual relative windows in the same consecutive occurrence order as the original source path. -/
@[expose] def windows (step : Rational) : Nat → Nat → List (Rational × Rational)
  | 0, _ => []
  | remaining + 1, index => (parameter step index, increment step index) :: windows step remaining (index + 1)

/-- The actual finite window inventory has exactly its supplied original count. -/
theorem windows_length (step : Rational) : ∀ remaining index, (windows step remaining index).length = remaining
  | 0, _ => rfl
  | remaining + 1, index => congrArg Nat.succ (windows_length step remaining (index + 1))

/-- The same retained relative endpoint belongs to the genuine reduced disk of every original source stage. -/
private theorem reduced_bound (step : Rational) (small : step ^ 2 ≤ 1 / 9) (index : Nat) :
    Gaussian.Norm.Basic.normSq (⟨0, increment step index⟩ : Canonical) ≤ 1 / 9 := by
  rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
  change 0 * 0 + increment step index * increment step index ≤ _
  exact (show 0 * 0 + increment step index * increment step index = (increment step index) ^ 2 by ring1).trans_le
    ((increment_square_le step index).trans small)

/-- Construct an original retained source edge between two actual cached consecutive circle points. -/
private def advance (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational)
    (small : step ^ 2 ≤ 1 / 9) (index : Nat) (sourcePoint : Canonical)
    (sourcePoint_eq : sourcePoint = curve.point (parameter step index))
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact sourcePoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output) :
    TargetEdge sourceOutput (curve.point (parameter step (index + 1))) :=
  let targetPoint := curve.point (parameter step (index + 1))
  have sourceOnCircle : sourcePoint = (circle base).point (parameter step index) :=
    sourcePoint_eq.trans (congrArg (fun retained => retained.point (parameter step index)) curve_eq)
  have sourceNonzero : sourcePoint ≠ 0 := sourceOnCircle ▸ point_nonzero base baseNonzero (parameter step index)
  have domain : 1 - parameter step index * increment step index ≠ 0 := by
    have positive := restore_denominator_pos step index 1 (by decide) (by decide)
    rewrite [Fraction.Field.one_mul] at positive
    exact positive.ne'
  have point_eq : targetPoint = (circle base).point
      ((parameter step index + increment step index) / (1 - parameter step index * increment step index)) :=
    (congrArg (fun retained => retained.point (parameter step (index + 1))) curve_eq).trans
      (congrArg (fun time => (circle base).point time) (restore_increment step index).symm)
  have denominator : sourcePoint⁻¹ * targetPoint + 1 ≠ 0 := by
    rewrite [sourceOnCircle, point_eq]
    exact Logarithm.denominator base baseNonzero (parameter step index) (increment step index) domain
  have relative : (sourcePoint⁻¹ * targetPoint - 1) / (sourcePoint⁻¹ * targetPoint + 1) =
      (⟨0, increment step index⟩ : Canonical) := by
    rewrite [sourceOnCircle, point_eq]
    exact Logarithm.reduced base baseNonzero (parameter step index) (increment step index) domain
  have bound : Gaussian.Norm.Basic.normSq
      ((sourcePoint⁻¹ * targetPoint - 1) / (sourcePoint⁻¹ * targetPoint + 1)) ≤ 1 / 9 := by
    rewrite [relative]
    exact reduced_bound step small index
  let terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact targetPoint) :=
    source.reanchorExact sourceNonzero targetPoint denominator bound (some ⟨sourceOutput, sourceOutput_eq⟩)
  let terminalOutput := terminal.output
  let reduced := Reconstruction.exactReducedValue targetPoint terminal.chart
  let coordinate : Spatial.Coordinate (0 : Canonical) reduced := Spatial.Coordinate.build 0 reduced
  let stages := fun depth => Local.Primitive.Stage.build (start := (0 : Canonical)) (finish := reduced) coordinate depth
  let edge := source.reanchorExactEdgeOfOutput sourceNonzero targetPoint denominator bound terminal
    (source.reanchorExact_cache_eq sourceNonzero targetPoint denominator bound sourceOutput sourceOutput_eq)
    terminalOutput rfl reduced rfl (coordinate := coordinate) stages
  ⟨⟨targetPoint, rfl⟩, terminal, ⟨terminalOutput, rfl⟩, sourceOutput_eq.symm ▸ edge⟩

/-- The original stage models of each retained edge admit its actual signed restoring-window coefficient. -/
private theorem advance_admission (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational)
    (small : step ^ 2 ≤ 1 / 9) (index : Nat) (sourcePoint : Canonical)
    (sourcePoint_eq : sourcePoint = curve.point (parameter step index))
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact sourcePoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output)
    (differential : (circle base).Differential) :
    RestoredAdmission differential
      (advance base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq source
        sourceOutput sourceOutput_eq).2.2.2.program
      (parameter step index) (increment step index) := by
  cases sourceOutput_eq
  dsimp only [advance]
  apply admission_of_stages (fun depth => Local.Primitive.Stage.build _ depth) _
    (fun depth => by
      rewrite [Chart.Anchored.AnchoredChart.reanchorExactEdgeOfOutput_program]
      exact Local.Primitive.program_model _ _ _ depth)
    base baseNonzero differential (parameter step index) (increment step index)
  · change (sourcePoint⁻¹ * curve.point (parameter step (index + 1)) - 1) /
      (sourcePoint⁻¹ * curve.point (parameter step (index + 1)) + 1) = _
    have domain := (restore_denominator_pos step index 1 (by decide) (by decide)).ne'
    rewrite [Fraction.Field.one_mul] at domain
    have actual := Logarithm.reduced base baseNonzero (parameter step index) (increment step index) domain
    rewrite [restore_increment] at actual
    rewrite [sourcePoint_eq, curve_eq]
    exact actual
  · intro time lower upper
    exact (restore_denominator_pos step index time lower upper).ne'
  · change Gaussian.Norm.Basic.normSq
      ((sourcePoint⁻¹ * curve.point (parameter step (index + 1)) - 1) /
        (sourcePoint⁻¹ * curve.point (parameter step (index + 1)) + 1)) ≤ _
    have domain := (restore_denominator_pos step index 1 (by decide) (by decide)).ne'
    rewrite [Fraction.Field.one_mul] at domain
    have actual := Logarithm.reduced base baseNonzero (parameter step index) (increment step index) domain
    rewrite [restore_increment] at actual
    rewrite [sourcePoint_eq, curve_eq, actual]
    exact reduced_bound step small index

/-- Each actual retained edge reads its original stage's single integration cell. -/
private theorem advance_singletons (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational)
    (small : step ^ 2 ≤ 1 / 9) (index : Nat) (sourcePoint : Canonical)
    (sourcePoint_eq : sourcePoint = curve.point (parameter step index))
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact sourcePoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output) (stage : Nat) :
    ∃ cell, ((advance base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq
      source sourceOutput sourceOutput_eq).2.2.2.program.model stage).cells = [cell] := by
  cases sourceOutput_eq
  dsimp only [advance]
  rewrite [Chart.Anchored.AnchoredChart.reanchorExactEdgeOfOutput_program, Local.Primitive.program_model]
  exact ⟨_, rfl⟩

/-- Continue the same original anchored source through the actual finite consecutive Cayley windows. -/
private def buildFrom (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational)
    (small : step ^ 2 ≤ 1 / 9) :
    (remaining index : Nat) → (sourcePoint : Canonical) →
    (sourcePoint_eq : sourcePoint = curve.point (parameter step index)) →
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact sourcePoint)) →
    (sourceOutput : CoherentNamed) → (sourceOutput_eq : sourceOutput = source.output) →
    Realization sourceOutput (curve.point (parameter step (index + remaining)))
  | 0, index, sourcePoint, sourcePoint_eq, source, sourceOutput, sourceOutput_eq =>
      ⟨⟨sourcePoint, sourcePoint_eq⟩, source, ⟨sourceOutput, sourceOutput_eq⟩, .nil sourceOutput⟩
  | remaining + 1, index, sourcePoint, sourcePoint_eq, source, sourceOutput, sourceOutput_eq =>
      let next := advance base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq source
        sourceOutput sourceOutput_eq
      let later := buildFrom base baseNonzero curve curve_eq step small remaining (index + 1)
        next.1.val next.1.property next.2.1 next.2.2.1.val next.2.2.1.property
      (prepend next later).castTarget (congrArg (fun index => curve.point (parameter step index))
        (show index + 1 + remaining = index + (remaining + 1) by omega0))

/-- The original finite continuation retains one actual source program per consecutive window. -/
private theorem buildFrom_length (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational) (small : step ^ 2 ≤ 1 / 9) :
    ∀ remaining index sourcePoint sourcePoint_eq source sourceOutput sourceOutput_eq,
      (buildFrom base baseNonzero curve curve_eq step small remaining index sourcePoint sourcePoint_eq
        source sourceOutput sourceOutput_eq).programs.length = remaining
  | 0, _, _, _, _, _, _ => rfl
  | remaining + 1, index, sourcePoint, sourcePoint_eq, source, sourceOutput, sourceOutput_eq => by
      let next := advance base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq source
        sourceOutput sourceOutput_eq
      have later := buildFrom_length base baseNonzero curve curve_eq step small remaining (index + 1)
        next.1.val next.1.property next.2.1 next.2.2.1.val next.2.2.1.property
      dsimp only [buildFrom]
      rewrite [Realization.castTarget_programs, prepend_programs, List.length_cons]
      exact congrArg Nat.succ later

/-- Every retained consecutive source edge has its true whole-cell restoring admission in original order. -/
private theorem buildFrom_admission (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational) (small : step ^ 2 ≤ 1 / 9)
    (differential : (circle base).Differential) :
    ∀ remaining index sourcePoint sourcePoint_eq source sourceOutput sourceOutput_eq,
      List.Forall₂ (fun program (window : Rational × Rational) =>
        RestoredAdmission differential program window.1 window.2)
        (buildFrom base baseNonzero curve curve_eq step small remaining index sourcePoint sourcePoint_eq
          source sourceOutput sourceOutput_eq).programs (windows step remaining index)
  | 0, _, _, _, _, _, _ => List.Forall₂.nil
  | remaining + 1, index, sourcePoint, sourcePoint_eq, source, sourceOutput, sourceOutput_eq => by
      let next := advance base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq source
        sourceOutput sourceOutput_eq
      have first := advance_admission base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq
        source sourceOutput sourceOutput_eq differential
      have later := buildFrom_admission base baseNonzero curve curve_eq step small differential remaining (index + 1)
        next.1.val next.1.property next.2.1 next.2.2.1.val next.2.2.1.property
      dsimp only [buildFrom, windows]
      rewrite [Realization.castTarget_programs, prepend_programs]
      exact List.Forall₂.cons first later

/-- Every retained continuation program keeps the same original singleton model at every stage. -/
private theorem buildFrom_singletons (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (step : Rational) (small : step ^ 2 ≤ 1 / 9) :
    ∀ remaining index sourcePoint sourcePoint_eq source sourceOutput sourceOutput_eq,
      ∀ program, program ∈ (buildFrom base baseNonzero curve curve_eq step small remaining index
        sourcePoint sourcePoint_eq source sourceOutput sourceOutput_eq).programs →
          ∀ stage, ∃ cell, (program.model stage).cells = [cell]
  | 0, _, _, _, _, _, _, _, member, _ => by nomatch member
  | remaining + 1, index, sourcePoint, sourcePoint_eq, source, sourceOutput, sourceOutput_eq,
      program, member, stage => by
    let next := advance base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq source
      sourceOutput sourceOutput_eq
    dsimp only [buildFrom] at member
    rewrite [Realization.castTarget_programs, prepend_programs] at member
    cases member with
    | head =>
      exact advance_singletons base baseNonzero curve curve_eq step small index sourcePoint sourcePoint_eq
        source sourceOutput sourceOutput_eq stage
    | tail _ member =>
      exact buildFrom_singletons base baseNonzero curve curve_eq step small remaining (index + 1)
        next.1.val next.1.property next.2.1 next.2.2.1.val next.2.2.1.property program member stage

/-- Read the actual bounded occurrence of the retained consecutive window list. -/
theorem windows_get (step : Rational) : ∀ remaining start (index : Fin remaining)
    (bound : index.val < (windows step remaining start).length),
    (windows step remaining start)[index.val]'bound =
      (parameter step (start + index.val), increment step (start + index.val))
  | 0, _, index, _ => False.elim (Nat.not_lt_zero index.val index.isLt)
  | remaining + 1, start, ⟨0, _⟩, _ => rfl
  | remaining + 1, start, ⟨index + 1, bounded⟩, _ => by
    have later := windows_get step remaining (start + 1) ⟨index, Nat.lt_of_succ_lt_succ bounded⟩
      (by rewrite [windows_length]; exact Nat.lt_of_succ_lt_succ bounded)
    exact later.trans (congrArg (fun retained => (parameter step retained, increment step retained))
      (show start + 1 + index = start + (index + 1) by omega0))

/-- Construct the genuine finite signed Cayley source segment for any supplied rational endpoint.

The original count and signed step are computed once. Each retained window
then caches its actual target point, original chart/correction, reduced
endpoint and coordinate outside its source-stage callback. The original
primitive path contains those same independently constructed source
programs. No integral, branch carry or endpoint lift is assumed.
-/
def ofCurve (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (endpoint : Rational)
    (initialPoint : Canonical) (initialPoint_eq : initialPoint = curve.point 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output) :
    Realization sourceOutput (curve.point endpoint) :=
  let parts := count endpoint
  let step := width endpoint parts
  let retained := buildFrom base baseNonzero curve curve_eq step (width_square_le endpoint) parts 0 initialPoint
    (initialPoint_eq.trans (congrArg curve.point
      (show (0 : Rational) = 0 * step by rewrite [Fraction.Field.zero_mul_direct]; rfl)))
    source sourceOutput sourceOutput_eq
  retained.castTarget (congrArg (fun time => curve.point time)
    ((congrArg (parameter step) (Nat.zero_add parts)).trans
      (parameter_finish endpoint parts (count_pos endpoint))))

/-- Construct the original circle cache once before building its finite signed source segment. -/
def build (base : Canonical) (baseNonzero : base ≠ 0) (endpoint : Rational)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0))) :
    Realization source.output ((circle base).point endpoint) :=
  let curve := circle base
  let initialPoint := curve.point 0
  let sourceOutput := source.output (input := CoherentNamed.Coherence.exact initialPoint)
  ofCurve base baseNonzero curve rfl endpoint initialPoint rfl source sourceOutput rfl

/-- The supplied original circle's finite source path retains exactly the computed number of actual programs. -/
theorem ofCurve_programs_length (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (endpoint : Rational)
    (initialPoint : Canonical) (initialPoint_eq : initialPoint = curve.point 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output) :
    (ofCurve base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
      source sourceOutput sourceOutput_eq).programs.length = count endpoint := by
  dsimp only [ofCurve]
  rewrite [Realization.castTarget_programs]
  exact buildFrom_length base baseNonzero curve curve_eq _ (width_square_le endpoint)
    _ _ _ _ source sourceOutput sourceOutput_eq

/-- Every actual original program of the supplied signed segment retains its own single source cell. -/
theorem ofCurve_model_singletons (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (endpoint : Rational)
    (initialPoint : Canonical) (initialPoint_eq : initialPoint = curve.point 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output) :
    ∀ program, program ∈ (ofCurve base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
      source sourceOutput sourceOutput_eq).programs → ∀ stage, ∃ cell, (program.model stage).cells = [cell] := by
  dsimp only [ofCurve]
  rewrite [Realization.castTarget_programs]
  exact buildFrom_singletons base baseNonzero curve curve_eq _ (width_square_le endpoint)
    _ _ _ _ source sourceOutput sourceOutput_eq

/-- The actual source programs admit their same supplied original curve differential on every signed restoring cell.

The differential is transported only through its original circle-cache
identity. Each actual stage keeps its own weighted allowance, and the
whole-cell domain guard is derived from the same finite parameter windows.
-/
theorem ofCurve_admission (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (endpoint : Rational)
    (initialPoint : Canonical) (initialPoint_eq : initialPoint = curve.point 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output)
    (differential : curve.Differential) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (differential.cast curve_eq) program window.1 window.2)
      (ofCurve base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
        source sourceOutput sourceOutput_eq).programs
      (windows (width endpoint (count endpoint)) (count endpoint) 0) := by
  dsimp only [ofCurve]
  rewrite [Realization.castTarget_programs]
  exact buildFrom_admission base baseNonzero curve curve_eq _ (width_square_le endpoint)
    (differential.cast curve_eq) _ _ _ _ source sourceOutput sourceOutput_eq

/-- The computed original circle's finite source path retains exactly its genuine original finite count. -/
theorem build_programs_length (base : Canonical) (baseNonzero : base ≠ 0) (endpoint : Rational)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0))) :
    (build base baseNonzero endpoint source).programs.length = count endpoint :=
  ofCurve_programs_length base baseNonzero _ rfl endpoint _ rfl source source.output rfl

/-- Every actual finite source program admits the supplied original circle differential with its own paid cells. -/
theorem build_admission (base : Canonical) (baseNonzero : base ≠ 0) (endpoint : Rational)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0)))
    (differential : (circle base).Differential) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission differential program window.1 window.2)
      (build base baseNonzero endpoint source).programs
      (windows (width endpoint (count endpoint)) (count endpoint) 0) :=
  ofCurve_admission base baseNonzero _ rfl endpoint _ rfl source source.output rfl differential

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment
