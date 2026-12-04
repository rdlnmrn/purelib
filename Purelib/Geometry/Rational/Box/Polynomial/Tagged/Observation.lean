module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Request
public import Purelib.Approximation.Gaussian.Process.Observation
import Purelib.Integration.CertifiedProgram.Process
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Rational.Request.Square
import Purelib.Tactic.Ring

/-! # Retained exact observations of an original tagged cut tree -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)

set_option genInjectivity false in
/-- One original box and tag with its exact source reading retained. -/
structure Sample (source : Canonical → Rational) where
  /-- The original leaf box. -/
  box : Box
  /-- The original tag in that box. -/
  tag : Tagged box
  /-- The cached original box content. -/
  weight : Rational
  /-- The weight is the content of the same original box. -/
  weight_eq : weight = Box.Content.boxContent box
  /-- The cached exact signed source reading. -/
  value : Rational
  /-- The cached reading evaluates the original source at the original tag. -/
  value_eq : value = source tag.point

constructive_injectivity Sample

/-- The exact signed contribution of the retained reading and original box content. -/
@[expose] def Sample.weighted {source : Canonical → Rational} (sample : Sample source) : Rational :=
  sample.value * sample.weight

/-- Materialize the original leaf boxes, tags and source readings in cut-tree order. -/
@[expose] def samples {box : Box} (mesh : Mesh box) (source : Canonical → Rational) : List (Sample source) :=
  match mesh with
  | .leaf tag => [⟨_, tag, Box.Content.boxContent _, rfl, source tag.point, rfl⟩]
  | .vertical _ _ left right => left.samples source ++ right.samples source
  | .horizontal _ _ lower upper => lower.samples source ++ upper.samples source

open Purelib.Data.List in
open Purelib.Data.Rat.Fraction.Order in
/-- The retained mesh leaf occurrences cover every point of the original closed rectangle. -/
theorem coveringSample {root : Box} (mesh : Mesh root) (source : Canonical → Rational) {tag : Canonical}
    (inside : root.Contains tag) :
    ∃ sample ∈ mesh.samples source, sample.box.Contains tag := by
  induction mesh with
  | leaf originalTag =>
    exact ⟨_, Membership.mem_singleton.mpr rfl, inside⟩
  | vertical cut valid left right leftIH rightIH =>
    by_cases earlier : tag.re ≤ cut
    · obtain ⟨sample, member, contained⟩ := leftIH ⟨inside.1, earlier, inside.2.2⟩
      exact ⟨sample, Membership.mem_append.mpr (.inl member), contained⟩
    · obtain ⟨sample, member, contained⟩ :=
        rightIH ⟨(Arithmetic.lt_of_not_ge_direct earlier).le, inside.2.1, inside.2.2⟩
      exact ⟨sample, Membership.mem_append.mpr (.inr member), contained⟩
  | horizontal cut valid lower upper lowerIH upperIH =>
    by_cases earlier : tag.im ≤ cut
    · obtain ⟨sample, member, contained⟩ := lowerIH ⟨inside.1, inside.2.1, inside.2.2.1, earlier⟩
      exact ⟨sample, Membership.mem_append.mpr (.inl member), contained⟩
    · obtain ⟨sample, member, contained⟩ := upperIH
        ⟨inside.1, inside.2.1, (Arithmetic.lt_of_not_ge_direct earlier).le, inside.2.2.2⟩
      exact ⟨sample, Membership.mem_append.mpr (.inr member), contained⟩

/-- Summing cached original signed leaf contributions gives the tree's actual reading. -/
theorem samples_weighted_sum {box : Box} (mesh : Mesh box) (source : Canonical → Rational) :
    ((mesh.samples source).map Sample.weighted).sum = mesh.reading source := by
  induction mesh with
  | leaf tag =>
      change tag.reading source + 0 = tag.reading source
      calc
        _ = 0 + tag.reading source := Fraction.Field.add_comm _ _
        _ = _ := Fraction.Field.zero_add _
  | vertical _ _ left right leftIH rightIH =>
      change (((left.samples source ++ right.samples source).map Sample.weighted).sum) = _
      rw [Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        leftIH, rightIH]
      rfl
  | horizontal _ _ lower upper lowerIH upperIH =>
      change (((lower.samples source ++ upper.samples source).map Sample.weighted).sum) = _
      rw [Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        lowerIH, upperIH]
      rfl

set_option genInjectivity false in
/-- Cached exact leaf observations and their signed total for one original mesh and source. -/
structure Observation {box : Box} (mesh : Mesh box) (source : Canonical → Rational) where
  /-- The original ordered leaf readings. -/
  samples : List (Sample source)
  /-- The retained samples come from the original mesh. -/
  samples_eq : samples = mesh.samples source
  /-- The cached sum of the same signed weighted readings. -/
  total : Rational
  /-- The total is computed from the retained samples. -/
  total_eq : total = (samples.map Sample.weighted).sum

constructive_injectivity Observation

/-- Materialize the exact leaf observations once and sum those same cached values. -/
@[expose] def observe {box : Box} (mesh : Mesh box) (source : Canonical → Rational) : Observation mesh source :=
  let retained := mesh.samples source
  ⟨retained, rfl, (retained.map Sample.weighted).sum, rfl⟩

/-- The cached total is exactly the original tree's signed reading. -/
theorem Observation.total_reading {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) : observation.total = mesh.reading source := by
  rw [observation.total_eq, observation.samples_eq]
  exact samples_weighted_sum mesh source

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Rational

/-- Select a mesh radius from a positive squared output-error request and the original box content. -/
@[expose] def outputRequestRadius (box : Box) (target : Rational) : Rational :=
  Budget.Weighted.allowance (Request.Square.gapTarget (target / 4)) (Box.Content.boxContent box)

/-- Allocate a separate positive squared-radius target to the original output process. -/
@[expose] def outputRequestTarget (target : Rational) : Rational := target / 32

/-- A positive output-error request yields a positive radius even for a zero-content box. -/
theorem outputRequestRadius_positive (box : Box) {target : Rational} (positive : 0 < target) :
    0 < outputRequestRadius box target :=
  Budget.Weighted.allowance_positive
    (Request.Square.gapTarget_pos (Fraction.Order.Field.div_pos_direct positive (by decide)))
    (Box.Content.boxContent_nonneg box)

/-- The independently selected output refinement target is positive. -/
theorem outputRequestTarget_positive {target : Rational} (positive : 0 < target) :
    0 < outputRequestTarget target := Fraction.Order.Field.div_pos_direct positive (by decide +kernel)

/-- The mesh and output allocations jointly pay the requested squared error. -/
theorem outputRequest_payment (box : Box) {target : Rational} (positive : 0 < target) :
    2 * (4 * (outputRequestTarget target + outputRequestTarget target) +
      (outputRequestRadius box target * Box.Content.boxContent box) ^ 2) < target := by
  have quarterPositive : 0 < target / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
  have radiusPositive := outputRequestRadius_positive box positive
  have contentNonnegative := Box.Content.boxContent_nonneg box
  have weighted := Budget.Weighted.mul_allowance_le
    (Request.Square.gapTarget_pos quarterPositive).le contentNonnegative
  have spatialNonnegative : 0 ≤ outputRequestRadius box target * Box.Content.boxContent box :=
    Arithmetic.mul_nonneg_direct radiusPositive.le contentNonnegative
  have spatial : outputRequestRadius box target * Box.Content.boxContent box ≤
      Request.Square.gapTarget (target / 4) := by
    change Box.Content.boxContent box * outputRequestRadius box target ≤ _ at weighted
    rw [Fraction.Field.mul_comm] at weighted
    exact weighted
  have square := (Arithmetic.pow_le_pow_direct spatialNonnegative spatial 2).trans_lt
    (Request.Square.gapTarget_sq_lt_target quarterPositive)
  have division32 : (target / 32) * 32 = target := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have division4 : (target / 4) * 4 = target := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := 2) _ (by decide)
  calc
    _ < (2 * (4 * (outputRequestTarget target + outputRequestTarget target) + target / 4)) * 2 := by
      have shifted := Arithmetic.add_lt_add_left_direct square
        (4 * (outputRequestTarget target + outputRequestTarget target))
      have paid := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) shifted
      exact Arithmetic.mul_lt_mul_of_pos_right_direct paid (by decide)
    _ = target * 2 := by
      change (2 * (4 * (target / 32 + target / 32) + target / 4)) * 2 = target * 2
      calc
        _ = (target / 32) * 32 + (target / 4) * 4 := by ring1
        _ = target * 2 := by rw [division32, division4]; ring1

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}

/-- Compare the original program sample with a retained observation of the selected actual mesh.

The observation keeps the original mesh and source as indices, the ordered
leaf readings and weights as cached data, and its total is summed from those
same caches. Its exact readback transfers the finite request payment.
-/
theorem request_observation_error_sq_le (integrates : Integrates family source scale program)
    (radius : Rational) (positive : 0 < radius)
    (observation : Tagged.Mesh.Observation
      (requestMesh box
        (Sparse.sub (Sparse.derivative 0 (vertical (requestDepth scale radius)))
          (Sparse.derivative 1 (horizontal (requestDepth scale radius)))) radius) source) :
    Norm.Basic.normSq (program.approximation.sample (requestDepth scale radius) -
      (⟨observation.total, 0⟩ : Canonical)) ≤ (radius * Box.Content.boxContent box) ^ 2 := by
  rewrite [observation.total_reading]
  exact integrates.request_sample_error_sq_le radius positive

/-- The selected actual tagged observation compares with a retained original output ball.

The preparation starts at the selected model depth, so its index ordering is
derived from the original search. The bound pays the tagged comparison at
the prepared stage and the actual prepared-cache/output-ball coherence
allowance separately, including when the source residual scale is zero. -/
theorem request_output_center_error_sq_le (integrates : Integrates family source scale program)
    (radius target : Rational) (positive : 0 < radius) (targetPositive : 0 < target)
    (state : program.output.name.process.State) :
    let depth := requestDepth scale radius
    let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
    let observation := (requestMesh box model radius).observe source
    let prepared := program.prepare ⟨depth, target, targetPositive⟩
    let ball := program.output.name.process.ball state
    Norm.Basic.normSq (ball.center - (⟨observation.total, 0⟩ : Canonical)) ≤
      2 * (4 * (prepared.radiusSq + ball.radiusSq) +
        (radius * Box.Content.boxContent box) ^ 2) := by
  let depth := requestDepth scale radius
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  let observation := (requestMesh box model radius).observe source
  let prepared := program.prepare ⟨depth, target, targetPositive⟩
  let ball := program.output.name.process.ball state
  have tagged := integrates.request_later_sample_error_sq_le radius positive prepared.index prepared.index_ge
  change Norm.Basic.normSq ((program.stage prepared.index).sample -
    (⟨(requestMesh box model radius).reading source, 0⟩ : Canonical)) ≤ _ at tagged
  rewrite [← observation.total_reading, ← prepared.cache_eq] at tagged
  have output := prepared.output_center_le program.output rfl state ball rfl
  have second := Norm.Bounds.normSq_sub_le_via ball.center prepared.cache.sample
    (⟨observation.total, 0⟩ : Canonical)
  rw [Norm.Bounds.normSq_sub_symm ball.center prepared.cache.sample] at second
  apply second.trans
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide)
  exact Arithmetic.add_le_add_direct output tagged

/-- Compare any sufficiently fine retained mesh to an actual cached output observation.

The geometric residual selects the original model depth and allowed mesh
diagonal. A certified preparation starts at that depth, while the supplied
ball and witness remain those of the original output process at its state.
-/
theorem fine_observation_error_sq_le (integrates : Integrates family source scale program)
    (radius target : Rational) (positive : 0 < radius) (targetPositive : 0 < target)
    {mesh : Tagged.Mesh box}
    (fine : mesh.Fine (requestTolerance box
      (Sparse.sub (Sparse.derivative 0 (vertical (requestDepth scale radius)))
        (Sparse.derivative 1 (horizontal (requestDepth scale radius)))) radius))
    (observation : Tagged.Mesh.Observation mesh source)
    {state : program.output.name.process.State}
    (saved : Process.Observation program.output.name.process state) :
    Norm.Basic.normSq (saved.witness.val - (⟨observation.total, 0⟩ : Canonical)) ≤
      2 * (saved.ball.radiusSq + 2 * (4 * (target + saved.ball.radiusSq) +
        (radius * Box.Content.boxContent box) ^ 2)) := by
  let depth := requestDepth scale radius
  let prepared := program.prepare ⟨depth, target, targetPositive⟩
  let reading : Canonical := ⟨observation.total, 0⟩
  have tagged := integrates.request_fine_later_sample_error_sq_le
    radius positive prepared.index prepared.index_ge mesh fine
  change Norm.Basic.normSq ((program.stage prepared.index).sample -
    (⟨mesh.reading source, 0⟩ : Canonical)) ≤ _ at tagged
  rw [← prepared.cache_eq, ← observation.total_reading] at tagged
  have output := prepared.output_center_le program.output rfl state saved.ball saved.ballEq
  have outputBudget : 4 * (prepared.radiusSq + saved.ball.radiusSq) ≤ 4 * (target + saved.ball.radiusSq) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct prepared.radiusSq_accurate.le (le_refl _)) (by decide)
  have cached := Norm.Bounds.normSq_sub_le_via saved.ball.center prepared.cache.sample reading
  rw [Norm.Bounds.normSq_sub_symm saved.ball.center prepared.cache.sample] at cached
  have centerBound : Norm.Basic.normSq (saved.ball.center - reading) ≤
      2 * (4 * (target + saved.ball.radiusSq) + (radius * Box.Content.boxContent box) ^ 2) :=
    cached.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (output.trans outputBudget) tagged) (by decide))
  have witnessBound : Norm.Basic.normSq (saved.witness.val - saved.ball.center) ≤ saved.ball.radiusSq := by
    rw [saved.ballEq]
    exact program.output.name.process.possible_inside saved.witness.property
  exact (Norm.Bounds.normSq_sub_le_via saved.witness.val saved.ball.center reading).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct witnessBound centerBound)
      (by decide))

/-- Compare two independently requested observations and the original output ball.

Each positive radius selects its own model depth, mesh and ordered source
readings. A preparation starting at the maximum of the two depths supplies a
common later sample, and the existing finite request payments bound both
actual totals. The output ball is that of the supplied original state. -/
theorem request_observations_output_error_sq_le (integrates : Integrates family source scale program)
    (firstRadius secondRadius target : Rational)
    (firstPositive : 0 < firstRadius) (secondPositive : 0 < secondRadius)
    (targetPositive : 0 < target) (state : program.output.name.process.State) :
    let firstDepth := requestDepth scale firstRadius
    let secondDepth := requestDepth scale secondRadius
    let firstModel := Sparse.sub (Sparse.derivative 0 (vertical firstDepth))
      (Sparse.derivative 1 (horizontal firstDepth))
    let secondModel := Sparse.sub (Sparse.derivative 0 (vertical secondDepth))
      (Sparse.derivative 1 (horizontal secondDepth))
    let first := (requestMesh box firstModel firstRadius).observe source
    let second := (requestMesh box secondModel secondRadius).observe source
    let prepared := program.prepare ⟨max firstDepth secondDepth, target, targetPositive⟩
    let ball := program.output.name.process.ball state
    Norm.Basic.normSq ((⟨first.total, 0⟩ : Canonical) - (⟨second.total, 0⟩ : Canonical)) ≤
        2 * ((firstRadius * Box.Content.boxContent box) ^ 2 +
          (secondRadius * Box.Content.boxContent box) ^ 2) ∧
      Norm.Basic.normSq (ball.center - (⟨first.total, 0⟩ : Canonical)) ≤
        2 * (4 * (prepared.radiusSq + ball.radiusSq) +
          (firstRadius * Box.Content.boxContent box) ^ 2) ∧
      Norm.Basic.normSq (ball.center - (⟨second.total, 0⟩ : Canonical)) ≤
        2 * (4 * (prepared.radiusSq + ball.radiusSq) +
          (secondRadius * Box.Content.boxContent box) ^ 2) := by
  let firstDepth := requestDepth scale firstRadius
  let secondDepth := requestDepth scale secondRadius
  let firstModel := Sparse.sub (Sparse.derivative 0 (vertical firstDepth))
    (Sparse.derivative 1 (horizontal firstDepth))
  let secondModel := Sparse.sub (Sparse.derivative 0 (vertical secondDepth))
    (Sparse.derivative 1 (horizontal secondDepth))
  let first := (requestMesh box firstModel firstRadius).observe source
  let second := (requestMesh box secondModel secondRadius).observe source
  let prepared := program.prepare ⟨max firstDepth secondDepth, target, targetPositive⟩
  let ball := program.output.name.process.ball state
  have one := integrates.request_later_sample_error_sq_le firstRadius firstPositive prepared.index
    (Nat.le_trans (Data.Nat.Order.le_max_left firstDepth secondDepth) prepared.index_ge)
  have two := integrates.request_later_sample_error_sq_le secondRadius secondPositive prepared.index
    (Nat.le_trans (Data.Nat.Order.le_max_right firstDepth secondDepth) prepared.index_ge)
  change Norm.Basic.normSq ((program.stage prepared.index).sample -
    (⟨(requestMesh box firstModel firstRadius).reading source, 0⟩ : Canonical)) ≤ _ at one
  change Norm.Basic.normSq ((program.stage prepared.index).sample -
    (⟨(requestMesh box secondModel secondRadius).reading source, 0⟩ : Canonical)) ≤ _ at two
  rewrite [← first.total_reading, ← prepared.cache_eq] at one
  rewrite [← second.total_reading, ← prepared.cache_eq] at two
  have output := prepared.output_center_le program.output rfl state ball rfl
  have pair := Norm.Bounds.normSq_sub_le_via (⟨first.total, 0⟩ : Canonical) prepared.cache.sample
    (⟨second.total, 0⟩ : Canonical)
  rw [Norm.Bounds.normSq_sub_symm (⟨first.total, 0⟩ : Canonical) prepared.cache.sample] at pair
  have firstBall := Norm.Bounds.normSq_sub_le_via ball.center prepared.cache.sample (⟨first.total, 0⟩ : Canonical)
  rw [Norm.Bounds.normSq_sub_symm ball.center prepared.cache.sample] at firstBall
  have secondBall := Norm.Bounds.normSq_sub_le_via ball.center prepared.cache.sample (⟨second.total, 0⟩ : Canonical)
  rw [Norm.Bounds.normSq_sub_symm ball.center prepared.cache.sample] at secondBall
  refine ⟨pair.trans ?_, firstBall.trans ?_, secondBall.trans ?_⟩
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct one two) (by decide)
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct output one) (by decide)
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct output two) (by decide)

/-- Refine the original output ball and pay both its radius and the original preparation target.

The retained input state is refined by the original output process. Its
actual ball and the preparation from the residual-selected depth each meet
the same positive target; no equality of their selected stages is assumed. -/
theorem request_refined_output_center_error_sq_le (integrates : Integrates family source scale program)
    (radius target : Rational) (positive : 0 < radius) (targetPositive : 0 < target)
    (state : program.output.name.process.State) :
    let depth := requestDepth scale radius
    let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
    let observation := (requestMesh box model radius).observe source
    let refined := program.output.name.process.refine state target targetPositive
    let ball := program.output.name.process.ball refined
    ball.radiusSq < target ∧
      Norm.Basic.normSq (ball.center - (⟨observation.total, 0⟩ : Canonical)) ≤
        2 * (4 * (target + target) + (radius * Box.Content.boxContent box) ^ 2) := by
  let depth := requestDepth scale radius
  let prepared := program.prepare ⟨depth, target, targetPositive⟩
  let process := program.output.name.process
  let refined := process.refine state target targetPositive
  let ball := process.ball refined
  have accurate : ball.radiusSq < target := process.accurate state target targetPositive
  constructor
  · exact accurate
  · apply (integrates.request_output_center_error_sq_le radius target positive targetPositive refined).trans
    apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide)
    apply Arithmetic.add_le_add_direct _ (le_refl _)
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct prepared.radiusSq_accurate.le accurate.le)
      (by decide)

/-- A single positive squared-error request controls the actual retained observation and refined output ball.

The original source residual selects the model and mesh, while the original
output process independently refines its supplied state. Both allocations are
positive, and their combined payment bounds the actual center error. -/
theorem output_request (integrates : Integrates family source scale program)
    (target : Rational) (positive : 0 < target)
    (state : program.output.name.process.State) :
    let radius := outputRequestRadius box target
    let outputTarget := outputRequestTarget target
    let depth := requestDepth scale radius
    let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
    let observation := (requestMesh box model radius).observe source
    let refined := program.output.name.process.refine state outputTarget (outputRequestTarget_positive positive)
    let ball := program.output.name.process.ball refined
    ball.radiusSq < outputTarget ∧
      Norm.Basic.normSq (ball.center - (⟨observation.total, 0⟩ : Canonical)) < target := by
  have paid := integrates.request_refined_output_center_error_sq_le
    (outputRequestRadius box target) (outputRequestTarget target)
    (outputRequestRadius_positive box positive) (outputRequestTarget_positive positive) state
  exact ⟨paid.1, paid.2.trans_lt (outputRequest_payment box positive)⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

end
