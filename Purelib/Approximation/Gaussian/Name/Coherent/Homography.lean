module

public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Process.Coherence.Homography
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Projective.Homography.Norm
import Purelib.Tactic.Ring

/-! Affine homographies on coherent names with independently certified source denominators. -/

namespace Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.LinearAlgebra.Coordinates2.Matrix
open Purelib.Geometry.Projective
open Purelib.Approximation.Rational.Geometric.Search
open Purelib.Approximation.Gaussian.Process.Homography (DenominatorFloor)
open Purelib.Approximation.Gaussian.Equivalence

/-- Read a separated homography starting at the retained state that certifies its denominator floor. -/
@[expose] public def homographyAt (input : CoherentNamed) (base : input.name.process.State) {matrix : GaussianMatrix}
    (chart : DenominatorFloor input.name.process base matrix) : CoherentNamed where
  name := ⟨chart.affine, Process.Based.BasedState.initial _ _⟩
  coherent := chart.coherent input.coherent

/-- Read a separated affine homography from the original named state. -/
@[expose] public def homography (input : CoherentNamed) {matrix : GaussianMatrix}
    (chart : DenominatorFloor input.name.process input.name.state matrix) : CoherentNamed :=
  input.homographyAt input.name.state chart

/-- The original based state read by the finite sampler of the transformed name. -/
@[expose] public def homographySourceState (input : CoherentNamed) {matrix : GaussianMatrix}
    (chart : DenominatorFloor input.name.process input.name.state matrix) (index : Nat) :
    Process.Based.BasedState input.name.process input.name.state :=
  let output := input.homography chart
  Process.Sampling.stateAt output.name.process output.name.state index

private theorem sourceAllowance_le (input : CoherentNamed) {matrix : GaussianMatrix}
    (chart : DenominatorFloor input.name.process input.name.state matrix) (s : chart.affine.State) :
    input.coherent.allowance s.source ≤ (input.homography chart).coherent.allowance s := by
  have one : (1 : Rational) ≤ chart.coefficient :=
    (zero_add 1).symm.trans_le (Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_nonneg_direct (by decide) chart.sensitivity_nonneg) 1)
  exact (one_mul _).symm.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct one
    (input.coherent.allowance_nonneg s.source))

private theorem sample_paid_after (input : CoherentNamed) (start : Nat) {target : Rational} (positive : 0 < target)
    {index : Nat} (after : firstQuarterBelow 1 start (input.coherent.accuracyRequest target) ≤ index) :
    input.coherent.allowance (Process.Sampling.stateAt input.name.process input.name.state index) < target :=
  input.coherent.stateAt_allowance_lt _ _ _ positive ((quarterRadius_antitone (by decide) after).trans_lt
    (firstQuarterBelow_accurate 1 (by decide) start _ (input.coherent.accuracyRequest_pos positive)))

/-- Equal inputs give equal affine outputs under the same matrix, with independent denominator floors and schedules.

The determinant bounds the displacement of the two images. Each comparison reads only one original possible
source value on either side, and each finite starting index is respected. -/
public def homography_respects (left right : CoherentNamed) {matrix : GaussianMatrix}
    (first : DenominatorFloor left.name.process left.name.state matrix)
    (last : DenominatorFloor right.name.process right.name.state matrix)
    (equivalent : NamedEquivalent left.name right.name) :
    NamedEquivalent (left.homography first).name (right.homography last).name where
  compare := by
    intro leftStart rightStart target positive
    let k := normSq (determinant matrix) / (first.lowerSq * last.lowerSq)
    have hk : 0 ≤ k := Field.div_nonneg_direct (normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct first.positive.le last.positive.le)
    let cost := 68 * k + 1
    have hk68 : 0 ≤ 68 * k := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 68) hk
    have hcost : 0 < cost := Arithmetic.add_pos_of_nonneg_of_pos_direct hk68 (by decide)
    let tolerance := target / cost
    have ht : 0 < tolerance := Field.div_pos_direct positive hcost
    let l := left.homography first
    let r := right.homography last
    refine ⟨firstQuarterBelow 1 leftStart (l.coherent.accuracyRequest tolerance),
      firstQuarterBelow 1 rightStart (r.coherent.accuracyRequest tolerance),
      firstQuarterBelow_ge .., firstQuarterBelow_ge .., ?_⟩
    intro i j hi hj
    let s := left.homographySourceState first i
    let t := right.homographySourceState last j
    let x := left.name.process.witness s.source
    let y := right.name.process.witness t.source
    have motion := Observation.Reading.distance_le
      (Observation.Reading.retain left _ x.val x.property) (Observation.Reading.retain right _ y.val y.property)
      ht ht ((sourceAllowance_le left first s).trans_lt (sample_paid_after l leftStart ht hi))
      ((sourceAllowance_le right last t).trans_lt (sample_paid_after r rightStart ht hj))
      (equivalent.compare 0 0 tolerance ht)
    have image := Homography.normSq_homographic_sub_le matrix x.val y.val first.positive last.positive
      (first.lower (s.persists x.property)) (last.lower (t.persists y.property))
    have below : 68 * k < cost := (add_zero _).symm.trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) (68 * k))
    calc
      _ ≤ k * (32 * (tolerance + tolerance) + 4 * tolerance) :=
        image.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct motion hk)
      _ = tolerance * (68 * k) := by ring1
      _ < tolerance * cost := Arithmetic.mul_lt_mul_of_pos_left_direct ht below
      _ = target := Fraction.Field.div_mul_cancel_of_ne _ _ hcost.ne'

/-- Transport affine agreement along an exact matrix equality, retaining each name's own denominator guard. -/
public def homography_respects_of_matrix_eq (left right : CoherentNamed) {m n : GaussianMatrix}
    (first : DenominatorFloor left.name.process left.name.state m)
    (last : DenominatorFloor right.name.process right.name.state n) (same : m = n)
    (equivalent : NamedEquivalent left.name right.name) :
    NamedEquivalent (left.homography first).name (right.homography last).name := by
  cases same
  exact homography_respects left right first last equivalent

/-- A finite reconstruction which returns the very source witness used at every image sample presents the input.

Its output sampling schedule may differ from the original one. The two independently paid semantic allowances
compare the recovered witness directly with the original name at every sufficiently late pair of indices. -/
public def homography_reconstruction (input : CoherentNamed) {matrix : GaussianMatrix}
    (chart : DenominatorFloor input.name.process input.name.state matrix) (data : Sequence.ApproximationData)
    (recovers : ∀ i, data.sample i = (input.name.process.witness (input.homographySourceState chart i).source).val) :
    NamedEquivalent data.toNamed input.name := by
  apply Equivalent.trans (Equivalent.toNamed_sampling data)
  constructor
  intro leftStart rightStart target positive
  let tolerance := target / 8
  have ht : 0 < tolerance := Field.div_pos_direct positive (by decide)
  let output := input.homography chart
  refine ⟨firstQuarterBelow 1 leftStart (output.coherent.accuracyRequest tolerance),
    firstQuarterBelow 1 rightStart (input.coherent.accuracyRequest tolerance),
    firstQuarterBelow_ge .., firstQuarterBelow_ge .., ?_⟩
  intro i j hi hj
  rw [recovers]
  let s := input.homographySourceState chart i
  let t := Process.Sampling.stateAt input.name.process input.name.state j
  have movement := input.coherent.possible_close (input.name.process.witness s.source).property
    (input.name.process.witness t).property
  apply movement.trans_lt
  calc
    _ < 4 * (tolerance + tolerance) := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
      (Arithmetic.add_lt_add_direct ((sourceAllowance_le input chart s).trans_lt
        (sample_paid_after output leftStart ht hi)) (sample_paid_after input rightStart ht hj))
    _ = tolerance * 8 := by ring1
    _ = target := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)

end Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
