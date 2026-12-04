module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
public import Purelib.Geometry.Surfaces.Implicit.Segment.Residual
import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Grid.Unit
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite ambient segment chains on one original implicit face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Approximation.Rational.Grid
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational}

/-- The actual original edge midpoint as convex weights of the selected cyclic occurrence. -/
public def midpointWeights (start : Fin 3) : ConvexWeights :=
  ⟨edgeWeights start (1 / 2),
    edgeWeights_nonnegative start (1 / 2) (by decide +kernel) (by decide +kernel), edgeWeights_total start (1 / 2)⟩

/-- The two actual mate occurrences give the same physical section midpoint.

Each face uses its own original cyclic weights and the reversal supplied
by the checked directed edge keys.
-/
public theorem linearPosition_mate_midpoint (prepared : Prepared leftInput equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (matched : mesh.manifold.incidence.mate first = some last) :
    prepared.linearPosition first.face (midpointWeights first.position).val =
      prepared.linearPosition last.face (midpointWeights last.position).val := by
  have same := prepared.linearPosition_mate mesh first last matched (1 / 2)
  rw [show (1 : Rational) - 1 / 2 = 1 / 2 by decide +kernel] at same
  exact same

/-- Interpolate the two original convex weight tuples at the supplied unit-grid time. -/
public def interpolate (first last : ConvexWeights) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    ConvexWeights := by
  refine ⟨fun slot => (1 - time) * first.val slot + time * last.val slot, ?_, ?_⟩
  · intro slot
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2) (first.property.1 slot))
      (Arithmetic.mul_nonneg_direct inside.1 (last.property.1 slot)))
  · rw [sumFin_add, sumFin_mul_left, sumFin_mul_left, first.property.2, last.property.2]
    ring1

/-- Retain the exact affine formula for each original interpolated weight. -/
public theorem interpolate_apply (first last : ConvexWeights) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) (slot : Fin 3) :
    (interpolate first last time inside).val slot = (1 - time) * first.val slot + time * last.val slot := (rfl)

/-- Read the same unit-grid node with denominator-one conversions of the binary natural labels. -/
private def gridTime (depth : Nat) (part : Fin (2 ^ depth + 1)) : Rational :=
  Fraction.Arithmetic.normalizedDiv (Fraction.Cast.fromInt (Int.ofNat part.val))
    (Fraction.Cast.fromInt (Int.ofNat (2 ^ depth)))

/-- The efficient node calculation reads the exact original rational unit-grid node. -/
private theorem gridTime_eq (depth : Nat) (part : Fin (2 ^ depth + 1)) :
    gridTime depth part = Unit.node (2 ^ depth) part := by
  unfold gridTime Unit.node
  rw [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]

/-- The absolute changes of two interpolated weights scale by the exact unit-clock gap. -/
public theorem interpolation_gap (first last : ConvexWeights) (early late : Rational)
    (earlyInside : 0 ≤ early ∧ early ≤ 1) (lateInside : 0 ≤ late ∧ late ≤ 1) :
    weightGap (interpolate first last early earlyInside) (interpolate first last late lateInside) =
      weightGap first last * ratAbs (late - early) := by
  rw [weightGap_eq, weightGap_eq, ← sumFin_mul_right]
  apply sumFin_congr
  intro slot
  change ratAbs ((1 - early) * first.val slot + early * last.val slot -
    ((1 - late) * first.val slot + late * last.val slot)) = _
  rw [show (1 - early) * first.val slot + early * last.val slot -
    ((1 - late) * first.val slot + late * last.val slot) =
       (first.val slot - last.val slot) * (late - early) by ring1, abs_mul_direct]

/-- The single rate ceiling for the original residual and all three secant-weighted coordinate gaps. -/
public def segmentRate (seed : FaceLift left index weights) (saved : SecantRanges equation box) : Rational :=
  let slope := seed.attempt.slope.magnitude
  let gaps := SecantRanges.coordinatePairing seed.spatialRate (fun axis => (saved axis).range.magnitude)
  max 1 (max slope (slope + gaps))

/-- The rate ceiling is positive. -/
private theorem segmentRate_pos (seed : FaceLift left index weights) (saved : SecantRanges equation box) :
    0 < segmentRate seed saved :=
  (show (0 : Rational) < 1 by decide +kernel).trans_le (Basic.le_max_left _ _)

/-- The dyadic width at the original computed unit-bracket depth is below the requested width. -/
private theorem halfPow_lt_of_computed_depth {target : Rational} (positive : 0 < target) :
    (1 / 2 : Rational) ^ firstQuarterBelow 1 0 (target ^ 2) < target := by
  have below := firstQuarterBelow_accurate 1 (by decide +kernel) 0 (target ^ 2)
    (Arithmetic.pow_pos_direct positive 2)
  rw [quarterRadius_eq_mul_pow, one_mul, ← Dyadic.half_pow_sq] at below
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le below

set_option genInjectivity false in
/-- An exact finite parameter grid with sufficient depth for both prepared clearances.

The grid retains its same original pair of convex weight tuples, and
every sample is computed on that original source face. The finite
index gives each actual bracket without constructing unused grid nodes.
-/
public structure FaceChain (seed : FaceLift left index weights) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (first last : ConvexWeights) where
  /-- A common depth for the interpolation grid and the original fiber bisections. -/
  depth : Nat
  /-- The spatial and residual moduli at that depth pay both original clearances. -/
  paid : segmentRate seed saved * (1 / 2 : Rational) ^ depth < min left.clearance.margin right.clearance.margin

namespace FaceChain

variable {seed : FaceLift left index weights} {saved : SecantRanges equation box} {first last : ConvexWeights}

/-- Choose the shared depth from the two positive clearances and the original scalar modulus. -/
public def prepare (seed : FaceLift left index weights) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (first last : ConvexWeights) : FaceChain seed right saved first last := by
  let clearance := min left.clearance.margin right.clearance.margin
  let cap := segmentRate seed saved
  let tolerance := clearance / cap
  have clearancePos : 0 < clearance := Basic.lt_min left.clearance.positive right.clearance.positive
  have capPos : 0 < cap := segmentRate_pos seed saved
  have scale := halfPow_lt_of_computed_depth (Field.div_pos_direct clearancePos capPos)
  exact ⟨firstQuarterBelow 1 0 (tolerance ^ 2), (mul_comm _ _).trans_lt ((Field.lt_div_iff_pos capPos).mp scale)⟩

variable (chain : FaceChain seed right saved first last)

/-- Reuse the same paid parameter depth for two other convex tuples on the same face. -/
@[expose] public def withEndpoints (source target : ConvexWeights) : FaceChain seed right saved source target :=
  ⟨chain.depth, chain.paid⟩

/-- Read the original convex weights at a bounded node of the actual unit interpolation grid. -/
public def atWeights (part : Fin (2 ^ chain.depth + 1)) : ConvexWeights :=
  interpolate first last (gridTime chain.depth part) (by
    rw [gridTime_eq]
    exact Unit.node_bounds (Nat.pow_pos (by decide +kernel)) part)

/-- The very first node has the supplied starting weights at every original position. -/
public theorem atWeights_zero (slot : Fin 3) : (chain.atWeights 0).val slot = first.val slot := by
  rw [atWeights, interpolate_apply]
  rw [gridTime_eq, Unit.node_zero _ rfl]
  ring1

/-- The final node has the supplied ending weights at every original position. -/
public theorem atWeights_last (slot : Fin 3) :
    (chain.atWeights (Fin.last (2 ^ chain.depth))).val slot = last.val slot := by
  let part := Fin.last (2 ^ chain.depth)
  rw [atWeights, interpolate_apply]
  change (1 - gridTime chain.depth part) * first.val slot + gridTime chain.depth part * last.val slot = _
  rw [gridTime_eq, Unit.node_one (Nat.pow_pos (by decide +kernel)) part rfl]
  ring1

/-- The original weight gap of adjacent nodes pays the existing spatial modulus. -/
public theorem adjacentGap (part : Fin (2 ^ chain.depth)) :
    weightGap (chain.atWeights part.castSucc) (chain.atWeights part.succ) ≤ 5 * (1 / 2 : Rational) ^ chain.depth := by
  unfold atWeights
  rw [interpolation_gap, gridTime_eq, gridTime_eq, Unit.node_dyadicStep,
    abs_of_nonnegative (Arithmetic.pow_nonneg_direct (by decide +kernel) _)]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    ((weightGap_le_two first last).trans (by decide +kernel))
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)

/-- Read the actual retained original crossing sample at one bounded node. -/
public def sample (part : Fin (2 ^ chain.depth + 1)) : (seed.withWeights (chain.atWeights part)).CrossingSample
    chain.depth :=
  (seed.withWeights (chain.atWeights part)).crossingSample chain.depth

/-- Every sufficiently deep sample of the same original face pays both prepared clearances. -/
public theorem sampleResidual_abs_lt {target : ConvexWeights} {depth : Nat}
    (sample : (seed.withWeights target).CrossingSample depth) (sufficient : chain.depth ≤ depth) :
    ratAbs sample.bracket.lowerValue < min left.clearance.margin right.clearance.margin := by
  have original : (seed.withWeights target).attempt.slope.magnitude = seed.attempt.slope.magnitude :=
    rfl
  have residual := sample.residual_abs_le_halfPower chain.depth sufficient
  rw [original] at residual
  have ceiling : seed.attempt.slope.magnitude ≤ segmentRate seed saved :=
    (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  exact (residual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct ceiling
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _))).trans_lt chain.paid

/-- The cached reading at each actual sample pays the common positive clearance. -/
public theorem sample_abs_lt (part : Fin (2 ^ chain.depth + 1)) :
    ratAbs (chain.sample part).bracket.lowerValue < min left.clearance.margin right.clearance.margin :=
  chain.sampleResidual_abs_lt (chain.sample part) (Nat.le_refl _)

/-- Compute the actual whole ambient segment from one original node to its next node. -/
public def segment (part : Fin (2 ^ chain.depth)) :
    SecantRanges.SegmentResidual saved (chain.sample part.castSucc).point (chain.sample part.succ).point
      ⟨(chain.sample part.castSucc).bracket.lowerValue, (chain.sample part.castSucc).value_eq⟩ :=
  let start := chain.sample part.castSucc
  let finish := chain.sample part.succ
  saved.segmentResidual start.inside finish.inside ⟨start.bracket.lowerValue, start.value_eq⟩

/-- Sufficiently close weights and deep original samples keep the whole segment within both clearances.

The actual sample depths may differ. The chain's depth fixes the
weight tolerance and pays the computed allowance of this same segment.
-/
public theorem segmentResidual_lt {source target : ConvexWeights} {firstDepth lastDepth : Nat}
    (start : (seed.withWeights source).CrossingSample firstDepth)
    (finish : (seed.withWeights target).CrossingSample lastDepth)
    (firstSufficient : chain.depth ≤ firstDepth) (lastSufficient : chain.depth ≤ lastDepth)
    (near : weightGap source target ≤ 5 * (1 / 2 : Rational) ^ chain.depth) :
    (saved.segmentResidual start.inside finish.inside ⟨start.bracket.lowerValue, start.value_eq⟩).bound <
      min left.clearance.margin right.clearance.margin := by
  let residualBound := saved.segmentResidual start.inside finish.inside ⟨start.bracket.lowerValue, start.value_eq⟩
  change residualBound.bound < _
  let scale := (1 / 2 : Rational) ^ chain.depth
  let slope := seed.attempt.slope.magnitude
  let rate := fun axis => (saved axis).range.magnitude
  have scaleNonnegative : 0 ≤ scale := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have magnitude : (seed.withWeights source).attempt.slope.magnitude = slope :=
    rfl
  have residual := start.residual_abs_le_halfPower chain.depth firstSufficient
  rw [magnitude] at residual
  have contribution (axis : Fin 3) : ratAbs (finish.point axis - start.point axis) * rate axis ≤
      seed.spatialRate axis * scale * rate axis := by
    rw [abs_sub_comm_direct]
    have close := spatialPointGap_le_halfPower start finish chain.depth firstSufficient lastSufficient near axis
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct close (saved axis).range.magnitude_nonneg
  rw [residualBound.bound_eq, SecantRanges.segmentAllowance_eq]
  change ratAbs start.bracket.lowerValue +
    SecantRanges.coordinatePairing (fun axis => ratAbs (finish.point axis - start.point axis)) rate < _
  calc
    _ ≤ slope * scale +
        SecantRanges.coordinatePairing (fun axis => seed.spatialRate axis * scale) rate :=
      Arithmetic.add_le_add_direct residual (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (contribution 0) (contribution 1)) (contribution 2))
    _ = (slope + SecantRanges.coordinatePairing seed.spatialRate rate) * scale := by
      unfold SecantRanges.coordinatePairing
      ring1
    _ ≤ segmentRate seed saved * scale := Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _)) scaleNonnegative
    _ < _ := chain.paid

/-- The original ambient segment allowance is strictly below both prepared clearances. -/
public theorem segment_lt (part : Fin (2 ^ chain.depth)) :
    (chain.segment part).bound < min left.clearance.margin right.clearance.margin :=
  chain.segmentResidual_lt (chain.sample part.castSucc) (chain.sample part.succ)
    (Nat.le_refl _) (Nat.le_refl _) (chain.adjacentGap part)

end FaceChain

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
