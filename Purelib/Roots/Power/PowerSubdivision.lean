module

public import Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
public import Purelib.Polynomial.ClearSheetContinuation.Subdivision.Dyadic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.SampleEquivalence
import Purelib.Approximation.Rational.Budget.Quotient
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Approximation.Rational.Geometric.Search

open Purelib.Roots.Coherent.CoherentRoot
open Purelib.Roots.Coherent.CoherentRoot.Chamber

public section

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior

open Purelib.Roots
open Purelib.Roots.Progressive.Power
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Roots.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Rational.Budget
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)

/-- The exact cached inputs and paid dyadic request for an anchored interior comparison. -/
@[expose] def AnchoredComparisonAtEdge : Type 1 :=
  ∀ {source target : Canonical} (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    {inputs : InteriorStep.Inputs bridge.val}
    {firstClock lastClock : Rational}
    {firstInside : InteriorStep.Inside firstClock} {lastInside : InteriorStep.Inside lastClock}
    {firstCache : InteriorStep.Cached bridge.val inputs firstClock firstInside}
    {lastCache : InteriorStep.Cached bridge.val inputs lastClock lastInside}
    (firstProgram : InteriorStep.Cached.Program firstCache) (lastProgram : InteriorStep.Cached.Program lastCache)
    (firstScale : {value : Rational //
      value = residualScale firstCache.polynomial.val firstCache.owner.val.box firstProgram.track})
    (lastScale : {value : Rational //
      value = residualScale lastCache.polynomial.val lastCache.owner.val.box lastProgram.track})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (firstNormalized : {value : CoherentNamed // value = CoherentNamed.div firstProgram.root.value denominator apart})
    (lastNormalized : {value : CoherentNamed // value = CoherentNamed.div lastProgram.root.value denominator apart})
    (anchor : CoherentNamed)
    (firstProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor firstNormalized.val})
    (lastProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor lastNormalized.val})
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (requested rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower : Rational)
    (requestedPositive : 0 < requested) (rootNonnegative : 0 ≤ rootCeiling)
    (denominatorNonnegative : 0 ≤ denominatorCeiling) (anchorNonnegative : 0 ≤ anchorCeiling)
    (normalizedNonnegative : 0 ≤ normalizedCeiling) (lowerPositive : 0 < lower)
    (denominatorRead : denominatorCeiling = (Name.Sampling.approximation denominator.name).centerBound)
    (anchorRead : anchorCeiling = (Name.Sampling.approximation anchor.name).centerBound)
    (lowerRead : lower = Name.Coherent.Division.SampleEquivalence.commonLower apart apart)
    (firstRootOrder : (Name.Sampling.approximation firstProgram.root.value.name).centerBound ≤ rootCeiling)
    (lastNormalizedOrder : (Name.Sampling.approximation lastNormalized.val.name).centerBound ≤ normalizedCeiling)
    (allowance : {value : Rational // value = Weighted.allowance requested
      (comparisonCoefficient rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower)})
    {initial depth : Nat}
    (clocks : Search.Selection (normSq (target - source)) initial allowance.val)
    (later : clocks.stage ≤ depth) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (firstInEdge : edge.left.parameter ≤ firstClock ∧ firstClock ≤ edge.right.parameter)
    (lastInEdge : edge.left.parameter ≤ lastClock ∧ lastClock ≤ edge.right.parameter),
    (targetProduct : {value : CoherentNamed // value = lastProduct.val}) ×
      (sourceProduct : {value : CoherentNamed // value = firstProduct.val}) ×
        Equivalence.Comparison (Name.Sampling.approximation targetProduct.val.name)
          (Name.Sampling.approximation sourceProduct.val.name) targetStart sourceStart requested

/-- Compare the supplied anchored interior products at one retained paid dyadic edge.

The same saved allowance pays all six existing requests. The original
programs, residual scales, quotients, denominator guard and products are
passed unchanged to the original comparison operation. Only its final
comparison tolerance is enlarged; all selected observation indices remain.
-/
def anchoredComparisonAtEdge : AnchoredComparisonAtEdge := by
  intro source target sourceUnit targetUnit degree degreeTwo small index bridge inputs
    firstClock lastClock firstInside lastInside firstCache lastCache firstProgram lastProgram firstScale lastScale
    denominator apart firstNormalized lastNormalized anchor firstProduct lastProduct
    rootTargetStart rootSourceStart targetStart sourceStart
    requested rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower
    requestedPositive rootNonnegative denominatorNonnegative anchorNonnegative normalizedNonnegative lowerPositive
    denominatorRead anchorRead lowerRead firstRootOrder lastNormalizedOrder allowance initial depth clocks later
    edge member firstInEdge lastInEdge
  let epsilon := allowance.val
  let displacement := normSq
    (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock)
  let rootBound := (Name.Sampling.approximation firstProgram.root.value.name).centerBound
  let normalizedBound := (Name.Sampling.approximation lastNormalized.val.name).centerBound
  have spatial : displacement < epsilon :=
    Subdivision.dyadicEdges_affine_distance_lt source (target - source) clocks later edge member
      ⟨lastClock, lastInside⟩ ⟨firstClock, firstInside⟩ lastInEdge firstInEdge
  have epsilonPositive : 0 < epsilon := clocks.targetPositive
  let targetAt := fun (error denominatorBound anchorBound floor : Rational) =>
    let raw := 128 * displacement + error
    let numerator := 2 * (error + 2 * (raw + error))
    let normalized := 4 * Quotient.quotientBound 1 rootBound denominatorBound floor numerator error + error
    let product := 2 * (error * normalizedBound + anchorBound * normalized) + error + normalized
    2 * (error + 2 * (product + error))
  have displacementPaid : displacement ≤ Weighted.allowance requested
      (comparisonCoefficient rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower) :=
    spatial.le.trans_eq allowance.property
  have scalarPaid := (comparison_tolerance_payment requested rootCeiling denominatorCeiling anchorCeiling
    normalizedCeiling lower displacement rootBound normalizedBound requestedPositive rootNonnegative
    denominatorNonnegative anchorNonnegative normalizedNonnegative lowerPositive
    (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _)
    (Name.Sampling.approximation firstProgram.root.value.name).centerBound_nonneg firstRootOrder
    lastNormalizedOrder displacementPaid).2
  have fixedPaid : targetAt epsilon denominatorCeiling anchorCeiling lower ≤ requested :=
    Eq.mpr (congrArg (fun error : Rational => targetAt error denominatorCeiling anchorCeiling lower ≤ requested)
      allowance.property) scalarPaid
  have denominatorPaid := Eq.mp
    (congrArg (fun bound : Rational => targetAt epsilon bound anchorCeiling lower ≤ requested) denominatorRead)
    fixedPaid
  have anchorPaid := Eq.mp
    (congrArg (fun bound : Rational => targetAt epsilon
      (Name.Sampling.approximation denominator.name).centerBound bound lower ≤ requested) anchorRead)
    denominatorPaid
  have actualPaid := Eq.mp
    (congrArg (fun bound : Rational => targetAt epsilon
      (Name.Sampling.approximation denominator.name).centerBound
      (Name.Sampling.approximation anchor.name).centerBound bound ≤ requested) lowerRead) anchorPaid
  let actual := anchoredProgramsComparison sourceUnit targetUnit degree degreeTwo small index bridge
    firstProgram lastProgram firstScale lastScale denominator apart firstNormalized lastNormalized anchor
    firstProduct lastProduct rootTargetStart rootSourceStart targetStart sourceStart
    (movementAllowance := epsilon) (samplingAllowance := epsilon) (denominatorAllowance := epsilon)
    (quotientAllowance := epsilon) (anchorAllowance := epsilon) (bridgeAllowance := epsilon)
    epsilonPositive epsilonPositive epsilonPositive epsilonPositive epsilonPositive epsilonPositive
  rcases actual with ⟨_targetProgram, _sourceProgram, _movement, _targetNormalized, _sourceNormalized,
    targetProduct, sourceProduct, compared⟩
  exact ⟨targetProduct, sourceProduct, compared.weaken requested actualPaid⟩

open Purelib.Data.Rat.Fraction.Order

/-- Use one saved pre-clock payment on supplied original interior programs and products. -/
@[expose] def AnchoredComparisonUse
    {source target : Canonical} (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested allowance : Rational) {initial : Nat}
    (clocks : Search.Selection (normSq (target - source)) initial allowance) : Type 1 :=
  ∀
    {inputs : InteriorStep.Inputs bridge.val}
    {firstClock lastClock : Rational}
    {firstInside : InteriorStep.Inside firstClock} {lastInside : InteriorStep.Inside lastClock}
    {firstCache : InteriorStep.Cached bridge.val inputs firstClock firstInside}
    {lastCache : InteriorStep.Cached bridge.val inputs lastClock lastInside}
    (firstProgram : InteriorStep.Cached.Program firstCache) (lastProgram : InteriorStep.Cached.Program lastCache)
    (firstScale : {value : Rational //
      value = residualScale firstCache.polynomial.val firstCache.owner.val.box firstProgram.track})
    (lastScale : {value : Rational //
      value = residualScale lastCache.polynomial.val lastCache.owner.val.box lastProgram.track})
    (firstNormalized : {value : CoherentNamed // value = CoherentNamed.div firstProgram.root.value denominator apart})
    (lastNormalized : {value : CoherentNamed // value = CoherentNamed.div lastProgram.root.value denominator apart})
    (firstProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor firstNormalized.val})
    (lastProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor lastNormalized.val})
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    {depth : Nat} (later : clocks.stage ≤ depth) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (firstInEdge : edge.left.parameter ≤ firstClock ∧ firstClock ≤ edge.right.parameter)
    (lastInEdge : edge.left.parameter ≤ lastClock ∧ lastClock ≤ edge.right.parameter),
    (targetProduct : {value : CoherentNamed // value = lastProduct.val}) ×
      (sourceProduct : {value : CoherentNamed // value = firstProduct.val}) ×
        Equivalence.Comparison (Name.Sampling.approximation targetProduct.val.name)
          (Name.Sampling.approximation sourceProduct.val.name) targetStart sourceStart requested

/-- The retained finite clock selection and its same-owner comparison operation.

The sensitivity uses only the actual bridge box, denominator guard and
anchor before any interior clock is chosen. The existing allowance and
search result are retained beside a callback sharing those fixed scalars.
-/
@[expose] def AnchoredComparisonPreparation
    {source target : Canonical} (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat) : Type 1 :=
  (allowance : {value : Rational // value = Weighted.allowance requested
    (comparisonCoefficient (2 * (1 + bridge.val.box.normSqBound))
      (2 * (1 + denominator.name.process.centerBound)) (2 * (1 + anchor.name.process.centerBound))
      (2 * (1 + bridge.val.box.normSqBound / apart.certificate.lowerSq))
      (Name.Coherent.Division.SampleEquivalence.commonLower apart apart))}) ×
    (clocks : Search.Selection (normSq (target - source)) initial allowance.val) ×
      AnchoredComparisonUse sourceUnit targetUnit degree degreeTwo small index bridge
        denominator apart anchor requested allowance.val clocks

/-- The complete callable type for preparing automatic bounds and clocks over the supplied owners. -/
@[expose] def PrepareAnchoredComparisons : Type 1 :=
  ∀ {source target : Canonical} (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ initial : Nat,
    AnchoredComparisonPreparation sourceUnit targetUnit degree degreeTwo small index bridge
      denominator apart anchor requested initial

/-- Prepare one automatic interior comparison payment using only the same retained owners.

The five fixed bounds are computed once before selecting subdivision
clocks. Every later callback consumes supplied programs and exact cached
quotients/products; their bound certificates come from the original scalar
readbacks, without a caller-supplied comparison or magnitude certificate.
-/
def prepareAnchoredComparisons : PrepareAnchoredComparisons := by
  intro source target sourceUnit targetUnit degree degreeTwo small index bridge
    denominator apart anchor requested requestedPositive initial
  let bridgeBound := bridge.val.box.normSqBound
  let rootCeiling := 2 * (1 + bridgeBound)
  let denominatorCeiling := 2 * (1 + denominator.name.process.centerBound)
  let anchorCeiling := 2 * (1 + anchor.name.process.centerBound)
  let normalizedCeiling := 2 * (1 + bridgeBound / apart.certificate.lowerSq)
  let lower := Name.Coherent.Division.SampleEquivalence.commonLower apart apart
  have twiceOneAddNonnegative (bound : Rational) (nonnegative : 0 ≤ bound) : 0 ≤ 2 * (1 + bound) := by
    have sum : 0 ≤ 1 + bound := (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (show (0 : Rational) ≤ 1 by decide) nonnegative)
    exact Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) sum
  have rootNonnegative : 0 ≤ rootCeiling :=
    twiceOneAddNonnegative _ bridge.val.box.normSqBound_nonneg
  have denominatorNonnegative : 0 ≤ denominatorCeiling :=
    twiceOneAddNonnegative _ denominator.name.process.centerBound_nonneg
  have anchorNonnegative : 0 ≤ anchorCeiling :=
    twiceOneAddNonnegative _ anchor.name.process.centerBound_nonneg
  have normalizedNonnegative : 0 ≤ normalizedCeiling :=
    twiceOneAddNonnegative _ (Field.div_nonneg_direct bridge.val.box.normSqBound_nonneg apart.certificate.positive.le)
  have lowerPositive : 0 < lower := Name.Coherent.Division.SampleEquivalence.commonLower_positive apart apart
  let paid := prepareComparisonClocks source target requested rootCeiling denominatorCeiling
    anchorCeiling normalizedCeiling lower requestedPositive rootNonnegative denominatorNonnegative
    anchorNonnegative normalizedNonnegative lowerPositive initial
  let use : AnchoredComparisonUse sourceUnit targetUnit degree degreeTwo small index bridge
      denominator apart anchor requested paid.1.val paid.2 := by
    intro inputs firstClock lastClock firstInside lastInside firstCache lastCache firstProgram lastProgram
      firstScale lastScale firstNormalized lastNormalized firstProduct lastProduct
      rootTargetStart rootSourceStart targetStart sourceStart depth later edge member firstInEdge lastInEdge
    have firstRead : (Name.Sampling.approximation firstProgram.root.value.name).centerBound = rootCeiling :=
      firstProgram.sampling_centerBound
    have lastRead : (Name.Sampling.approximation lastNormalized.val.name).centerBound = normalizedCeiling :=
      lastProgram.normalized_sampling_centerBound denominator apart lastNormalized
    have firstRootOrder : (Name.Sampling.approximation firstProgram.root.value.name).centerBound ≤ rootCeiling := by
      rewrite [firstRead]
      exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl _
    have lastNormalizedOrder :
        (Name.Sampling.approximation lastNormalized.val.name).centerBound ≤ normalizedCeiling := by
      rewrite [lastRead]
      exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl _
    exact anchoredComparisonAtEdge sourceUnit targetUnit degree degreeTwo small index bridge
      firstProgram lastProgram firstScale lastScale denominator apart firstNormalized lastNormalized anchor
      firstProduct lastProduct rootTargetStart rootSourceStart targetStart sourceStart
      requested rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower
      requestedPositive rootNonnegative denominatorNonnegative anchorNonnegative normalizedNonnegative lowerPositive
      (rfl) (rfl) (rfl) firstRootOrder lastNormalizedOrder paid.1 paid.2 later edge member firstInEdge lastInEdge
  exact ⟨paid.1, paid.2, use⟩

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
