module

public import Purelib.RootIsolation.Residual.Global.Assignment
public import Purelib.RootIsolation.FTA.Squarefree.Preparation
public import Purelib.RootIsolation.Refinement.Basic
public import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.RootIsolation.Residual.Global.Bounds
import Purelib.RootIsolation.Track.Residual
import Purelib.Polynomial.Clearance.Box.Interior
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Identifying a transported root in an original target isolation

A small residual at an actual transported refinement supplies a displayed
anchor in the target coefficient square. Localization uses the existing
target partition and retains one winding box inside both original owners.
-/

namespace Purelib.RootIsolation.Exact.Ownership

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.AccuracyRadius
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Box.Residual.Radius
open Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Residual.Global.Assignment (AssignedResult assignInsideWithElimination insideResidualTarget
  insideResidualTarget_pos)
open Residual.Global.Bounds (outsideResidualThreshold outsideResidualThreshold_pos outsideResidualThreshold_le)

variable {p : CoefficientPolynomial} {input : FTA.Squarefree.Input p} {localBox : Box}

set_option genInjectivity false in
/-- The actual endpoint selection and shared winding witness for two original owners. -/
public structure Endpoint (target : FTA.Squarefree.Preparation input)
    (transported : Track.Basic.WindingOneTrack p localBox) where
  /-- The paid radius for the original transported refinement. -/
  request : Rational
  /-- The same positive radius used by the transported refiner. -/
  requestPositive : 0 < request
  /-- The actual transported state at its supplied refinement request. -/
  original : Refinement transported.initial.raw request
  /-- The saved state is the request's literal transported refinement. -/
  original_eq : original.state = transported.refine transported.initial request requestPositive
  /-- The separately paid localization radius for the original target assignment. -/
  localizationRadius : Rational
  /-- The same target preparation's assignment of the actual transported refinement anchor. -/
  localized : AssignedResult input original.state.box.anchor localizationRadius target.boxes.isolation
  /-- The actual assignment-radius refinement of the target selection lies in the transported owner. -/
  sourceStrict : localized.owner.refined.box.StrictInterior transported.initial.box

constructive_injectivity Endpoint

/-- The actual retained target-side refinement also lies inside its selected original target track. -/
public theorem Endpoint.targetStrict {target : FTA.Squarefree.Preparation input}
    {transported : Track.Basic.WindingOneTrack p localBox} (endpoint : Endpoint target transported) :
    endpoint.localized.owner.refined.box.StrictInterior
      (target.boxes.isolation.tracks.get endpoint.localized.owner.owner).initial.box :=
  endpoint.localized.owner.refined_strict

/-- The original target degree index of the retained selected track. -/
public def Endpoint.targetIndex {target : FTA.Squarefree.Preparation input}
    {transported : Track.Basic.WindingOneTrack p localBox} (endpoint : Endpoint target transported) : Fin p.natDegree :=
  Fin.cast target.boxes.isolation.tracks_length endpoint.localized.owner.owner

/-- Reading the degree index recovers the original selected index in the target track list. -/
public theorem Endpoint.trackIndex_eq {target : FTA.Squarefree.Preparation input}
    {transported : Track.Basic.WindingOneTrack p localBox} (endpoint : Endpoint target transported) :
    target.boxes.isolation.trackIndex endpoint.targetIndex = endpoint.localized.owner.owner :=
  Fin.ext rfl

/-- A centered localization square within the residual strip fits strictly inside the retained source box. -/
private theorem nearStrict {source localized : Box}
    (clearance : Clearance.Box.Boundary.Basic.BoundaryClearance p source) {sample : Canonical}
    (inside : source.Contains sample) (residual : normSq (p.eval sample) < clearance.bound / 4)
    (near : ∀ point, localized.Contains point →
      normSq (point - sample) ≤ clearance.residualInteriorRadius ^ 2) :
    localized.StrictInterior source := by
  let radius := clearance.residualInteriorRadius
  let nonnegative := clearance.residualInteriorRadius_pos.le
  let centered := Box.Square.Centered.Affine.centeredSquare sample radius nonnegative
  have strip := clearance.residualInteriorMargins inside residual
  have left := Arithmetic.sub_lt_sub_right_direct strip.1 radius
  have bottom := Arithmetic.sub_lt_sub_right_direct strip.2.2.1 radius
  have leftIdentity : source.xLower + radius - radius = source.xLower := by ring1
  have bottomIdentity : source.yLower + radius - radius = source.yLower := by ring1
  rw [leftIdentity] at left
  rw [bottomIdentity] at bottom
  have centeredStrict : centered.StrictInterior source := ⟨left, strip.2.1, bottom, strip.2.2.2⟩
  have fit (point : Canonical) (contained : localized.Contains point) : centered.Contains point :=
    Box.Square.Centered.centeredBox_contains_of_normSq_sub_le nonnegative (near point contained)
  have lower := fit ⟨localized.xLower, localized.yLower⟩ ⟨le_rfl, localized.x_valid, le_rfl, localized.y_valid⟩
  have upper := fit ⟨localized.xUpper, localized.yUpper⟩ ⟨localized.x_valid, le_rfl, localized.y_valid, le_rfl⟩
  exact Box.Refinement.StrictInterior.of_refines centeredStrict ⟨lower.1, upper.2.1, lower.2.2.1, upper.2.2.2⟩

/-- Select the original target owner from a transported root's actual refinement.

The transported region may extend outside the target coefficient square. Its
paid residual forces the actual refinement anchor into that square. The same
residual pays the transported boundary strip and the original target
localization request, placing the actual shared witness in both owners.
-/
public def Endpoint.ofTrack (target : FTA.Squarefree.Preparation input)
    (transported : Track.Basic.WindingOneTrack p localBox) : Endpoint target transported := by
  let source := transported.initial
  let clearance := source.clearance
  let strip := clearance.residualInteriorRadius
  have stripPositive := clearance.residualInteriorRadius_pos
  have stripSquare := Arithmetic.pow_pos_direct stripPositive 2
  let epsilon := accuracyRadius (strip ^ 2 / 18)
  have capPositive := Field.div_pos_direct stripSquare (by decide +kernel : (0 : Rational) < 18)
  have epsilonPositive := accuracyRadius_pos capPositive
  have nearby : 18 * epsilon ^ 2 < strip ^ 2 := by
    rw [Fraction.Field.mul_comm]
    exact (Field.lt_div_iff_pos (by decide +kernel : (0 : Rational) < 18)).mp (accuracyRadius_sq_lt capPositive)
  let floor := min (outsideResidualThreshold p)
    (min (insideResidualTarget input epsilon) (clearance.bound / 4))
  have floorPositive : 0 < floor := Fraction.Order.Basic.lt_min (outsideResidualThreshold_pos input.degreePositive)
    (Fraction.Order.Basic.lt_min (insideResidualTarget_pos input epsilonPositive)
      (Field.div_pos_direct clearance.positive (by decide +kernel)))
  let threshold := floor / 2
  have thresholdPositive := Field.div_pos_direct floorPositive (by decide +kernel : (0 : Rational) < 2)
  have thresholdSmall : threshold < floor := by
    apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    have doubled := Arithmetic.add_lt_add_right_direct floorPositive floor
    rw [Fraction.Field.zero_add] at doubled
    exact doubled.trans_eq (by ring1)
  let paid := residualRefinementRadius p localBox threshold
  let paidPositive := residualRefinementRadius_pos p localBox thresholdPositive
  let original : Refinement transported.initial.raw paid :=
    ⟨transported.refine source paid paidPositive, transported.strict source paid paidPositive,
      transported.accurate source paid paidPositive⟩
  let anchor := original.state.box.anchor
  have residualBound : normSq (p.eval anchor) ≤ threshold :=
    Track.Residual.refined_anchor_residual_le input.degreePositive transported source thresholdPositive
  have residualFloor := residualBound.trans_lt thresholdSmall
  have anchorSource : source.box.Contains anchor :=
    (Box.Refinement.StrictInterior.refines original.strict).contains original.state.box.contains_anchor
  have inside : (largeSquareBox p).Contains anchor := by
    by_cases contains : (largeSquareBox p).Contains anchor
    · exact contains
    · exact (not_lt_of_ge (outsideResidualThreshold_le input.degreeAtLeastTwo anchor contains)
        (residualFloor.trans_le (Fraction.Order.Basic.min_le_left _ _))).elim
  have originalTarget : normSq (p.eval anchor) < insideResidualTarget input epsilon :=
    residualFloor.trans_le ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))
  have originalStrip : normSq (p.eval anchor) < clearance.bound / 4 :=
    residualFloor.trans_le ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _))
  let localized := assignInsideWithElimination input target.elimination target.boxes target.support anchor inside
    epsilonPositive originalTarget
  have localizedSource : localized.state.box.StrictInterior source.box := by
    apply nearStrict clearance anchorSource originalStrip
    intro point pointInside
    have radiusLe := Arithmetic.pow_le_pow_direct localized.radiusPositive.le localized.radiusLeRequested 2
    have distanceLe := Arithmetic.mul_le_mul_of_nonneg_left_direct radiusLe
      (by decide +kernel : (0 : Rational) ≤ 18)
    exact ((localized.bandNearSample point pointInside).trans distanceLe).trans nearby.le
  have shared : localized.owner.refined.box.StrictInterior source.box := by
    apply Box.Refinement.StrictInterior.of_refines localizedSource
    have originalRefined := localized.owner.refined_strict_source
    rw [localized.trackInitial] at originalRefined
    exact Box.Refinement.StrictInterior.refines originalRefined
  exact ⟨paid, paidPositive, original, rfl, epsilon, localized, shared⟩

end Purelib.RootIsolation.Exact.Ownership
