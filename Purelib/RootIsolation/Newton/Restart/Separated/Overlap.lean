module

public import Purelib.RootIsolation.Newton.Restart.Separated.State
public import Purelib.RootIsolation.Track.Basic
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual.Radius
import Purelib.Geometry.Rational.Box.Square.Anchored
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Common winding refinement for a separated Newton restart

The replacement has the prescribed radius. A sufficiently small refinement
of the original winding box supplies the Newton anchor and is retained
strictly inside both the original ambient and the centered replacement.
-/

namespace Purelib.RootIsolation.Newton.Restart.Separated

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Box
open Dense.Gaussian.Bounds.Box.Residual.Radius
open Dense.Gaussian.Newton.Box
open Basic (SeparatedRestartInput)

variable {p : CoefficientPolynomial} {original ambient : Box}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p ambient}

set_option genInjectivity false in
/-- A restart together with the original winding refinement witnessing the same root. -/
public structure Overlap (track : Track.Basic.WindingOneTrack p original)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p ambient) (radius : Rational) where
  /-- The actual selected winding box of the original track. -/
  refined : State.WindingOne.Basic.WindingOneState p original
  /-- The actual refined box is strictly inside the original track owner. -/
  originalStrict : refined.box.StrictInterior track.initial.box
  /-- The separated Newton restart at the retained anchor. -/
  input : SeparatedRestartInput separation
  /-- The actual restart uses the same prescribed radius. -/
  radius_eq : input.radius = radius
  /-- The source of the Newton restart uses the refined box's actual anchor. -/
  anchor_eq : input.source.anchor = refined.box.anchor
  /-- The same winding box fits strictly in the new centered box. -/
  centeredStrict : refined.box.StrictInterior input.centeredBox

constructive_injectivity Overlap

/-- The Newton displacement is controlled by the actual residual divided by the certified derivative margin. -/
private theorem displacement_le_quotient (input : SeparatedRestartInput separation) :
    Norm.Basic.normSq (Anchor.anchorNewtonCenter p input.source - input.source.anchor) ≤
      Norm.Basic.normSq (p.eval input.source.anchor) / separation.margin := by
  have inverseBound := Field.inv_le_inv_of_pos_direct separation.margin_pos input.newton.derivativeLower
  rw [Anchor.normSq_anchorNewtonCenter_sub_anchor input.newton.derivativeNonzero]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct inverseBound (Norm.Basic.normSq_nonneg _)

/-- A box and a new center within the quarter-radius bounds give a strict common refinement. -/
private theorem strict_with_quarter_budgets (box : Box) (center : Canonical) {radius : Rational}
    (positive : 0 < radius) (diagonal : box.diagonalSq ≤ (radius / 4) ^ 2)
    (movement : Norm.Basic.normSq (center - box.anchor) ≤ (radius / 4) ^ 2) :
    box.StrictInterior (Box.Square.Centered.Affine.centeredSquare center radius positive.le) := by
  let innerRadius := 2 * (radius / 4)
  have innerPositive : 0 < innerRadius := Arithmetic.mul_pos_direct (by decide +kernel)
    (Field.div_pos_direct positive (by decide +kernel))
  have innerLt : innerRadius < radius := by
    have ratio : innerRadius = (2 * radius) / 4 := by
      unfold innerRadius
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [ratio]
    apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
    exact (Arithmetic.mul_lt_mul_of_pos_right_direct (by decide +kernel : (2 : Rational) < 4) positive).trans_eq
      (by ring1)

  have quarterNonnegative := (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 4)).le
  exact Box.Refinement.StrictInterior.of_refines
    (Box.Square.Centered.centeredSquare_strictInterior_of_lt center innerPositive.le positive.le innerLt)
    (Box.CenteredSquare.box_refines_centeredSquare_of_anchor_near quarterNonnegative
      innerPositive.le diagonal movement le_rfl)

/-- Prepare a prescribed-radius restart from an actual original winding track.

A finite residual request pays the original refinement, including enough
room to carry that same winding box into the replacement. The residual
ceiling supplies all four displayed anchor margins. The supplied Taylor
budget uses the same positive radius and derivative margin.
-/
public def Overlap.ofTrack (track : Track.Basic.WindingOneTrack p original)
    (degreePositive : 0 < p.natDegree) (radius : Rational) (positive : 0 < radius)
    (clearance : Rational) (clearancePositive : 0 < clearance)
    (padded : ∀ anchor : Canonical, Norm.Basic.normSq (p.eval anchor) < clearance →
      ambient.xLower + 2 * radius < anchor.re ∧ anchor.re + 2 * radius < ambient.xUpper ∧
        ambient.yLower + 2 * radius < anchor.im ∧ anchor.im + 2 * radius < ambient.yUpper)
    (taylorPaid : 2 * (36 * Taylor.denseTaylorRemainderBound p ambient * radius ^ 2) ≤ separation.margin) :
    Overlap track separation radius := by
  let quarter := radius / 4
  have quarterPositive : 0 < quarter := Field.div_pos_direct positive (by decide +kernel)
  let newtonLimit := min separation.threshold (min (2 * radius ^ 2) (separation.margin * quarter ^ 2))
  have newtonLimitPositive : 0 < newtonLimit :=
    Fraction.Order.Basic.lt_min separation.threshold_pos
      (Fraction.Order.Basic.lt_min
        (Arithmetic.mul_pos_direct (by decide +kernel) (Arithmetic.pow_pos_direct positive 2))
        (Arithmetic.mul_pos_direct separation.margin_pos (Arithmetic.pow_pos_direct quarterPositive 2)))
  let residualLimit := min (clearance / 2) newtonLimit
  have limitPositive : 0 < residualLimit := Fraction.Order.Basic.lt_min
    (Field.div_pos_direct clearancePositive (by decide +kernel)) newtonLimitPositive
  let epsilon := min quarter (residualRefinementRadius p original residualLimit)
  have epsilonPositive : 0 < epsilon := Fraction.Order.Basic.lt_min quarterPositive
    (residualRefinementRadius_pos p original limitPositive)
  let refined := track.refine track.initial epsilon epsilonPositive
  have accurate : refined.box.diagonalSq ≤ epsilon ^ 2 := track.accurate _ _ _
  have residual := Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero p degreePositive
    refined.refinesAmbient refined.proper (by rw [refined.rawWindingFour]; decide +kernel)
  have lipPositive := denseLipschitzBound_pos p original
  have epsilonFits : epsilon ≤ residualRefinementRadius p original residualLimit :=
    Fraction.Order.Basic.min_le_right _ _
  have controlled : Norm.Basic.normSq (p.eval refined.box.anchor) ≤ residualLimit :=
    (residual.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (accurate.trans (Arithmetic.pow_le_pow_direct epsilonPositive.le epsilonFits 2)) lipPositive.le)).trans
      (lipschitz_mul_residualRadius_sq_le p original limitPositive)
  have halfLt : clearance / 2 < clearance := by
    apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    have doubled := Arithmetic.add_lt_add_right_direct clearancePositive clearance
    rw [Fraction.Field.zero_add] at doubled
    exact doubled.trans_eq (by ring1)
  have margins := padded refined.box.anchor
    ((controlled.trans (Fraction.Order.Basic.min_le_left _ _)).trans_lt halfLt)
  have newtonControlled : Norm.Basic.normSq (p.eval refined.box.anchor) ≤ newtonLimit :=
    controlled.trans (Fraction.Order.Basic.min_le_right _ _)
  have anchorResidual : Norm.Basic.normSq (p.eval refined.box.anchor) ≤ 2 * radius ^ 2 :=
    newtonControlled.trans ((Fraction.Order.Basic.min_le_right _ _).trans
      (Fraction.Order.Basic.min_le_left _ _))
  have boundedResidual : Norm.Basic.normSq (p.eval refined.box.anchor) / separation.margin ≤ quarter ^ 2 :=
    (Field.div_le_iff_pos separation.margin_pos).mpr
      ((newtonControlled.trans ((Fraction.Order.Basic.min_le_right _ _).trans
        (Fraction.Order.Basic.min_le_right _ _))).trans_eq (by ring1))
  have quarterLe : quarter ≤ radius := by
    apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (by decide +kernel : (1 : Rational) ≤ 4) positive.le
    exact (show radius = radius * 1 by ring1).le.trans scaled
  have squareOrdered := Arithmetic.pow_le_pow_direct quarterPositive.le quarterLe 2
  let input := SeparatedRestartInput.ofAnchored (separation := separation)
    refined.box.anchor radius positive
    margins.1 margins.2.1 margins.2.2.1 margins.2.2.2
    (anchorResidual.trans (by
      have scale : 1 ≤ denseLipschitzBound p ambient := Fraction.Order.Basic.le_max_left _ _
      exact (show 2 * radius ^ 2 = 1 * (2 * radius ^ 2) by ring1).le.trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct scale
          (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)))))
    (newtonControlled.trans (Fraction.Order.Basic.min_le_left _ _))
    (boundedResidual.trans squareOrdered) taylorPaid
  have same : input.source.anchor = refined.box.anchor :=
    Box.Square.Anchored.anchoredSquare_anchor refined.box.anchor radius positive.le
  have displacement :
      Norm.Basic.normSq (Anchor.anchorNewtonCenter p input.source - refined.box.anchor) ≤ quarter ^ 2 := by
    have estimated := displacement_le_quotient input
    rw [same] at estimated
    exact estimated.trans boundedResidual
  have strict := track.strict track.initial epsilon epsilonPositive
  have smallDiagonal := accurate.trans (Arithmetic.pow_le_pow_direct epsilonPositive.le
    (Fraction.Order.Basic.min_le_left quarter _) 2)
  refine ⟨refined, strict, input, rfl, same, ?_⟩
  change refined.box.StrictInterior
    (Box.Square.Centered.Affine.centeredSquare (Anchor.anchorNewtonCenter p input.source) radius positive.le)
  exact strict_with_quarter_budgets refined.box _ positive smallDiagonal displacement

end Purelib.RootIsolation.Newton.Restart.Separated
