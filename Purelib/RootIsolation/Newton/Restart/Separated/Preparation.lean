module

public import Purelib.RootIsolation.Newton.Restart.Separated.Track
public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual.Radius
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian

/-!
# Predictable Newton squares from original winding tracks

A finite refinement of the original track pays residual and displacement
requests on a fixed root ambient. Its same original anchor drives the
existing separated restart. The retained winding box lies strictly inside
both the original owner and the predictable Newton square, preserving a
common occurrence for later whole-program comparison.
-/

public section

namespace Purelib.RootIsolation.Newton.Restart.Separated.Basic.SeparatedRestartInput

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient originalAmbient : Box}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}

/-- An original refined winding state and a Newton restart driven by its same retained anchor.

The original track and requested radius remain parameters. The dependent
view retains the anchor identity, exact radius and strict containment of
the winding box in both the original owner and the new Newton square.
-/
@[expose] def Preparation (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient)
    (original : Track.Basic.WindingOneTrack polynomial originalAmbient) (radius : Fraction.Rational) : Type :=
  (source : State.WindingOne.Basic.WindingOneState polynomial originalAmbient) ×
    {input : SeparatedRestartInput separation // input.source.anchor = source.box.anchor ∧ input.radius = radius ∧
      source.box.StrictInterior original.initial.box ∧ source.box.StrictInterior input.centeredBox}

namespace Preparation

variable {original : Track.Basic.WindingOneTrack polynomial originalAmbient} {radius : Fraction.Rational}

/-- Read the exact original winding refinement retained as the common root occurrence. -/
@[expose] def source (prepared : Preparation separation original radius) :
    State.WindingOne.Basic.WindingOneState polynomial originalAmbient := prepared.1

/-- Read the retained separated restart driven by the original refinement's anchor. -/
@[expose] def input (prepared : Preparation separation original radius) : SeparatedRestartInput separation :=
  prepared.2.val

/-- The restart evaluates the polynomial at the same original winding refinement's anchor. -/
theorem anchor_eq (prepared : Preparation separation original radius) :
    prepared.input.source.anchor = prepared.source.box.anchor := prepared.2.property.1

/-- The restart retains exactly the supplied common positive radius. -/
theorem radius_eq (prepared : Preparation separation original radius) : prepared.input.radius = radius :=
  prepared.2.property.2.1

/-- The retained common winding refinement lies strictly inside its original owner. -/
theorem source_strict_original (prepared : Preparation separation original radius) :
    prepared.source.box.StrictInterior original.initial.box := prepared.2.property.2.2.1

/-- The same retained winding refinement lies strictly inside its predictable Newton square. -/
theorem source_strict_prepared (prepared : Preparation separation original radius) :
    prepared.source.box.StrictInterior prepared.input.centeredBox := prepared.2.property.2.2.2

/-- Refine an original winding track once and prepare a predictable Newton square from its same anchor.

The supplied radius pays the fixed ambient's Taylor bound and side margins.
A computed residual request and finite track refinement pay all remaining
threshold, displacement and containment conditions. No new root isolation
or independently selected occurrence is used.
-/
def ofTrack (degreePositive : 0 < polynomial.natDegree)
    (original : Track.Basic.WindingOneTrack polynomial originalAmbient)
    (inner : Box) (supported : original.initial.box.Refines inner)
    (lipschitz : Fraction.Rational)
    (lipschitz_eq : lipschitz = Bounds.Box.denseLipschitzBound polynomial ambient)
    (radius : Fraction.Rational) (positive : 0 < radius)
    (leftMargin : ambient.xLower + 2 * radius < inner.xLower)
    (rightMargin : inner.xUpper + 2 * radius < ambient.xUpper)
    (bottomMargin : ambient.yLower + 2 * radius < inner.yLower)
    (topMargin : inner.yUpper + 2 * radius < ambient.yUpper)
    (taylorSmall : 2 * (36 * Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient *
      radius ^ 2) ≤ separation.margin) : Preparation separation original radius := by
  have lipschitzPositive : 0 < lipschitz := by
    rewrite [lipschitz_eq]
    exact Bounds.Box.denseLipschitzBound_pos polynomial ambient
  let quarter := radius / 4
  have quarterPositive : 0 < quarter := Fraction.Order.Field.div_pos_direct positive (by decide)
  have quarterLe : quarter ≤ radius := by
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (show (1 / 4 : Fraction.Rational) ≤ 1 by decide) positive.le
    change radius / 4 ≤ radius
    rewrite [Fraction.Field.div_eq_mul_inv_direct, show (4 : Fraction.Rational)⁻¹ = 1 / 4 by decide]
    exact scaled.trans_eq (Fraction.Field.mul_one_direct _)
  have quarterSquareLe := Order.Arithmetic.pow_le_pow_direct quarterPositive.le quarterLe 2
  let request := min (min separation.threshold (separation.margin * quarter ^ 2)) (lipschitz * quarter ^ 2)
  have requestPositive : 0 < request := Fraction.Order.Basic.lt_min
    (Fraction.Order.Basic.lt_min separation.threshold_pos
      (Order.Arithmetic.mul_pos_direct separation.margin_pos
        (Order.Arithmetic.pow_pos_direct quarterPositive 2)))
    (Order.Arithmetic.mul_pos_direct lipschitzPositive
      (Order.Arithmetic.pow_pos_direct quarterPositive 2))
  let residualRadius := min 1 (request / lipschitz)
  have residualRadius_eq : residualRadius =
      Bounds.Box.Residual.Radius.residualRefinementRadius polynomial ambient request := by
    dsimp only [residualRadius, Bounds.Box.Residual.Radius.residualRefinementRadius]
    rewrite [lipschitz_eq]
    rfl
  have residualRadiusPositive : 0 < residualRadius := residualRadius_eq ▸
    Bounds.Box.Residual.Radius.residualRefinementRadius_pos polynomial ambient requestPositive
  let refinementRadius := min residualRadius quarter
  have refinementPositive : 0 < refinementRadius :=
    Fraction.Order.Basic.lt_min residualRadiusPositive quarterPositive
  let source := original.refine original.initial refinementRadius refinementPositive
  have sourceInner : source.box.Refines inner := (original.nested _ _ _).trans supported
  have twiceNonnegative : 0 ≤ 2 * radius :=
    (Order.Arithmetic.mul_pos_direct (by decide) positive).le
  have innerRefines : inner.Refines ambient := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (calc
        ambient.xLower = ambient.xLower + 0 := by ring1
        _ ≤ ambient.xLower + 2 * radius := Order.Arithmetic.add_le_add_direct
          (Fraction.Order.Basic.le_refl _) twiceNonnegative
        _ < inner.xLower := leftMargin).le
    · exact (calc
        inner.xUpper = inner.xUpper + 0 := by ring1
        _ ≤ inner.xUpper + 2 * radius := Order.Arithmetic.add_le_add_direct
          (Fraction.Order.Basic.le_refl _) twiceNonnegative
        _ < ambient.xUpper := rightMargin).le
    · exact (calc
        ambient.yLower = ambient.yLower + 0 := by ring1
        _ ≤ ambient.yLower + 2 * radius := Order.Arithmetic.add_le_add_direct
          (Fraction.Order.Basic.le_refl _) twiceNonnegative
        _ < inner.yLower := bottomMargin).le
    · exact (calc
        inner.yUpper = inner.yUpper + 0 := by ring1
        _ ≤ inner.yUpper + 2 * radius := Order.Arithmetic.add_le_add_direct
          (Fraction.Order.Basic.le_refl _) twiceNonnegative
        _ < ambient.yUpper := topMargin).le
  have sourceRefines : source.box.Refines ambient := sourceInner.trans innerRefines
  have sourceSmall : source.box.diagonalSq ≤ quarter ^ 2 := (original.accurate _ _ _).trans
    (Order.Arithmetic.pow_le_pow_direct refinementPositive.le (Fraction.Order.Basic.min_le_right _ _) 2)
  have residualBound : Bounds.Box.Residual.anchorResidualBound polynomial ambient source.box ≤
      request := by
    have radiusPaid : lipschitz * residualRadius ^ 2 ≤ request := by
      rewrite [lipschitz_eq, residualRadius_eq]
      exact Bounds.Box.Residual.Radius.lipschitz_mul_residualRadius_sq_le
        polynomial ambient requestPositive
    change Bounds.Box.denseLipschitzBound polynomial ambient * source.box.diagonalSq ≤ request
    rewrite [← lipschitz_eq]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      ((original.accurate _ _ _).trans (Order.Arithmetic.pow_le_pow_direct refinementPositive.le
        (Fraction.Order.Basic.min_le_left _ _) 2)) lipschitzPositive.le).trans radiusPaid
  have residual := Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero polynomial degreePositive
    sourceRefines source.proper source.raw.rawWinding_ne
  have paid : Gaussian.Norm.Basic.normSq (polynomial.eval source.box.anchor) ≤ request := residual.trans residualBound
  have threshold : Gaussian.Norm.Basic.normSq (polynomial.eval source.box.anchor) ≤ separation.threshold :=
    paid.trans ((Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.min_le_left _ _))
  have displacement : Gaussian.Norm.Basic.normSq (polynomial.eval source.box.anchor) / separation.margin ≤
      quarter ^ 2 := (Fraction.Order.Field.div_le_iff_pos separation.margin_pos).mpr (by
    exact (paid.trans ((Fraction.Order.Basic.min_le_left _ _).trans
      (Fraction.Order.Basic.min_le_right _ _))).trans_eq (Fraction.Field.mul_comm _ _))
  have radiusSquarePositive := Order.Arithmetic.pow_pos_direct positive 2
  have anchorResidual : Gaussian.Norm.Basic.normSq (polynomial.eval source.box.anchor) ≤
      lipschitz * (2 * radius ^ 2) :=
    (paid.trans (Fraction.Order.Basic.min_le_right _ _)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (quarterSquareLe.trans (by
          have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
            (show (1 : Fraction.Rational) ≤ 2 by decide) radiusSquarePositive.le
          rewrite [Fraction.Field.one_mul] at scaled
          exact scaled)) lipschitzPositive.le)
  have anchorInner := sourceInner.contains source.box.contains_anchor
  let input := ofAnchored (separation := separation) source.box.anchor radius positive
    (leftMargin.trans_le anchorInner.1)
    ((Order.Arithmetic.add_le_add_right_direct anchorInner.2.1 _).trans_lt rightMargin)
    (bottomMargin.trans_le anchorInner.2.2.1)
    ((Order.Arithmetic.add_le_add_right_direct anchorInner.2.2.2 _).trans_lt topMargin)
    (by rewrite [← lipschitz_eq]; exact anchorResidual) threshold (displacement.trans quarterSquareLe) taylorSmall
  have anchorSame : input.source.anchor = source.box.anchor :=
    Box.Square.Anchored.anchoredSquare_anchor source.box.anchor radius positive.le
  have centerNear : Gaussian.Norm.Basic.normSq
      (Dense.Gaussian.Newton.Box.Anchor.anchorNewtonCenter polynomial input.source - source.box.anchor) ≤
      quarter ^ 2 := by
    rw [← anchorSame]
    exact input.displacement_le _ (by rw [anchorSame]; exact displacement)
  have halfPositive : 0 < radius / 2 := Fraction.Order.Field.div_pos_direct positive (by decide)
  have twiceQuarter : 2 * quarter ≤ radius / 2 := by
    have equal : 2 * quarter = radius / 2 := by
      dsimp only [quarter]
      change 2 * (radius * (4 : Fraction.Rational)⁻¹) = radius * (2 : Fraction.Rational)⁻¹
      rw [show (4 : Fraction.Rational)⁻¹ = 1 / 4 by decide,
        show (2 : Fraction.Rational)⁻¹ = 1 / 4 + 1 / 4 by decide]
      ring1
    exact equal ▸ Fraction.Order.Basic.le_refl _
  have sourceHalf := Box.CenteredSquare.box_refines_centeredSquare_of_anchor_near quarterPositive.le
    halfPositive.le sourceSmall centerNear twiceQuarter
  have halfStrict : radius / 2 < radius := by
    have scaled := Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive
      (show (1 / 2 : Fraction.Rational) < 1 by decide)
    simpa only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
      Fraction.Field.mul_one_direct] using scaled
  have strictPrepared : source.box.StrictInterior input.centeredBox :=
    Box.Refinement.StrictInterior.of_refines (Box.Square.Centered.centeredSquare_strictInterior_of_lt
      (Dense.Gaussian.Newton.Box.Anchor.anchorNewtonCenter polynomial input.source)
      halfPositive.le positive.le halfStrict) sourceHalf
  exact ⟨source, input, anchorSame, rfl, original.strict _ _ _, strictPrepared⟩

/-- The original refinement program starting at its same retained common winding state. -/
@[expose] def commonTrack (prepared : Preparation separation original radius) :
    Track.Basic.WindingOneTrack polynomial originalAmbient := original.startingAt prepared.source

/-- Construct the predictable Newton root track using the supplied same cached clearance and elimination.

The returned track begins on the prepared square. Its winding certificate
and all four line clearances retain that exact square and supplied bound.
-/
@[expose] def track (prepared : Preparation separation original radius) (input : FTA.Squarefree.Input polynomial)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearance : Clearance.Box.Boundary.Basic.BoundaryClearance polynomial prepared.input.centeredBox) :
    Track.Basic.WindingOneTrack polynomial prepared.input.centeredBox :=
  Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree elimination
    (prepared.input.centeredStateWithClearance input.degreeAtLeastTwo clearance)

/-- The prepared track begins on the exact predictable Newton square. -/
theorem track_initial_box (prepared : Preparation separation original radius) (input : FTA.Squarefree.Input polynomial)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearance : Clearance.Box.Boundary.Basic.BoundaryClearance polynomial prepared.input.centeredBox) :
    (prepared.track input elimination clearance).initial.box = prepared.input.centeredBox := rfl

/-- The prepared track retains exactly the supplied cached initial boundary margin. -/
theorem track_initial_clearance (prepared : Preparation separation original radius)
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearance : Clearance.Box.Boundary.Basic.BoundaryClearance polynomial prepared.input.centeredBox) :
    (prepared.track input elimination clearance).initial.clearance.bound = clearance.bound := rfl

/-- Compare retained original and prepared root approximations through one shared common approximation.

The two endpoint values retain their exact winding-track identities, and
both strict comparisons consume the same supplied common-track value.
The original comparison order and independent requests are preserved;
no root approximation, track refinement or classification is constructed.
-/
def equivalent_of_values (prepared : Preparation separation original radius)
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    (target : Track.Basic.WindingOneTrack polynomial prepared.input.centeredBox)
    (target_box : target.initial.box = prepared.input.centeredBox)
    (originalRetained : {value : CoherentRoot.Approximation // value = CoherentRoot.approximation original})
    (targetRetained : {value : CoherentRoot.Approximation // value = CoherentRoot.approximation target})
    (commonRetained : {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation prepared.commonTrack}) :
    NamedEquivalent originalRetained.val.toNamed targetRetained.val.toNamed :=
  let old := Track.Comparison.namedEquivalent_of_initial_strict_of_values input elimination clearances original
    prepared.commonTrack prepared.source_strict_original originalRetained commonRetained
  have strict : prepared.source.box.StrictInterior target.initial.box := by
    rewrite [target_box]
    exact prepared.source_strict_prepared
  let fresh := Track.Comparison.namedEquivalent_of_initial_strict_of_values input elimination clearances
    target prepared.commonTrack strict targetRetained commonRetained
  old.trans fresh.symm

/-- The original and prepared complete root programs agree through their same retained winding refinement.

One original elimination and line-clearance provider compare both actual
programs with the common track. Strict containment identifies the same root
occurrence without reclassification or a new independent isolation.
-/
def equivalent (prepared : Preparation separation original radius) (input : FTA.Squarefree.Input polynomial)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    (target : Track.Basic.WindingOneTrack polynomial prepared.input.centeredBox)
    (target_box : target.initial.box = prepared.input.centeredBox) :
    NamedEquivalent (CoherentRoot.named original).name
      (CoherentRoot.named target).name :=
  let old := Track.Comparison.namedEquivalent_of_initial_strict input elimination clearances original
    prepared.commonTrack prepared.source_strict_original
  have strict : prepared.source.box.StrictInterior target.initial.box := by
    rewrite [target_box]
    exact prepared.source_strict_prepared
  let fresh := Track.Comparison.namedEquivalent_of_initial_strict input elimination clearances
    target prepared.commonTrack strict
  old.trans fresh.symm

end Preparation

end Purelib.RootIsolation.Newton.Restart.Separated.Basic.SeparatedRestartInput
