module

public import Purelib.RootIsolation.Newton.Restart.Separated.Overlap
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Uniqueness
import Purelib.RootIsolation.Track.Separation.Separated
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Pairwise separation of same-radius restarts

Two original local tracks retain their separated winding refinements. If
their centered replacements met, a square about the displayed common point
would contain both refinements, contradicting the common derivative budget.
-/

namespace Purelib.RootIsolation.Newton.Restart.Separated

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Refinement
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Dense.Gaussian.Derivative.Separation.Uniqueness (separatedUniquenessDiagonalThreshold)
open Dense.Gaussian.Newton.Box
open RootIsolation.Track.Separation.Separated (separated_tracks_not_supported_in_small_common_box_of_refines)

variable {p : CoefficientPolynomial} {ambient leftOriginal rightOriginal : Box}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p ambient}

/-- The retained restart reads the supplied radius on its exact centered square. -/
private theorem centeredBox_shape (input : Basic.SeparatedRestartInput separation) {radius : Rational}
    (same : input.radius = radius) (positive : 0 < radius) :
    input.centeredBox = centeredSquare (Anchor.anchorNewtonCenter p input.source) radius positive.le := by
  cases same
  rfl

/-- The quarter-margin Taylor payment makes every double-radius common square smaller than the uniqueness threshold. -/
public theorem uniquenessRadius_paid {radius : Rational} (positive : 0 < radius)
    (quarterTaylor : 2 * (36 * denseTaylorRemainderBound p ambient * radius ^ 2) ≤ separation.margin / 4) :
    32 * radius ^ 2 < separatedUniquenessDiagonalThreshold ambient separation := by
  let coefficient := denseTaylorRemainderBound p ambient
  have coefficientPositive := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos p ambient
  have paid := (Field.le_div_iff_pos (by decide +kernel : (0 : Rational) < 4)).mp quarterTaylor
  have squarePositive := Arithmetic.pow_pos_direct positive 2
  have strictlyLess := Arithmetic.mul_lt_mul_of_pos_right_direct
    (by decide +kernel : (256 : Rational) < 288) (Arithmetic.mul_pos_direct coefficientPositive squarePositive)
  have denominatorPositive := Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 8) coefficientPositive
  apply (Field.lt_div_iff_pos denominatorPositive).mpr
  exact ((show (32 * radius ^ 2) * (8 * coefficient) = 256 * (coefficient * radius ^ 2) by ring1).le.trans_lt
    (strictlyLess.trans_eq (show 288 * (coefficient * radius ^ 2) =
      (2 * (36 * coefficient * radius ^ 2)) * 4 by ring1))).trans_le paid

/-- Separated retained refinements stay separated after recentering at the same radius. -/
private theorem centeredSeparated_of_refinedApart {leftTrack : Track.Basic.WindingOneTrack p leftOriginal}
    {rightTrack : Track.Basic.WindingOneTrack p rightOriginal} {radius : Rational}
    (left : Overlap leftTrack separation radius) (right : Overlap rightTrack separation radius)
    (degreePositive : 0 < p.natDegree) (radiusPositive : 0 < radius)
    (refinedApart : left.refined.box.Separated right.refined.box)
    (radiusSmall : 32 * radius ^ 2 < separatedUniquenessDiagonalThreshold ambient separation) :
    left.input.centeredBox.Separated right.input.centeredBox := by
  by_cases apart : left.input.centeredBox.Separated right.input.centeredBox
  · exact apart
  · have overlap := Box.contains_overlapPoint_of_not_separated apart
    let point := Box.overlapPoint left.input.centeredBox right.input.centeredBox
    let nonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) radiusPositive.le
    let common := centeredSquare point (2 * radius) nonnegative
    have leftShape := centeredBox_shape left.input left.radius_eq radiusPositive
    have rightShape := centeredBox_shape right.input right.radius_eq radiusPositive
    have leftBox : left.input.centeredBox.Refines common := by
      have inside : left.input.centeredBox.Contains point := overlap.1
      rw [leftShape] at inside ⊢
      exact Box.CenteredSquare.centeredSquare_refines_double_at_member radiusPositive.le inside
    have rightBox : right.input.centeredBox.Refines common := by
      have inside : right.input.centeredBox.Contains point := overlap.2
      rw [rightShape] at inside ⊢
      exact Box.CenteredSquare.centeredSquare_refines_double_at_member radiusPositive.le inside
    have diagonal : common.diagonalSq = 32 * radius ^ 2 := by
      unfold common
      rw [Box.Square.Centered.Affine.centeredSquare_diagonalSq]
      ring1
    have leftContained := StrictInterior.refines left.centeredStrict
    have rightContained := StrictInterior.refines right.centeredStrict
    exact (separated_tracks_not_supported_in_small_common_box_of_refines degreePositive separation
      leftTrack rightTrack left.refined right.refined
      (leftContained.trans left.input.centeredBox_refines)
      (rightContained.trans right.input.centeredBox_refines)
      refinedApart
      common (leftContained.trans leftBox) (rightContained.trans rightBox)
      (diagonal.trans_lt radiusSmall)).elim

/-- Separated original local boxes give separated actual centered replacements at the shared radius.

Both exact target tracks retain their own original ambient boxes. The common
analytic ambient is supplied by the two retained restart fit certificates.
The uniqueness budget is paid at the same prescribed radius.
-/
public theorem Overlap.centeredSeparated {leftTrack : Track.Basic.WindingOneTrack p leftOriginal}
    {rightTrack : Track.Basic.WindingOneTrack p rightOriginal} {radius : Rational}
    (left : Overlap leftTrack separation radius) (right : Overlap rightTrack separation radius)
    (degreePositive : 0 < p.natDegree) (radiusPositive : 0 < radius)
    (originalApart : leftOriginal.Separated rightOriginal)
    (radiusSmall : 32 * radius ^ 2 < separatedUniquenessDiagonalThreshold ambient separation) :
    left.input.centeredBox.Separated right.input.centeredBox :=
  centeredSeparated_of_refinedApart left right degreePositive radiusPositive
    (originalApart.of_refines left.refined.refinesAmbient right.refined.refinesAmbient) radiusSmall

/-- Separated initial isolation boxes give separated actual centered replacements.

The two original tracks may share their ambient. The retained strict
refinements of their respective initial boxes carry the original separation
into the common-radius restart proof.
-/
public theorem Overlap.centeredSeparated_of_initialApart {leftTrack : Track.Basic.WindingOneTrack p leftOriginal}
    {rightTrack : Track.Basic.WindingOneTrack p rightOriginal} {radius : Rational}
    (left : Overlap leftTrack separation radius) (right : Overlap rightTrack separation radius)
    (degreePositive : 0 < p.natDegree) (radiusPositive : 0 < radius)
    (initialApart : leftTrack.initial.box.Separated rightTrack.initial.box)
    (radiusSmall : 32 * radius ^ 2 < separatedUniquenessDiagonalThreshold ambient separation) :
    left.input.centeredBox.Separated right.input.centeredBox :=
  centeredSeparated_of_refinedApart left right degreePositive radiusPositive
    (initialApart.of_refines
      (StrictInterior.refines left.originalStrict)
      (StrictInterior.refines right.originalStrict)) radiusSmall

/-- A square of radius at most a displayed scale fits the double-scale square about a nearby point. -/
private theorem centeredSquare_refines_double_of_member {center member : Canonical}
    {radius scale : Rational} (nonnegative : 0 ≤ radius) (scaleNonnegative : 0 ≤ scale)
    (radiusLe : radius ≤ scale)
    (inside : (centeredSquare center scale scaleNonnegative).Contains member) :
    (centeredSquare member radius nonnegative).Refines
      (centeredSquare center (2 * scale) (Arithmetic.mul_nonneg_direct (by decide +kernel) scaleNonnegative)) := by
  change center.re - 2 * scale ≤ member.re - radius ∧ member.re + radius ≤ center.re + 2 * scale ∧
    center.im - 2 * scale ≤ member.im - radius ∧ member.im + radius ≤ center.im + 2 * scale
  have lower (outer inner : Rational) (bound : outer - scale ≤ inner) :
      outer - 2 * scale ≤ inner - radius := by
    calc
      outer - 2 * scale = (outer - scale) - scale := by ring1
      _ ≤ inner - radius := Arithmetic.sub_le_sub_direct bound radiusLe
  have upper (outer inner : Rational) (bound : inner ≤ outer + scale) :
      inner + radius ≤ outer + 2 * scale := by
    calc
      inner + radius ≤ (outer + scale) + scale := Arithmetic.add_le_add_direct bound radiusLe
      _ = outer + 2 * scale := by ring1
  exact ⟨lower _ _ inside.1, upper _ _ inside.2.1, lower _ _ inside.2.2.1, upper _ _ inside.2.2.2⟩

/-- A uniqueness scale supplies a uniform lower squared distance between the actual restarted owner boxes.

The two original track initial boxes are separated. Each retained common
refinement stays in its own restarted box. Two displayed box members
closer than the scale would place both exact refinements inside one
double-scale square, contradicting the original same-fibre uniqueness
budget. The small restart radius enters only through its upper bound.
-/
public theorem Overlap.centeredDistanceLower_of_initialApart {leftTrack : Track.Basic.WindingOneTrack p leftOriginal}
    {rightTrack : Track.Basic.WindingOneTrack p rightOriginal} {radius scale : Rational}
    (left : Overlap leftTrack separation radius) (right : Overlap rightTrack separation radius)
    (degreePositive : 0 < p.natDegree) (radiusPositive : 0 < radius) (scalePositive : 0 < scale)
    (initialApart : leftTrack.initial.box.Separated rightTrack.initial.box)
    (radiusFits : 2 * radius ≤ scale)
    (scaleFits : 32 * scale ^ 2 < separatedUniquenessDiagonalThreshold ambient separation)
    {leftPoint rightPoint : Canonical}
    (leftInside : left.input.centeredBox.Contains leftPoint)
    (rightInside : right.input.centeredBox.Contains rightPoint) :
    scale ^ 2 ≤ Purelib.Data.Gaussian.Norm.Basic.normSq (leftPoint - rightPoint) := by
  apply Arithmetic.le_of_not_gt_direct
  intro close
  let twiceNonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) radiusPositive.le
  let scaleDoubleNonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) scalePositive.le
  let common := centeredSquare rightPoint (2 * scale) scaleDoubleNonnegative
  have leftShape := centeredBox_shape left.input left.radius_eq radiusPositive
  have rightShape := centeredBox_shape right.input right.radius_eq radiusPositive
  rw [leftShape] at leftInside
  rw [rightShape] at rightInside
  have leftCovered : left.input.centeredBox.Refines (centeredSquare leftPoint (2 * radius) twiceNonnegative) := by
    rw [leftShape]
    exact Box.CenteredSquare.centeredSquare_refines_double_at_member radiusPositive.le leftInside
  have rightCovered : right.input.centeredBox.Refines (centeredSquare rightPoint (2 * radius) twiceNonnegative) := by
    rw [rightShape]
    exact Box.CenteredSquare.centeredSquare_refines_double_at_member radiusPositive.le rightInside
  have near : (centeredSquare rightPoint scale scalePositive.le).Contains leftPoint :=
    Box.Square.Centered.centeredBox_contains_of_normSq_sub_le scalePositive.le close.le
  have centerInside := Box.Square.Centered.centeredSquare_contains_center rightPoint scale scalePositive.le
  have leftFits := centeredSquare_refines_double_of_member twiceNonnegative scalePositive.le radiusFits near
  have rightFits := centeredSquare_refines_double_of_member twiceNonnegative scalePositive.le radiusFits centerInside
  have leftRetained := StrictInterior.refines left.centeredStrict
  have rightRetained := StrictInterior.refines right.centeredStrict
  have apart := initialApart.of_refines (StrictInterior.refines left.originalStrict)
    (StrictInterior.refines right.originalStrict)
  have diagonal : common.diagonalSq = 32 * scale ^ 2 := by
    unfold common
    rw [Box.Square.Centered.Affine.centeredSquare_diagonalSq]
    ring1
  exact separated_tracks_not_supported_in_small_common_box_of_refines degreePositive separation
    leftTrack rightTrack left.refined right.refined
    (leftRetained.trans left.input.centeredBox_refines) (rightRetained.trans right.input.centeredBox_refines)
    apart common (leftRetained.trans (leftCovered.trans leftFits))
    (rightRetained.trans (rightCovered.trans rightFits)) (diagonal.trans_lt scaleFits)

end Purelib.RootIsolation.Newton.Restart.Separated
