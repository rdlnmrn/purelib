module

public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Provenance.PolynomialRoot
public import Purelib.Data.Rat.Interval.SignBracket
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Approximation.Gaussian.Geometric.SignBracket
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Refinement
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Approximation.Gaussian.Residual
import Purelib.Polynomial.Dense.Gaussian.Coprime.Operations
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion
import Purelib.Riemann.RootContinuation.CoherentRoot.Localization
import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Fast real-axis bracketing for isolated roots of real polynomials

When a squarefree real polynomial has a winding-one isolating box straddling
the real axis with opposite endpoint signs, pure rational bisection encloses
the unique root in that box without running Newton-band refinement. Equivalence
to the bisection channel is constructed lazily, certifying operational realness
and computing stage-number real-interval bounds with zero `stateAt` evaluations.
-/

public section

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.RealBracket

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint normSq_realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.RootIsolation

private theorem sub_nonneg_of_le {a b : Rational} (h : a ≤ b) : 0 ≤ b - a := by
  have s := sub_le_sub_right_direct h a
  have e : a - a = 0 := by ring1
  rwa [e] at s

private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  add_le_add_direct (le_refl c) h

private theorem inv_pos_rat {a : Rational} (aPos : 0 < a) : 0 < a⁻¹ := by
  have h := div_pos_direct (by decide : (0 : Rational) < 1) aPos
  rw [Fraction.Field.div_eq_mul_inv_direct] at h
  have e : (1 : Rational) * a⁻¹ = a⁻¹ := by ring1
  rwa [e] at h

private theorem div_le_div_pos_right {a b c : Rational} (h : a ≤ b) (cPos : 0 < c) : a / c ≤ b / c := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  exact mul_le_mul_of_nonneg_right_direct h (inv_pos_rat cPos).le

/-- A nonnegative rational whose square is strictly below `eps ^ 2` is strictly below `eps`. -/
private theorem lt_of_sq_lt_sq {a eps : Rational} (_aNonneg : 0 ≤ a) (epsPos : 0 < eps)
    (sqLt : a ^ 2 < eps ^ 2) : a < eps := by
  if hLt : a < eps then
    exact hLt
  else
    have epsLe : eps ≤ a := le_of_not_gt_direct hLt
    have sqGe : eps ^ 2 ≤ a ^ 2 := pow_le_pow_direct epsPos.le epsLe 2
    exact False.elim ((not_lt_of_ge sqGe) sqLt)

/-- Signed upper bound from a strict square inequality. -/
private theorem signed_lt_of_sq_lt {a eps : Rational} (epsPos : 0 < eps) (sqLt : a ^ 2 < eps ^ 2) :
    a < eps ∧ -a < eps := by
  constructor
  · if aNonneg : 0 ≤ a then
      exact lt_of_sq_lt_sq aNonneg epsPos sqLt
    else
      exact (lt_of_not_ge_direct aNonneg).trans epsPos
  · if negNonneg : 0 ≤ -a then
      have negSq : (-a) ^ 2 < eps ^ 2 := by
        have eqSq : (-a) ^ 2 = a ^ 2 := by ring1
        rwa [eqSq]
      exact lt_of_sq_lt_sq negNonneg epsPos negSq
    else
      exact (lt_of_not_ge_direct negNonneg).trans epsPos

/-- A strict squared-distance bound implies strict bounds on both coordinate differences. -/
private theorem coord_lt_of_normSq_lt {z w : Canonical} {eps : Rational} (epsPos : 0 < eps)
    (distLt : normSq (z - w) < eps ^ 2) :
    z.re - w.re < eps ∧ w.re - z.re < eps ∧ z.im - w.im < eps ∧ w.im - z.im < eps := by
  have reSq : (z.re - w.re) ^ 2 < eps ^ 2 :=
    (Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq z w).trans_lt distLt
  have imSq : (z.im - w.im) ^ 2 < eps ^ 2 := by
    have h := add_le_add_direct (sq_nonneg_direct (z.re - w.re)) (le_refl ((z.im - w.im) ^ 2))
    have eqL : 0 + (z.im - w.im) ^ 2 = (z.im - w.im) ^ 2 := by ring1
    rw [eqL] at h
    exact h.trans_lt distLt
  have reB := signed_lt_of_sq_lt epsPos reSq
  have imB := signed_lt_of_sq_lt epsPos imSq
  refine ⟨reB.1, ?_, imB.1, ?_⟩
  · have eqR : w.re - z.re = -(z.re - w.re) := by ring1
    rw [eqR]
    exact reB.2
  · have eqI : w.im - z.im = -(z.im - w.im) := by ring1
    rw [eqI]
    exact imB.2

/-- A strict squared-diagonal bound implies strict bounds on both box dimensions. -/
private theorem box_widths_lt_of_diagonalSq_lt {b : Box} {eps : Rational} (epsPos : 0 < eps)
    (diagLt : b.diagonalSq < eps ^ 2) :
    b.xUpper - b.xLower < eps ∧ b.yUpper - b.yLower < eps := by
  rw [Box.diagonalSq_eq_original] at diagLt
  have xNonneg : 0 ≤ b.xUpper - b.xLower := sub_nonneg_of_le b.x_valid
  have yNonneg : 0 ≤ b.yUpper - b.yLower := sub_nonneg_of_le b.y_valid
  have xSq : (b.xUpper - b.xLower) ^ 2 < eps ^ 2 := by
    have h := add_le_add_direct (le_refl ((b.xUpper - b.xLower) ^ 2)) (sq_nonneg_direct (b.yUpper - b.yLower))
    have eqL : (b.xUpper - b.xLower) ^ 2 + 0 = (b.xUpper - b.xLower) ^ 2 := by ring1
    rw [eqL] at h
    exact h.trans_lt diagLt
  have ySq : (b.yUpper - b.yLower) ^ 2 < eps ^ 2 := by
    have h := add_le_add_direct (sq_nonneg_direct (b.xUpper - b.xLower)) (le_refl ((b.yUpper - b.yLower) ^ 2))
    have eqL : 0 + (b.yUpper - b.yLower) ^ 2 = (b.yUpper - b.yLower) ^ 2 := by ring1
    rw [eqL] at h
    exact h.trans_lt diagLt
  exact ⟨lt_of_sq_lt_sq xNonneg epsPos xSq, lt_of_sq_lt_sq yNonneg epsPos ySq⟩

/-- Two quarters of a positive rational are strictly smaller than the whole. -/
private theorem two_quarters_lt {g : Rational} (gPos : 0 < g) : 2 * (g / 4) < g := by
  have eq2 : 2 * (g / 4) = g / 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have h : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
    calc 2 * (g * (4 : Rational)⁻¹) = (2 * (4 : Rational)⁻¹) * g := by ring1
      _ = (2 : Rational)⁻¹ * g := by rw [h]
      _ = g * (2 : Rational)⁻¹ := by ring1
  rw [eq2]
  have halfPos : 0 < g / 2 := div_pos_direct gPos (by decide)
  have h := add_lt_add_left_direct halfPos (g / 2)
  have eqL : g / 2 + 0 = g / 2 := by ring1
  have eqR : g / 2 + g / 2 = g := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
    calc g * (2 : Rational)⁻¹ + g * (2 : Rational)⁻¹ =
        ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) * g := by ring1
      _ = 1 * g := by rw [h2]
      _ = g := by ring1
  rwa [eqL, eqR] at h

/-- Reconstruct a rational coordinate polynomial when every Gaussian coefficient has zero imaginary part. -/
private theorem coeffs_eq_map_real : ∀ (cs : List Canonical),
    cs.all (fun c => decide (c.im = 0)) = true →
    cs = (cs.map (fun c => c.re)).map Data.Gaussian.Cast.CoordinateTaylor.ofCoordinate
  | [], _ => rfl
  | c :: rest, h => by
    change (decide (c.im = 0) && rest.all (fun c => decide (c.im = 0))) = true at h
    cases hImBool : decide (c.im = 0) with
    | false =>
      rw [hImBool] at h
      cases h
    | true =>
      rw [hImBool] at h
      have hIm : c.im = 0 := of_decide_eq_true hImBool
      have hRest : rest.all (fun c => decide (c.im = 0)) = true := h
      change c :: rest =
        Data.Gaussian.Cast.CoordinateTaylor.ofCoordinate c.re ::
          (rest.map (fun c => c.re)).map Data.Gaussian.Cast.CoordinateTaylor.ofCoordinate
      congr 1
      · cases c with
        | mk re im =>
          dsimp only at hIm
          cases hIm
          rfl
      · exact coeffs_eq_map_real rest hRest

/-- Extract a rational polynomial from a Gaussian polynomial with all-real coefficients. -/
def realPoly? (p : CoefficientPolynomial) :
    Option (PSigma fun q : CoordinatePolynomial => PLift (p = gaussianPolynomial q)) :=
  if hAll : p.coeffs.all (fun c => decide (c.im = 0)) = true then
    let q : CoordinatePolynomial := ⟨p.coeffs.map (fun c => c.re)⟩
    some ⟨q, ⟨by
      cases p with
      | mk cs =>
        change (⟨cs⟩ : CoefficientPolynomial) = ⟨(cs.map (fun c => c.re)).map _⟩
        exact congrArg DensePolynomial.mk (coeffs_eq_map_real cs hAll)⟩⟩
  else none

/-- Every Gaussian root inside a winding-one box of a nonlinear squarefree polynomial equals that box's root. -/
private def equivInBox {channel : CoherentNamed} (view : CertifiedName.View channel)
    (degGe2 : 2 ≤ view.polynomial.natDegree)
    (w : CoherentNamed) (res : Residual view.polynomial w)
    (margin : Rational) (marginPos : 0 < margin) (tailStart : Nat)
    (insideStrict : ∀ k, tailStart ≤ k →
      view.track.initial.box.xLower + margin ≤ (res.source.sample k).re ∧
      (res.source.sample k).re + margin ≤ view.track.initial.box.xUpper ∧
      view.track.initial.box.yLower + margin ≤ (res.source.sample k).im ∧
      (res.source.sample k).im + margin ≤ view.track.initial.box.yUpper) :
    NamedEquivalent view.root.value.name w.name := by
  let sqInput : FTA.Squarefree.Input view.polynomial := ⟨view.input.squarefree, degGe2⟩
  let boxes := FTA.Squarefree.Build.BoxFTA.prove sqInput
  let prepW := CoherentRoot.Localization.Preparation.ofIsolation sqInput boxes rfl
    res.source res.scale res.scale_nonnegative res.bound
  let selW := prepW.select
  let idxW := selW.anchor.nearby.owner
  let trackK := boxes.isolation.tracks.get idxW
  let rootK := prepW.roots.get idxW
  have eqW : NamedEquivalent w.name rootK.value.name := by
    have h := selW.equivalent.toNamed
    rw [rootK.value_approximation]
    exact res.equivalent.trans h
  let b0 := view.track.initial.box
  let eps := margin / 4
  have epsPos : 0 < eps := div_pos_direct marginPos (by decide)
  have epsSqPos : 0 < eps ^ 2 := pow_pos_direct epsPos 2
  let cmpW := selW.equivalent.compare tailStart 0 (eps ^ 2) epsSqPos
  let nK := Search.firstQuarterBelow (CoherentRoot.scale trackK) cmpW.rightIndex (eps ^ 2)
  have nKGe : cmpW.rightIndex ≤ nK := Search.firstQuarterBelow_ge _ _ _
  have wClose : normSq (res.source.sample cmpW.leftIndex - rootK.approximation.sample nK) < eps ^ 2 :=
    cmpW.close (Nat.le_refl _) nKGe
  have kDiagLt : (CoherentRoot.state trackK nK).box.diagonalSq < eps ^ 2 :=
    (CoherentRoot.state_diagonal_le trackK nK).trans_lt
      (Search.firstQuarterBelow_accurate (CoherentRoot.scale trackK)
        (CoherentRoot.scale_positive trackK).le cmpW.rightIndex (eps ^ 2) epsSqPos)
  have kWidths := box_widths_lt_of_diagonalSq_lt epsPos kDiagLt
  have wCoords := coord_lt_of_normSq_lt epsPos wClose
  have wIn := insideStrict cmpW.leftIndex cmpW.left_ge
  have kAnchorIn := (CoherentRoot.state trackK nK).box.contains_anchor
  have kAnchorEq : rootK.approximation.sample nK = (CoherentRoot.state trackK nK).box.anchor := by
    rw [rootK.approximation_eq, CoherentRoot.approximation_sample]
    rfl
  rw [kAnchorEq] at wCoords
  have twoEpsLtMargin : 2 * eps < margin := two_quarters_lt marginPos
  have kStrictB0 : (CoherentRoot.state trackK nK).box.StrictInterior b0 := by
    let bK := (CoherentRoot.state trackK nK).box
    let wS := res.source.sample cmpW.leftIndex
    have hXL : b0.xLower < bK.xLower := by
      have sumLt : wS.re - bK.xLower < margin := by
        have s := add_lt_add_direct wCoords.1
          ((sub_le_sub_right_direct kAnchorIn.2.1 bK.xLower).trans_lt kWidths.1)
        have eqS : (wS.re - bK.anchor.re) + (bK.anchor.re - bK.xLower) = wS.re - bK.xLower := by ring1
        have eq2 : eps + eps = 2 * eps := by ring1
        rw [eqS, eq2] at s
        exact s.trans twoEpsLtMargin
      have l1 : b0.xLower + margin < bK.xLower + margin := by
        have a := add_lt_add_right_direct sumLt bK.xLower
        have eL : wS.re - bK.xLower + bK.xLower = wS.re := by ring1
        have eR : margin + bK.xLower = bK.xLower + margin := by ring1
        rw [eL, eR] at a
        exact wIn.1.trans_lt a
      have r1 := sub_lt_sub_right_direct l1 margin
      have e1 : b0.xLower + margin - margin = b0.xLower := by ring1
      have e2 : bK.xLower + margin - margin = bK.xLower := by ring1
      rwa [e1, e2] at r1
    have hXU : bK.xUpper < b0.xUpper := by
      have sumLt : bK.xUpper - wS.re < margin := by
        have s := add_lt_add_direct wCoords.2.1
          ((sub_le_sub_left_direct kAnchorIn.1 bK.xUpper).trans_lt kWidths.1)
        have eqS : (bK.anchor.re - wS.re) + (bK.xUpper - bK.anchor.re) = bK.xUpper - wS.re := by ring1
        have eq2 : eps + eps = 2 * eps := by ring1
        rw [eqS, eq2] at s
        exact s.trans twoEpsLtMargin
      have a := add_lt_add_right_direct sumLt wS.re
      have eL : bK.xUpper - wS.re + wS.re = bK.xUpper := by ring1
      have eR : margin + wS.re = wS.re + margin := by ring1
      rw [eL, eR] at a
      exact a.trans_le wIn.2.1
    have hYL : b0.yLower < bK.yLower := by
      have sumLt : wS.im - bK.yLower < margin := by
        have s := add_lt_add_direct wCoords.2.2.1
          ((sub_le_sub_right_direct kAnchorIn.2.2.2 bK.yLower).trans_lt kWidths.2)
        have eqS : (wS.im - bK.anchor.im) + (bK.anchor.im - bK.yLower) = wS.im - bK.yLower := by ring1
        have eq2 : eps + eps = 2 * eps := by ring1
        rw [eqS, eq2] at s
        exact s.trans twoEpsLtMargin
      have l1 : b0.yLower + margin < bK.yLower + margin := by
        have a := add_lt_add_right_direct sumLt bK.yLower
        have eL : wS.im - bK.yLower + bK.yLower = wS.im := by ring1
        have eR : margin + bK.yLower = bK.yLower + margin := by ring1
        rw [eL, eR] at a
        exact wIn.2.2.1.trans_lt a
      have r1 := sub_lt_sub_right_direct l1 margin
      have e1 : b0.yLower + margin - margin = b0.yLower := by ring1
      have e2 : bK.yLower + margin - margin = bK.yLower := by ring1
      rwa [e1, e2] at r1
    have hYU : bK.yUpper < b0.yUpper := by
      have sumLt : bK.yUpper - wS.im < margin := by
        have s := add_lt_add_direct wCoords.2.2.2
          ((sub_le_sub_left_direct kAnchorIn.2.2.1 bK.yUpper).trans_lt kWidths.2)
        have eqS : (bK.anchor.im - wS.im) + (bK.yUpper - bK.anchor.im) = bK.yUpper - wS.im := by ring1
        have eq2 : eps + eps = 2 * eps := by ring1
        rw [eqS, eq2] at s
        exact s.trans twoEpsLtMargin
      have a := add_lt_add_right_direct sumLt wS.im
      have eL : bK.yUpper - wS.im + wS.im = bK.yUpper := by ring1
      have eR : margin + wS.im = wS.im + margin := by ring1
      rw [eL, eR] at a
      exact a.trans_le wIn.2.2.2
    exact ⟨hXL, hXU, hYL, hYU⟩
  let one : CoefficientPolynomial := DensePolynomial.constant 1
  have factorization : Dense.Gaussian.Factorization.Identity.ProductIdentity
      view.polynomial view.polynomial one :=
    Dense.Gaussian.Factorization.Identity.factorizationOfCandidateEvals view.polynomial view.polynomial one (by
      intro point _
      rewrite [DensePolynomial.eval_constant]
      exact (Data.Gaussian.Basic.mul_one _).symm)
  let coprime := Dense.Gaussian.Coprime.Operations.CoprimeCertificate.constantRight sqInput.nonzero
  let localOne : CoherentRoot.FactorRegion.LocalCofactor one trackK.initial.box :=
    .inl ⟨1, by decide, by decide⟩
  let region := CoherentRoot.FactorRegion.ofRoot rootK view.polynomial one sqInput.nonzero
    factorization coprime nK (some localOne)
  have nested : region.current.box.Refines b0 := by
    rw [region.current_eq, rootK.stateAt_eq]
    exact (CoherentRoot.state_refines_of_le trackK region.index_ge).trans
      (Box.Refinement.StrictInterior.refines kStrictB0)
  exact (region.equivalent sqInput view.root nested).trans eqW.symm

/-- Lazy operational equivalence between a winding-one root and any root strictly inside its initial box. -/
private def lazyEquivalentInBox {channel : CoherentNamed} (view : CertifiedName.View channel)
    (degGe2 : 2 ≤ view.polynomial.natDegree)
    (w : CoherentNamed) (res : Residual view.polynomial w)
    (margin : Rational) (marginPos : 0 < margin) (tailStart : Nat)
    (insideStrict : ∀ k, tailStart ≤ k →
      view.track.initial.box.xLower + margin ≤ (res.source.sample k).re ∧
      (res.source.sample k).re + margin ≤ view.track.initial.box.xUpper ∧
      view.track.initial.box.yLower + margin ≤ (res.source.sample k).im ∧
      (res.source.sample k).im + margin ≤ view.track.initial.box.yUpper) :
    NamedEquivalent view.root.value.name w.name where
  compare leftStart rightStart target targetPos :=
    (equivInBox view degGe2 w res margin marginPos tailStart insideStrict).compare
      leftStart rightStart target targetPos

set_option genInjectivity false in
/-- A real-polynomial winding-one root equipped with a pure rational sign bracket inside its initial box. -/
structure RealRootData {channel : CoherentNamed} (view : CertifiedName.View channel) where
  /-- The defining polynomial has degree at least two. -/
  degGe2 : 2 ≤ view.polynomial.natDegree
  /-- The extracted rational polynomial whose real embedding is `view.polynomial`. -/
  realPoly : CoordinatePolynomial
  /-- Exact coefficientwise agreement with the original Gaussian polynomial. -/
  polyEq : view.polynomial = gaussianPolynomial realPoly
  /-- The initial box lower imaginary edge lies strictly below the real axis. -/
  yLoNeg : view.track.initial.box.yLower < 0
  /-- The initial box upper imaginary edge lies strictly above the real axis. -/
  yHiPos : 0 < view.track.initial.box.yUpper
  /-- The polynomial is nonzero at the initial box's left real edge. -/
  vLoNe : realPoly.eval view.track.initial.box.xLower ≠ 0
  /-- The polynomial is nonzero at the initial box's right real edge. -/
  vHiNe : realPoly.eval view.track.initial.box.xUpper ≠ 0
  /-- The current rational sign bracket (forward or reversed). -/
  bracket : Bracket realPoly.eval ⊕ Bracket (-realPoly).eval
  /-- The current bracket interval refines the initial box's real span. -/
  refines : (match bracket with | .inl b => b.interval | .inr b => b.interval).Refines
    ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩

constructive_injectivity RealRootData

namespace RealRootData

/-- The current rational interval of this sign bracket. -/
@[expose] def interval {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) : Interval.Bounds :=
  match data.bracket with
  | .inl b => b.interval
  | .inr b => b.interval

/-- The current bracket lower endpoint is at least the initial track box's `xLower`. -/
theorem refines_lower {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) :
    view.track.initial.box.xLower ≤ data.interval.lower := by
  unfold interval
  cases hB : data.bracket with
  | inl b =>
    have r := data.refines
    rw [hB] at r
    exact r.1
  | inr b =>
    have r := data.refines
    rw [hB] at r
    exact r.1

/-- The current bracket upper endpoint is at most the initial track box's `xUpper`. -/
theorem refines_upper {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) :
    data.interval.upper ≤ view.track.initial.box.xUpper := by
  unfold interval
  cases hB : data.bracket with
  | inl b =>
    have r := data.refines
    rw [hB] at r
    exact r.2
  | inr b =>
    have r := data.refines
    rw [hB] at r
    exact r.2

/-- Perform one pure rational bisection step on the retained sign bracket. -/
def bisect {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) : RealRootData view :=
  match hB : data.bracket with
  | .inl b =>
    have refB : b.interval.Refines
        ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩ := by
      have r := data.refines
      rw [hB] at r
      exact r
    { data with
      bracket := .inl b.bisect
      refines := Interval.Refinement.intervalRefines_trans b.bisect_refines refB }
  | .inr b =>
    have refB : b.interval.Refines
        ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩ := by
      have r := data.refines
      rw [hB] at r
      exact r
    { data with
      bracket := .inr b.bisect
      refines := Interval.Refinement.intervalRefines_trans b.bisect_refines refB }

/-- Perform `steps` pure rational bisections on the retained sign bracket. -/
def iterateBisect {channel : CoherentNamed} {view : CertifiedName.View channel} :
    Nat → RealRootData view → RealRootData view
  | 0, data => data
  | steps + 1, data => iterateBisect steps data.bisect

/-- Construct a `RealRootData` at stage zero when `view.polynomial` is real and changes sign across the box. -/
def ofView? {channel : CoherentNamed} (view : CertifiedName.View channel) : Option (RealRootData view) :=
  if degGe2 : 2 ≤ view.polynomial.natDegree then
    match realPoly? view.polynomial with
    | none => none
    | some ⟨pRe, ⟨polyEq⟩⟩ =>
      let b0 := view.track.initial.box
      if yLoNeg : b0.yLower < 0 then
        if yHiPos : 0 < b0.yUpper then
          let vLo := pRe.eval b0.xLower
          let vHi := pRe.eval b0.xUpper
          let span : Interval.Bounds := ⟨b0.xLower, b0.xUpper, b0.x_valid⟩
          if hFwd : vLo < 0 ∧ 0 < vHi then
            let b : Bracket pRe.eval := ⟨span, hFwd.1.le, hFwd.2.le⟩
            some ⟨degGe2, pRe, polyEq, yLoNeg, yHiPos, ne_of_lt hFwd.1, ne_of_gt hFwd.2, .inl b, ⟨le_rfl, le_rfl⟩⟩
          else if hRev : 0 < vLo ∧ vHi < 0 then
            have eq0 : -(0 : Rational) = 0 := by decide
            have lLe : (-pRe).eval b0.xLower ≤ 0 := by
              rw [DensePolynomial.eval_neg]
              have h := neg_le_neg_direct hRev.1.le
              rwa [eq0] at h
            have rGe : 0 ≤ (-pRe).eval b0.xUpper := by
              rw [DensePolynomial.eval_neg]
              have h := neg_le_neg_direct hRev.2.le
              rwa [eq0] at h
            let b : Bracket (-pRe).eval := ⟨span, lLe, rGe⟩
            some ⟨degGe2, pRe, polyEq, yLoNeg, yHiPos, ne_of_gt hRev.1, ne_of_lt hRev.2, .inr b, ⟨le_rfl, le_rfl⟩⟩
          else none
        else none
      else none
  else none

/-- The lazy bisection channel associated with this bracket. -/
def bracketChannel {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) : CoherentNamed :=
  match data.bracket with
  | .inl b => SignBracket.channel b
  | .inr b => SignBracket.channel b

/-- The underlying geometric sample stream of this bracket. -/
private def bracketSource {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) : GeometricApproximation :=
  match data.bracket with
  | .inl b => SignBracket.source b
  | .inr b => SignBracket.source b

private theorem bracketChannel_name {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) :
    data.bracketChannel.name = data.bracketSource.toApproximation.toNamed := by
  unfold bracketChannel bracketSource
  cases data.bracket with
  | inl b => exact SignBracket.channel_name b
  | inr b => exact SignBracket.channel_name b

private theorem bracketSource_sample_inside {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (index : Nat) :
    data.interval.Contains (data.bracketSource.sample index).re := by
  unfold bracketSource interval
  cases data.bracket with
  | inl b =>
    rw [SignBracket.source_sample]
    exact SignBracket.sample_inside b index
  | inr b =>
    rw [SignBracket.source_sample]
    exact SignBracket.sample_inside b index

private theorem bracketSource_sample_im {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (index : Nat) :
    (data.bracketSource.sample index).im = 0 := by
  unfold bracketSource
  cases data.bracket with
  | inl b => rw [SignBracket.source_sample]; rfl
  | inr b => rw [SignBracket.source_sample]; rfl

/-- Squared lower-endpoint polynomial residual for a forward or reversed sign bracket. -/
private theorem bracket_eval_sq_le {f : Rational → Rational} (b : Bracket f) :
    f b.interval.lower ^ 2 ≤ (f b.interval.upper - f b.interval.lower) ^ 2 := by
  have negNonneg : 0 ≤ -f b.interval.lower := by
    have h := neg_le_neg_direct b.left
    have eq0 : -(0 : Rational) = 0 := by decide
    rwa [eq0] at h
  have negLe : -f b.interval.lower ≤ f b.interval.upper - f b.interval.lower := by
    have h := sub_le_sub_right_direct b.right (f b.interval.lower)
    have e : (0 : Rational) - f b.interval.lower = -f b.interval.lower := by ring1
    rwa [e] at h
  have sq := pow_le_pow_direct negNonneg negLe 2
  have e : (-f b.interval.lower) ^ 2 = f b.interval.lower ^ 2 := by ring1
  rwa [e] at sq

/-- Direct residual on `SignBracket.source` whose `source` field is definitionally `SignBracket.source`. -/
private def directBracketResidual {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) :
    (scale : Rational) × PLift (0 ≤ scale ∧
      ∀ k, normSq (view.polynomial.eval (data.bracketSource.sample k)) ≤ quarterRadius scale k) := by
  let slope := denseEvalSqLipschitzBound data.realPoly data.interval
  have slopeNonneg : 0 ≤ slope := (denseHornerSqBounds_nonneg data.realPoly data.interval).2
  let scale := slope * data.interval.width ^ 2
  have scaleNonneg : 0 ≤ scale := mul_nonneg_direct slopeNonneg (sq_nonneg_direct _)
  refine ⟨scale, ⟨scaleNonneg, ?_⟩⟩
  intro k
  unfold bracketSource
  cases hB : data.bracket with
  | inl b =>
    have intEq : data.interval = b.interval := by unfold interval; rw [hB]
    let cur := b.iterate k
    have ref := b.iterate_refines k
    have loIn : b.interval.Contains cur.interval.lower := ⟨ref.1, cur.interval.valid.trans ref.2⟩
    have hiIn : b.interval.Contains cur.interval.upper := ⟨ref.1.trans cur.interval.valid, ref.2⟩
    have lip := eval_sub_sq_le data.realPoly b.interval loIn hiIn
    rw [SignBracket.source_sample, data.polyEq]
    change normSq ((gaussianPolynomial data.realPoly).eval
      (Data.Gaussian.Cast.CoordinateTaylor.ofCoordinate (SignBracket.sample b k))) ≤ quarterRadius scale k
    rw [eval_gaussianPolynomial]
    change normSq (realPoint (data.realPoly.eval (SignBracket.sample b k))) ≤ quarterRadius scale k
    rw [normSq_realPoint]
    change data.realPoly.eval cur.interval.lower ^ 2 ≤ quarterRadius scale k
    have h1 := bracket_eval_sq_le cur
    have h2 : (data.realPoly.eval cur.interval.upper - data.realPoly.eval cur.interval.lower) ^ 2 =
        (data.realPoly.eval cur.interval.lower - data.realPoly.eval cur.interval.upper) ^ 2 := by ring1
    rw [h2] at h1
    have h3 : (cur.interval.lower - cur.interval.upper) ^ 2 = cur.interval.width ^ 2 := by
      change (cur.interval.lower - cur.interval.upper) ^ 2 = (cur.interval.upper - cur.interval.lower) ^ 2
      ring1
    calc data.realPoly.eval cur.interval.lower ^ 2
        ≤ denseEvalSqLipschitzBound data.realPoly b.interval * (cur.interval.lower - cur.interval.upper) ^ 2 :=
          h1.trans lip
      _ = denseEvalSqLipschitzBound data.realPoly b.interval * quarterRadius (b.interval.width ^ 2) k := by
          rw [h3, b.iterate_width_sq]
      _ = quarterRadius (denseEvalSqLipschitzBound data.realPoly b.interval * b.interval.width ^ 2) k := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
      _ = quarterRadius scale k := by
          dsimp only [scale, slope]; rw [intEq]
  | inr b =>
    have intEq : data.interval = b.interval := by unfold interval; rw [hB]
    let cur := b.iterate k
    have ref := b.iterate_refines k
    have loIn : b.interval.Contains cur.interval.lower := ⟨ref.1, cur.interval.valid.trans ref.2⟩
    have hiIn : b.interval.Contains cur.interval.upper := ⟨ref.1.trans cur.interval.valid, ref.2⟩
    have lip := eval_sub_sq_le data.realPoly b.interval loIn hiIn
    rw [SignBracket.source_sample, data.polyEq]
    change normSq ((gaussianPolynomial data.realPoly).eval
      (Data.Gaussian.Cast.CoordinateTaylor.ofCoordinate (SignBracket.sample b k))) ≤ quarterRadius scale k
    rw [eval_gaussianPolynomial]
    change normSq (realPoint (data.realPoly.eval (SignBracket.sample b k))) ≤ quarterRadius scale k
    rw [normSq_realPoint]
    change data.realPoly.eval cur.interval.lower ^ 2 ≤ quarterRadius scale k
    have h1 := bracket_eval_sq_le cur
    rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg] at h1
    have hEq1 : (-data.realPoly.eval cur.interval.lower) ^ 2 = data.realPoly.eval cur.interval.lower ^ 2 := by ring1
    have hEq2 : (-data.realPoly.eval cur.interval.upper - -data.realPoly.eval cur.interval.lower) ^ 2 =
        (data.realPoly.eval cur.interval.lower - data.realPoly.eval cur.interval.upper) ^ 2 := by ring1
    rw [hEq1, hEq2] at h1
    have h3 : (cur.interval.lower - cur.interval.upper) ^ 2 = cur.interval.width ^ 2 := by
      change (cur.interval.lower - cur.interval.upper) ^ 2 = (cur.interval.upper - cur.interval.lower) ^ 2
      ring1
    calc data.realPoly.eval cur.interval.lower ^ 2
        ≤ denseEvalSqLipschitzBound data.realPoly b.interval * (cur.interval.lower - cur.interval.upper) ^ 2 :=
          h1.trans lip
      _ = denseEvalSqLipschitzBound data.realPoly b.interval * quarterRadius (b.interval.width ^ 2) k := by
          rw [h3, b.iterate_width_sq]
      _ = quarterRadius (denseEvalSqLipschitzBound data.realPoly b.interval * b.interval.width ^ 2) k := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
      _ = quarterRadius scale k := by
          dsimp only [scale, slope]; rw [intEq]

/-- Lipschitz margin keeping all sufficiently small-residual points strictly away from a nonzero endpoint. -/
private theorem away_from_endpoint {p : CoordinatePolynomial} {span : Interval.Bounds}
    {edge x : Rational} (edgeIn : span.Contains edge) (xIn : span.Contains x)
    (resSmall : p.eval x ^ 2 ≤ p.eval edge ^ 2 / 4) :
    p.eval edge ^ 2 / (4 * (denseEvalSqLipschitzBound p span + 1)) ≤ (x - edge) ^ 2 := by
  have diffGe : p.eval edge ^ 2 / 4 ≤ (p.eval x - p.eval edge) ^ 2 := by
    have sq2 : p.eval edge ^ 2 ≤ 2 * (p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2) := by
      have nn := sq_nonneg_direct (2 * p.eval x - p.eval edge)
      have h := add_le_add_direct (le_refl (p.eval edge ^ 2)) nn
      have eL : p.eval edge ^ 2 + 0 = p.eval edge ^ 2 := by ring1
      have eR : p.eval edge ^ 2 + (2 * p.eval x - p.eval edge) ^ 2 =
          2 * (p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2) := by ring1
      rwa [eL, eR] at h
    have halfLe : p.eval edge ^ 2 / 2 ≤ p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2 := by
      have s := mul_le_mul_of_nonneg_left_direct sq2 (by decide : (0 : Rational) ≤ (2 : Rational)⁻¹)
      have eL : (2 : Rational)⁻¹ * p.eval edge ^ 2 = p.eval edge ^ 2 / 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      have eR : (2 : Rational)⁻¹ * (2 * (p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2)) =
          p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2 := by
        have h : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc (2 : Rational)⁻¹ * (2 * (p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2)) =
            ((2 : Rational)⁻¹ * 2) * (p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2) := by ring1
          _ = 1 * (p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2) := by rw [h]
          _ = p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2 := by ring1
      rwa [eL, eR] at s
    have subLe := sub_le_sub_direct halfLe resSmall
    have eL : p.eval edge ^ 2 / 2 - p.eval edge ^ 2 / 4 = p.eval edge ^ 2 / 4 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      have h : (2 : Rational)⁻¹ - (4 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
      calc p.eval edge ^ 2 * (2 : Rational)⁻¹ - p.eval edge ^ 2 * (4 : Rational)⁻¹ =
          ((2 : Rational)⁻¹ - (4 : Rational)⁻¹) * p.eval edge ^ 2 := by ring1
        _ = (4 : Rational)⁻¹ * p.eval edge ^ 2 := by rw [h]
        _ = p.eval edge ^ 2 * (4 : Rational)⁻¹ := by ring1
    have eR : p.eval x ^ 2 + (p.eval x - p.eval edge) ^ 2 - p.eval x ^ 2 =
        (p.eval x - p.eval edge) ^ 2 := by ring1
    rwa [eL, eR] at subLe
  let L := denseEvalSqLipschitzBound p span
  have lNonneg : 0 ≤ L := (denseHornerSqBounds_nonneg p span).2
  have lip : (p.eval x - p.eval edge) ^ 2 ≤ (L + 1) * (x - edge) ^ 2 := by
    have base := eval_sub_sq_le p span xIn edgeIn
    have lLe : L ≤ L + 1 := by
      have h := add_le_add_left_rat (by decide : (0 : Rational) ≤ 1) L
      have e : L + 0 = L := by ring1
      rwa [e] at h
    exact base.trans (mul_le_mul_of_nonneg_right_direct lLe (sq_nonneg_direct (x - edge)))
  have l1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct lNonneg (by decide)
  have denomPos : 0 < 4 * (L + 1) := mul_pos_direct (by decide) l1Pos
  have chained : p.eval edge ^ 2 / 4 ≤ (L + 1) * (x - edge) ^ 2 := diffGe.trans lip
  have scaled := mul_le_mul_of_nonneg_left_direct chained (inv_pos_rat l1Pos).le
  have eL : (L + 1)⁻¹ * (p.eval edge ^ 2 / 4) = p.eval edge ^ 2 / (4 * (L + 1)) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have invMul : (4 * (L + 1))⁻¹ = (4 : Rational)⁻¹ * (L + 1)⁻¹ := by
      have h : (4 * (L + 1)) * ((4 : Rational)⁻¹ * (L + 1)⁻¹) = 1 := by
        calc (4 * (L + 1)) * ((4 : Rational)⁻¹ * (L + 1)⁻¹) =
            (4 * (4 : Rational)⁻¹) * ((L + 1) * (L + 1)⁻¹) := by ring1
          _ = 1 * 1 := by
            rw [Fraction.Field.mul_inv_cancel (4 : Rational) (by decide),
              Fraction.Field.mul_inv_cancel (L + 1) l1Pos.ne']
          _ = 1 := by ring1
      have hInv := congrArg (fun t => (4 * (L + 1))⁻¹ * t) h
      have e1 : (4 * (L + 1))⁻¹ * (4 * (L + 1) * ((4 : Rational)⁻¹ * (L + 1)⁻¹)) =
          ((4 * (L + 1))⁻¹ * (4 * (L + 1))) * ((4 : Rational)⁻¹ * (L + 1)⁻¹) := by ring1
      rw [e1, Fraction.Field.inv_mul_cancel _ denomPos.ne'] at hInv
      have e2 : (1 : Rational) * ((4 : Rational)⁻¹ * (L + 1)⁻¹) = (4 : Rational)⁻¹ * (L + 1)⁻¹ := by ring1
      have e3 : (4 * (L + 1))⁻¹ * 1 = (4 * (L + 1))⁻¹ := by ring1
      rw [e2, e3] at hInv
      exact hInv.symm
    rw [invMul]
    ring1
  have eR : (L + 1)⁻¹ * ((L + 1) * (x - edge) ^ 2) = (x - edge) ^ 2 := by
    calc (L + 1)⁻¹ * ((L + 1) * (x - edge) ^ 2) = ((L + 1)⁻¹ * (L + 1)) * (x - edge) ^ 2 := by ring1
      _ = 1 * (x - edge) ^ 2 := by rw [Fraction.Field.inv_mul_cancel _ l1Pos.ne']
      _ = (x - edge) ^ 2 := by ring1
  rwa [eL, eR] at scaled

/-- Lazy equivalence between this winding-one root and any real-sample residual channel inside its initial box. -/
def equivalentOfRealResidual {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (w : CoherentNamed) (res : Residual view.polynomial w)
    (samplesReal : ∀ k, ∃ x : Rational, res.source.sample k = realPoint x ∧
      (⟨view.track.initial.box.xLower, view.track.initial.box.xUpper,
        view.track.initial.box.x_valid⟩ : Interval.Bounds).Contains x) :
    NamedEquivalent channel.name w.name := by
  let b0 := view.track.initial.box
  let span : Interval.Bounds := ⟨b0.xLower, b0.xUpper, b0.x_valid⟩
  let L := denseEvalSqLipschitzBound data.realPoly span
  have lNonneg : 0 ≤ L := (denseHornerSqBounds_nonneg data.realPoly span).2
  have l1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct lNonneg (by decide)
  have sqPos (v : Rational) (vNe : v ≠ 0) : 0 < v ^ 2 := by
    if hLt : v < 0 then
      have hNeg : 0 < -v := by
        have h := sub_pos_direct hLt
        have e : (0 : Rational) - v = -v := by ring1
        rwa [e] at h
      have sq := pow_pos_direct hNeg 2
      have e : (-v) ^ 2 = v ^ 2 := by ring1
      rwa [e] at sq
    else if hGt : 0 < v then
      exact pow_pos_direct hGt 2
    else
      exact False.elim (vNe (Fraction.Order.Basic.le_antisymm v 0 (le_of_not_gt_direct hGt) (le_of_not_gt_direct hLt)))
  have vLoSqPos : 0 < data.realPoly.eval b0.xLower ^ 2 := sqPos _ data.vLoNe
  have vHiSqPos : 0 < data.realPoly.eval b0.xUpper ^ 2 := sqPos _ data.vHiNe
  let vMin := min (data.realPoly.eval b0.xLower ^ 2) (data.realPoly.eval b0.xUpper ^ 2)
  have vMinPos : 0 < vMin := Fraction.Order.Basic.lt_min vLoSqPos vHiSqPos
  let distSq := vMin / (4 * (L + 1))
  have distSqPos : 0 < distSq := div_pos_direct vMinPos (mul_pos_direct (by decide) l1Pos)
  let xMargin := min distSq (1 : Rational)
  have xMarginPos : 0 < xMargin := Fraction.Order.Basic.lt_min distSqPos (by decide)
  have xMarginSqLe : xMargin ^ 2 ≤ distSq := by
    have le1 : xMargin ≤ 1 := Fraction.Order.Basic.min_le_right _ _
    have leD : xMargin ≤ distSq := Fraction.Order.Basic.min_le_left _ _
    have h := mul_le_mul_of_nonneg_left_direct le1 xMarginPos.le
    have e1 : xMargin * xMargin = xMargin ^ 2 := by ring1
    have e2 : xMargin * 1 = xMargin := by ring1
    rw [e1, e2] at h
    exact h.trans leD
  have negYLoPos : 0 < -b0.yLower := by
    have h := sub_pos_direct data.yLoNeg
    have e : (0 : Rational) - b0.yLower = -b0.yLower := by ring1
    rwa [e] at h
  let yMargin := min (-b0.yLower) b0.yUpper
  have yMarginPos : 0 < yMargin := Fraction.Order.Basic.lt_min negYLoPos data.yHiPos
  let margin := min xMargin yMargin
  have marginPos : 0 < margin := Fraction.Order.Basic.lt_min xMarginPos yMarginPos
  have marginSqLe : margin ^ 2 ≤ distSq :=
    (pow_le_pow_direct marginPos.le (Fraction.Order.Basic.min_le_left _ _) 2).trans xMarginSqLe
  have marginYLo : b0.yLower + margin ≤ 0 := by
    have mLe : margin ≤ -b0.yLower :=
      (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
    have h := add_le_add_left_rat mLe b0.yLower
    have e : b0.yLower + -b0.yLower = 0 := by ring1
    rwa [e] at h
  have marginYHi : 0 + margin ≤ b0.yUpper := by
    have mLe : margin ≤ b0.yUpper :=
      (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)
    have e : (0 : Rational) + margin = margin := by ring1
    rwa [e]
  let thresh := vMin / 4
  have threshPos : 0 < thresh := div_pos_direct vMinPos (by decide)
  let tailStart := Search.firstQuarterBelow res.scale 0 thresh
  refine view.equivalent.trans (lazyEquivalentInBox view data.degGe2 w res margin marginPos tailStart ?_)
  intro k kGe
  obtain ⟨x, xEq, xIn⟩ := samplesReal k
  have rBound : normSq (view.polynomial.eval (res.source.sample k)) ≤ thresh :=
    (res.bound k).trans ((quarterRadius_antitone res.scale_nonnegative kGe).trans_lt
      (Search.firstQuarterBelow_accurate res.scale res.scale_nonnegative 0 thresh threshPos)).le
  rw [xEq, data.polyEq] at rBound
  have evalEq : (gaussianPolynomial data.realPoly).eval (realPoint x) = realPoint (data.realPoly.eval x) :=
    eval_gaussianPolynomial data.realPoly x
  rw [evalEq, normSq_realPoint] at rBound
  have loSmall : data.realPoly.eval x ^ 2 ≤ data.realPoly.eval b0.xLower ^ 2 / 4 :=
    rBound.trans (div_le_div_pos_right (Fraction.Order.Basic.min_le_left _ _) (by decide))
  have hiSmall : data.realPoly.eval x ^ 2 ≤ data.realPoly.eval b0.xUpper ^ 2 / 4 :=
    rBound.trans (div_le_div_pos_right (Fraction.Order.Basic.min_le_right _ _) (by decide))
  have loAway := away_from_endpoint ⟨le_rfl, b0.x_valid⟩ xIn loSmall
  have hiAway := away_from_endpoint ⟨b0.x_valid, le_rfl⟩ xIn hiSmall
  have loSq : margin ^ 2 ≤ (x - b0.xLower) ^ 2 :=
    marginSqLe.trans ((div_le_div_pos_right (Fraction.Order.Basic.min_le_left _ _)
      (mul_pos_direct (by decide) l1Pos)).trans loAway)
  have hiSq : margin ^ 2 ≤ (b0.xUpper - x) ^ 2 := by
    have e : (x - b0.xUpper) ^ 2 = (b0.xUpper - x) ^ 2 := by ring1
    rw [e] at hiAway
    exact marginSqLe.trans ((div_le_div_pos_right (Fraction.Order.Basic.min_le_right _ _)
      (mul_pos_direct (by decide) l1Pos)).trans hiAway)
  have loLe : b0.xLower + margin ≤ x := by
    have xGe : 0 ≤ x - b0.xLower := sub_nonneg_of_le xIn.1
    have mLe : margin ≤ x - b0.xLower := by
      if hM : margin ≤ x - b0.xLower then
        exact hM
      else
        have ltM : x - b0.xLower < margin := lt_of_not_ge_direct hM
        have sqLt : (x - b0.xLower) ^ 2 < margin ^ 2 := by
          have p1 := mul_le_mul_of_nonneg_left_direct ltM.le xGe
          have p2 := mul_lt_mul_of_pos_right_direct ltM marginPos
          have e1 : (x - b0.xLower) * (x - b0.xLower) = (x - b0.xLower) ^ 2 := by ring1
          have e2 : margin * margin = margin ^ 2 := by ring1
          rw [e1] at p1
          rw [e2] at p2
          exact p1.trans_lt p2
        exact False.elim ((not_lt_of_ge loSq) sqLt)
    have h := add_le_add_left_rat mLe b0.xLower
    have e : b0.xLower + (x - b0.xLower) = x := by ring1
    rwa [e] at h
  have hiLe : x + margin ≤ b0.xUpper := by
    have xGe : 0 ≤ b0.xUpper - x := sub_nonneg_of_le xIn.2
    have mLe : margin ≤ b0.xUpper - x := by
      if hM : margin ≤ b0.xUpper - x then
        exact hM
      else
        have ltM : b0.xUpper - x < margin := lt_of_not_ge_direct hM
        have sqLt : (b0.xUpper - x) ^ 2 < margin ^ 2 := by
          have p1 := mul_le_mul_of_nonneg_left_direct ltM.le xGe
          have p2 := mul_lt_mul_of_pos_right_direct ltM marginPos
          have e1 : (b0.xUpper - x) * (b0.xUpper - x) = (b0.xUpper - x) ^ 2 := by ring1
          have e2 : margin * margin = margin ^ 2 := by ring1
          rw [e1] at p1
          rw [e2] at p2
          exact p1.trans_lt p2
        exact False.elim ((not_lt_of_ge hiSq) sqLt)
    have h := add_le_add_left_rat mLe x
    have e : x + (b0.xUpper - x) = b0.xUpper := by ring1
    rwa [e] at h
  rw [xEq]
  exact ⟨loLe, hiLe, marginYLo, marginYHi⟩

/-- Lazy equivalence between the original channel and its pure-rational bisection channel. -/
def equivalentBracket {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) :
    NamedEquivalent channel.name data.bracketChannel.name := by
  let b0 := view.track.initial.box
  let span : Interval.Bounds := ⟨b0.xLower, b0.xUpper, b0.x_valid⟩
  let ⟨scaleB, ⟨scaleBNonneg, boundB⟩⟩ := data.directBracketResidual
  let res : Residual view.polynomial data.bracketChannel :=
    Residual.ofGeometric view.input.degreePositive data.bracketSource
      (data.bracketChannel_name ▸ NamedEquivalent.refl _) scaleB scaleBNonneg boundB
  exact data.equivalentOfRealResidual data.bracketChannel res (fun k => by
    have hLo : span.lower ≤ data.interval.lower := by
      change view.track.initial.box.xLower ≤ data.interval.lower
      unfold interval
      cases hB : data.bracket with
      | inl b =>
        have r := data.refines
        rw [hB] at r
        exact r.1
      | inr b =>
        have r := data.refines
        rw [hB] at r
        exact r.1
    have hHi : data.interval.upper ≤ span.upper := by
      change data.interval.upper ≤ view.track.initial.box.xUpper
      unfold interval
      cases hB : data.bracket with
      | inl b =>
        have r := data.refines
        rw [hB] at r
        exact r.2
      | inr b =>
        have r := data.refines
        rw [hB] at r
        exact r.2
    have hIn := data.bracketSource_sample_inside k
    have hIm : (data.bracketSource.sample k).im = 0 := by
      unfold bracketSource
      cases data.bracket <;> (rw [SignBracket.source_sample]; rfl)
    have hEq : data.bracketSource.sample k = realPoint (data.bracketSource.sample k).re := by
      cases hS : data.bracketSource.sample k with
      | mk re im =>
        rw [hS] at hIm
        dsimp only at hIm
        cases hIm
        rfl
    exact ⟨(data.bracketSource.sample k).re, hEq, ⟨hLo.trans hIn.1, hIn.2.trans hHi⟩⟩)

/-- Certify operational realness of this real-polynomial winding-one root without `stateAt 1`. -/
def real {channel : CoherentNamed} {view : CertifiedName.View channel} (data : RealRootData view) :
    NamedEquivalent channel.name channel.conj.name := by
  have eqB := data.equivalentBracket
  have bReal : NamedEquivalent data.bracketChannel.name data.bracketChannel.conj.name := by
    unfold bracketChannel
    cases data.bracket with
    | inl b => exact SignBracket.real b
    | inr b => exact SignBracket.real b
  exact eqB.trans (bReal.trans (CoherentNamed.conj_respects eqB.symm))

/-- Certify equality when a rational point inside the initial box is an exact root of `data.realPoly`. -/
def equalOfExactRoot {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (q : Rational) (isRoot : data.realPoly.eval q = 0)
    (inBox : view.track.initial.box.xLower ≤ q ∧ q ≤ view.track.initial.box.xUpper) :
    NamedEquivalent channel.name (Coherence.exact (realPoint q)).name := by
  let b0 := view.track.initial.box
  have qGtLo : b0.xLower < q := by
    if hLt : b0.xLower < q then
      exact hLt
    else
      have hEq : b0.xLower = q := Fraction.Order.Basic.le_antisymm b0.xLower q inBox.1 (le_of_not_gt_direct hLt)
      exact False.elim (data.vLoNe (hEq ▸ isRoot))
  have qLtHi : q < b0.xUpper := by
    if hLt : q < b0.xUpper then
      exact hLt
    else
      have hEq : q = b0.xUpper := Fraction.Order.Basic.le_antisymm q b0.xUpper inBox.2 (le_of_not_gt_direct hLt)
      exact False.elim (data.vHiNe (hEq.symm ▸ isRoot))
  have xMarginPos : 0 < min (q - b0.xLower) (b0.xUpper - q) :=
    Fraction.Order.Basic.lt_min (sub_pos_direct qGtLo) (sub_pos_direct qLtHi)
  have negYLoPos : 0 < -b0.yLower := by
    have h := sub_pos_direct data.yLoNeg
    have e : (0 : Rational) - b0.yLower = -b0.yLower := by ring1
    rwa [e] at h
  have yMarginPos : 0 < min (-b0.yLower) b0.yUpper := Fraction.Order.Basic.lt_min negYLoPos data.yHiPos
  let margin := min (min (q - b0.xLower) (b0.xUpper - q)) (min (-b0.yLower) b0.yUpper)
  have marginPos : 0 < margin := Fraction.Order.Basic.lt_min xMarginPos yMarginPos
  let qPt := realPoint q
  let res : Residual view.polynomial (Coherence.exact qPt) :=
    Residual.ofGeometric view.input.degreePositive (GeometricApproximation.exact qPt)
      (Sequence.Name.Exact.exact_toConstantNamed qPt).symm 0 (le_refl 0) (by
        intro k
        change normSq (view.polynomial.eval qPt) ≤ quarterRadius 0 k
        rw [data.polyEq]
        have ev : (gaussianPolynomial data.realPoly).eval qPt = realPoint (data.realPoly.eval q) :=
          eval_gaussianPolynomial data.realPoly q
        rw [ev, isRoot, normSq_realPoint]
        have z0 : (0 : Rational) ^ 2 = 0 := by decide
        rw [z0]
        exact quarterRadius_nonneg (le_refl 0) k)
  refine view.equivalent.trans (lazyEquivalentInBox view data.degGe2 (Coherence.exact qPt) res margin marginPos 0 ?_)
  intro _ _
  change b0.xLower + margin ≤ q ∧ q + margin ≤ b0.xUpper ∧ b0.yLower + margin ≤ 0 ∧ 0 + margin ≤ b0.yUpper
  refine ⟨?_, ?_, ?_, ?_⟩
  · have mLe : margin ≤ q - b0.xLower :=
      (Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.min_le_left _ _)
    have h := add_le_add_left_rat mLe b0.xLower
    have e : b0.xLower + (q - b0.xLower) = q := by ring1
    rwa [e] at h
  · have mLe : margin ≤ b0.xUpper - q :=
      (Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.min_le_right _ _)
    have h := add_le_add_left_rat mLe q
    have e : q + (b0.xUpper - q) = b0.xUpper := by ring1
    rwa [e] at h
  · have mLe : margin ≤ -b0.yLower :=
      (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
    have h := add_le_add_left_rat mLe b0.yLower
    have e : b0.yLower + -b0.yLower = 0 := by ring1
    rwa [e] at h
  · have mLe : margin ≤ b0.yUpper :=
      (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)
    have e : (0 : Rational) + margin = margin := by ring1
    rwa [e]

/-- Transport stage-number persistence and box bounds across an exact channel-to-approximation equality. -/
private def approxStage {channel : CoherentNamed} (approx : Sequence.ApproximationData)
    (eq : channel = CoherentNamed.ofApproximation approx) (n : Nat)
    (lo hi imB : Rational)
    (hBounds : ∀ {k : Nat}, n ≤ k →
      lo ≤ (approx.sample k).re ∧ (approx.sample k).re ≤ hi ∧
      -imB ≤ (approx.sample k).im ∧ (approx.sample k).im ≤ imB) :
    (stage : channel.name.process.State) ×
      PLift ((∀ {v : Canonical}, channel.name.process.Possible stage v →
          channel.name.process.Possible channel.name.state v) ∧
        (∀ {v : Canonical}, channel.name.process.Possible stage v →
          lo ≤ v.re ∧ v.re ≤ hi ∧ -imB ≤ v.im ∧ v.im ≤ imB)) := by
  cases eq
  refine ⟨n, ⟨?_, ?_⟩⟩
  · intro v possible
    rcases possible with ⟨k, _, rfl⟩
    exact ⟨k, Nat.zero_le k, rfl⟩
  · intro v possible
    rcases possible with ⟨k, kGe, rfl⟩
    exact hBounds kGe

/-- Compute a pure stage-number state whose candidates stay within `margin` of `data.interval` and `0` imaginarily. -/
def tailStage {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (channelEq : channel = view.root.value)
    (margin : Rational) (marginPos : 0 < margin) :
    (stage : channel.name.process.State) ×
      PLift ((∀ {v : Canonical}, channel.name.process.Possible stage v →
          channel.name.process.Possible channel.name.state v) ∧
        (∀ {v : Canonical}, channel.name.process.Possible stage v →
          data.interval.lower - margin ≤ v.re ∧ v.re ≤ data.interval.upper + margin ∧
          -margin ≤ v.im ∧ v.im ≤ margin)) := by
  let scale := CoherentRoot.scale view.track
  have scalePos : 0 < scale := CoherentRoot.scale_positive view.track
  let half := margin / 2
  have halfPos : 0 < half := div_pos_direct marginPos (by decide)
  have halfSqPos : 0 < half ^ 2 := pow_pos_direct halfPos 2
  let nStage : Nat := Search.firstQuarterBelow scale 0 (half ^ 2)
  exact approxStage view.root.approximation (channelEq.trans view.root.value_approximation) nStage
    (data.interval.lower - margin) (data.interval.upper + margin) margin (by
      intro k kGe
      have eqB : NamedEquivalent view.root.value.name data.bracketChannel.name :=
        view.equivalent.symm.trans data.equivalentBracket
      have qSmall : quarterRadius scale k < half ^ 2 :=
        (quarterRadius_antitone scalePos.le kGe).trans_lt
          (Search.firstQuarterBelow_accurate scale scalePos.le 0 (half ^ 2) halfSqPos)
      have approxEq : Equivalence.Equivalent view.root.approximation data.bracketSource.toApproximation := by
        have h := eqB
        rw [view.root.value_approximation, data.bracketChannel_name] at h
        exact Equivalence.Equivalent.trans
          (Equivalence.Equivalent.symm (Equivalence.Equivalent.toNamed_sampling view.root.approximation))
          (Equivalence.Equivalent.trans h (Equivalence.Equivalent.toNamed_sampling _))
      let cmp := approxEq.compare k 0 (half ^ 2) halfSqPos
      have closeLate : normSq (view.root.approximation.sample cmp.leftIndex -
          data.bracketSource.sample cmp.rightIndex) < half ^ 2 :=
        cmp.close (Nat.le_refl _) (Nat.le_refl _)
      have selfClose : normSq (view.root.approximation.sample k -
          view.root.approximation.sample cmp.leftIndex) < half ^ 2 := by
        have hMove := view.root.geometric.later_close cmp.left_ge
        have eqSub : view.root.approximation.sample k - view.root.approximation.sample cmp.leftIndex =
            -(view.root.geometric.sample cmp.leftIndex - view.root.geometric.sample k) := by
          change view.root.approximation.sample k - view.root.approximation.sample cmp.leftIndex =
            -(view.root.approximation.sample cmp.leftIndex - view.root.approximation.sample k)
          ring1
        rw [eqSub, Data.Gaussian.Norm.Basic.normSq_neg]
        exact hMove.trans_lt qSmall
      have c1 := coord_lt_of_normSq_lt halfPos selfClose
      have c2 := coord_lt_of_normSq_lt halfPos closeLate
      have halfSum : half + half = margin := by
        change margin / 2 + margin / 2 = margin
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
        calc margin * (2 : Rational)⁻¹ + margin * (2 : Rational)⁻¹ =
            ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) * margin := by ring1
          _ = 1 * margin := by rw [h2]
          _ = margin := by ring1
      let wSample := data.bracketSource.sample cmp.rightIndex
      have wIn : data.interval.Contains wSample.re := data.bracketSource_sample_inside cmp.rightIndex
      have wIm : wSample.im = 0 := data.bracketSource_sample_im cmp.rightIndex
      have hHi : (view.root.approximation.sample k).re - wSample.re < margin := by
        have s := add_lt_add_direct c1.1 c2.1
        have e : ((view.root.approximation.sample k).re - (view.root.approximation.sample cmp.leftIndex).re) +
            ((view.root.approximation.sample cmp.leftIndex).re - wSample.re) =
            (view.root.approximation.sample k).re - wSample.re := by ring1
        rwa [e, halfSum] at s
      have hLo : wSample.re - (view.root.approximation.sample k).re < margin := by
        have s := add_lt_add_direct c2.2.1 c1.2.1
        have e : (wSample.re - (view.root.approximation.sample cmp.leftIndex).re) +
            ((view.root.approximation.sample cmp.leftIndex).re - (view.root.approximation.sample k).re) =
            wSample.re - (view.root.approximation.sample k).re := by ring1
        rwa [e, halfSum] at s
      have hImHi : (view.root.approximation.sample k).im < margin := by
        have s := add_lt_add_direct c1.2.2.1 c2.2.2.1
        have e : ((view.root.approximation.sample k).im - (view.root.approximation.sample cmp.leftIndex).im) +
            ((view.root.approximation.sample cmp.leftIndex).im - wSample.im) =
            (view.root.approximation.sample k).im - wSample.im := by ring1
        rw [e, halfSum, wIm] at s
        have e0 : (view.root.approximation.sample k).im - 0 = (view.root.approximation.sample k).im := by ring1
        rwa [e0] at s
      have hImLo : -margin < (view.root.approximation.sample k).im := by
        have s := add_lt_add_direct c2.2.2.2 c1.2.2.2
        have e : (wSample.im - (view.root.approximation.sample cmp.leftIndex).im) +
            ((view.root.approximation.sample cmp.leftIndex).im - (view.root.approximation.sample k).im) =
            wSample.im - (view.root.approximation.sample k).im := by ring1
        rw [e, halfSum, wIm] at s
        have hNeg := neg_lt_neg_direct s
        have e0 : -(0 - (view.root.approximation.sample k).im) = (view.root.approximation.sample k).im := by ring1
        rwa [e0] at hNeg
      refine ⟨?_, ?_, hImLo.le, hImHi.le⟩
      · have h1 := add_lt_add_right_direct hLo (view.root.approximation.sample k).re
        have e1 : wSample.re - (view.root.approximation.sample k).re + (view.root.approximation.sample k).re =
            wSample.re := by ring1
        rw [e1] at h1
        have h2 := sub_lt_sub_right_direct (wIn.1.trans_lt h1) margin
        have e2 : margin + (view.root.approximation.sample k).re - margin =
            (view.root.approximation.sample k).re := by ring1
        rw [e2] at h2
        exact h2.le
      · have h1 := add_lt_add_right_direct hHi wSample.re
        have e1 : (view.root.approximation.sample k).re - wSample.re + wSample.re =
            (view.root.approximation.sample k).re := by ring1
        rw [e1] at h1
        have h2 : margin + wSample.re ≤ data.interval.upper + margin := by
          have a := add_le_add_right_direct wIn.2 margin
          have e2 : margin + wSample.re = wSample.re + margin := by ring1
          rwa [e2]
        exact (h1.trans_le h2).le)

/-- Refine a real root bracket by pure rational bisection until its squared width is at most `target`. -/
def refineTo {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (target : Rational) (targetPos : 0 < target) :
    (next : RealRootData view) ×
      PLift (data.interval.lower ≤ next.interval.lower ∧ next.interval.upper ≤ data.interval.upper ∧
        next.interval.width ^ 2 ≤ target) :=
  match hB : data.bracket with
  | .inl b =>
    let k := Search.firstQuarterBelow (b.interval.width ^ 2) 0 target
    let b' := b.iterate k
    have ref := b.iterate_refines k
    have wLe : b'.interval.width ^ 2 ≤ target := by
      rw [b.iterate_width_sq]
      exact (Search.firstQuarterBelow_accurate (b.interval.width ^ 2) (sq_nonneg_direct _) 0 target targetPos).le
    have boxRef : data.interval.lower ≤ b'.interval.lower ∧ b'.interval.upper ≤ data.interval.upper := by
      unfold interval
      rw [hB]
      exact ref
    have dRef : b.interval.Refines
        ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩ := by
      have h := data.refines; rwa [hB] at h
    have spanRef : b'.interval.Refines
        ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩ :=
      ⟨dRef.1.trans ref.1, ref.2.trans dRef.2⟩
    ⟨{ data with bracket := .inl b', refines := spanRef }, ⟨boxRef.1, boxRef.2, wLe⟩⟩
  | .inr b =>
    let k := Search.firstQuarterBelow (b.interval.width ^ 2) 0 target
    let b' := b.iterate k
    have ref := b.iterate_refines k
    have wLe : b'.interval.width ^ 2 ≤ target := by
      rw [b.iterate_width_sq]
      exact (Search.firstQuarterBelow_accurate (b.interval.width ^ 2) (sq_nonneg_direct _) 0 target targetPos).le
    have boxRef : data.interval.lower ≤ b'.interval.lower ∧ b'.interval.upper ≤ data.interval.upper := by
      unfold interval
      rw [hB]
      exact ref
    have dRef : b.interval.Refines
        ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩ := by
      have h := data.refines; rwa [hB] at h
    have spanRef : b'.interval.Refines
        ⟨view.track.initial.box.xLower, view.track.initial.box.xUpper, view.track.initial.box.x_valid⟩ :=
      ⟨dRef.1.trans ref.1, ref.2.trans dRef.2⟩
    ⟨{ data with bracket := .inr b', refines := spanRef }, ⟨boxRef.1, boxRef.2, wLe⟩⟩

private theorem possible_of_toNamed_sample (approx : Sequence.ApproximationData) (n : Name.Basic.Named)
    (h : n = approx.toNamed) (s : n.process.State) :
    ∃ N : Nat, ∀ k, N ≤ k → n.process.Possible s (approx.sample k) := by
  subst h
  exact ⟨s, fun k hk => ⟨k, hk, rfl⟩⟩

/-- For any `state` of `data.bracketChannel` and positive `eps`, there is a rational sample `y` inside
`data.interval` with `|data.realPoly.eval y| ≤ eps` that is possible from `state`. -/
theorem exists_bracket_sample {channel : CoherentNamed} {view : CertifiedName.View channel}
    (data : RealRootData view) (state : data.bracketChannel.name.process.State)
    {eps : Rational} (epsPos : 0 < eps) :
    ∃ y : Rational, data.interval.Contains y ∧
      -eps ≤ data.realPoly.eval y ∧ data.realPoly.eval y ≤ eps ∧
      data.bracketChannel.name.process.Possible state ⟨y, 0⟩ := by
  let ⟨scale, ⟨scaleNn, hBound⟩⟩ := data.directBracketResidual
  have epsSqPos : 0 < eps ^ 2 := pow_pos_direct epsPos 2
  obtain ⟨N, hPoss⟩ := possible_of_toNamed_sample data.bracketSource.toApproximation
    data.bracketChannel.name data.bracketChannel_name state
  let k := Search.firstQuarterBelow scale N (eps ^ 2)
  have hkGe : N ≤ k := Search.firstQuarterBelow_ge scale N (eps ^ 2)
  have hkLt : quarterRadius scale k < eps ^ 2 :=
    Search.firstQuarterBelow_accurate scale scaleNn N (eps ^ 2) epsSqPos
  have hPt : data.bracketSource.sample k = ⟨(data.bracketSource.sample k).re, 0⟩ :=
    Data.Gaussian.Basic.ext rfl (data.bracketSource_sample_im k)
  have hB := hBound k
  rw [data.polyEq, hPt] at hB
  change normSq ((gaussianPolynomial data.realPoly).eval
    (realPoint (data.bracketSource.sample k).re)) ≤ quarterRadius scale k at hB
  have hEv : (gaussianPolynomial data.realPoly).eval (realPoint (data.bracketSource.sample k).re) =
      realPoint (data.realPoly.eval (data.bracketSource.sample k).re) :=
    eval_gaussianPolynomial data.realPoly _
  rw [hEv, normSq_realPoint] at hB
  have hBnds := Data.Rat.Bounds.Square.signed_bounds_of_sq_le_sq epsPos.le (hB.trans hkLt.le)
  have hPk : data.bracketChannel.name.process.Possible state ⟨(data.bracketSource.sample k).re, 0⟩ :=
    hPt ▸ hPoss k hkGe
  exact ⟨(data.bracketSource.sample k).re, data.bracketSource_sample_inside k, hBnds.1, hBnds.2, hPk⟩

end RealRootData

/-- Fast stage-zero realness certificate for any nonlinear real polynomial root changing sign across its box. -/
def tryReal {channel : CoherentNamed} (view : CertifiedName.View channel) :
    Option (NamedEquivalent channel.name channel.conj.name) :=
  (RealRootData.ofView? view).map RealRootData.real

end Purelib.Approximation.Gaussian.Provenance.Algebraic.RealBracket

end
