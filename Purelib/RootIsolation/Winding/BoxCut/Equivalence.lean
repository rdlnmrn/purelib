module

public import Purelib.RootIsolation.Winding.BoxCut.Basic
import Purelib.RootIsolation.Exact.Residual.Common
import Purelib.Geometry.Rational.Box.Intersection
import Purelib.Polynomial.Clearance.Box.Boundary.Intersection
import Purelib.Polynomial.Clearance.Box.Boundary.Factor
import Purelib.RootIsolation.Exact.PolynomialCount
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Decidable coincidence of complex root boxes for different defining polynomials. -/

public section

namespace Purelib.RootIsolation.Winding.BoxCut.SingletonBox

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Intersection
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Factorization.Identity
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)

/-- Every sufficiently small residual in the first box lies inside the second box
and makes its squarefree polynomial arbitrarily small. Each request uses one rational tolerance. -/
def Approaches (a b : SingletonBox) : Prop :=
  ∀ ε : Rational, 0 < ε → ∃ δ : Rational, 0 < δ ∧ ∀ z : Canonical, a.box.StrictContains z →
    (a.squarefree.eval z).normSq < δ → b.box.StrictContains z ∧ (b.squarefree.eval z).normSq < ε

/-- Two boxes isolate the same root when their rational residual conditions imply one another. -/
def SameBox (a b : SingletonBox) : Prop := Approaches a b ∧ Approaches b a

/-- Each complex root box isolates the same root as itself. -/
theorem sameBox_refl (a : SingletonBox) : SameBox a a := by
  have self : Approaches a a := fun ε ep => ⟨ε, ep, fun _ inside small => ⟨inside, small⟩⟩
  exact ⟨self, self⟩

/-- Coincidence of isolated roots is symmetric. -/
theorem sameBox_symm {a b : SingletonBox} (h : SameBox a b) : SameBox b a := ⟨h.2, h.1⟩

private theorem approaches_trans {a b c : SingletonBox} (ab : Approaches a b) (bc : Approaches b c) :
    Approaches a c := by
  intro ε ep
  obtain ⟨t, tp, tail⟩ := bc ε ep
  obtain ⟨δ, dp, head⟩ := ab t tp
  exact ⟨δ, dp, fun z inside small => let mid := head z inside small; tail z mid.1 mid.2⟩

/-- Coincidence composes across different boxes and defining polynomials. -/
theorem sameBox_trans {a b c : SingletonBox} (ab : SameBox a b) (bc : SameBox b c) : SameBox a c :=
  ⟨approaches_trans ab.1 bc.1, approaches_trans bc.2 ab.2⟩

private theorem approaches_of_common {a b : SingletonBox} {g f t : CoefficientPolynomial} {box : Box}
    (af : ProductIdentity a.squarefree g f) (bf : ProductIdentity b.squarefree g t)
    (proper : box.Proper) (ic : BoundaryClearance g box) (inA : box.Refines a.box) (inB : box.Refines b.box)
    (nz : quadrupledBoxWinding g box ≠ 0) : Approaches a b := by
  let gc := a.owner.clearance.ofFactor af
  have positive := Exact.winding_ge_four_of_nested (outer := a.box) proper ic gc inA nz
  have gn : quadrupledBoxWinding g a.box ≠ 0 := by omega0
  intro ε ep
  obtain ⟨κ, kp, scale⟩ := Exact.product_tolerance t b.box ep
  let limit := min κ (min ic.bound gc.bound)
  have pos : 0 < limit := Fraction.Order.Basic.lt_min kp (Fraction.Order.Basic.lt_min ic.positive gc.positive)
  obtain ⟨δ, dp, factor⟩ := Exact.factor_tolerance a.proper a.owner.clearance a.singleton af gn pos
  refine ⟨δ, dp, fun z inside small => ?_⟩
  have gsmall := factor z inside.contains small
  have atBoth := gsmall.trans_le (Fraction.Order.Basic.min_le_right _ _)
  have four := (Exact.factor_windings_of_nonzero a.proper a.owner.clearance a.singleton af gn).1
  have i := Exact.inside_nested_of_small_residual proper ic gc inA nz four inside.contains
    (atBoth.trans_le (Fraction.Order.Basic.min_le_left _ _)) (atBoth.trans_le (Fraction.Order.Basic.min_le_right _ _))
  have bi : b.box.StrictContains z :=
    ⟨inB.1.trans_lt i.1, i.2.1.trans_le inB.2.1, inB.2.2.1.trans_lt i.2.2.1, i.2.2.2.trans_le inB.2.2.2⟩
  exact ⟨bi, (congrArg Canonical.normSq (eval_factorization bf z)).trans_lt
    (scale z bi.contains _ (gsmall.trans_le (Fraction.Order.Basic.min_le_left _ _)))⟩

private theorem overlap_of_approaches {a b : SingletonBox} (h : Approaches a b) : Overlap a.box b.box := by
  obtain ⟨δ, dp, transfer⟩ := h 1 (by decide)
  obtain ⟨z, inside, small⟩ := Exact.exists_small_residual a.proper a.owner.clearance a.winding_ne_zero dp
  exact overlap_of_inside inside (transfer z inside small).1

private theorem common_winding {a b : SingletonBox} (overlap : Overlap a.box b.box) :
    let common := quadrupledBoxWinding (Dense.Gaussian.GCD.extendedGCD a.squarefree b.squarefree).gcd
      (overlapBox overlap) ≠ 0
    (Approaches a b → common) ∧ (common → SameBox a b) := by
  dsimp only
  let d := Dense.Gaussian.GCD.extendedGCD a.squarefree b.squarefree
  have af := factorizationOfCandidateEvals a.squarefree d.gcd d.pFactor (fun z _ => d.pIdentity z)
  have bf := factorizationOfCandidateEvals b.squarefree d.gcd d.qFactor (fun z _ => d.qIdentity z)
  have fits := overlapBox_refines overlap
  let clear : BoundaryClearance d.gcd (overlapBox overlap) :=
    Clearance.Box.Boundary.Intersection.BoxClearance.BoundaryClearance.intersection
      (a.owner.clearance.ofFactor af) (b.owner.clearance.ofFactor bf) fits.1 fits.2
  have proper : (overlapBox overlap).Proper := overlap
  constructor
  · intro approaches
    apply (Exact.gcd_winding_iff a.squarefree b.squarefree proper clear).mpr
    intro ε ep
    obtain ⟨δ, dp, transfer⟩ := approaches ε ep
    obtain ⟨z, ai, small⟩ := Exact.exists_small_residual a.proper a.owner.clearance a.winding_ne_zero
      (Fraction.Order.Basic.lt_min dp ep)
    have bi := transfer z ai (small.trans_le (Fraction.Order.Basic.min_le_left _ _))
    exact ⟨z, inside_overlapBox overlap ai bi.1, small.trans_le (Fraction.Order.Basic.min_le_right _ _), bi.2⟩
  · intro nz
    exact ⟨approaches_of_common af bf proper clear fits.1 fits.2 nz,
      approaches_of_common bf af proper clear fits.2 fits.1 nz⟩

/-- One direction of residual transfer already characterizes equality of singleton boxes.
Arbitrarily small common samples force nonzero gcd winding on the intersection, hence transfer in both directions. -/
theorem sameBox_iff_approaches {a b : SingletonBox} : SameBox a b ↔ Approaches a b :=
  ⟨And.left, fun h => let cert := common_winding (overlap_of_approaches h); cert.2 (cert.1 h)⟩

/-- Decide coincidence by four rational bound comparisons and a single gcd winding on their proper intersection. -/
def sameBoxDecide (a b : SingletonBox) : Decidable (SameBox a b) :=
  if h : Overlap a.box b.box then
    if hit : quadrupledBoxWinding (Dense.Gaussian.GCD.extendedGCD a.squarefree b.squarefree).gcd (overlapBox h) ≠ 0 then
      isTrue ((common_winding h).2 hit)
    else isFalse (fun same => hit ((common_winding h).1 same.1))
  else isFalse (fun same => h (overlap_of_approaches same.1))

instance (a b : SingletonBox) : Decidable (SameBox a b) := sameBoxDecide a b

private theorem zero_iff_common (a : SingletonBox) (q : CoefficientPolynomial) :
    a.isZeroAt q = true ↔ Exact.CommonResidual a.squarefree q a.box := by
  let d := Dense.Gaussian.GCD.extendedGCD a.squarefree q
  have factor := factorizationOfCandidateEvals a.squarefree d.gcd d.pFactor (fun z _ => d.pIdentity z)
  have spec := Exact.gcd_winding_iff a.squarefree q a.proper (a.owner.clearance.ofFactor factor)
  apply (a.isZeroAt_iff_winding q).trans
  exact ⟨fun four => spec.mp (fun zero => (by decide : (4 : Int) ≠ 0) (four.symm.trans zero)),
    fun common => (Exact.factor_windings_of_nonzero a.proper a.owner.clearance a.singleton factor (spec.mpr common)).1⟩

private theorem transfer_common {a b : SingletonBox} (h : Approaches a b) {q : CoefficientPolynomial}
    (common : Exact.CommonResidual a.squarefree q a.box) : Exact.CommonResidual b.squarefree q b.box := by
  intro ε ep
  obtain ⟨δ, dp, transfer⟩ := h ε ep
  obtain ⟨z, inside, l, r⟩ := common _ (Fraction.Order.Basic.lt_min dp ep)
  have pair := transfer z inside (l.trans_le (Fraction.Order.Basic.min_le_left _ _))
  exact ⟨z, pair.1, pair.2, r.trans_le (Fraction.Order.Basic.min_le_right _ _)⟩

/-- Coincident boxes give identical zero tests for every Gaussian polynomial. -/
theorem isZeroAt_congr {a b : SingletonBox} (same : SameBox a b) (q : CoefficientPolynomial) :
    a.isZeroAt q = b.isZeroAt q := by
  have iff := ((zero_iff_common a q).trans ⟨transfer_common same.1, transfer_common same.2⟩).trans
    (zero_iff_common b q).symm
  cases ha : a.isZeroAt q <;> cases hb : b.isZeroAt q
  · rfl
  · cases ha.symm.trans (iff.mpr hb)
  · cases hb.symm.trans (iff.mp ha)
  · rfl

/-- Every singleton box vanishes on its own squarefree representative. -/
theorem isZeroAt_squarefree (b : SingletonBox) : b.isZeroAt b.squarefree = true := by
  apply (zero_iff_common b b.squarefree).mpr
  intro ε ep
  obtain ⟨z, inside, small⟩ := Exact.exists_small_residual b.proper b.owner.clearance b.winding_ne_zero ep
  exact ⟨z, inside, small, small⟩

/-- Every singleton box vanishes on its own defining polynomial. -/
theorem isZeroAt_self (b : SingletonBox) : b.isZeroAt b.poly = true := by
  apply (zero_iff_common b b.poly).mpr
  intro ε ep
  obtain ⟨κ, kp, scale⟩ := Exact.product_tolerance b.radical.cofactor b.box ep
  obtain ⟨z, inside, small⟩ := Exact.exists_small_residual b.proper b.owner.clearance b.winding_ne_zero
    (Fraction.Order.Basic.lt_min ep kp)
  refine ⟨z, inside, small.trans_le (Fraction.Order.Basic.min_le_left _ _), ?_⟩
  exact (congrArg Canonical.normSq (eval_factorization b.radical.divides z)).trans_lt
    (scale z inside.contains _ (small.trans_le (Fraction.Order.Basic.min_le_right _ _)))

/-- A nested singleton box for the same squarefree representative isolates the same root. -/
theorem sameBox_of_refines {a b : SingletonBox} (sameRad : a.squarefree = b.squarefree)
    (fits : a.box.Refines b.box) : SameBox a b := by
  apply sameBox_iff_approaches.mpr
  intro ε ep
  refine ⟨ε, ep, fun z inside small => ?_⟩
  exact ⟨⟨fits.1.trans_lt inside.1, inside.2.1.trans_le fits.2.1,
    fits.2.2.1.trans_lt inside.2.2.1, inside.2.2.2.trans_le fits.2.2.2⟩, sameRad ▸ small⟩

end Purelib.RootIsolation.Winding.BoxCut.SingletonBox

end
