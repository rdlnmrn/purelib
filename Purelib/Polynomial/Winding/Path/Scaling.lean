module

public import Purelib.Polynomial.Winding.Path
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Product
import Purelib.Tactic.Ring

/-! Endpoint corrections for constant complex scaling of a polynomial path. -/

public section

namespace Purelib.Polynomial.Winding.Path

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_pos)
open Dense.Basic (DensePolynomial)
open Dense.Rational.CauchyIndex.Basic (cauchyIndex2_constants cauchyIndex2_eq_of_eval_eq)
open Dense.Rational.Pair.Product (eval_productReal eval_productImag)

namespace ClearEdge

private def constantOn (e : ClearEdge) (s : Canonical) (nz : s ≠ 0) : ClearEdge where
  realPart := DensePolynomial.constant s.re
  imagPart := DensePolynomial.constant s.im
  lower := e.lower
  upper := e.upper
  proper := e.proper
  forward := e.forward
  clearance := ⟨normSq s, normSq_pos nz, fun t _ => by
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    exact Rat.Fraction.Order.Basic.le_refl (normSq s)⟩

/-- A fixed nonzero Gaussian factor changes the raw index by the difference of its two vertex corrections. -/
theorem rawIndex_scaled (e f : ClearEdge) (s : Canonical) (nz : s ≠ 0) (lo : e.lower = f.lower)
    (hi : e.upper = f.upper) (dir : e.forward = f.forward) (read : ∀ t, f.evalAt t = e.evalAt t * s) :
    f.rawIndex = e.rawIndex - productVertexCorrection e.startVal s + productVertexCorrection e.stopVal s := by
  let c := constantOn e s nz
  let prod := e.mul c rfl rfl rfl
  have value (t : Rational) : c.evalAt t = s := by
    apply Gaussian.Basic.ext <;> exact DensePolynomial.eval_constant _ _
  have rp (t : Rational) : prod.evalAt t = e.evalAt t * s := by
    rw [← value t]
    apply Gaussian.Basic.ext
    · exact eval_productReal _ _ _ _ _
    · exact eval_productImag _ _ _ _ _
  have same : f.rawIndex = prod.rawIndex := by
    unfold rawIndex
    have a : f.startParam = prod.startParam := by
      change f.startParam = e.startParam
      unfold startParam; rw [lo, hi, dir]
    have b : f.stopParam = prod.stopParam := by
      change f.stopParam = e.stopParam
      unfold stopParam; rw [lo, hi, dir]
    rw [a, b]
    exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _
      (fun t => congrArg Canonical.re ((read t).trans (rp t).symm))
      (fun t => congrArg Canonical.im ((read t).trans (rp t).symm))
  have zero : c.rawIndex = 0 := cauchyIndex2_constants s.re s.im c.startParam c.stopParam
  have prodEq := e.mul_rawIndex c rfl rfl rfl
  rw [zero, add_zero, show c.startVal = s from value _, show c.stopVal = s from value _] at prodEq
  exact same.trans prodEq

end ClearEdge

/-- Every target edge has the source evaluation multiplied by the same Gaussian scalar. -/
@[expose] def SyncChains.Scaled (s : Canonical) :
    {a b c d : Canonical} → {first : ClearChain a b} → {second : ClearChain c d} → SyncChains first second → Prop
  | _, _, _, _, _, _, .nil _ _ => True
  | _, _, _, _, _, _, .cons (e1 := e) (e2 := f) _ _ _ tail =>
    (∀ t : Rational, f.evalAt t = e.evalAt t * s) ∧ tail.Scaled s

/-- The intermediate vertex corrections cancel along an entire synchronized chain. -/
theorem SyncChains.scaled_rawIndex {a b c d : Canonical} {first : ClearChain a b} {second : ClearChain c d}
    (sync : SyncChains first second) (s : Canonical) (nz : s ≠ 0) (scaled : sync.Scaled s) :
    second.rawIndex = first.rawIndex - ClearEdge.productVertexCorrection a s +
      ClearEdge.productVertexCorrection b s := by
  induction sync with
  | nil => change (0 : Int) = 0 - _ + _; ring1
  | @cons a b c d e f ea fc rest tail lo hi dir other ih =>
    have edge := e.rawIndex_scaled f s nz lo hi dir scaled.1
    have after := ih scaled.2
    rw [ea] at edge
    change f.rawIndex + tail.rawIndex = (e.rawIndex + rest.rawIndex) - _ + _
    rw [edge, after]
    ring1

/-- Constant complex scaling preserves the winding of a closed polynomial loop in any orientation. -/
theorem ClosedLoop.scaled_winding {first second : ClosedLoop} (sync : SyncChains first.chain second.chain)
    (s : Canonical) (nz : s ≠ 0) (scaled : sync.Scaled s) : second.winding = first.winding := by
  apply ClosedLoop.winding_eq_of_rawWinding_eq
  have eq := sync.scaled_rawIndex s nz scaled
  change second.chain.rawIndex = first.chain.rawIndex
  rw [eq]
  ring1

end Purelib.Polynomial.Winding.Path
