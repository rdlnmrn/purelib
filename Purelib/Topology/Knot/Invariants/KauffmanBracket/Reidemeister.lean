module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Diagram.Reidemeister
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Tactic.QuotientFreeOmega

/-!
# Reidemeister I and II invariance of the Kauffman bracket

Proves the exact transformation laws of the state-sum Kauffman bracket under Reidemeister I
(`addCurlOnEdge`, `addCurlOnCircle`) and Reidemeister II (`addBigon`, `addBigonTwoCircles`).
-/

namespace Purelib.Topology.Knot.Invariants.KauffmanBracket.Reidemeister

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits
open Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle

public section

/-! ## Reidemeister I invariance -/

/-- Reidemeister I curl on an existing edge `e` changes `stateCircles` by `+1` (oriented) or `0` (unoriented). -/
private theorem addCurlOnEdge_stateCircles (D : LinkDiagram) (e : Fin (2 * D.crossings))
    (sign : CrossingSign) (s : Fin D.crossings → Bool) (b : Bool) :
    stateCircles (addCurlOnEdge D e sign) (snocBool s b) =
      stateCircles D s + if isOrientedSmoothing sign b then 1 else 0 := by
  let D' := addCurlOnEdge D e sign
  let s' : Fin D'.crossings → Bool := snocBool s b
  let n := D.crossings
  have hn : n = D.crossings := rfl
  have hCross : D'.crossings = n + 1 := rfl
  have hSgnOld : ∀ c : Fin n, D'.signs ⟨c.val, by have := c.isLt; omega0⟩ = D.signs c := fun c =>
    dite_eq_left c.isLt
  have hSgnNew : D'.signs ⟨n, by omega0⟩ = sign := dite_eq_right (Nat.lt_irrefl n)
  have hSOld : ∀ c : Fin n, s' ⟨c.val, by have := c.isLt; omega0⟩ = s c := fun c =>
    dite_eq_left c.isLt
  have hSNew : s' ⟨n, by omega0⟩ = b := dite_eq_right (Nat.lt_irrefl n)
  let emb (x : Fin (4 * n)) : Fin (4 * D'.crossings) := ⟨x.val, by have := x.isLt; omega0⟩
  have hSmoothOld : ∀ x : Fin (4 * n), smoothInvFwd D' s' (emb x) = emb (smoothInvFwd D s x) := by
    intro x
    let c : Fin n := ⟨x.val / 4, by have := x.isLt; omega0⟩
    let r := x.val % 4
    have hr : r < 4 := by omega0
    have hxEq : x = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
      Fin.ext (by change x.val = 4 * (x.val / 4) + x.val % 4; omega0)
    rw [hxEq]
    apply Fin.ext
    have h1 := smoothInvFwd_eval D' s' ⟨c.val, by have := c.isLt; omega0⟩ r hr
    have h2 := smoothInvFwd_eval D s c r hr
    change (smoothInvFwd D' s' ⟨4 * c.val + r, _⟩).val = (smoothInvFwd D s ⟨4 * c.val + r, _⟩).val
    rw [h1, h2, hSgnOld c, hSOld c]
  have hSmoothNew : ∀ r : Nat, (hr : r < 4) →
      smoothInvFwd D' s' ⟨4 * n + r, by omega0⟩ =
        ⟨4 * n + smoothOffset (isOrientedSmoothing sign b) r, by
          have := smoothOffset_lt (isOrientedSmoothing sign b) r; omega0⟩ := by
    intro r hr
    apply Fin.ext
    have h1 := smoothInvFwd_eval D' s' ⟨n, by omega0⟩ r hr
    rw [h1, hSgnNew, hSNew]
  let hOutE : Fin (4 * n) := outHalf e
  let hInGE : Fin (4 * n) := inHalf (D.glue.forward e)
  have hEdgeNew0 : edgeInvFwd D' ⟨4 * n + 0, by omega0⟩ = emb hOutE := by
    have hIn : (⟨4 * n + 0, by omega0⟩ : Fin (4 * D'.crossings)) =
      inHalf (⟨2 * n, by omega0⟩ : Fin (2 * D'.crossings)) :=
      Fin.ext (by change 4 * n + 0 = 2 * (2 * n); omega0)
    rw [hIn, edgeInvFwd_in]
    apply Fin.ext
    change 2 * (spliceTwoBwd D.glue e ⟨2 * n, by omega0⟩).val + 1 = 2 * e.val + 1
    unfold spliceTwoBwd
    rw [dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
  have hEdgeNew1 : edgeInvFwd D' ⟨4 * n + 1, by omega0⟩ = ⟨4 * n + 2, by omega0⟩ := by
    have hOut : (⟨4 * n + 1, by omega0⟩ : Fin (4 * D'.crossings)) =
      outHalf (⟨2 * n, by omega0⟩ : Fin (2 * D'.crossings)) :=
      Fin.ext (by change 4 * n + 1 = 2 * (2 * n) + 1; omega0)
    rw [hOut, edgeInvFwd_out]
    apply Fin.ext
    change 2 * (spliceTwoFwd D.glue e ⟨2 * n, by omega0⟩).val = 4 * n + 2
    unfold spliceTwoFwd
    rw [dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
    change 2 * (2 * n + 1) = 4 * n + 2; omega0
  have hEdgeNew2 : edgeInvFwd D' ⟨4 * n + 2, by omega0⟩ = ⟨4 * n + 1, by omega0⟩ := by
    have hIn : (⟨4 * n + 2, by omega0⟩ : Fin (4 * D'.crossings)) =
      inHalf (⟨2 * n + 1, by omega0⟩ : Fin (2 * D'.crossings)) :=
      Fin.ext (by change 4 * n + 2 = 2 * (2 * n + 1); omega0)
    rw [hIn, edgeInvFwd_in]
    apply Fin.ext
    change 2 * (spliceTwoBwd D.glue e ⟨2 * n + 1, by omega0⟩).val + 1 = 4 * n + 1
    unfold spliceTwoBwd
    rw [dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)), ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)]
    change 2 * (2 * n) + 1 = 4 * n + 1; omega0
  have hEdgeNew3 : edgeInvFwd D' ⟨4 * n + 3, by omega0⟩ = emb hInGE := by
    have hOut : (⟨4 * n + 3, by omega0⟩ : Fin (4 * D'.crossings)) =
      outHalf (⟨2 * n + 1, by omega0⟩ : Fin (2 * D'.crossings)) :=
      Fin.ext (by change 4 * n + 3 = 2 * (2 * n + 1) + 1; omega0)
    rw [hOut, edgeInvFwd_out]
    apply Fin.ext
    change 2 * (spliceTwoFwd D.glue e ⟨2 * n + 1, by omega0⟩).val = 2 * (D.glue.forward e).val
    unfold spliceTwoFwd
    rw [dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)), ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)]
  have hEdgeOutE : edgeInvFwd D' (emb hOutE) = ⟨4 * n + 0, by omega0⟩ := by
    rw [← hEdgeNew0, edgeInvFwd_inv]
  have hEdgeInGE : edgeInvFwd D' (emb hInGE) = ⟨4 * n + 3, by omega0⟩ := by
    rw [← hEdgeNew3, edgeInvFwd_inv]
  have hEdgeOld : ∀ x : Fin (4 * n), x ≠ hOutE → x ≠ hInGE →
      edgeInvFwd D' (emb x) = emb (edgeInvFwd D x) := by
    intro x hNe1 hNe2
    let p : Fin (2 * n) := ⟨x.val / 2, by have := x.isLt; omega0⟩
    by_cases hEven : x.val % 2 = 0
    · have hxIn : x = inHalf p := Fin.ext (by change x.val = 2 * (x.val / 2); omega0)
      have hpNe : p.val ≠ (D.glue.forward e).val := fun hEq => hNe2 (hxIn.trans (congrArg inHalf (Fin.ext hEq)))
      rw [hxIn]
      have hEmbIn : emb (inHalf p) = inHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) := Fin.ext rfl
      rw [hEmbIn, edgeInvFwd_in, edgeInvFwd_in]
      apply Fin.ext
      change 2 * (spliceTwoBwd D.glue e ⟨p.val, by have := p.isLt; omega0⟩).val + 1 =
        2 * (D.glue.backward p).val + 1
      unfold spliceTwoBwd
      rw [dite_eq_left p.isLt, ite_eq_right hpNe]
    · have hxOut : x = outHalf p := Fin.ext (by change x.val = 2 * (x.val / 2) + 1; omega0)
      have hpNe : p.val ≠ e.val := fun hEq => hNe1 (hxOut.trans (congrArg outHalf (Fin.ext hEq)))
      rw [hxOut]
      have hEmbOut : emb (outHalf p) =
        outHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) := Fin.ext rfl
      rw [hEmbOut, edgeInvFwd_out, edgeInvFwd_out]
      apply Fin.ext
      change 2 * (spliceTwoFwd D.glue e ⟨p.val, by have := p.isLt; omega0⟩).val =
        2 * (D.glue.forward p).val
      unfold spliceTwoFwd
      rw [dite_eq_left p.isLt, ite_eq_right hpNe]
  let f := stateStep D s
  let f' := stateStep D' s'
  have hStepOld : ∀ x : Fin (4 * n), x ≠ hOutE → x ≠ hInGE → f'.forward (emb x) = emb (f.forward x) := by
    intro x h1 h2
    change smoothInvFwd D' s' (edgeInvFwd D' (emb x)) = emb (smoothInvFwd D s (edgeInvFwd D x))
    rw [hEdgeOld x h1 h2, hSmoothOld]
  have hStepNew0_to_old : f'.forward ⟨4 * n + 0, by omega0⟩ = emb (f.forward hInGE) := by
    change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 0, _⟩) =
      emb (smoothInvFwd D s (edgeInvFwd D (inHalf (D.glue.forward e))))
    rw [hEdgeNew0, hSmoothOld, edgeInvFwd_in, D.glue.backward_forward]
  have hStepNew3_to_old : f'.forward ⟨4 * n + 3, by omega0⟩ = emb (f.forward hOutE) := by
    change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 3, _⟩) = emb (smoothInvFwd D s (edgeInvFwd D (outHalf e)))
    rw [hEdgeNew3, hSmoothOld, edgeInvFwd_out]
  cases hOri : isOrientedSmoothing sign b with
  | true =>
      rw [ite_eq_left rfl]
      have hStepOutE : f'.forward (emb hOutE) = ⟨4 * n + 3, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' (emb hOutE)) = _
        rw [hEdgeOutE, hSmoothNew 0 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 0 = 4 * n + 3; rw [hOri]; rfl
      have hStepInGE : f'.forward (emb hInGE) = ⟨4 * n + 0, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' (emb hInGE)) = _
        rw [hEdgeInGE, hSmoothNew 3 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 3 = 4 * n + 0; rw [hOri]; rfl
      have hStepNew1 : f'.forward ⟨4 * n + 1, by omega0⟩ = ⟨4 * n + 1, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 1, _⟩) = _
        rw [hEdgeNew1, hSmoothNew 2 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 2 = 4 * n + 1; rw [hOri]; rfl
      have hStepNew2 : f'.forward ⟨4 * n + 2, by omega0⟩ = ⟨4 * n + 2, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 2, _⟩) = _
        rw [hEdgeNew2, hSmoothNew 1 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 1 = 4 * n + 2; rw [hOri]; rfl
      let B : OrbitBridge f f' 0 2 :=
        { toTwo := fun x => Sum.inl (emb x)
          toOne := fun y =>
            if h : y.val < 4 * n then Sum.inl ⟨y.val, h⟩
            else if y.val = 4 * n + 0 then Sum.inl (f.forward hInGE)
            else if y.val = 4 * n + 3 then Sum.inl (f.forward hOutE)
            else if y.val = 4 * n + 1 then Sum.inr ⟨0, by decide⟩
            else Sum.inr ⟨1, by decide⟩
          rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          rep₂ := fun k => if k.val = 0 then ⟨4 * n + 1, by omega0⟩ else ⟨4 * n + 2, by omega0⟩
          toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          toOne_rep₂ := fun k => by
            by_cases hk : k.val = 0
            · rw [ite_eq_left hk]
              rw [dite_eq_right (by omega0 : ¬ (4 * n + 1 < 4 * n)),
                  ite_eq_right (by omega0 : 4 * n + 1 ≠ 4 * n + 0),
                  ite_eq_right (by omega0 : 4 * n + 1 ≠ 4 * n + 3),
                  ite_eq_left rfl]
              exact congrArg Sum.inr (Fin.ext hk.symm)
            · have hk1 : k.val = 1 := by have := k.isLt; omega0
              rw [ite_eq_right hk]
              rw [dite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n)),
                  ite_eq_right (by omega0 : 4 * n + 2 ≠ 4 * n + 0),
                  ite_eq_right (by omega0 : 4 * n + 2 ≠ 4 * n + 3),
                  ite_eq_right (by omega0 : 4 * n + 2 ≠ 4 * n + 1)]
              exact congrArg Sum.inr (Fin.ext hk1.symm)
          step₁ := fun x => by
            refine ⟨emb (f.forward x), rfl, ?_⟩
            by_cases h1 : x = hOutE
            · subst h1; refine ⟨2, ?_⟩
              change f'.forward (f'.forward (emb hOutE)) = _
              rw [hStepOutE, hStepNew3_to_old]
            · by_cases h2 : x = hInGE
              · subst h2; refine ⟨2, ?_⟩
                change f'.forward (f'.forward (emb hInGE)) = _
                rw [hStepInGE, hStepNew0_to_old]
              · exact ⟨1, hStepOld x h1 h2⟩
          step₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · let x : Fin (4 * n) := ⟨y.val, hy⟩
              have hyEq : y = emb x := Fin.ext rfl
              rw [hyEq, dite_eq_left hy]
              by_cases h1 : x = hOutE
              · refine ⟨f.forward x, ?_, 1, rfl⟩
                rw [h1, hStepOutE, dite_eq_right (by omega0 : ¬ (4 * n + 3 < 4 * n)),
                    ite_eq_right (by omega0 : 4 * n + 3 ≠ 4 * n + 0), ite_eq_left rfl]
              · by_cases h2 : x = hInGE
                · refine ⟨f.forward x, ?_, 1, rfl⟩
                  rw [h2, hStepInGE, dite_eq_right (by omega0 : ¬ (4 * n + 0 < 4 * n)), ite_eq_left rfl]
                · refine ⟨f.forward x, ?_, 1, rfl⟩
                  rw [hStepOld x h1 h2, dite_eq_left (f.forward x).isLt]
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 4 * n + 0
              · have hyEq : y = ⟨4 * n + 0, by omega0⟩ := Fin.ext h0
                rw [ite_eq_left h0, hyEq, hStepNew0_to_old]
                exact ⟨f.forward hInGE, dite_eq_left (f.forward hInGE).isLt, 0, rfl⟩
              · rw [ite_eq_right h0]
                by_cases h3 : y.val = 4 * n + 3
                · have hyEq : y = ⟨4 * n + 3, by omega0⟩ := Fin.ext h3
                  rw [ite_eq_left h3, hyEq, hStepNew3_to_old]
                  exact ⟨f.forward hOutE, dite_eq_left (f.forward hOutE).isLt, 0, rfl⟩
                · rw [ite_eq_right h3]
                  by_cases h1 : y.val = 4 * n + 1
                  · have hyEq : y = ⟨4 * n + 1, by omega0⟩ := Fin.ext h1
                    rw [ite_eq_left h1, hyEq, hStepNew1,
                        dite_eq_right (by omega0 : ¬ (4 * n + 1 < 4 * n)),
                        ite_eq_right (by omega0 : 4 * n + 1 ≠ 4 * n + 0),
                        ite_eq_right (by omega0 : 4 * n + 1 ≠ 4 * n + 3), ite_eq_left rfl]
                  · have h2 : y.val = 4 * n + 2 := by have := y.isLt; omega0
                    have hyEq : y = ⟨4 * n + 2, by omega0⟩ := Fin.ext h2
                    rw [ite_eq_right h1, hyEq, hStepNew2,
                        dite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n)),
                        ite_eq_right (by omega0 : 4 * n + 2 ≠ 4 * n + 0),
                        ite_eq_right (by omega0 : 4 * n + 2 ≠ 4 * n + 3),
                        ite_eq_right (by omega0 : 4 * n + 2 ≠ 4 * n + 1)]
          round₁ := fun x => ⟨x, dite_eq_left x.isLt, 0, rfl⟩
          round₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · rw [dite_eq_left hy]; exact ⟨y, rfl, 0, rfl⟩
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 4 * n + 0
              · have hyEq : y = ⟨4 * n + 0, by omega0⟩ := Fin.ext h0
                rw [ite_eq_left h0, hyEq]
                exact ⟨emb (f.forward hInGE), rfl, 1, hStepNew0_to_old⟩
              · rw [ite_eq_right h0]
                by_cases h3 : y.val = 4 * n + 3
                · have hyEq : y = ⟨4 * n + 3, by omega0⟩ := Fin.ext h3
                  rw [ite_eq_left h3, hyEq]
                  exact ⟨emb (f.forward hOutE), rfl, 1, hStepNew3_to_old⟩
                · rw [ite_eq_right h3]
                  by_cases h1 : y.val = 4 * n + 1
                  · have hyEq : y = ⟨4 * n + 1, by omega0⟩ := Fin.ext h1
                    rw [ite_eq_left h1, hyEq]; exact ⟨0, rfl⟩
                  · have h2 : y.val = 4 * n + 2 := by have := y.isLt; omega0
                    have hyEq : y = ⟨4 * n + 2, by omega0⟩ := Fin.ext h2
                    rw [ite_eq_right h1, hyEq]; exact ⟨0, rfl⟩ }
      have hC := stateCircles_of_bridge (L₁ := 0) (L₂ := 1) B
      change stateCircles D' s' = stateCircles D s + 1
      omega0
  | false =>
      rw [ite_eq_right (by decide : false ≠ true), Nat.add_zero]
      have hStepOutE : f'.forward (emb hOutE) = ⟨4 * n + 2, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' (emb hOutE)) = _
        rw [hEdgeOutE, hSmoothNew 0 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 0 = 4 * n + 2; rw [hOri]; rfl
      have hStepNew2 : f'.forward ⟨4 * n + 2, by omega0⟩ = ⟨4 * n + 3, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 2, _⟩) = _
        rw [hEdgeNew2, hSmoothNew 1 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 1 = 4 * n + 3; rw [hOri]; rfl
      have hStepInGE : f'.forward (emb hInGE) = ⟨4 * n + 1, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' (emb hInGE)) = _
        rw [hEdgeInGE, hSmoothNew 3 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 3 = 4 * n + 1; rw [hOri]; rfl
      have hStepNew1 : f'.forward ⟨4 * n + 1, by omega0⟩ = ⟨4 * n + 0, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 1, _⟩) = _
        rw [hEdgeNew1, hSmoothNew 2 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 2 = 4 * n + 0; rw [hOri]; rfl
      let B : OrbitBridge f f' 0 0 :=
        { toTwo := fun x => Sum.inl (emb x)
          toOne := fun y =>
            if h : y.val < 4 * n then Sum.inl ⟨y.val, h⟩
            else if y.val = 4 * n + 0 || y.val = 4 * n + 1 then Sum.inl (f.forward hInGE)
            else Sum.inl (f.forward hOutE)
          rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          toOne_rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          step₁ := fun x => by
            refine ⟨emb (f.forward x), rfl, ?_⟩
            by_cases h1 : x = hOutE
            · subst h1; refine ⟨3, ?_⟩
              change f'.forward (f'.forward (f'.forward (emb hOutE))) = _
              rw [hStepOutE, hStepNew2, hStepNew3_to_old]
            · by_cases h2 : x = hInGE
              · subst h2; refine ⟨3, ?_⟩
                change f'.forward (f'.forward (f'.forward (emb hInGE))) = _
                rw [hStepInGE, hStepNew1, hStepNew0_to_old]
              · exact ⟨1, hStepOld x h1 h2⟩
          step₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · let x : Fin (4 * n) := ⟨y.val, hy⟩
              have hyEq : y = emb x := Fin.ext rfl
              rw [hyEq, dite_eq_left hy]
              by_cases h1 : x = hOutE
              · refine ⟨f.forward x, ?_, 1, rfl⟩
                rw [h1, hStepOutE, dite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n)),
                    ite_eq_right (by
                      rw [decide_eq_false (by omega0 : 4 * n + 2 ≠ 4 * n + 0),
                          decide_eq_false (by omega0 : 4 * n + 2 ≠ 4 * n + 1)]; decide)]
              · by_cases h2 : x = hInGE
                · refine ⟨f.forward x, ?_, 1, rfl⟩
                  rw [h2, hStepInGE, dite_eq_right (by omega0 : ¬ (4 * n + 1 < 4 * n)),
                      ite_eq_left (by
                        have hB : decide (4 * n + 1 = 4 * n + 1) = true := decide_eq_true rfl
                        rw [hB]; cases decide (4 * n + 1 = 4 * n + 0) <;> rfl)]
                · refine ⟨f.forward x, ?_, 1, rfl⟩
                  rw [hStepOld x h1 h2, dite_eq_left (f.forward x).isLt]
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 4 * n + 0
              · have hyEq : y = ⟨4 * n + 0, by omega0⟩ := Fin.ext h0
                have hCond : (decide (y.val = 4 * n + 0) || decide (y.val = 4 * n + 1)) = true := by
                  rw [decide_eq_true h0]; rfl
                rw [ite_eq_left hCond, hyEq, hStepNew0_to_old]
                exact ⟨f.forward hInGE, dite_eq_left (f.forward hInGE).isLt, 0, rfl⟩
              · by_cases h1 : y.val = 4 * n + 1
                · have hyEq : y = ⟨4 * n + 1, by omega0⟩ := Fin.ext h1
                  have hCond : (decide (y.val = 4 * n + 0) || decide (y.val = 4 * n + 1)) = true := by
                    rw [decide_eq_true h1]; cases decide (y.val = 4 * n + 0) <;> rfl
                  rw [ite_eq_left hCond, hyEq, hStepNew1]
                  refine ⟨f.forward hInGE, ?_, 0, rfl⟩
                  rw [dite_eq_right (by omega0 : ¬ (4 * n + 0 < 4 * n)),
                      ite_eq_left (by rw [decide_eq_true rfl]; rfl)]
                · have hCond : (decide (y.val = 4 * n + 0) || decide (y.val = 4 * n + 1)) ≠ true := by
                    rw [decide_eq_false h0, decide_eq_false h1]; decide
                  rw [ite_eq_right hCond]
                  by_cases h2 : y.val = 4 * n + 2
                  · have hyEq : y = ⟨4 * n + 2, by omega0⟩ := Fin.ext h2
                    rw [hyEq, hStepNew2]
                    refine ⟨f.forward hOutE, ?_, 0, rfl⟩
                    rw [dite_eq_right (by omega0 : ¬ (4 * n + 3 < 4 * n)),
                        ite_eq_right (by
                          rw [decide_eq_false (by omega0 : 4 * n + 3 ≠ 4 * n + 0),
                              decide_eq_false (by omega0 : 4 * n + 3 ≠ 4 * n + 1)]; decide)]
                  · have h3 : y.val = 4 * n + 3 := by have := y.isLt; omega0
                    have hyEq : y = ⟨4 * n + 3, by omega0⟩ := Fin.ext h3
                    rw [hyEq, hStepNew3_to_old]
                    exact ⟨f.forward hOutE, dite_eq_left (f.forward hOutE).isLt, 0, rfl⟩
          round₁ := fun x => ⟨x, dite_eq_left x.isLt, 0, rfl⟩
          round₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · rw [dite_eq_left hy]; exact ⟨y, rfl, 0, rfl⟩
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 4 * n + 0
              · have hyEq : y = ⟨4 * n + 0, by omega0⟩ := Fin.ext h0
                have hCond : (decide (y.val = 4 * n + 0) || decide (y.val = 4 * n + 1)) = true := by
                  rw [decide_eq_true h0]; rfl
                rw [ite_eq_left hCond, hyEq]
                exact ⟨emb (f.forward hInGE), rfl, 1, hStepNew0_to_old⟩
              · by_cases h1 : y.val = 4 * n + 1
                · have hyEq : y = ⟨4 * n + 1, by omega0⟩ := Fin.ext h1
                  have hCond : (decide (y.val = 4 * n + 0) || decide (y.val = 4 * n + 1)) = true := by
                    rw [decide_eq_true h1]; cases decide (y.val = 4 * n + 0) <;> rfl
                  rw [ite_eq_left hCond, hyEq]
                  refine ⟨emb (f.forward hInGE), rfl, 2, ?_⟩
                  change f'.forward (f'.forward ⟨4 * n + 1, _⟩) = _
                  rw [hStepNew1, hStepNew0_to_old]
                · have hCond : (decide (y.val = 4 * n + 0) || decide (y.val = 4 * n + 1)) ≠ true := by
                    rw [decide_eq_false h0, decide_eq_false h1]; decide
                  rw [ite_eq_right hCond]
                  by_cases h2 : y.val = 4 * n + 2
                  · have hyEq : y = ⟨4 * n + 2, by omega0⟩ := Fin.ext h2
                    rw [hyEq]
                    refine ⟨emb (f.forward hOutE), rfl, 2, ?_⟩
                    change f'.forward (f'.forward ⟨4 * n + 2, _⟩) = _
                    rw [hStepNew2, hStepNew3_to_old]
                  · have h3 : y.val = 4 * n + 3 := by have := y.isLt; omega0
                    have hyEq : y = ⟨4 * n + 3, by omega0⟩ := Fin.ext h3
                    rw [hyEq]
                    exact ⟨emb (f.forward hOutE), rfl, 1, hStepNew3_to_old⟩ }
      have hC := stateCircles_of_bridge (L₁ := 0) (L₂ := 0) B
      change stateCircles D' s' = stateCircles D s
      omega0

/-- Reidemeister I on an existing edge multiplies the Kauffman bracket by `(-A³)^{sign.weight}`. -/
theorem bracket_addCurlOnEdge (D : LinkDiagram) (e : Fin (2 * D.crossings)) (sign : CrossingSign) :
    bracket (addCurlOnEdge D e sign) = mul (negA3Pow sign.weight) (bracket D) := by
  have hPosC : 0 < D.crossings := by have := e.isLt; omega0
  unfold bracket
  change add (sumStates D.crossings (fun s => stateTerm (addCurlOnEdge D e sign) (snocBool s false)))
      (sumStates D.crossings (fun s => stateTerm (addCurlOnEdge D e sign) (snocBool s true))) =
    mul (negA3Pow sign.weight) (sumStates D.crossings (stateTerm D))
  rw [← sumStates_add, ← sumStates_mul_left]
  refine sumStates_congr (fun s => ?_)
  unfold stateTerm totalCircles
  have hTriv : (addCurlOnEdge D e sign).trivialCircles = D.trivialCircles := rfl
  have hCirc0 := addCurlOnEdge_stateCircles D e sign s false
  have hCirc1 := addCurlOnEdge_stateCircles D e sign s true
  have hExp0 : stateExp (D.crossings + 1) (snocBool s false) = stateExp D.crossings s + 1 := by
    rw [stateExp_snocBool, ite_eq_right (by decide : false ≠ true)]
  have hExp1 : stateExp (D.crossings + 1) (snocBool s true) = stateExp D.crossings s + (-1) := by
    rw [stateExp_snocBool, ite_eq_left rfl]
  have hTotPos : 0 < D.trivialCircles + stateCircles D s := by
    have := stateCircles_pos_of_crossings_pos D hPosC s; omega0
  change add
      (mul (varPow (stateExp (D.crossings + 1) (snocBool s false)))
        (pow kauffmanD ((addCurlOnEdge D e sign).trivialCircles +
          stateCircles (addCurlOnEdge D e sign) (snocBool s false) - 1)))
      (mul (varPow (stateExp (D.crossings + 1) (snocBool s true)))
        (pow kauffmanD ((addCurlOnEdge D e sign).trivialCircles +
          stateCircles (addCurlOnEdge D e sign) (snocBool s true) - 1))) = _
  rw [hTriv, hCirc0, hCirc1, hExp0, hExp1, ← varPow_mul (stateExp D.crossings s) 1,
      ← varPow_mul (stateExp D.crossings s) (-1)]
  cases sign with
  | positive =>
      have hSub : D.trivialCircles + (stateCircles D s + 1) - 1 = (D.trivialCircles + stateCircles D s - 1) + 1 := by
        omega0
      change add
          (mul (mul (varPow (stateExp D.crossings s)) (varPow 1))
            (pow kauffmanD (D.trivialCircles + (stateCircles D s + 1) - 1)))
          (mul (mul (varPow (stateExp D.crossings s)) (varPow (-1)))
            (pow kauffmanD (D.trivialCircles + (stateCircles D s + 0) - 1))) =
        mul (negA3Pow 1) (mul (varPow (stateExp D.crossings s)) (pow kauffmanD (D.trivialCircles +
          stateCircles D s - 1)))
      rw [hSub, Nat.add_zero (stateCircles D s), pow_succ]
      rw [mul_assoc (varPow (stateExp D.crossings s)) (varPow 1),
          ← mul_assoc (varPow 1) kauffmanD,
          mul_assoc (varPow (stateExp D.crossings s)) (varPow (-1)),
          ← mul_add, ← add_mul, kauffman_r1_pos,
          mul_comm (varPow (stateExp D.crossings s)) (mul (negA3Pow 1) _),
          mul_assoc (negA3Pow 1), mul_comm (pow kauffmanD _) (varPow _)]
  | negative =>
      have hSub : D.trivialCircles + (stateCircles D s + 1) - 1 = (D.trivialCircles + stateCircles D s - 1) + 1 := by
        omega0
      change add
          (mul (mul (varPow (stateExp D.crossings s)) (varPow 1))
            (pow kauffmanD (D.trivialCircles + (stateCircles D s + 0) - 1)))
          (mul (mul (varPow (stateExp D.crossings s)) (varPow (-1)))
            (pow kauffmanD (D.trivialCircles + (stateCircles D s + 1) - 1))) =
        mul (negA3Pow (-1)) (mul (varPow (stateExp D.crossings s)) (pow kauffmanD (D.trivialCircles +
          stateCircles D s - 1)))
      rw [hSub, Nat.add_zero (stateCircles D s), pow_succ]
      rw [mul_assoc (varPow (stateExp D.crossings s)) (varPow 1),
          mul_assoc (varPow (stateExp D.crossings s)) (varPow (-1)),
          ← mul_assoc (varPow (-1)) kauffmanD,
          ← mul_add, ← add_mul, kauffman_r1_neg,
          mul_comm (varPow (stateExp D.crossings s)) (mul (negA3Pow (-1)) _),
          mul_assoc (negA3Pow (-1)), mul_comm (pow kauffmanD _) (varPow _)]

/-- Reidemeister I curl on a crossing-free trivial circle changes `stateCircles` by `+2` (oriented) or `+1`
  (unoriented). -/
private theorem addCurlOnCircle_stateCircles (D : LinkDiagram) (hPos : 0 < D.trivialCircles)
    (sign : CrossingSign) (s : Fin D.crossings → Bool) (b : Bool) :
    stateCircles (addCurlOnCircle D hPos sign) (snocBool s b) =
      stateCircles D s + if isOrientedSmoothing sign b then 2 else 1 := by
  let D' := addCurlOnCircle D hPos sign
  let s' : Fin D'.crossings → Bool := snocBool s b
  let n := D.crossings
  have hn : n = D.crossings := rfl
  have hCross : D'.crossings = n + 1 := rfl
  have hSgnOld : ∀ c : Fin n, D'.signs ⟨c.val, by have := c.isLt; omega0⟩ = D.signs c := fun c =>
    dite_eq_left c.isLt
  have hSgnNew : D'.signs ⟨n, by omega0⟩ = sign := dite_eq_right (Nat.lt_irrefl n)
  have hSOld : ∀ c : Fin n, s' ⟨c.val, by have := c.isLt; omega0⟩ = s c := fun c =>
    dite_eq_left c.isLt
  have hSNew : s' ⟨n, by omega0⟩ = b := dite_eq_right (Nat.lt_irrefl n)
  let emb (x : Fin (4 * n)) : Fin (4 * D'.crossings) := ⟨x.val, by have := x.isLt; omega0⟩
  have hSmoothOld : ∀ x : Fin (4 * n), smoothInvFwd D' s' (emb x) = emb (smoothInvFwd D s x) := by
    intro x
    let c : Fin n := ⟨x.val / 4, by have := x.isLt; omega0⟩
    let r := x.val % 4
    have hr : r < 4 := by omega0
    have hxEq : x = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
      Fin.ext (by change x.val = 4 * (x.val / 4) + x.val % 4; omega0)
    rw [hxEq]
    apply Fin.ext
    rw [smoothInvFwd_eval D' s' ⟨c.val, by have := c.isLt; omega0⟩ r hr,
        smoothInvFwd_eval D s c r hr, hSgnOld c, hSOld c]
  have hSmoothNew : ∀ r : Nat, (hr : r < 4) →
      smoothInvFwd D' s' ⟨4 * n + r, by omega0⟩ =
        ⟨4 * n + smoothOffset (isOrientedSmoothing sign b) r,
          by have := smoothOffset_lt (isOrientedSmoothing sign b) r; omega0⟩ := by
    intro r hr
    apply Fin.ext
    rw [smoothInvFwd_eval D' s' ⟨n, by omega0⟩ r hr, hSgnNew, hSNew]
  have hEdgeOld : ∀ x : Fin (4 * n), edgeInvFwd D' (emb x) = emb (edgeInvFwd D x) := by
    intro x
    let p : Fin (2 * n) := ⟨x.val / 2, by have := x.isLt; omega0⟩
    by_cases hEven : x.val % 2 = 0
    · have hxIn : x = inHalf p := Fin.ext (by change x.val = 2 * (x.val / 2); omega0)
      rw [hxIn]
      have hEmbIn : emb (inHalf p) = inHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) := Fin.ext rfl
      rw [hEmbIn, edgeInvFwd_in, edgeInvFwd_in]
      apply Fin.ext
      change 2 * ((bijectionSum D.glue swap2).backward ⟨p.val, _⟩).val + 1 = 2 * (D.glue.backward p).val + 1
      unfold bijectionSum bijectionSumBwd
      dsimp only
      rw [dite_eq_left p.isLt]
    · have hxOut : x = outHalf p := Fin.ext (by change x.val = 2 * (x.val / 2) + 1; omega0)
      rw [hxOut]
      have hEmbOut : emb (outHalf p) =
        outHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) := Fin.ext rfl
      rw [hEmbOut, edgeInvFwd_out, edgeInvFwd_out]
      apply Fin.ext
      change 2 * ((bijectionSum D.glue swap2).forward ⟨p.val, _⟩).val = 2 * (D.glue.forward p).val
      unfold bijectionSum bijectionSumFwd
      dsimp only
      rw [dite_eq_left p.isLt]
  have hEdgeNew0 : edgeInvFwd D' ⟨4 * n + 0, by omega0⟩ = ⟨4 * n + 3, by omega0⟩ := by
    have hIn : (⟨4 * n + 0, by omega0⟩ : Fin (4 * D'.crossings)) =
      inHalf (⟨2 * n, by omega0⟩ : Fin (2 * D'.crossings)) :=
      Fin.ext (by change 4 * n + 0 = 2 * (2 * n); omega0)
    rw [hIn, edgeInvFwd_in]
    apply Fin.ext
    change 2 * ((bijectionSum D.glue swap2).backward ⟨2 * n, _⟩).val + 1 = 4 * n + 3
    unfold bijectionSum bijectionSumBwd; dsimp only
    rw [dite_eq_right (Nat.lt_irrefl (2 * n))]
    change 2 * (2 * n + (swap2.backward ⟨2 * n - 2 * n, _⟩).val) + 1 = 4 * n + 3
    have hZ : (⟨2 * n - 2 * n, by omega0⟩ : Fin 2) = ⟨0, by decide⟩ :=
      Fin.ext (by change 2 * n - 2 * n = 0; omega0)
    rw [hZ]; change 2 * (2 * n + 1) + 1 = 4 * n + 3; omega0
  have hEdgeNew3 : edgeInvFwd D' ⟨4 * n + 3, by omega0⟩ = ⟨4 * n + 0, by omega0⟩ := by
    rw [← hEdgeNew0, edgeInvFwd_inv]
  have hEdgeNew1 : edgeInvFwd D' ⟨4 * n + 1, by omega0⟩ = ⟨4 * n + 2, by omega0⟩ := by
    have hOut : (⟨4 * n + 1, by omega0⟩ : Fin (4 * D'.crossings)) =
      outHalf (⟨2 * n, by omega0⟩ : Fin (2 * D'.crossings)) :=
      Fin.ext (by change 4 * n + 1 = 2 * (2 * n) + 1; omega0)
    rw [hOut, edgeInvFwd_out]
    apply Fin.ext
    change 2 * ((bijectionSum D.glue swap2).forward ⟨2 * n, _⟩).val = 4 * n + 2
    unfold bijectionSum bijectionSumFwd; dsimp only
    rw [dite_eq_right (Nat.lt_irrefl (2 * n))]
    change 2 * (2 * n + (swap2.forward ⟨2 * n - 2 * n, _⟩).val) = 4 * n + 2
    have hZ : (⟨2 * n - 2 * n, by omega0⟩ : Fin 2) = ⟨0, by decide⟩ :=
      Fin.ext (by change 2 * n - 2 * n = 0; omega0)
    rw [hZ]; change 2 * (2 * n + 1) = 4 * n + 2; omega0
  have hEdgeNew2 : edgeInvFwd D' ⟨4 * n + 2, by omega0⟩ = ⟨4 * n + 1, by omega0⟩ := by
    rw [← hEdgeNew1, edgeInvFwd_inv]
  let f := stateStep D s
  let f' := stateStep D' s'
  have hStepOld : ∀ x : Fin (4 * n), f'.forward (emb x) = emb (f.forward x) := by
    intro x
    change smoothInvFwd D' s' (edgeInvFwd D' (emb x)) = emb (smoothInvFwd D s (edgeInvFwd D x))
    rw [hEdgeOld x, hSmoothOld]
  cases hOri : isOrientedSmoothing sign b with
  | true =>
      rw [ite_eq_left rfl]
      have hFix : ∀ r : Nat, (hr : r < 4) → f'.forward ⟨4 * n + r, by omega0⟩ = ⟨4 * n + r, by omega0⟩ := by
        intro r hr
        match r, hr with
        | 0, _ =>
            change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 0, _⟩) = _
            rw [hEdgeNew0, hSmoothNew 3 (by decide)]; apply Fin.ext
            change 4 * n + smoothOffset (isOrientedSmoothing sign b) 3 = 4 * n + 0; rw [hOri]; rfl
        | 1, _ =>
            change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 1, _⟩) = _
            rw [hEdgeNew1, hSmoothNew 2 (by decide)]; apply Fin.ext
            change 4 * n + smoothOffset (isOrientedSmoothing sign b) 2 = 4 * n + 1; rw [hOri]; rfl
        | 2, _ =>
            change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 2, _⟩) = _
            rw [hEdgeNew2, hSmoothNew 1 (by decide)]; apply Fin.ext
            change 4 * n + smoothOffset (isOrientedSmoothing sign b) 1 = 4 * n + 2; rw [hOri]; rfl
        | 3, _ =>
            change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 3, _⟩) = _
            rw [hEdgeNew3, hSmoothNew 0 (by decide)]; apply Fin.ext
            change 4 * n + smoothOffset (isOrientedSmoothing sign b) 0 = 4 * n + 3; rw [hOri]; rfl
        | r + 4, hr => exact False.elim (by omega0)
      let B : OrbitBridge f f' 0 4 :=
        { toTwo := fun x => Sum.inl (emb x)
          toOne := fun y =>
            if h : y.val < 4 * n then Sum.inl ⟨y.val, h⟩
            else Sum.inr ⟨y.val - 4 * n, by have := y.isLt; omega0⟩
          rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          rep₂ := fun k => ⟨4 * n + k.val, by have := k.isLt; omega0⟩
          toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          toOne_rep₂ := fun k => by
            rw [dite_eq_right (by omega0 : ¬ (4 * n + k.val < 4 * n))]
            exact congrArg Sum.inr (Fin.ext (by change 4 * n + k.val - 4 * n = k.val; omega0))
          step₁ := fun x => ⟨emb (f.forward x), rfl, 1, hStepOld x⟩
          step₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · let x : Fin (4 * n) := ⟨y.val, hy⟩
              have hyEq : y = emb x := Fin.ext rfl
              rw [hyEq, dite_eq_left hy, hStepOld x]
              exact ⟨f.forward x, dite_eq_left (f.forward x).isLt, 1, rfl⟩
            · rw [dite_eq_right hy]; dsimp only
              have hr : y.val - 4 * n < 4 := by have := y.isLt; omega0
              have hyEq : y = ⟨4 * n + (y.val - 4 * n), by omega0⟩ :=
                Fin.ext (by change y.val = 4 * n + (y.val - 4 * n); omega0)
              have hF : f'.forward y = y := by rw [hyEq, hFix (y.val - 4 * n) hr]
              rw [hF, dite_eq_right hy]
          round₁ := fun x => ⟨x, dite_eq_left x.isLt, 0, rfl⟩
          round₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · rw [dite_eq_left hy]; exact ⟨y, rfl, 0, rfl⟩
            · rw [dite_eq_right hy]
              exact ⟨0, Fin.ext (by change y.val = 4 * n + (y.val - 4 * n); omega0)⟩ }
      have hC := stateCircles_of_bridge (L₁ := 0) (L₂ := 2) B
      change stateCircles D' s' = stateCircles D s + 2
      omega0
  | false =>
      rw [ite_eq_right (by decide : false ≠ true)]
      have hStep0 : f'.forward ⟨4 * n + 0, by omega0⟩ = ⟨4 * n + 1, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 0, _⟩) = _
        rw [hEdgeNew0, hSmoothNew 3 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 3 = 4 * n + 1; rw [hOri]; rfl
      have hStep1 : f'.forward ⟨4 * n + 1, by omega0⟩ = ⟨4 * n + 0, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 1, _⟩) = _
        rw [hEdgeNew1, hSmoothNew 2 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 2 = 4 * n + 0; rw [hOri]; rfl
      have hStep2 : f'.forward ⟨4 * n + 2, by omega0⟩ = ⟨4 * n + 3, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 2, _⟩) = _
        rw [hEdgeNew2, hSmoothNew 1 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 1 = 4 * n + 3; rw [hOri]; rfl
      have hStep3 : f'.forward ⟨4 * n + 3, by omega0⟩ = ⟨4 * n + 2, by omega0⟩ := by
        change smoothInvFwd D' s' (edgeInvFwd D' ⟨4 * n + 3, _⟩) = _
        rw [hEdgeNew3, hSmoothNew 0 (by decide)]; apply Fin.ext
        change 4 * n + smoothOffset (isOrientedSmoothing sign b) 0 = 4 * n + 2; rw [hOri]; rfl
      let B : OrbitBridge f f' 0 2 :=
        { toTwo := fun x => Sum.inl (emb x)
          toOne := fun y =>
            if h : y.val < 4 * n then Sum.inl ⟨y.val, h⟩
            else if y.val < 4 * n + 2 then Sum.inr ⟨0, by decide⟩
            else Sum.inr ⟨1, by decide⟩
          rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          rep₂ := fun k => if k.val = 0 then ⟨4 * n + 0, by omega0⟩ else ⟨4 * n + 2, by omega0⟩
          toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
          toOne_rep₂ := fun k => by
            by_cases hk : k.val = 0
            · rw [ite_eq_left hk, dite_eq_right (by omega0 : ¬ (4 * n + 0 < 4 * n)),
                  ite_eq_left (by omega0 : 4 * n + 0 < 4 * n + 2)]
              exact congrArg Sum.inr (Fin.ext hk.symm)
            · have hk1 : k.val = 1 := by have := k.isLt; omega0
              rw [ite_eq_right hk, dite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n)),
                  ite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n + 2))]
              exact congrArg Sum.inr (Fin.ext hk1.symm)
          step₁ := fun x => ⟨emb (f.forward x), rfl, 1, hStepOld x⟩
          step₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · let x : Fin (4 * n) := ⟨y.val, hy⟩
              have hyEq : y = emb x := Fin.ext rfl
              rw [hyEq, dite_eq_left hy, hStepOld x]
              exact ⟨f.forward x, dite_eq_left (f.forward x).isLt, 1, rfl⟩
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 4 * n + 0
              · have hyEq : y = ⟨4 * n + 0, by omega0⟩ := Fin.ext h0
                rw [ite_eq_left (by omega0 : y.val < 4 * n + 2), hyEq, hStep0,
                    dite_eq_right (by omega0 : ¬ (4 * n + 1 < 4 * n)),
                    ite_eq_left (by omega0 : 4 * n + 1 < 4 * n + 2)]
              · by_cases h1 : y.val = 4 * n + 1
                · have hyEq : y = ⟨4 * n + 1, by omega0⟩ := Fin.ext h1
                  rw [ite_eq_left (by omega0 : y.val < 4 * n + 2), hyEq, hStep1,
                      dite_eq_right (by omega0 : ¬ (4 * n + 0 < 4 * n)),
                      ite_eq_left (by omega0 : 4 * n + 0 < 4 * n + 2)]
                · by_cases h2 : y.val = 4 * n + 2
                  · have hyEq : y = ⟨4 * n + 2, by omega0⟩ := Fin.ext h2
                    rw [ite_eq_right (by omega0 : ¬ (y.val < 4 * n + 2)), hyEq, hStep2,
                        dite_eq_right (by omega0 : ¬ (4 * n + 3 < 4 * n)),
                        ite_eq_right (by omega0 : ¬ (4 * n + 3 < 4 * n + 2))]
                  · have h3 : y.val = 4 * n + 3 := by have := y.isLt; omega0
                    have hyEq : y = ⟨4 * n + 3, by omega0⟩ := Fin.ext h3
                    rw [ite_eq_right (by omega0 : ¬ (y.val < 4 * n + 2)), hyEq, hStep3,
                        dite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n)),
                        ite_eq_right (by omega0 : ¬ (4 * n + 2 < 4 * n + 2))]
          round₁ := fun x => ⟨x, dite_eq_left x.isLt, 0, rfl⟩
          round₂ := fun y => by
            by_cases hy : y.val < 4 * n
            · rw [dite_eq_left hy]; exact ⟨y, rfl, 0, rfl⟩
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 4 * n + 0
              · have hyEq : y = ⟨4 * n + 0, by omega0⟩ := Fin.ext h0
                rw [ite_eq_left (by omega0 : y.val < 4 * n + 2), hyEq]; exact ⟨0, rfl⟩
              · by_cases h1 : y.val = 4 * n + 1
                · have hyEq : y = ⟨4 * n + 1, by omega0⟩ := Fin.ext h1
                  rw [ite_eq_left (by omega0 : y.val < 4 * n + 2), hyEq]; exact ⟨1, hStep1⟩
                · by_cases h2 : y.val = 4 * n + 2
                  · have hyEq : y = ⟨4 * n + 2, by omega0⟩ := Fin.ext h2
                    rw [ite_eq_right (by omega0 : ¬ (y.val < 4 * n + 2)), hyEq]; exact ⟨0, rfl⟩
                  · have h3 : y.val = 4 * n + 3 := by have := y.isLt; omega0
                    have hyEq : y = ⟨4 * n + 3, by omega0⟩ := Fin.ext h3
                    rw [ite_eq_right (by omega0 : ¬ (y.val < 4 * n + 2)), hyEq]; exact ⟨1, hStep3⟩ }
      have hC := stateCircles_of_bridge (L₁ := 0) (L₂ := 1) B
      change stateCircles D' s' = stateCircles D s + 1
      omega0

/-- Reidemeister I on a trivial circle multiplies the Kauffman bracket by `(-A³)^{sign.weight}`. -/
theorem bracket_addCurlOnCircle (D : LinkDiagram) (hPos : 0 < D.trivialCircles) (sign : CrossingSign) :
    bracket (addCurlOnCircle D hPos sign) = mul (negA3Pow sign.weight) (bracket D) := by
  unfold bracket
  change add (sumStates D.crossings (fun s => stateTerm (addCurlOnCircle D hPos sign) (snocBool s false)))
      (sumStates D.crossings (fun s => stateTerm (addCurlOnCircle D hPos sign) (snocBool s true))) =
    mul (negA3Pow sign.weight) (sumStates D.crossings (stateTerm D))
  rw [← sumStates_add, ← sumStates_mul_left]
  refine sumStates_congr (fun s => ?_)
  unfold stateTerm totalCircles
  have hTriv : (addCurlOnCircle D hPos sign).trivialCircles = D.trivialCircles - 1 := rfl
  have hCirc0 := addCurlOnCircle_stateCircles D hPos sign s false
  have hCirc1 := addCurlOnCircle_stateCircles D hPos sign s true
  have hExp0 : stateExp (D.crossings + 1) (snocBool s false) = stateExp D.crossings s + 1 := by
    rw [stateExp_snocBool, ite_eq_right (by decide : false ≠ true)]
  have hExp1 : stateExp (D.crossings + 1) (snocBool s true) = stateExp D.crossings s + (-1) := by
    rw [stateExp_snocBool, ite_eq_left rfl]
  change add
      (mul (varPow (stateExp (D.crossings + 1) (snocBool s false)))
        (pow kauffmanD ((addCurlOnCircle D hPos sign).trivialCircles +
          stateCircles (addCurlOnCircle D hPos sign) (snocBool s false) - 1)))
      (mul (varPow (stateExp (D.crossings + 1) (snocBool s true)))
        (pow kauffmanD ((addCurlOnCircle D hPos sign).trivialCircles +
          stateCircles (addCurlOnCircle D hPos sign) (snocBool s true) - 1))) = _
  rw [hTriv, hCirc0, hCirc1, hExp0, hExp1, ← varPow_mul (stateExp D.crossings s) 1,
      ← varPow_mul (stateExp D.crossings s) (-1)]
  cases sign with
  | positive =>
      have hSub1 : D.trivialCircles - 1 + (stateCircles D s + 2) - 1 =
          (D.trivialCircles + stateCircles D s - 1) + 1 := by omega0
      have hSub2 : D.trivialCircles - 1 + (stateCircles D s + 1) - 1 =
          D.trivialCircles + stateCircles D s - 1 := by omega0
      change add
          (mul (mul (varPow (stateExp D.crossings s)) (varPow 1))
            (pow kauffmanD (D.trivialCircles - 1 + (stateCircles D s + 2) - 1)))
          (mul (mul (varPow (stateExp D.crossings s)) (varPow (-1)))
            (pow kauffmanD (D.trivialCircles - 1 + (stateCircles D s + 1) - 1))) =
        mul (negA3Pow 1) (mul (varPow (stateExp D.crossings s)) (pow kauffmanD (D.trivialCircles +
          stateCircles D s - 1)))
      rw [hSub1, hSub2, pow_succ]
      rw [mul_assoc (varPow (stateExp D.crossings s)) (varPow 1),
          ← mul_assoc (varPow 1) kauffmanD,
          mul_assoc (varPow (stateExp D.crossings s)) (varPow (-1)),
          ← mul_add, ← add_mul, kauffman_r1_pos,
          mul_comm (varPow (stateExp D.crossings s)) (mul (negA3Pow 1) _),
          mul_assoc (negA3Pow 1), mul_comm (pow kauffmanD _) (varPow _)]
  | negative =>
      have hSub1 : D.trivialCircles - 1 + (stateCircles D s + 1) - 1 =
          D.trivialCircles + stateCircles D s - 1 := by omega0
      have hSub2 : D.trivialCircles - 1 + (stateCircles D s + 2) - 1 =
          (D.trivialCircles + stateCircles D s - 1) + 1 := by omega0
      change add
          (mul (mul (varPow (stateExp D.crossings s)) (varPow 1))
            (pow kauffmanD (D.trivialCircles - 1 + (stateCircles D s + 1) - 1)))
          (mul (mul (varPow (stateExp D.crossings s)) (varPow (-1)))
            (pow kauffmanD (D.trivialCircles - 1 + (stateCircles D s + 2) - 1))) =
        mul (negA3Pow (-1)) (mul (varPow (stateExp D.crossings s)) (pow kauffmanD (D.trivialCircles +
          stateCircles D s - 1)))
      rw [hSub1, hSub2, pow_succ]
      rw [mul_assoc (varPow (stateExp D.crossings s)) (varPow 1),
          mul_assoc (varPow (stateExp D.crossings s)) (varPow (-1)),
          ← mul_assoc (varPow (-1)) kauffmanD,
          ← mul_add, ← add_mul, kauffman_r1_neg,
          mul_comm (varPow (stateExp D.crossings s)) (mul (negA3Pow (-1)) _),
          mul_assoc (negA3Pow (-1)), mul_comm (pow kauffmanD _) (varPow _)]

/-! ## Reidemeister II invariance (two trivial circles) -/

/-- Forward map of the 8-half-edge step bijection for the standalone two-crossing bigon on two circles. -/
@[expose] def bigonCircleStepFwd (ori₁ ori₂ : Bool) (h : Fin 8) : Fin 8 :=
  match ori₁, ori₂, h.val with
  | true, true, 0 => ⟨6, by decide⟩
  | true, true, 1 => ⟨7, by decide⟩
  | true, true, 2 => ⟨4, by decide⟩
  | true, true, 3 => ⟨5, by decide⟩
  | true, true, 4 => ⟨2, by decide⟩
  | true, true, 5 => ⟨3, by decide⟩
  | true, true, 6 => ⟨0, by decide⟩
  | true, true, _ => ⟨1, by decide⟩
  | true, false, 0 => ⟨7, by decide⟩
  | true, false, 1 => ⟨6, by decide⟩
  | true, false, 2 => ⟨5, by decide⟩
  | true, false, 3 => ⟨4, by decide⟩
  | true, false, 4 => ⟨2, by decide⟩
  | true, false, 5 => ⟨3, by decide⟩
  | true, false, 6 => ⟨0, by decide⟩
  | true, false, _ => ⟨1, by decide⟩
  | false, true, 0 => ⟨6, by decide⟩
  | false, true, 1 => ⟨7, by decide⟩
  | false, true, 2 => ⟨4, by decide⟩
  | false, true, 3 => ⟨5, by decide⟩
  | false, true, 4 => ⟨3, by decide⟩
  | false, true, 5 => ⟨2, by decide⟩
  | false, true, 6 => ⟨1, by decide⟩
  | false, true, _ => ⟨0, by decide⟩
  | false, false, 0 => ⟨7, by decide⟩
  | false, false, 1 => ⟨6, by decide⟩
  | false, false, 2 => ⟨5, by decide⟩
  | false, false, 3 => ⟨4, by decide⟩
  | false, false, 4 => ⟨3, by decide⟩
  | false, false, 5 => ⟨2, by decide⟩
  | false, false, 6 => ⟨1, by decide⟩
  | false, false, _ => ⟨0, by decide⟩

/-- Backward map of the 8-half-edge step bijection for the standalone two-crossing bigon on two circles. -/
@[expose] def bigonCircleStepBwd (ori₁ ori₂ : Bool) (h : Fin 8) : Fin 8 :=
  match ori₁, ori₂, h.val with
  | true, true, 0 => ⟨6, by decide⟩
  | true, true, 1 => ⟨7, by decide⟩
  | true, true, 2 => ⟨4, by decide⟩
  | true, true, 3 => ⟨5, by decide⟩
  | true, true, 4 => ⟨2, by decide⟩
  | true, true, 5 => ⟨3, by decide⟩
  | true, true, 6 => ⟨0, by decide⟩
  | true, true, _ => ⟨1, by decide⟩
  | true, false, 0 => ⟨6, by decide⟩
  | true, false, 1 => ⟨7, by decide⟩
  | true, false, 2 => ⟨4, by decide⟩
  | true, false, 3 => ⟨5, by decide⟩
  | true, false, 4 => ⟨3, by decide⟩
  | true, false, 5 => ⟨2, by decide⟩
  | true, false, 6 => ⟨1, by decide⟩
  | true, false, _ => ⟨0, by decide⟩
  | false, true, 0 => ⟨7, by decide⟩
  | false, true, 1 => ⟨6, by decide⟩
  | false, true, 2 => ⟨5, by decide⟩
  | false, true, 3 => ⟨4, by decide⟩
  | false, true, 4 => ⟨2, by decide⟩
  | false, true, 5 => ⟨3, by decide⟩
  | false, true, 6 => ⟨0, by decide⟩
  | false, true, _ => ⟨1, by decide⟩
  | false, false, 0 => ⟨7, by decide⟩
  | false, false, 1 => ⟨6, by decide⟩
  | false, false, 2 => ⟨5, by decide⟩
  | false, false, 3 => ⟨4, by decide⟩
  | false, false, 4 => ⟨3, by decide⟩
  | false, false, 5 => ⟨2, by decide⟩
  | false, false, 6 => ⟨1, by decide⟩
  | false, false, _ => ⟨0, by decide⟩

/-- Exact 8-half-edge step bijection of the standalone two-crossing bigon on two circles. -/
@[expose] def bigonCircleStep (ori₁ ori₂ : Bool) : Bijection 8 8 :=
  { forward := bigonCircleStepFwd ori₁ ori₂
    backward := bigonCircleStepBwd ori₁ ori₂
    backward_forward := by revert ori₁ ori₂; decide
    forward_backward := by revert ori₁ ori₂; decide }

private def bigonCircleEdgeOff (v : Nat) : Nat :=
  match v with | 0 => 5 | 1 => 4 | 2 => 7 | 3 => 6 | 4 => 1 | 5 => 0 | 6 => 3 | _ => 2

private theorem bigonCircleEdgeOff_lt (v : Nat) : bigonCircleEdgeOff v < 8 := by
  match v with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | _ + 7 => change 2 < 8; decide

private theorem bigonCircleStepFwd_val (ori₁ ori₂ : Bool) (idx : Fin 8) :
    (if bigonCircleEdgeOff idx.val < 4 then smoothOffset ori₁ (bigonCircleEdgeOff idx.val)
     else 4 + smoothOffset ori₂ (bigonCircleEdgeOff idx.val - 4)) =
      (bigonCircleStepFwd ori₁ ori₂ idx).val := by
  revert ori₁ ori₂ idx; decide

private theorem orbitCount_bigonCircleStep (ori₁ ori₂ : Bool) :
    orbitCount (bigonCircleStep ori₁ ori₂) = if ori₁ = ori₂ then 4 else 2 := by
  cases ori₁ <;> cases ori₂ <;> decide

/-- Exact `stateCircles` formula for `addBigonTwoCircles` on all four smoothings of the fresh bigon. -/
private theorem addBigonTwoCircles_stateCircles (D : LinkDiagram) (hTwo : 2 ≤ D.trivialCircles)
    (sign : CrossingSign) (s : Fin D.crossings → Bool) (b₁ b₂ : Bool) :
    stateCircles (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s b₁) b₂) =
      stateCircles D s +
        if isOrientedSmoothing sign b₁ = isOrientedSmoothing sign.reverse b₂ then 2 else 1 := by
  let D' := addBigonTwoCircles D hTwo sign
  let s' : Fin D'.crossings → Bool := snocBool (snocBool s b₁) b₂
  let n := D.crossings
  have hn : n = D.crossings := rfl
  have hCross : D'.crossings = n + 2 := rfl
  let ori₁ := isOrientedSmoothing sign b₁
  let ori₂ := isOrientedSmoothing sign.reverse b₂
  have hSgnOld : ∀ c : Fin n, D'.signs ⟨c.val, by have := c.isLt; omega0⟩ = D.signs c := fun c =>
    dite_eq_left c.isLt
  have hSgnN : D'.signs ⟨n, by omega0⟩ = sign := by
    change (if h : n < n then _ else if n = n then sign else sign.reverse) = sign
    rw [dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
  have hSgnN1 : D'.signs ⟨n + 1, by omega0⟩ = sign.reverse := by
    change (if h : n + 1 < n then _ else if n + 1 = n then sign else sign.reverse) = sign.reverse
    rw [dite_eq_right (by omega0 : ¬ (n + 1 < n)), ite_eq_right (by omega0 : n + 1 ≠ n)]
  have hSOld : ∀ c : Fin n, s' ⟨c.val, by have := c.isLt; omega0⟩ = s c := fun c => by
    unfold s' snocBool
    rw [dite_eq_left (by have := c.isLt; omega0 : c.val < n + 1), dite_eq_left c.isLt]
  have hSN : s' ⟨n, by omega0⟩ = b₁ := by
    unfold s' snocBool
    rw [dite_eq_left (by omega0 : n < n + 1), dite_eq_right (Nat.lt_irrefl n)]
  have hSN1 : s' ⟨n + 1, by omega0⟩ = b₂ := by
    unfold s' snocBool
    rw [dite_eq_right (Nat.lt_irrefl (n + 1))]
  let castH : Bijection (4 * n + 8) (4 * D'.crossings) :=
    { forward := fun h => ⟨h.val, by have := h.isLt; omega0⟩
      backward := fun h => ⟨h.val, by have := h.isLt; omega0⟩
      backward_forward := fun _ => rfl
      forward_backward := fun _ => rfl }
  have hConj : ∀ h : Fin (4 * n + 8),
      (stateStep D' s').forward (castH.forward h) =
        castH.forward ((bijectionSum (stateStep D s) (bigonCircleStep ori₁ ori₂)).forward h) := by
    intro h
    by_cases hOld : h.val < 4 * n
    · let x : Fin (4 * n) := ⟨h.val, hOld⟩
      have hxVal : x.val = h.val := rfl
      have hEdge : edgeInvFwd D' (castH.forward h) =
        ⟨(edgeInvFwd D x).val, by have := (edgeInvFwd D x).isLt; omega0⟩ := by
        let p : Fin (2 * n) := ⟨x.val / 2, by have := x.isLt; omega0⟩
        by_cases hEven : x.val % 2 = 0
        · have hxIn : x = inHalf p := Fin.ext (by change x.val = 2 * (x.val / 2); omega0)
          have hCIn : castH.forward h = inHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) :=
            Fin.ext (by change h.val = 2 * (x.val / 2); omega0)
          apply Fin.ext
          change (edgeInvFwd D' (castH.forward h)).val = (edgeInvFwd D x).val
          rw [hCIn, hxIn, edgeInvFwd_in, edgeInvFwd_in]
          change 2 * (D'.glue.backward ⟨p.val, _⟩).val + 1 = 2 * (D.glue.backward p).val + 1
          have hGlueB : (D'.glue.backward ⟨p.val, by have := p.isLt; omega0⟩).val = (D.glue.backward p).val := by
            change ((bijectionSum D.glue bigonUnlinkGlue).backward ⟨p.val, by have := p.isLt; omega0⟩).val = _
            unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_left p.isLt]
          rw [hGlueB]
        · have hxOut : x = outHalf p := Fin.ext (by change x.val = 2 * (x.val / 2) + 1; omega0)
          have hCOut : castH.forward h = outHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) :=
            Fin.ext (by change h.val = 2 * (x.val / 2) + 1; omega0)
          apply Fin.ext
          change (edgeInvFwd D' (castH.forward h)).val = (edgeInvFwd D x).val
          rw [hCOut, hxOut, edgeInvFwd_out, edgeInvFwd_out]
          change 2 * (D'.glue.forward ⟨p.val, _⟩).val = 2 * (D.glue.forward p).val
          have hGlueF : (D'.glue.forward ⟨p.val, by have := p.isLt; omega0⟩).val = (D.glue.forward p).val := by
            change ((bijectionSum D.glue bigonUnlinkGlue).forward ⟨p.val, by have := p.isLt; omega0⟩).val = _
            unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_left p.isLt]
          rw [hGlueF]
      change smoothInvFwd D' s' (edgeInvFwd D' (castH.forward h)) = _
      rw [hEdge]
      apply Fin.ext
      let y := edgeInvFwd D x
      let cy : Fin n := ⟨y.val / 4, by have := y.isLt; omega0⟩
      let ry := y.val % 4
      have hry : ry < 4 := by omega0
      have hyEq : y = ⟨4 * cy.val + ry, by have := cy.isLt; omega0⟩ :=
        Fin.ext (by change y.val = 4 * (y.val / 4) + y.val % 4; omega0)
      have hyV : y.val = 4 * cy.val + ry := congrArg Fin.val hyEq
      have hSub : (⟨y.val, by have := y.isLt; omega0⟩ : Fin (4 * D'.crossings)) =
          ⟨4 * cy.val + ry, by have := cy.isLt; omega0⟩ := Fin.ext hyV
      rw [hSub, smoothInvFwd_eval D' s' ⟨cy.val, by have := cy.isLt; omega0⟩ ry hry, hSgnOld cy, hSOld cy]
      change 4 * cy.val + _ = ((bijectionSum (stateStep D s) (bigonCircleStep ori₁ ori₂)).forward h).val
      unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_left hOld]
      change 4 * cy.val + _ = (smoothInvFwd D s y).val
      rw [hyEq, smoothInvFwd_eval D s cy ry hry]
    · let idx : Fin 8 := ⟨h.val - 4 * n, by have := h.isLt; omega0⟩
      have hValEq : h.val = 4 * n + idx.val := by change h.val = 4 * n + (h.val - 4 * n); omega0
      have hNewEdge : ∀ v : Nat, (hv : v < 8) →
          edgeInvFwd D' ⟨4 * n + v, by omega0⟩ =
            ⟨4 * n + bigonCircleEdgeOff v, by have := bigonCircleEdgeOff_lt v; omega0⟩ := by
        intro v hv
        match v, hv with
        | 0, _ =>
            have hIn : (⟨4 * n + 0, by omega0⟩ : Fin (4 * D'.crossings)) =
              inHalf (⟨2 * n + 0, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 0 = 2 * (2 * n + 0); omega0)
            rw [hIn, edgeInvFwd_in]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).backward ⟨2 * n + 0, _⟩).val + 1 = 4 * n + 5
            unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 0 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.backward ⟨2 * n + 0 - 2 * n, _⟩).val) + 1 = 4 * n + 5
            have hZ : (⟨2 * n + 0 - 2 * n, by omega0⟩ : Fin 4) = ⟨0, by decide⟩ :=
              Fin.ext (by change 2 * n + 0 - 2 * n = 0; omega0)
            rw [hZ]; change 2 * (2 * n + 2) + 1 = 4 * n + 5; omega0
        | 1, _ =>
            have hOut : (⟨4 * n + 1, by omega0⟩ : Fin (4 * D'.crossings)) =
              outHalf (⟨2 * n + 0, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 1 = 2 * (2 * n + 0) + 1; omega0)
            rw [hOut, edgeInvFwd_out]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).forward ⟨2 * n + 0, _⟩).val = 4 * n + 4
            unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 0 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.forward ⟨2 * n + 0 - 2 * n, _⟩).val) = 4 * n + 4
            have hZ : (⟨2 * n + 0 - 2 * n, by omega0⟩ : Fin 4) = ⟨0, by decide⟩ :=
              Fin.ext (by change 2 * n + 0 - 2 * n = 0; omega0)
            rw [hZ]; change 2 * (2 * n + 2) = 4 * n + 4; omega0
        | 2, _ =>
            have hIn : (⟨4 * n + 2, by omega0⟩ : Fin (4 * D'.crossings)) =
              inHalf (⟨2 * n + 1, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 2 = 2 * (2 * n + 1); omega0)
            rw [hIn, edgeInvFwd_in]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).backward ⟨2 * n + 1, _⟩).val + 1 = 4 * n + 7
            unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.backward ⟨2 * n + 1 - 2 * n, _⟩).val) + 1 = 4 * n + 7
            have hZ : (⟨2 * n + 1 - 2 * n, by omega0⟩ : Fin 4) = ⟨1, by decide⟩ :=
              Fin.ext (by change 2 * n + 1 - 2 * n = 1; omega0)
            rw [hZ]; change 2 * (2 * n + 3) + 1 = 4 * n + 7; omega0
        | 3, _ =>
            have hOut : (⟨4 * n + 3, by omega0⟩ : Fin (4 * D'.crossings)) =
              outHalf (⟨2 * n + 1, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 3 = 2 * (2 * n + 1) + 1; omega0)
            rw [hOut, edgeInvFwd_out]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).forward ⟨2 * n + 1, _⟩).val = 4 * n + 6
            unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.forward ⟨2 * n + 1 - 2 * n, _⟩).val) = 4 * n + 6
            have hZ : (⟨2 * n + 1 - 2 * n, by omega0⟩ : Fin 4) = ⟨1, by decide⟩ :=
              Fin.ext (by change 2 * n + 1 - 2 * n = 1; omega0)
            rw [hZ]; change 2 * (2 * n + 3) = 4 * n + 6; omega0
        | 4, _ =>
            have hIn : (⟨4 * n + 4, by omega0⟩ : Fin (4 * D'.crossings)) =
              inHalf (⟨2 * n + 2, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 4 = 2 * (2 * n + 2); omega0)
            rw [hIn, edgeInvFwd_in]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).backward ⟨2 * n + 2, _⟩).val + 1 = 4 * n + 1
            unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 2 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.backward ⟨2 * n + 2 - 2 * n, _⟩).val) + 1 = 4 * n + 1
            have hZ : (⟨2 * n + 2 - 2 * n, by omega0⟩ : Fin 4) = ⟨2, by decide⟩ :=
              Fin.ext (by change 2 * n + 2 - 2 * n = 2; omega0)
            rw [hZ]; change 2 * (2 * n + 0) + 1 = 4 * n + 1; omega0
        | 5, _ =>
            have hOut : (⟨4 * n + 5, by omega0⟩ : Fin (4 * D'.crossings)) =
              outHalf (⟨2 * n + 2, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 5 = 2 * (2 * n + 2) + 1; omega0)
            rw [hOut, edgeInvFwd_out]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).forward ⟨2 * n + 2, _⟩).val = 4 * n + 0
            unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 2 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.forward ⟨2 * n + 2 - 2 * n, _⟩).val) = 4 * n + 0
            have hZ : (⟨2 * n + 2 - 2 * n, by omega0⟩ : Fin 4) = ⟨2, by decide⟩ :=
              Fin.ext (by change 2 * n + 2 - 2 * n = 2; omega0)
            rw [hZ]; change 2 * (2 * n + 0) = 4 * n + 0; omega0
        | 6, _ =>
            have hIn : (⟨4 * n + 6, by omega0⟩ : Fin (4 * D'.crossings)) =
              inHalf (⟨2 * n + 3, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 6 = 2 * (2 * n + 3); omega0)
            rw [hIn, edgeInvFwd_in]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).backward ⟨2 * n + 3, _⟩).val + 1 = 4 * n + 3
            unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 3 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.backward ⟨2 * n + 3 - 2 * n, _⟩).val) + 1 = 4 * n + 3
            have hZ : (⟨2 * n + 3 - 2 * n, by omega0⟩ : Fin 4) = ⟨3, by decide⟩ :=
              Fin.ext (by change 2 * n + 3 - 2 * n = 3; omega0)
            rw [hZ]; change 2 * (2 * n + 1) + 1 = 4 * n + 3; omega0
        | 7, _ =>
            have hOut : (⟨4 * n + 7, by omega0⟩ : Fin (4 * D'.crossings)) =
              outHalf (⟨2 * n + 3, by omega0⟩ : Fin (2 * D'.crossings)) :=
              Fin.ext (by change 4 * n + 7 = 2 * (2 * n + 3) + 1; omega0)
            rw [hOut, edgeInvFwd_out]; apply Fin.ext
            change 2 * ((bijectionSum D.glue bigonUnlinkGlue).forward ⟨2 * n + 3, _⟩).val = 4 * n + 2
            unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + 3 < 2 * n))]
            change 2 * (2 * n + (bigonUnlinkGlue.forward ⟨2 * n + 3 - 2 * n, _⟩).val) = 4 * n + 2
            have hZ : (⟨2 * n + 3 - 2 * n, by omega0⟩ : Fin 4) = ⟨3, by decide⟩ :=
              Fin.ext (by change 2 * n + 3 - 2 * n = 3; omega0)
            rw [hZ]; change 2 * (2 * n + 1) = 4 * n + 2; omega0
        | v + 8, hv => exact False.elim (by omega0)
      have hNewSmooth : ∀ v : Nat, (hv : v < 8) →
          (smoothInvFwd D' s' ⟨4 * n + v, by omega0⟩).val =
            4 * n + if v < 4 then smoothOffset ori₁ v else 4 + smoothOffset ori₂ (v - 4) := by
        intro v hv
        by_cases hv4 : v < 4
        · rw [ite_eq_left hv4, smoothInvFwd_eval D' s' ⟨n, by omega0⟩ v hv4, hSgnN, hSN]
        · rw [ite_eq_right hv4]
          have hEqV : (⟨4 * n + v, by omega0⟩ : Fin (4 * D'.crossings)) =
              ⟨4 * (n + 1) + (v - 4), by omega0⟩ :=
            Fin.ext (by change 4 * n + v = 4 * (n + 1) + (v - 4); omega0)
          rw [hEqV, smoothInvFwd_eval D' s' ⟨n + 1, by omega0⟩ (v - 4) (by omega0), hSgnN1, hSN1]
          change 4 * (n + 1) + smoothOffset ori₂ (v - 4) = 4 * n + (4 + smoothOffset ori₂ (v - 4))
          omega0
      apply Fin.ext
      change (smoothInvFwd D' s' (edgeInvFwd D' (castH.forward h))).val =
        ((bijectionSum (stateStep D s) (bigonCircleStep ori₁ ori₂)).forward h).val
      have hCastEq : castH.forward h = ⟨4 * n + idx.val, by have := idx.isLt; omega0⟩ := Fin.ext hValEq
      rw [hCastEq, hNewEdge idx.val idx.isLt, hNewSmooth _ (bigonCircleEdgeOff_lt idx.val)]
      unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right hOld]
      have hIdxVal : idx.val = h.val - 4 * n := rfl
      have hSub : (⟨h.val - 4 * n, by have := h.isLt; omega0⟩ : Fin 8) = idx :=
        Fin.ext (by change h.val - 4 * n = idx.val; rw [hIdxVal])
      change 4 * n + _ = 4 * n + (bigonCircleStepFwd ori₁ ori₂ ⟨h.val - 4 * n, _⟩).val
      rw [hSub, bigonCircleStepFwd_val ori₁ ori₂ idx]
  have hOrb := orbitCount_conjugate castH
    (bijectionSum (stateStep D s) (bigonCircleStep ori₁ ori₂))
    (stateStep D' s') hConj
  rw [orbitCount_bijectionSum, orbitCount_bigonCircleStep] at hOrb
  have hTwo := two_mul_stateCircles D s
  have hTwo' := two_mul_stateCircles D' s'
  change stateCircles D' s' = stateCircles D s + if ori₁ = ori₂ then 2 else 1
  by_cases hEq : ori₁ = ori₂
  · rw [ite_eq_left hEq] at hOrb ⊢; omega0
  · rw [ite_eq_right hEq] at hOrb ⊢; omega0

/-- Helper combining the four smoothings of a cancelling pair of opposite-sign crossings. -/
private theorem cancel_pair_sum (E0 : Int) (r0 rU : Nat) (_hR0 : 0 < r0) (hRU : 0 < rU)
    (sign : CrossingSign) (swapped : Bool) :
    let w : Bool → Bool → LaurentInt := fun b₁ b₂ =>
      let exp := E0 + (if b₁ then -1 else 1) + (if b₂ then -1 else 1)
      let o₁ := isOrientedSmoothing sign b₁
      let o₂ := isOrientedSmoothing sign.reverse b₂
      let c :=
        match swapped, o₁, o₂ with
        | true, false, false => r0
        | true, true, true => rU + 1
        | true, _, _ => rU
        | false, true, true => r0
        | false, false, false => rU + 1
        | false, _, _ => rU
      mul (varPow exp) (pow kauffmanD (c - 1))
    add (add (w false false) (w true false)) (add (w false true) (w true true)) =
      mul (varPow E0) (pow kauffmanD (r0 - 1)) := by
  dsimp only
  have hIfF : (if false = true then (-1 : Int) else 1) = 1 := rfl
  have hIfT : (if true = true then (-1 : Int) else 1) = -1 := rfl
  have hSubU : rU + 1 - 1 = (rU - 1) + 1 := by omega0
  have hE00 : E0 + 1 + 1 = E0 + 2 := by omega0
  have hE10 : E0 + -1 + 1 = E0 := by omega0
  have hE01 : E0 + 1 + -1 = E0 := by omega0
  have hE11 : E0 + -1 + -1 = E0 + (-2) := by omega0
  cases sign <;> cases swapped <;> (
    dsimp only [isOrientedSmoothing, CrossingSign.reverse]
    rw [hIfF, hIfT, hE00, hE10, hE01, hE11, hSubU, pow_succ,
        ← varPow_mul E0 2, ← varPow_mul E0 (-2),
        mul_assoc (varPow E0) (varPow 2), mul_assoc (varPow E0) (varPow (-2))]
    have h3 : add (mul (varPow E0) (mul (varPow 2) (pow kauffmanD (rU - 1))))
        (add (mul (varPow E0) (mul kauffmanD (pow kauffmanD (rU - 1))))
             (mul (varPow E0) (mul (varPow (-2)) (pow kauffmanD (rU - 1))))) = zero := by
      rw [← mul_add, ← mul_add, ← add_mul, ← add_mul,
          add_comm kauffmanD (varPow (-2)), ← add_assoc, kauffman_r2_cancel, zero_mul, mul_zero]
    refine ext (fun e => by
      have hZ := congrArg (fun p => coeff p e) h3
      rw [coeff_add, coeff_add, coeff_zero] at hZ
      rw [coeff_add, coeff_add, coeff_add]
      omega0))

/-- Reidemeister II on two trivial circles preserves the Kauffman bracket identically. -/
theorem bracket_addBigonTwoCircles (D : LinkDiagram) (hTwo : 2 ≤ D.trivialCircles) (sign : CrossingSign) :
    bracket (addBigonTwoCircles D hTwo sign) = bracket D := by
  unfold bracket
  change add
      (add (sumStates D.crossings
          (fun s => stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s false) false)))
           (sumStates D.crossings
               (fun s => stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s true) false))))
      (add (sumStates D.crossings
          (fun s => stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s false) true)))
           (sumStates D.crossings
               (fun s => stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s true) true)))) =
    sumStates D.crossings (stateTerm D)
  rw [← sumStates_add, ← sumStates_add, ← sumStates_add]
  refine sumStates_congr (fun s => ?_)
  unfold stateTerm totalCircles
  have hTriv : (addBigonTwoCircles D hTwo sign).trivialCircles = D.trivialCircles - 2 := rfl
  let r0 := D.trivialCircles + stateCircles D s
  let rU := D.trivialCircles - 1 + stateCircles D s
  have hR0 : 0 < r0 := by omega0
  have hRU : 0 < rU := by omega0
  have hTermEq : ∀ b₁ b₂ : Bool,
      stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s b₁) b₂) =
      mul (varPow (stateExp D.crossings s + (if b₁ then -1 else 1) + (if b₂ then -1 else 1)))
        (pow kauffmanD ((match false, isOrientedSmoothing sign b₁, isOrientedSmoothing sign.reverse b₂ with
          | true, false, false => r0
          | true, true, true => rU + 1
          | true, _, _ => rU
          | false, true, true => r0
          | false, false, false => rU + 1
          | false, _, _ => rU) - 1)) := by
    intro b₁ b₂
    unfold stateTerm totalCircles
    change mul (varPow (stateExp (D.crossings + 2) (snocBool (snocBool s b₁) b₂)))
        (pow kauffmanD ((addBigonTwoCircles D hTwo sign).trivialCircles +
          stateCircles (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s b₁) b₂) - 1)) = _
    rw [stateExp_snocBool, stateExp_snocBool, hTriv, addBigonTwoCircles_stateCircles]
    congr 2
    have hK2 : D.trivialCircles = (D.trivialCircles - 2) + 2 := (Nat.sub_add_cancel hTwo).symm
    have hK1 : D.trivialCircles - 1 = (D.trivialCircles - 2) + 1 := by
      rw [hK2]; omega0
    have hArith : ∀ m : Nat,
        m + (stateCircles D s + 2) - 1 = m + 1 + stateCircles D s + 1 - 1 ∧
        m + (stateCircles D s + 1) - 1 = m + 1 + stateCircles D s - 1 ∧
        m + (stateCircles D s + 2) - 1 = m + 2 + stateCircles D s - 1 :=
      fun m => ⟨by omega0, by omega0, by omega0⟩
    dsimp only [r0, rU]
    rw [hK1, hK2]
    cases isOrientedSmoothing sign b₁ <;> cases isOrientedSmoothing sign.reverse b₂ <;> dsimp only
    · rw [ite_eq_left rfl]; exact (hArith (D.trivialCircles - 2)).1
    · rw [ite_eq_right (by decide : false ≠ true)]; exact (hArith (D.trivialCircles - 2)).2.1
    · rw [ite_eq_right (by decide : true ≠ false)]; exact (hArith (D.trivialCircles - 2)).2.1
    · rw [ite_eq_left rfl]; exact (hArith (D.trivialCircles - 2)).2.2
  change add (add (stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s false) false))
                  (stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s true) false)))
             (add (stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s false) true))
                  (stateTerm (addBigonTwoCircles D hTwo sign) (snocBool (snocBool s true) true))) = _
  rw [hTermEq false false, hTermEq true false, hTermEq false true, hTermEq true true]
  exact cancel_pair_sum (stateExp D.crossings s) r0 rU hR0 hRU sign false

/-! ## Reidemeister II invariance (two edges, parallel and anti-parallel) -/

/-- Exact 8-slot local smoothing involution for a bigon (`k = 4` boundary, `j = 4` internal).
Slot layout:
- parallel (`antiParallel = false`):
  boundary `0 = inOver(n)`, `1 = inUnder(n)`, `2 = outOver(n+1)`, `3 = outUnder(n+1)`;
  internal `4 = outOver(n)`, `5 = inOver(n+1)`, `6 = outUnder(n)`, `7 = inUnder(n+1)`.
- anti-parallel (`antiParallel = true`):
  boundary `0 = inOver(n)`, `1 = outUnder(n)`, `2 = outOver(n+1)`, `3 = inUnder(n+1)`;
  internal `4 = outOver(n)`, `5 = inOver(n+1)`, `6 = outUnder(n+1)`, `7 = inUnder(n)`. -/
@[expose] def bigonLocalPos (antiParallel : Bool) (u : Fin 8) : Nat :=
  if !antiParallel then
    match u.val with
    | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 7 | 4 => 1 | 5 => 4 | 6 => 3 | _ => 6
  else
    match u.val with
    | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 1 | 5 => 4 | 6 => 7 | _ => 2

/-- Inverse of `bigonLocalPos` mapping raw offset `0..7` in `{4n..4n+7}` back to `Fin 8` slot. -/
@[expose] def bigonLocalSlot (antiParallel : Bool) (raw : Nat) : Fin 8 :=
  if !antiParallel then
    match raw with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨6, by decide⟩
    | 4 => ⟨5, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨7, by decide⟩ | _ => ⟨3, by decide⟩
  else
    match raw with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨7, by decide⟩ | 3 => ⟨1, by decide⟩
    | 4 => ⟨5, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨3, by decide⟩ | _ => ⟨6, by decide⟩

/-- Internal edge involution on the 4 internal slots `{4,5,6,7}` (`0↔1`, `2↔3`). -/
@[expose] def bigonIntEdge (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

/-- Local smoothing involution on `Fin 8` induced by `(ori₁, ori₂)` on crossings `(n, n+1)`. -/
@[expose] def bigonLocalSmooth (antiParallel ori₁ ori₂ : Bool) (u : Fin 8) : Fin 8 :=
  let raw := bigonLocalPos antiParallel u
  let raw' := if raw < 4 then smoothOffset ori₁ raw else 4 + smoothOffset ori₂ (raw - 4)
  bigonLocalSlot antiParallel raw'

/-- Flat lookup table equal to `bigonLocalSmooth ap true false` for fast kernel certificate checks. -/
private def bigonTableTF (antiParallel : Bool) (u : Fin 8) : Fin 8 :=
  if !antiParallel then
    match u.val with
    | 0 => ⟨6, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩ | 5 => ⟨7, by decide⟩ | 6 => ⟨0, by decide⟩ | _ => ⟨5, by decide⟩
  else
    match u.val with
    | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨6, by decide⟩ | 3 => ⟨5, by decide⟩
    | 4 => ⟨7, by decide⟩ | 5 => ⟨3, by decide⟩ | 6 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩

/-- Flat lookup table equal to `bigonLocalSmooth ap false true` for fast kernel certificate checks. -/
private def bigonTableFT (antiParallel : Bool) (u : Fin 8) : Fin 8 :=
  if !antiParallel then
    match u.val with
    | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨7, by decide⟩ | 3 => ⟨5, by decide⟩
    | 4 => ⟨6, by decide⟩ | 5 => ⟨3, by decide⟩ | 6 => ⟨4, by decide⟩ | _ => ⟨2, by decide⟩
  else
    match u.val with
    | 0 => ⟨7, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩ | 5 => ⟨6, by decide⟩ | 6 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩

/-- Flat lookup table equal to `bigonLocalSmooth ap ap ap` for fast kernel certificate checks. -/
private def bigonTableLoop (antiParallel : Bool) (u : Fin 8) : Fin 8 :=
  if !antiParallel then
    match u.val with
    | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩
    | 4 => ⟨6, by decide⟩ | 5 => ⟨7, by decide⟩ | 6 => ⟨4, by decide⟩ | _ => ⟨5, by decide⟩
  else
    match u.val with
    | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩
    | 4 => ⟨7, by decide⟩ | 5 => ⟨6, by decide⟩ | 6 => ⟨5, by decide⟩ | _ => ⟨4, by decide⟩

private theorem bigonLocalSmooth_eq_tableTF (antiParallel : Bool) (u : Fin 8) :
    bigonLocalSmooth antiParallel true false u = bigonTableTF antiParallel u := by
  revert antiParallel u; decide

private theorem bigonLocalSmooth_eq_tableFT (antiParallel : Bool) (u : Fin 8) :
    bigonLocalSmooth antiParallel false true u = bigonTableFT antiParallel u := by
  revert antiParallel u; decide

private theorem bigonLocalSmooth_eq_tableLoop (antiParallel : Bool) (u : Fin 8) :
    bigonLocalSmooth antiParallel antiParallel antiParallel u = bigonTableLoop antiParallel u := by
  revert antiParallel u; decide

private theorem bigonCertTF_FT_check (antiParallel : Bool) :
    checkLocalTangleCert (k := 4) (j := 4) (K₁ := 0) (K₂ := 0) bigonIntEdge
      (bigonTableTF antiParallel) (bigonTableFT antiParallel)
      (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun _ => none) (fun _ => none) = true := by
  cases antiParallel <;> decide +kernel

/-- Kernel-checked `LocalTangleCert` matching `(true, false)` and `(false, true)` of a parallel or anti-parallel
  bigon. -/
private def bigonCertTF_FT (antiParallel : Bool) :
    LocalTangleCert 4 4 0 0 bigonIntEdge
      (bigonTableTF antiParallel)
      (bigonTableFT antiParallel) :=
  mkLocalTangleCert bigonIntEdge _ _
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
    (fun _ => none) (fun _ => none)
    (bigonCertTF_FT_check antiParallel)

private theorem bigonCertTF_Loop_check (antiParallel : Bool) :
    checkLocalTangleCert (k := 4) (j := 4) (K₁ := 0) (K₂ := 2) bigonIntEdge
      (bigonTableTF antiParallel) (bigonTableLoop antiParallel)
      (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun r => if r.val = 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩)
      (fun _ => none)
      (fun u =>
        if !antiParallel then
          if u.val = 4 || u.val = 7 then some ⟨0, by decide⟩
          else if u.val = 5 || u.val = 6 then some ⟨1, by decide⟩
          else none
        else
          if u.val = 4 || u.val = 6 then some ⟨0, by decide⟩
          else if u.val = 5 || u.val = 7 then some ⟨1, by decide⟩
          else none) = true := by
  cases antiParallel <;> decide +kernel

/-- Kernel-checked `LocalTangleCert` matching `(true, false)` and `(false, false)` (parallel, `+1` loop)
or `(true, false)` and `(true, true)` (anti-parallel, `+1` loop). -/
private def bigonCertTF_Loop (antiParallel : Bool) :
    LocalTangleCert 4 4 0 2 bigonIntEdge
      (bigonTableTF antiParallel)
      (bigonTableLoop antiParallel) :=
  mkLocalTangleCert bigonIntEdge _ _
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
    (fun r => if r.val = 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩)
    (fun _ => none)
    (fun u =>
      if !antiParallel then
        if u.val = 4 || u.val = 7 then some ⟨0, by decide⟩
        else if u.val = 5 || u.val = 6 then some ⟨1, by decide⟩
        else none
      else
        if u.val = 4 || u.val = 6 then some ⟨0, by decide⟩
        else if u.val = 5 || u.val = 7 then some ⟨1, by decide⟩
        else none)
    (bigonCertTF_Loop_check antiParallel)

private theorem bigonLocalPos_lt (antiParallel : Bool) (u : Fin 8) :
    bigonLocalPos antiParallel u < 8 := by
  revert antiParallel u; decide

private theorem bigonLocalSlot_pos (antiParallel : Bool) (u : Fin 8) :
    bigonLocalSlot antiParallel (bigonLocalPos antiParallel u) = u := by
  revert antiParallel u; decide

private theorem bigonLocalPos_slot (antiParallel : Bool) (raw : Fin 8) :
    bigonLocalPos antiParallel (bigonLocalSlot antiParallel raw.val) = raw.val := by
  revert antiParallel raw; decide

private def bigonIdTargetIdx (antiParallel : Bool) (u : Fin 8) : Fin 4 :=
  if !antiParallel then
    match u.val with
    | 0 => ⟨0, by decide⟩ | 7 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩ | 5 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  else
    match u.val with
    | 0 => ⟨0, by decide⟩ | 6 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩
    | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩

private def bigonIdNextSlot (antiParallel : Bool) (i : Fin 4) : Fin 8 :=
  bigonLocalSmooth antiParallel (!antiParallel) (!antiParallel)
    ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩

private theorem bigonIdNextSlot_lt (antiParallel : Bool) (i : Fin 4) :
    (bigonIdNextSlot antiParallel i).val < 4 := by
  revert antiParallel i; decide

private theorem bigonIdNextSlot_target (antiParallel : Bool) (i : Fin 4) :
    bigonIdTargetIdx antiParallel (bigonIdNextSlot antiParallel i) =
      bigonIdTargetIdx antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩ := by
  revert antiParallel i; decide

private def bigonO2Slot (ap : Bool) : Fin 8 := if ap then ⟨3, by decide⟩ else ⟨1, by decide⟩

private def bigonI2Slot (ap : Bool) : Fin 8 := if ap then ⟨1, by decide⟩ else ⟨3, by decide⟩

private theorem bigonIdTarget_s0 (ap : Bool) :
    bigonIdTargetIdx ap (bigonLocalSmooth ap (!ap) (!ap) ⟨0, by decide⟩) = ⟨1, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_s2 (ap : Bool) :
    bigonIdTargetIdx ap (bigonLocalSmooth ap (!ap) (!ap) ⟨2, by decide⟩) = ⟨0, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_o2 (ap : Bool) :
    bigonIdTargetIdx ap (bigonLocalSmooth ap (!ap) (!ap) (bigonO2Slot ap)) = ⟨3, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_i2 (ap : Bool) :
    bigonIdTargetIdx ap (bigonLocalSmooth ap (!ap) (!ap) (bigonI2Slot ap)) = ⟨2, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_b0 (ap : Bool) : bigonIdTargetIdx ap ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_b2 (ap : Bool) : bigonIdTargetIdx ap ⟨2, by decide⟩ = ⟨1, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_b1 (ap : Bool) :
    bigonIdTargetIdx ap ⟨1, by decide⟩ = if ap then ⟨3, by decide⟩ else ⟨2, by decide⟩ := by
  revert ap; decide

private theorem bigonIdTarget_b3 (ap : Bool) :
    bigonIdTargetIdx ap ⟨3, by decide⟩ = if ap then ⟨2, by decide⟩ else ⟨3, by decide⟩ := by
  revert ap; decide

/-- Finite port-routing law for internal bigon slots: even raw offsets route via `step2.backward` on
odd `Fin 4` indices, odd raw offsets route via `step2.forward` on even `Fin 4` indices. -/
private theorem bigonInt_portRoute (ap : Bool) (i : Fin 4) :
    let p := bigonLocalPos ap ⟨4 + i.val, by have := i.isLt; omega0⟩
    let q := bigonLocalPos ap ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩
    let rv : Fin 4 := ⟨p / 2, by have := bigonLocalPos_lt ap ⟨4 + i.val, by have := i.isLt; omega0⟩; omega0⟩
    let src := (bigonPerm4 ap).backward rv
    (p % 2 = 0 →
      (src.val = 1 ∨ src.val = 3) ∧
      2 * ((bigonPerm4 ap).forward ⟨src.val - 1, by have := src.isLt; omega0⟩).val + 1 = q) ∧
    (p % 2 ≠ 0 →
      (src.val = 0 ∨ src.val = 2) ∧
      2 * ((bigonPerm4 ap).forward ⟨(src.val + 1) % 4, by omega0⟩).val = q) := by
  revert ap i; decide

private theorem bigonBdry0_port (ap : Bool) :
    bigonLocalPos ap ⟨0, by decide⟩ = 0 ∧ ((bigonPerm4 ap).backward ⟨0, by decide⟩).val = 0 := by
  revert ap; decide

private theorem bigonBdry2_port (ap : Bool) :
    bigonLocalPos ap ⟨2, by decide⟩ = 5 ∧ ((bigonPerm4 ap).backward ⟨2, by decide⟩).val = 1 := by
  revert ap; decide

private theorem bigonBdry1_port_false :
    bigonLocalPos false ⟨1, by decide⟩ = 2 ∧ ((bigonPerm4 false).backward ⟨1, by decide⟩).val = 2 := by
  decide

private theorem bigonBdry1_port_true :
    bigonLocalPos true ⟨1, by decide⟩ = 3 ∧ ((bigonPerm4 true).backward ⟨1, by decide⟩).val = 3 := by
  decide

private theorem bigonBdry3_port_false :
    bigonLocalPos false ⟨3, by decide⟩ = 7 ∧ ((bigonPerm4 false).backward ⟨3, by decide⟩).val = 3 := by
  decide

private theorem bigonBdry3_port_true :
    bigonLocalPos true ⟨3, by decide⟩ = 6 ∧ ((bigonPerm4 true).backward ⟨3, by decide⟩).val = 2 := by
  decide

/-- Helper describing the exact `glue` action of `addBigon` on old and fresh ports. -/
private theorem addBigon_edge_eval (D : LinkDiagram)
    (e₁ e₂ : Fin (2 * D.crossings)) (hNe : e₁ ≠ e₂)
    (sign : CrossingSign) (antiParallel : Bool) :
    let D' := addBigon D e₁ e₂ hNe sign antiParallel
    let n := D.crossings
    let emb (x : Fin (4 * n)) : Fin (4 * D'.crossings) :=
      ⟨x.val, by change x.val < 4 * (n + 2); have := x.isLt; omega0⟩
    let loc (u : Fin 8) : Fin (4 * D'.crossings) :=
      ⟨4 * n + bigonLocalPos antiParallel u, by
        change 4 * n + _ < 4 * (n + 2)
        have := bigonLocalPos_lt antiParallel u; omega0⟩
    (∀ i : Fin 4, edgeInvFwd D' (loc ⟨4 + i.val, by have := i.isLt; omega0⟩) =
        loc ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩) ∧
    edgeInvFwd D' (loc ⟨0, by decide⟩) = emb (outHalf e₁) ∧
    edgeInvFwd D' (loc ⟨2, by decide⟩) = emb (inHalf (D.glue.forward e₁)) ∧
    edgeInvFwd D' (loc ⟨1, by decide⟩) =
      (if antiParallel then emb (inHalf (D.glue.forward e₂)) else emb (outHalf e₂)) ∧
    edgeInvFwd D' (loc ⟨3, by decide⟩) =
      (if antiParallel then emb (outHalf e₂) else emb (inHalf (D.glue.forward e₂))) ∧
    (∀ x : Fin (4 * n),
      x ≠ outHalf e₁ → x ≠ inHalf (D.glue.forward e₁) →
      x ≠ outHalf e₂ → x ≠ inHalf (D.glue.forward e₂) →
      edgeInvFwd D' (emb x) = emb (edgeInvFwd D x)) := by
  let D' := addBigon D e₁ e₂ hNe sign antiParallel
  let n := D.crossings
  have hn : n = D.crossings := rfl
  have hCross : D'.crossings = n + 2 := rfl
  let step1 := spliceTwo D.glue e₁
  let step2 := spliceTwo step1 ⟨e₂.val, by have := e₂.isLt; omega0⟩
  let reord := bigonReorder n antiParallel
  have hReordOld : ∀ p : Fin (2 * n),
      reord.forward ⟨p.val, by have := p.isLt; omega0⟩ = ⟨p.val, by have := p.isLt; omega0⟩ ∧
      reord.backward ⟨p.val, by have := p.isLt; omega0⟩ = ⟨p.val, by have := p.isLt; omega0⟩ := by
    intro p
    constructor
    · apply Fin.ext
      change ((bijectionSum (identity (2 * n)) (bigonPerm4 antiParallel)).forward ⟨p.val, _⟩).val = p.val
      unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_left p.isLt]; rfl
    · apply Fin.ext
      change ((bijectionSum (identity (2 * n)) (bigonPerm4 antiParallel)).backward ⟨p.val, _⟩).val = p.val
      unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_left p.isLt]; rfl
  have hReordNew : ∀ (rv : Nat) (hrv : rv < 4),
      reord.forward ⟨2 * n + rv, by omega0⟩ =
        ⟨2 * n + ((bigonPerm4 antiParallel).forward ⟨rv, hrv⟩).val,
          by have := ((bigonPerm4 antiParallel).forward ⟨rv, hrv⟩).isLt; omega0⟩ ∧
      reord.backward ⟨2 * n + rv, by omega0⟩ =
        ⟨2 * n + ((bigonPerm4 antiParallel).backward ⟨rv, hrv⟩).val,
          by have := ((bigonPerm4 antiParallel).backward ⟨rv, hrv⟩).isLt; omega0⟩ := by
    intro rv hrv
    constructor
    · apply Fin.ext
      change ((bijectionSum (identity (2 * n)) (bigonPerm4 antiParallel)).forward ⟨2 * n + rv, _⟩).val = _
      unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + rv < 2 * n))]
      change 2 * n + ((bigonPerm4 antiParallel).forward ⟨2 * n + rv - 2 * n, _⟩).val = _
      have hSub : (⟨2 * n + rv - 2 * n, by omega0⟩ : Fin 4) = ⟨rv, hrv⟩ :=
        Fin.ext (by change 2 * n + rv - 2 * n = rv; omega0)
      rw [hSub]
    · apply Fin.ext
      change ((bijectionSum (identity (2 * n)) (bigonPerm4 antiParallel)).backward ⟨2 * n + rv, _⟩).val = _
      unfold bijectionSum bijectionSumBwd; dsimp only; rw [dite_eq_right (by omega0 : ¬ (2 * n + rv < 2 * n))]
      change 2 * n + ((bigonPerm4 antiParallel).backward ⟨2 * n + rv - 2 * n, _⟩).val = _
      have hSub : (⟨2 * n + rv - 2 * n, by omega0⟩ : Fin 4) = ⟨rv, hrv⟩ :=
        Fin.ext (by change 2 * n + rv - 2 * n = rv; omega0)
      rw [hSub]
  have hNeVal : e₁.val ≠ e₂.val := fun h => hNe (Fin.ext h)
  have hNeFwd : (D.glue.forward e₁).val ≠ (D.glue.forward e₂).val := by
    intro hEq
    have hB := congrArg D.glue.backward (Fin.ext hEq : D.glue.forward e₁ = D.glue.forward e₂)
    rw [D.glue.backward_forward, D.glue.backward_forward] at hB
    exact hNe hB
  have hStep2Fwd_new : ∀ r : Fin 4,
      step2.forward ⟨2 * n + r.val, by have := r.isLt; omega0⟩ =
        match r.val with
        | 0 => ⟨2 * n + 1, by omega0⟩
        | 1 => ⟨(D.glue.forward e₁).val, by have := (D.glue.forward e₁).isLt; omega0⟩
        | 2 => ⟨2 * n + 3, by omega0⟩
        | _ => ⟨(D.glue.forward e₂).val, by have := (D.glue.forward e₂).isLt; omega0⟩ := by
    intro r
    rcases r with ⟨rv, hrv⟩
    match rv, hrv with
    | 0, _ =>
        change spliceTwoFwd step1 ⟨e₂.val, _⟩ ⟨2 * n, _⟩ = ⟨2 * n + 1, _⟩
        unfold spliceTwoFwd
        rw [dite_eq_left (by omega0 : 2 * n < 2 * n + 2), ite_eq_right (by have := e₂.isLt; omega0 : 2 * n ≠ e₂.val)]
        apply Fin.ext
        change (spliceTwoFwd D.glue e₁ ⟨2 * n, _⟩).val = 2 * n + 1
        unfold spliceTwoFwd; rw [dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
    | 1, _ =>
        change spliceTwoFwd step1 ⟨e₂.val, _⟩ ⟨2 * n + 1, _⟩ = _
        unfold spliceTwoFwd
        rw [dite_eq_left (by omega0 : 2 * n + 1 < 2 * n + 2),
            ite_eq_right (by have := e₂.isLt; omega0 : 2 * n + 1 ≠ e₂.val)]
        apply Fin.ext
        change (spliceTwoFwd D.glue e₁ ⟨2 * n + 1, _⟩).val = (D.glue.forward e₁).val
        unfold spliceTwoFwd
        rw [dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)), ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)]
    | 2, _ =>
        change spliceTwoFwd step1 ⟨e₂.val, _⟩ ⟨2 * n + 2, _⟩ = ⟨2 * n + 3, _⟩
        unfold spliceTwoFwd; rw [dite_eq_right (Nat.lt_irrefl (2 * n + 2)), ite_eq_left rfl]
    | 3, _ =>
        change spliceTwoFwd step1 ⟨e₂.val, _⟩ ⟨2 * n + 3, _⟩ = _
        unfold spliceTwoFwd
        rw [dite_eq_right (by omega0 : ¬ (2 * n + 3 < 2 * n + 2)), ite_eq_right (by omega0 : 2 * n + 3 ≠ 2 * n + 2)]
        apply Fin.ext
        change (spliceTwoFwd D.glue e₁ ⟨e₂.val, _⟩).val = (D.glue.forward e₂).val
        unfold spliceTwoFwd; rw [dite_eq_left e₂.isLt, ite_eq_right hNeVal.symm]
    | rv + 4, hrv => exact False.elim (by omega0)
  have hStep2Bwd_new : ∀ r : Fin 4,
      step2.backward ⟨2 * n + r.val, by have := r.isLt; omega0⟩ =
        match r.val with
        | 0 => ⟨e₁.val, by have := e₁.isLt; omega0⟩
        | 1 => ⟨2 * n + 0, by omega0⟩
        | 2 => ⟨e₂.val, by have := e₂.isLt; omega0⟩
        | _ => ⟨2 * n + 2, by omega0⟩ := by
    intro r
    rcases r with ⟨rv, hrv⟩
    match rv, hrv with
    | 0, _ =>
        change spliceTwoBwd step1 ⟨e₂.val, _⟩ ⟨2 * n, _⟩ = _
        unfold spliceTwoBwd
        have hStep1E2 : (step1.forward ⟨e₂.val, by have := e₂.isLt; omega0⟩).val = (D.glue.forward e₂).val := by
          change (spliceTwoFwd D.glue e₁ ⟨e₂.val, _⟩).val = _
          unfold spliceTwoFwd; rw [dite_eq_left e₂.isLt, ite_eq_right hNeVal.symm]
        rw [dite_eq_left (by omega0 : 2 * n < 2 * n + 2),
            ite_eq_right (by
              change 2 * n ≠ (step1.forward ⟨e₂.val, _⟩).val
              rw [hStep1E2]; have := (D.glue.forward e₂).isLt; omega0)]
        apply Fin.ext
        change (spliceTwoBwd D.glue e₁ ⟨2 * n, _⟩).val = e₁.val
        unfold spliceTwoBwd; rw [dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
    | 1, _ =>
        change spliceTwoBwd step1 ⟨e₂.val, _⟩ ⟨2 * n + 1, _⟩ = _
        unfold spliceTwoBwd
        have hStep1E2 : (step1.forward ⟨e₂.val, by have := e₂.isLt; omega0⟩).val = (D.glue.forward e₂).val := by
          change (spliceTwoFwd D.glue e₁ ⟨e₂.val, _⟩).val = _
          unfold spliceTwoFwd; rw [dite_eq_left e₂.isLt, ite_eq_right hNeVal.symm]
        rw [dite_eq_left (by omega0 : 2 * n + 1 < 2 * n + 2),
            ite_eq_right (by
              change 2 * n + 1 ≠ (step1.forward ⟨e₂.val, _⟩).val
              rw [hStep1E2]; have := (D.glue.forward e₂).isLt; omega0)]
        apply Fin.ext
        change (spliceTwoBwd D.glue e₁ ⟨2 * n + 1, _⟩).val = 2 * n + 0
        unfold spliceTwoBwd
        rw [dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)), ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)]
        change 2 * n = 2 * n + 0; omega0
    | 2, _ =>
        change spliceTwoBwd step1 ⟨e₂.val, _⟩ ⟨2 * n + 2, _⟩ = _
        unfold spliceTwoBwd; rw [dite_eq_right (Nat.lt_irrefl (2 * n + 2)), ite_eq_left rfl]; rfl
    | 3, _ =>
        change spliceTwoBwd step1 ⟨e₂.val, _⟩ ⟨2 * n + 3, _⟩ = _
        unfold spliceTwoBwd
        rw [dite_eq_right (by omega0 : ¬ (2 * n + 3 < 2 * n + 2)), ite_eq_right (by omega0 : 2 * n + 3 ≠ 2 * n + 2)]
        rfl
    | rv + 4, hrv => exact False.elim (by omega0)
  have hD'GlueFwd_new : ∀ (rv : Nat) (hrv : rv < 4),
      D'.glue.forward ⟨2 * n + rv, by omega0⟩ =
        reord.forward (step2.forward ⟨2 * n + ((bigonPerm4 antiParallel).backward ⟨rv, hrv⟩).val,
          by have := ((bigonPerm4 antiParallel).backward ⟨rv, hrv⟩).isLt; omega0⟩) := by
    intro rv hrv
    change reord.forward (step2.forward (reord.backward ⟨2 * n + rv, by omega0⟩)) = _
    rw [(hReordNew rv hrv).2]
  have hD'GlueBwd_new : ∀ (rv : Nat) (hrv : rv < 4),
      D'.glue.backward ⟨2 * n + rv, by omega0⟩ =
        reord.forward (step2.backward ⟨2 * n + ((bigonPerm4 antiParallel).backward ⟨rv, hrv⟩).val,
          by have := ((bigonPerm4 antiParallel).backward ⟨rv, hrv⟩).isLt; omega0⟩) := by
    intro rv hrv
    change reord.forward (step2.backward (reord.backward ⟨2 * n + rv, by omega0⟩)) = _
    rw [(hReordNew rv hrv).2]
  -- Evaluate the 8 fresh half-edges for both `antiParallel = false` and `antiParallel = true`:
  have hNewAll :
      (∀ i : Fin 4, edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩,
          by have := bigonLocalPos_lt antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩; omega0⟩ =
        ⟨4 * n + bigonLocalPos antiParallel ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩,
          by
            have := bigonLocalPos_lt antiParallel
              ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩
            omega0⟩) ∧
      edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel ⟨0, by decide⟩,
        by have := bigonLocalPos_lt antiParallel ⟨0, by decide⟩; omega0⟩ =
        ⟨(outHalf e₁).val, by have := (outHalf e₁).isLt; omega0⟩ ∧
      edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel ⟨2, by decide⟩,
        by have := bigonLocalPos_lt antiParallel ⟨2, by decide⟩; omega0⟩ =
        ⟨(inHalf (D.glue.forward e₁)).val, by have := (inHalf (D.glue.forward e₁)).isLt; omega0⟩ ∧
      edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel ⟨1, by decide⟩,
        by have := bigonLocalPos_lt antiParallel ⟨1, by decide⟩; omega0⟩ =
        (if antiParallel then ⟨(inHalf (D.glue.forward e₂)).val, by have := (inHalf (D.glue.forward e₂)).isLt; omega0⟩
         else ⟨(outHalf e₂).val, by have := (outHalf e₂).isLt; omega0⟩) ∧
      edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel ⟨3, by decide⟩,
        by have := bigonLocalPos_lt antiParallel ⟨3, by decide⟩; omega0⟩ =
        (if antiParallel then ⟨(outHalf e₂).val, by have := (outHalf e₂).isLt; omega0⟩
         else ⟨(inHalf (D.glue.forward e₂)).val, by have := (inHalf (D.glue.forward e₂)).isLt; omega0⟩) := by
    have hInPort : ∀ (rv : Nat) (hrv : rv < 4),
        edgeInvFwd D' ⟨4 * n + 2 * rv, by omega0⟩ =
          outHalf (D'.glue.backward ⟨2 * n + rv, by omega0⟩) := by
      intro rv hrv
      have hEq : (⟨4 * n + 2 * rv, by omega0⟩ : Fin (4 * D'.crossings)) =
          inHalf (⟨2 * n + rv, by omega0⟩ : Fin (2 * D'.crossings)) :=
        Fin.ext (by change 4 * n + 2 * rv = 2 * (2 * n + rv); omega0)
      rw [hEq, edgeInvFwd_in]
    have hOutPort : ∀ (rv : Nat) (hrv : rv < 4),
        edgeInvFwd D' ⟨4 * n + 2 * rv + 1, by omega0⟩ =
          inHalf (D'.glue.forward ⟨2 * n + rv, by omega0⟩) := by
      intro rv hrv
      have hEq : (⟨4 * n + 2 * rv + 1, by omega0⟩ : Fin (4 * D'.crossings)) =
          outHalf (⟨2 * n + rv, by omega0⟩ : Fin (2 * D'.crossings)) :=
        Fin.ext (by change 4 * n + 2 * rv + 1 = 2 * (2 * n + rv) + 1; omega0)
      rw [hEq, edgeInvFwd_out]
    have hBdryIn : ∀ (u : Fin 8) (rv : Fin 4) (src : Fin 4) (e : Fin (2 * n)),
        bigonLocalPos antiParallel u = 2 * rv.val →
        ((bigonPerm4 antiParallel).backward rv).val = src.val →
        step2.backward ⟨2 * n + src.val, by have := src.isLt; omega0⟩ =
          ⟨e.val, by have := e.isLt; omega0⟩ →
        edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel u,
            by have := bigonLocalPos_lt antiParallel u; omega0⟩ =
          ⟨(outHalf e).val, by have := (outHalf e).isLt; omega0⟩ := by
      intro u rv src e hPos hSrc hStep
      have hFin1 : (⟨4 * n + bigonLocalPos antiParallel u,
          by have := bigonLocalPos_lt antiParallel u; omega0⟩ : Fin (4 * D'.crossings)) =
          ⟨4 * n + 2 * rv.val, by have := rv.isLt; omega0⟩ :=
        Fin.ext (by change 4 * n + bigonLocalPos antiParallel u = 4 * n + 2 * rv.val; rw [hPos])
      rw [hFin1, hInPort rv.val rv.isLt, hD'GlueBwd_new rv.val rv.isLt]
      have hFin2 : (⟨2 * n + ((bigonPerm4 antiParallel).backward ⟨rv.val, rv.isLt⟩).val,
          by have := ((bigonPerm4 antiParallel).backward ⟨rv.val, rv.isLt⟩).isLt; omega0⟩ :
            Fin (2 * D.crossings + 2 + 2)) =
          ⟨2 * n + src.val, by have := src.isLt; omega0⟩ :=
        Fin.ext (by change 2 * n + ((bigonPerm4 antiParallel).backward rv).val = 2 * n + src.val; rw [hSrc])
      rw [hFin2, hStep, (hReordOld e).1]; rfl
    have hBdryOut : ∀ (u : Fin 8) (rv : Fin 4) (src : Fin 4) (e : Fin (2 * n)),
        bigonLocalPos antiParallel u = 2 * rv.val + 1 →
        ((bigonPerm4 antiParallel).backward rv).val = src.val →
        step2.forward ⟨2 * n + src.val, by have := src.isLt; omega0⟩ =
          ⟨e.val, by have := e.isLt; omega0⟩ →
        edgeInvFwd D' ⟨4 * n + bigonLocalPos antiParallel u,
            by have := bigonLocalPos_lt antiParallel u; omega0⟩ =
          ⟨(inHalf e).val, by have := (inHalf e).isLt; omega0⟩ := by
      intro u rv src e hPos hSrc hStep
      have hFin1 : (⟨4 * n + bigonLocalPos antiParallel u,
          by have := bigonLocalPos_lt antiParallel u; omega0⟩ : Fin (4 * D'.crossings)) =
          ⟨4 * n + 2 * rv.val + 1, by have := rv.isLt; omega0⟩ :=
        Fin.ext (by change 4 * n + bigonLocalPos antiParallel u = 4 * n + 2 * rv.val + 1; omega0)
      rw [hFin1, hOutPort rv.val rv.isLt, hD'GlueFwd_new rv.val rv.isLt]
      have hFin2 : (⟨2 * n + ((bigonPerm4 antiParallel).backward ⟨rv.val, rv.isLt⟩).val,
          by have := ((bigonPerm4 antiParallel).backward ⟨rv.val, rv.isLt⟩).isLt; omega0⟩ :
            Fin (2 * D.crossings + 2 + 2)) =
          ⟨2 * n + src.val, by have := src.isLt; omega0⟩ :=
        Fin.ext (by change 2 * n + ((bigonPerm4 antiParallel).backward rv).val = 2 * n + src.val; rw [hSrc])
      rw [hFin2, hStep, (hReordOld e).1]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      let p := bigonLocalPos antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩
      let rv : Fin 4 := ⟨p / 2, by have := bigonLocalPos_lt antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩; omega0⟩
      let src := (bigonPerm4 antiParallel).backward rv
      have hRoute := bigonInt_portRoute antiParallel i
      by_cases hEven : p % 2 = 0
      · have ⟨hSrcOdd, hTarget⟩ := hRoute.1 hEven
        have hpLt : p < 8 := bigonLocalPos_lt antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩
        have hFin1 : (⟨4 * n + p, by omega0⟩ : Fin (4 * D'.crossings)) =
            ⟨4 * n + 2 * rv.val, by have := rv.isLt; omega0⟩ :=
          Fin.ext (by change 4 * n + p = 4 * n + 2 * (p / 2); omega0)
        change edgeInvFwd D' ⟨4 * n + p, _⟩ = _
        rw [hFin1, hInPort rv.val rv.isLt, hD'GlueBwd_new rv.val rv.isLt]
        have hStepVal : step2.backward ⟨2 * n + src.val, by have := src.isLt; omega0⟩ =
            ⟨2 * n + (src.val - 1), by have := src.isLt; omega0⟩ := by
          rcases hSrcOdd with h1 | h3
          · have h1' : src.val = 1 := h1
            have hFinS : (⟨2 * n + src.val, by have := src.isLt; omega0⟩ : Fin (2 * D.crossings + 2 + 2)) =
                ⟨2 * n + (⟨1, by decide⟩ : Fin 4).val, by omega0⟩ :=
              Fin.ext (by change 2 * n + src.val = 2 * n + 1; rw [h1'])
            rw [hFinS, hStep2Bwd_new ⟨1, by decide⟩]
            exact Fin.ext (by change 2 * n + 0 = 2 * n + (src.val - 1); rw [h1'])
          · have h3' : src.val = 3 := h3
            have hFinS : (⟨2 * n + src.val, by have := src.isLt; omega0⟩ : Fin (2 * D.crossings + 2 + 2)) =
                ⟨2 * n + (⟨3, by decide⟩ : Fin 4).val, by omega0⟩ :=
              Fin.ext (by change 2 * n + src.val = 2 * n + 3; rw [h3'])
            rw [hFinS, hStep2Bwd_new ⟨3, by decide⟩]
            exact Fin.ext (by change 2 * n + 2 = 2 * n + (src.val - 1); rw [h3'])
        change outHalf (reord.forward (step2.backward ⟨2 * n + src.val, _⟩)) = _
        rw [hStepVal, (hReordNew (src.val - 1) (by have := src.isLt; omega0)).1]
        have hTgt : 2 * ((bigonPerm4 antiParallel).forward ⟨src.val - 1, by have := src.isLt; omega0⟩).val + 1 =
            bigonLocalPos antiParallel ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩ := hTarget
        exact Fin.ext (by
          change 2 * (2 * n + ((bigonPerm4 antiParallel).forward ⟨src.val - 1, _⟩).val) + 1 =
            4 * n + bigonLocalPos antiParallel ⟨4 + (bigonIntEdge i).val, _⟩
          omega0)
      · have ⟨hSrcEven, hTarget⟩ := hRoute.2 hEven
        have hpLt : p < 8 := bigonLocalPos_lt antiParallel ⟨4 + i.val, by have := i.isLt; omega0⟩
        have hFin1 : (⟨4 * n + p, by omega0⟩ : Fin (4 * D'.crossings)) =
            ⟨4 * n + 2 * rv.val + 1, by have := rv.isLt; omega0⟩ :=
          Fin.ext (by change 4 * n + p = 4 * n + 2 * (p / 2) + 1; omega0)
        change edgeInvFwd D' ⟨4 * n + p, _⟩ = _
        rw [hFin1, hOutPort rv.val rv.isLt, hD'GlueFwd_new rv.val rv.isLt]
        have hSrcLt3 : src.val + 1 < 4 := by
          rcases hSrcEven with h0 | h2
          · have h0' : src.val = 0 := h0; omega0
          · have h2' : src.val = 2 := h2; omega0
        have hStepVal : step2.forward ⟨2 * n + src.val, by have := src.isLt; omega0⟩ =
            ⟨2 * n + (src.val + 1), by change 2 * n + (src.val + 1) < 2 * n + 2 + 2; omega0⟩ := by
          rcases hSrcEven with h0 | h2
          · have h0' : src.val = 0 := h0
            have hFinS : (⟨2 * n + src.val, by have := src.isLt; omega0⟩ : Fin (2 * D.crossings + 2 + 2)) =
                ⟨2 * n + (⟨0, by decide⟩ : Fin 4).val, by omega0⟩ :=
              Fin.ext (by change 2 * n + src.val = 2 * n + 0; rw [h0'])
            rw [hFinS, hStep2Fwd_new ⟨0, by decide⟩]
            exact Fin.ext (by change 2 * n + 1 = 2 * n + (src.val + 1); rw [h0'])
          · have h2' : src.val = 2 := h2
            have hFinS : (⟨2 * n + src.val, by have := src.isLt; omega0⟩ : Fin (2 * D.crossings + 2 + 2)) =
                ⟨2 * n + (⟨2, by decide⟩ : Fin 4).val, by omega0⟩ :=
              Fin.ext (by change 2 * n + src.val = 2 * n + 2; rw [h2'])
            rw [hFinS, hStep2Fwd_new ⟨2, by decide⟩]
            exact Fin.ext (by change 2 * n + 3 = 2 * n + (src.val + 1); rw [h2'])
        have hModEq : (⟨src.val + 1, hSrcLt3⟩ : Fin 4) = ⟨(src.val + 1) % 4, by omega0⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hSrcLt3).symm
        change inHalf (reord.forward (step2.forward ⟨2 * n + src.val, _⟩)) = _
        rw [hStepVal, (hReordNew (src.val + 1) hSrcLt3).1]
        have hTgt : 2 * ((bigonPerm4 antiParallel).forward ⟨(src.val + 1) % 4, by omega0⟩).val =
            bigonLocalPos antiParallel ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩ := hTarget
        exact Fin.ext (by
          change 2 * (2 * n + ((bigonPerm4 antiParallel).forward ⟨src.val + 1, hSrcLt3⟩).val) =
            4 * n + bigonLocalPos antiParallel ⟨4 + (bigonIntEdge i).val, _⟩
          rw [hModEq]; omega0)
    · have ⟨hP, hS⟩ := bigonBdry0_port antiParallel
      exact hBdryIn ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ e₁ hP hS
        (by rw [hStep2Bwd_new ⟨0, by decide⟩]; rfl)
    · have ⟨hP, hS⟩ := bigonBdry2_port antiParallel
      exact hBdryOut ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ (D.glue.forward e₁)
        hP hS (by rw [hStep2Fwd_new ⟨1, by decide⟩]; rfl)
    · by_cases hAp : antiParallel = true
      · rw [ite_eq_left hAp]
        have hP : bigonLocalPos antiParallel ⟨1, by decide⟩ = 2 * 1 + 1 := by
          rw [hAp]; exact bigonBdry1_port_true.1
        have hS : ((bigonPerm4 antiParallel).backward ⟨1, by decide⟩).val = 3 := by
          rw [hAp]; exact bigonBdry1_port_true.2
        exact hBdryOut ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (D.glue.forward e₂)
          hP hS (by rw [hStep2Fwd_new ⟨3, by decide⟩]; rfl)
      · rw [ite_eq_right hAp]
        have hF : antiParallel = false := Bool.eq_false_iff.mpr hAp
        have hP : bigonLocalPos antiParallel ⟨1, by decide⟩ = 2 * 1 := by
          rw [hF]; exact bigonBdry1_port_false.1
        have hS : ((bigonPerm4 antiParallel).backward ⟨1, by decide⟩).val = 2 := by
          rw [hF]; exact bigonBdry1_port_false.2
        exact hBdryIn ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ e₂
          hP hS (by rw [hStep2Bwd_new ⟨2, by decide⟩]; rfl)
    · by_cases hAp : antiParallel = true
      · rw [ite_eq_left hAp]
        have hP : bigonLocalPos antiParallel ⟨3, by decide⟩ = 2 * 3 := by
          rw [hAp]; exact bigonBdry3_port_true.1
        have hS : ((bigonPerm4 antiParallel).backward ⟨3, by decide⟩).val = 2 := by
          rw [hAp]; exact bigonBdry3_port_true.2
        exact hBdryIn ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ e₂
          hP hS (by rw [hStep2Bwd_new ⟨2, by decide⟩]; rfl)
      · rw [ite_eq_right hAp]
        have hF : antiParallel = false := Bool.eq_false_iff.mpr hAp
        have hP : bigonLocalPos antiParallel ⟨3, by decide⟩ = 2 * 3 + 1 := by
          rw [hF]; exact bigonBdry3_port_false.1
        have hS : ((bigonPerm4 antiParallel).backward ⟨3, by decide⟩).val = 3 := by
          rw [hF]; exact bigonBdry3_port_false.2
        exact hBdryOut ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ (D.glue.forward e₂)
          hP hS (by rw [hStep2Fwd_new ⟨3, by decide⟩]; rfl)
  refine ⟨hNewAll.1, hNewAll.2.1, hNewAll.2.2.1, hNewAll.2.2.2.1, hNewAll.2.2.2.2, ?_⟩
  intro x h1 h2 h3 h4
  let p : Fin (2 * n) := ⟨x.val / 2, by have := x.isLt; omega0⟩
  by_cases hEven : x.val % 2 = 0
  · have hxIn : x = inHalf p := Fin.ext (by change x.val = 2 * (x.val / 2); omega0)
    have hp1 : p.val ≠ (D.glue.forward e₁).val := fun hEq => h2 (hxIn.trans (congrArg inHalf (Fin.ext hEq)))
    have hp2 : p.val ≠ (D.glue.forward e₂).val := fun hEq => h4 (hxIn.trans (congrArg inHalf (Fin.ext hEq)))
    rw [hxIn]
    have hEmbIn : (⟨(inHalf p).val, by
        change (inHalf p).val < 4 * (n + 2); have := (inHalf p).isLt; omega0⟩ : Fin (4 * D'.crossings)) =
        inHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) := Fin.ext rfl
    change edgeInvFwd D' (⟨(inHalf p).val, by
      change (inHalf p).val < 4 * (n + 2); have := (inHalf p).isLt; omega0⟩ : Fin (4 * D'.crossings)) = _
    rw [hEmbIn, edgeInvFwd_in, edgeInvFwd_in]
    apply Fin.ext
    change 2 * (reord.forward (step2.backward (reord.backward ⟨p.val, _⟩))).val + 1 =
      2 * (D.glue.backward p).val + 1
    rw [(hReordOld p).2]
    have hStep1E2 : (step1.forward ⟨e₂.val, by have := e₂.isLt; omega0⟩).val = (D.glue.forward e₂).val := by
      change (spliceTwoFwd D.glue e₁ ⟨e₂.val, _⟩).val = _
      unfold spliceTwoFwd; rw [dite_eq_left e₂.isLt, ite_eq_right hNeVal.symm]
    have hS2 : step2.backward ⟨p.val, by have := p.isLt; omega0⟩ =
        ⟨(D.glue.backward p).val, by have := (D.glue.backward p).isLt; omega0⟩ := by
      change spliceTwoBwd step1 ⟨e₂.val, _⟩ ⟨p.val, _⟩ = _
      unfold spliceTwoBwd
      rw [dite_eq_left (by have := p.isLt; omega0 : p.val < 2 * n + 2),
          ite_eq_right (by change p.val ≠ (step1.forward ⟨e₂.val, _⟩).val; rw [hStep1E2]; exact hp2)]
      apply Fin.ext
      change (spliceTwoBwd D.glue e₁ ⟨p.val, _⟩).val = (D.glue.backward p).val
      unfold spliceTwoBwd; rw [dite_eq_left p.isLt, ite_eq_right hp1]
    rw [hS2, (hReordOld (D.glue.backward p)).1]
  · have hxOut : x = outHalf p := Fin.ext (by change x.val = 2 * (x.val / 2) + 1; omega0)
    have hp1 : p.val ≠ e₁.val := fun hEq => h1 (hxOut.trans (congrArg outHalf (Fin.ext hEq)))
    have hp2 : p.val ≠ e₂.val := fun hEq => h3 (hxOut.trans (congrArg outHalf (Fin.ext hEq)))
    rw [hxOut]
    have hEmbOut : (⟨(outHalf p).val, by
        change (outHalf p).val < 4 * (n + 2); have := (outHalf p).isLt; omega0⟩ : Fin (4 * D'.crossings)) =
        outHalf (⟨p.val, by have := p.isLt; omega0⟩ : Fin (2 * D'.crossings)) := Fin.ext rfl
    change edgeInvFwd D' (⟨(outHalf p).val, by
      change (outHalf p).val < 4 * (n + 2); have := (outHalf p).isLt; omega0⟩ : Fin (4 * D'.crossings)) = _
    rw [hEmbOut, edgeInvFwd_out, edgeInvFwd_out]
    apply Fin.ext
    change 2 * (reord.forward (step2.forward (reord.backward ⟨p.val, by have := p.isLt; omega0⟩))).val =
      2 * (D.glue.forward p).val
    rw [(hReordOld p).2]
    have hS2 : step2.forward ⟨p.val, by have := p.isLt; omega0⟩ =
        ⟨(D.glue.forward p).val, by have := (D.glue.forward p).isLt; omega0⟩ := by
      change spliceTwoFwd step1 ⟨e₂.val, _⟩ ⟨p.val, _⟩ = _
      unfold spliceTwoFwd
      rw [dite_eq_left (by have := p.isLt; omega0 : p.val < 2 * n + 2), ite_eq_right hp2]
      apply Fin.ext
      change (spliceTwoFwd D.glue e₁ ⟨p.val, _⟩).val = (D.glue.forward p).val
      unfold spliceTwoFwd; rw [dite_eq_left p.isLt, ite_eq_right hp1]
    rw [hS2, (hReordOld (D.glue.forward p)).1]

/-- Exact `stateCircles` comparison for the 4 smoothings of `addBigon` on two edges. -/
private theorem addBigon_stateCircles_all (D : LinkDiagram)
    (e₁ e₂ : Fin (2 * D.crossings)) (hNe : e₁ ≠ e₂)
    (sign : CrossingSign) (antiParallel : Bool) (s : Fin D.crossings → Bool) :
    let D' := addBigon D e₁ e₂ hNe sign antiParallel
    let st (o₁ o₂ : Bool) : Fin (D.crossings + 2) → Bool :=
      snocBool (snocBool s (if sign == .positive then !o₁ else o₁))
        (if sign.reverse == .positive then !o₂ else o₂)
    stateCircles D' (st (!antiParallel) (!antiParallel)) = stateCircles D s ∧
    stateCircles D' (st true false) = stateCircles D' (st false true) ∧
    stateCircles D' (st antiParallel antiParallel) = stateCircles D' (st true false) + 1 := by
  let D' := addBigon D e₁ e₂ hNe sign antiParallel
  let n := D.crossings
  have hn : n = D.crossings := rfl
  have hCross : D'.crossings = n + 2 := rfl
  let mkState (o₁ o₂ : Bool) : Fin D'.crossings → Bool :=
    snocBool (snocBool s (if sign == .positive then !o₁ else o₁))
      (if sign.reverse == .positive then !o₂ else o₂)
  have hOri1 : ∀ o₁ o₂, isOrientedSmoothing (D'.signs ⟨n, by omega0⟩) (mkState o₁ o₂ ⟨n, by omega0⟩) = o₁ := by
    intro o₁ o₂
    have hSg : D'.signs ⟨n, by omega0⟩ = sign := by
      change (if h : n < n then _ else if n = n then sign else sign.reverse) = sign
      rw [dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
    have hSt : mkState o₁ o₂ ⟨n, by omega0⟩ = (if sign == .positive then !o₁ else o₁) := by
      unfold mkState snocBool
      rw [dite_eq_left (by omega0 : n < n + 1), dite_eq_right (Nat.lt_irrefl n)]
    rw [hSg, hSt]; cases sign <;> cases o₁ <;> rfl
  have hOri2 : ∀ o₁ o₂, isOrientedSmoothing (D'.signs ⟨n + 1, by omega0⟩) (mkState o₁ o₂ ⟨n + 1, by omega0⟩) = o₂ := by
    intro o₁ o₂
    have hSg : D'.signs ⟨n + 1, by omega0⟩ = sign.reverse := by
      change (if h : n + 1 < n then _ else if n + 1 = n then sign else sign.reverse) = sign.reverse
      rw [dite_eq_right (by omega0 : ¬ (n + 1 < n)), ite_eq_right (by omega0 : n + 1 ≠ n)]
    have hSt : mkState o₁ o₂ ⟨n + 1, by omega0⟩ = (if sign.reverse == .positive then !o₂ else o₂) := by
      unfold mkState snocBool; rw [dite_eq_right (Nat.lt_irrefl (n + 1))]
    rw [hSg, hSt]; cases sign <;> cases o₂ <;> rfl
  have hOldSign : ∀ c : Fin n, D'.signs ⟨c.val, by have := c.isLt; omega0⟩ = D.signs c := fun c =>
    dite_eq_left c.isLt
  have hOldState : ∀ o₁ o₂ (c : Fin n), mkState o₁ o₂ ⟨c.val, by have := c.isLt; omega0⟩ = s c := fun o₁ o₂ c => by
    unfold mkState snocBool
    rw [dite_eq_left (by have := c.isLt; omega0 : c.val < n + 1), dite_eq_left c.isLt]
  let emb (x : Fin (4 * n)) : Fin (4 * D'.crossings) := ⟨x.val, by have := x.isLt; omega0⟩
  let loc (u : Fin 8) : Fin (4 * D'.crossings) :=
    ⟨4 * n + bigonLocalPos antiParallel u, by have := bigonLocalPos_lt antiParallel u; omega0⟩
  have hLocInj : ∀ a b : Fin 8, loc a = loc b → a = b := by
    intro a b hEq
    have hVal : bigonLocalPos antiParallel a = bigonLocalPos antiParallel b := by
      have hv := congrArg Fin.val hEq
      change 4 * n + bigonLocalPos antiParallel a = 4 * n + bigonLocalPos antiParallel b at hv
      omega0
    rw [← bigonLocalSlot_pos antiParallel a, ← bigonLocalSlot_pos antiParallel b, hVal]
  have hSmoothOld : ∀ o₁ o₂ (x : Fin (4 * n)),
      smoothInvFwd D' (mkState o₁ o₂) (emb x) = emb (smoothInvFwd D s x) := by
    intro o₁ o₂ x
    let c : Fin n := ⟨x.val / 4, by have := x.isLt; omega0⟩
    let r := x.val % 4
    have hr : r < 4 := by omega0
    have hxEq : x = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
      Fin.ext (by change x.val = 4 * (x.val / 4) + x.val % 4; omega0)
    rw [hxEq]
    apply Fin.ext
    rw [smoothInvFwd_eval D' (mkState o₁ o₂) ⟨c.val, by have := c.isLt; omega0⟩ r hr,
        smoothInvFwd_eval D s c r hr, hOldSign c, hOldState o₁ o₂ c]
  have hSmoothLoc : ∀ o₁ o₂ (u : Fin 8),
      (smoothInv D' (mkState o₁ o₂)).forward (loc u) = loc (bigonLocalSmooth antiParallel o₁ o₂ u) := by
    intro o₁ o₂ u
    let raw := bigonLocalPos antiParallel u
    have hraw : raw < 8 := bigonLocalPos_lt antiParallel u
    apply Fin.ext
    change (smoothInvFwd D' (mkState o₁ o₂) ⟨4 * n + raw, _⟩).val =
      4 * n + bigonLocalPos antiParallel (bigonLocalSlot antiParallel
        (if raw < 4 then smoothOffset o₁ raw else 4 + smoothOffset o₂ (raw - 4)))
    by_cases h4 : raw < 4
    · rw [ite_eq_left h4,
          bigonLocalPos_slot antiParallel ⟨smoothOffset o₁ raw, by have := smoothOffset_lt o₁ raw; omega0⟩,
          smoothInvFwd_eval D' (mkState o₁ o₂) ⟨n, by omega0⟩ raw h4, hOri1 o₁ o₂]
    · rw [ite_eq_right h4,
          bigonLocalPos_slot antiParallel ⟨4 + smoothOffset o₂ (raw - 4), by
            have := smoothOffset_lt o₂ (raw - 4); omega0⟩]
      have hSub : (⟨4 * n + raw, by omega0⟩ : Fin (4 * D'.crossings)) =
          ⟨4 * (n + 1) + (raw - 4), by omega0⟩ :=
        Fin.ext (by change 4 * n + raw = 4 * (n + 1) + (raw - 4); omega0)
      have hEval := smoothInvFwd_eval D' (mkState o₁ o₂) ⟨n + 1, by omega0⟩ (raw - 4) (by omega0)
      change (smoothInvFwd D' (mkState o₁ o₂) ⟨4 * n + raw, by omega0⟩).val = 4 * n + (4 + smoothOffset o₂ (raw - 4))
      rw [hSub, hEval, hOri2 o₁ o₂]
      change 4 * (n + 1) + smoothOffset o₂ (raw - 4) = 4 * n + (4 + smoothOffset o₂ (raw - 4))
      omega0
  have ⟨hIntE0, hB0, hB2, hB1, hB3, hExtE⟩ := addBigon_edge_eval D e₁ e₂ hNe sign antiParallel
  have hIntE : ∀ i : Fin 4,
      (edgeInv D').forward (loc ⟨4 + i.val, by have := i.isLt; omega0⟩) =
        loc ⟨4 + (bigonIntEdge i).val, by have := (bigonIntEdge i).isLt; omega0⟩ := hIntE0
  have hExtS : ∀ o₁ o₂ o₁' o₂' (h : Fin (4 * D'.crossings)), (∀ u, loc u ≠ h) →
      (smoothInv D' (mkState o₁ o₂)).forward h = (smoothInv D' (mkState o₁' o₂')).forward h := by
    intro o₁ o₂ o₁' o₂' h hNotIn
    have hLt : h.val < 4 * n := by
      by_cases hL : h.val < 4 * n
      · exact hL
      · let raw := h.val - 4 * n
        have hraw : raw < 8 := by have := h.isLt; omega0
        let u := bigonLocalSlot antiParallel raw
        have hHit : loc u = h := by
          apply Fin.ext
          change 4 * n + bigonLocalPos antiParallel (bigonLocalSlot antiParallel raw) = h.val
          rw [bigonLocalPos_slot antiParallel ⟨raw, hraw⟩]
          change 4 * n + (h.val - 4 * n) = h.val; omega0
        exact False.elim (hNotIn u hHit)
    let x : Fin (4 * n) := ⟨h.val, hLt⟩
    have hxEq : h = emb x := Fin.ext rfl
    rw [hxEq]
    change smoothInvFwd D' (mkState o₁ o₂) (emb x) = smoothInvFwd D' (mkState o₁' o₂') (emb x)
    rw [hSmoothOld o₁ o₂ x, hSmoothOld o₁' o₂' x]
  -- Part 2 & 3: instant via `orbitCount_of_localTangle` + kernel-checked certificates!
  have hPart2 : stateCircles D' (mkState true false) = stateCircles D' (mkState false true) := by
    have hOrb := orbitCount_of_localTangle (edgeInv D')
      (smoothInv D' (mkState true false)) (smoothInv D' (mkState false true))
      loc hLocInj bigonIntEdge
      (bigonTableTF antiParallel) (bigonTableFT antiParallel)
      hIntE
      (fun u => (hSmoothLoc true false u).trans (congrArg loc (bigonLocalSmooth_eq_tableTF antiParallel u)))
      (fun u => (hSmoothLoc false true u).trans (congrArg loc (bigonLocalSmooth_eq_tableFT antiParallel u)))
      (hExtS true false false true)
      (bigonCertTF_FT antiParallel)
    have h1 := two_mul_stateCircles D' (mkState true false)
    have h2 := two_mul_stateCircles D' (mkState false true)
    change orbitCount (stateStep D' (mkState true false)) + 0 =
      orbitCount (stateStep D' (mkState false true)) + 0 at hOrb
    omega0
  have hPart3 : stateCircles D' (mkState antiParallel antiParallel) =
      stateCircles D' (mkState true false) + 1 := by
    have hOrb := orbitCount_of_localTangle (edgeInv D')
      (smoothInv D' (mkState true false)) (smoothInv D' (mkState antiParallel antiParallel))
      loc hLocInj bigonIntEdge
      (bigonTableTF antiParallel) (bigonTableLoop antiParallel)
      hIntE
      (fun u => (hSmoothLoc true false u).trans (congrArg loc (bigonLocalSmooth_eq_tableTF antiParallel u)))
      (fun u => (hSmoothLoc antiParallel antiParallel u).trans
        (congrArg loc (bigonLocalSmooth_eq_tableLoop antiParallel u)))
      (hExtS true false antiParallel antiParallel)
      (bigonCertTF_Loop antiParallel)
    have h1 := two_mul_stateCircles D' (mkState true false)
    have h2 := two_mul_stateCircles D' (mkState antiParallel antiParallel)
    change orbitCount (stateStep D' (mkState true false)) + 2 =
      orbitCount (stateStep D' (mkState antiParallel antiParallel)) + 0 at hOrb
    omega0
  -- Part 1: identity smoothing `(!antiParallel, !antiParallel)` via direct 3-step `OrbitBridge`!
  have hPart1 : stateCircles D' (mkState (!antiParallel) (!antiParallel)) = stateCircles D s := by
    let sId := mkState (!antiParallel) (!antiParallel)
    let f := stateStep D s
    let f' := stateStep D' sId
    let hO1 : Fin (4 * n) := outHalf e₁
    let hI1 : Fin (4 * n) := inHalf (D.glue.forward e₁)
    let hO2 : Fin (4 * n) := outHalf e₂
    let hI2 : Fin (4 * n) := inHalf (D.glue.forward e₂)
    have hDistinct : hO1 ≠ hI1 ∧ hO1 ≠ hO2 ∧ hO1 ≠ hI2 ∧ hI1 ≠ hO2 ∧ hI1 ≠ hI2 ∧ hO2 ≠ hI2 := by
      have hNeV : e₁.val ≠ e₂.val := fun h => hNe (Fin.ext h)
      have hNeF : (D.glue.forward e₁).val ≠ (D.glue.forward e₂).val := by
        intro hEq
        have hB := congrArg D.glue.backward (Fin.ext hEq : D.glue.forward e₁ = D.glue.forward e₂)
        rw [D.glue.backward_forward, D.glue.backward_forward] at hB; exact hNe hB
      refine ⟨fun h => by have hv := congrArg Fin.val h; change 2 * e₁.val + 1 = 2 * _ at hv; omega0,
        fun h => hNeV (by have hv := congrArg Fin.val h; change 2 * e₁.val + 1 = 2 * e₂.val + 1 at hv; omega0),
        fun h => by have hv := congrArg Fin.val h; change 2 * e₁.val + 1 = 2 * _ at hv; omega0,
        fun h => by have hv := congrArg Fin.val h; change 2 * _ = 2 * e₂.val + 1 at hv; omega0,
        fun h => hNeF (by have hv := congrArg Fin.val h; change 2 * _ = 2 * _ at hv; omega0),
        fun h => by have hv := congrArg Fin.val h; change 2 * e₂.val + 1 = 2 * _ at hv; omega0⟩
    have hE_O1 : edgeInvFwd D' (emb hO1) = loc ⟨0, by decide⟩ := by
      have h0 : edgeInvFwd D' (loc ⟨0, by decide⟩) = emb hO1 := hB0
      rw [← h0, edgeInvFwd_inv]
    have hE_I1 : edgeInvFwd D' (emb hI1) = loc ⟨2, by decide⟩ := by
      have h2 : edgeInvFwd D' (loc ⟨2, by decide⟩) = emb hI1 := hB2
      rw [← h2, edgeInvFwd_inv]
    have hE_O2 : edgeInvFwd D' (emb hO2) = loc (bigonO2Slot antiParallel) := by
      unfold bigonO2Slot
      by_cases hAp : antiParallel = true
      · rw [ite_eq_left hAp]
        have hB3' : edgeInvFwd D' (loc ⟨3, by decide⟩) = emb hO2 := by rw [hB3, ite_eq_left hAp]
        rw [← hB3', edgeInvFwd_inv]
      · rw [ite_eq_right hAp]
        have hB1' : edgeInvFwd D' (loc ⟨1, by decide⟩) = emb hO2 := by rw [hB1, ite_eq_right hAp]
        rw [← hB1', edgeInvFwd_inv]
    have hE_I2 : edgeInvFwd D' (emb hI2) = loc (bigonI2Slot antiParallel) := by
      unfold bigonI2Slot
      by_cases hAp : antiParallel = true
      · rw [ite_eq_left hAp]
        have hB1' : edgeInvFwd D' (loc ⟨1, by decide⟩) = emb hI2 := by rw [hB1, ite_eq_left hAp]
        rw [← hB1', edgeInvFwd_inv]
      · rw [ite_eq_right hAp]
        have hB3' : edgeInvFwd D' (loc ⟨3, by decide⟩) = emb hI2 := by rw [hB3, ite_eq_right hAp]
        rw [← hB3', edgeInvFwd_inv]
    let targetOfIdx (k : Fin 4) : Fin (4 * n) :=
      match k.val with
      | 0 => f.forward hI1
      | 1 => f.forward hO1
      | 2 => f.forward hI2
      | _ => f.forward hO2
    let targetOf (u : Fin 8) : Fin (4 * n) := targetOfIdx (bigonIdTargetIdx antiParallel u)
    have hStepLoc : ∀ u : Fin 8, f'.forward (loc u) =
        if h : u.val < 4 then
          emb (targetOf u)
        else
          loc (bigonIdNextSlot antiParallel ⟨u.val - 4, by have := u.isLt; omega0⟩) := by
      intro u
      by_cases hu4 : u.val < 4
      · rw [dite_eq_left hu4]
        change smoothInvFwd D' sId (edgeInvFwd D' (loc u)) = emb (targetOf u)
        rcases u with ⟨uv, huv⟩
        match uv, huv with
        | 0, _ =>
            rw [hB0, hSmoothOld]
            have hT : targetOf ⟨0, by decide⟩ = f.forward hI1 := congrArg targetOfIdx (bigonIdTarget_b0 antiParallel)
            rw [hT]
            change emb (smoothInvFwd D s (outHalf e₁)) =
              emb (smoothInvFwd D s (edgeInvFwd D (inHalf (D.glue.forward e₁))))
            rw [edgeInvFwd_in, D.glue.backward_forward]
        | 1, _ =>
            rw [hB1]
            have hT : targetOf ⟨1, by decide⟩ =
                targetOfIdx (if antiParallel then ⟨3, by decide⟩ else ⟨2, by decide⟩) :=
              congrArg targetOfIdx (bigonIdTarget_b1 antiParallel)
            rw [hT]
            by_cases hAp : antiParallel = true
            · rw [ite_eq_left hAp, ite_eq_left hAp, hSmoothOld]
              change emb (smoothInvFwd D s (inHalf (D.glue.forward e₂))) =
                emb (smoothInvFwd D s (edgeInvFwd D (outHalf e₂)))
              rw [edgeInvFwd_out]
            · rw [ite_eq_right hAp, ite_eq_right hAp, hSmoothOld]
              change emb (smoothInvFwd D s (outHalf e₂)) =
                emb (smoothInvFwd D s (edgeInvFwd D (inHalf (D.glue.forward e₂))))
              rw [edgeInvFwd_in, D.glue.backward_forward]
        | 2, _ =>
            rw [hB2, hSmoothOld]
            have hT : targetOf ⟨2, by decide⟩ = f.forward hO1 := congrArg targetOfIdx (bigonIdTarget_b2 antiParallel)
            rw [hT]
            change emb (smoothInvFwd D s (inHalf (D.glue.forward e₁))) =
              emb (smoothInvFwd D s (edgeInvFwd D (outHalf e₁)))
            rw [edgeInvFwd_out]
        | 3, _ =>
            rw [hB3]
            have hT : targetOf ⟨3, by decide⟩ =
                targetOfIdx (if antiParallel then ⟨2, by decide⟩ else ⟨3, by decide⟩) :=
              congrArg targetOfIdx (bigonIdTarget_b3 antiParallel)
            rw [hT]
            by_cases hAp : antiParallel = true
            · rw [ite_eq_left hAp, ite_eq_left hAp, hSmoothOld]
              change emb (smoothInvFwd D s (outHalf e₂)) =
                emb (smoothInvFwd D s (edgeInvFwd D (inHalf (D.glue.forward e₂))))
              rw [edgeInvFwd_in, D.glue.backward_forward]
            · rw [ite_eq_right hAp, ite_eq_right hAp, hSmoothOld]
              change emb (smoothInvFwd D s (inHalf (D.glue.forward e₂))) =
                emb (smoothInvFwd D s (edgeInvFwd D (outHalf e₂)))
              rw [edgeInvFwd_out]
        | uv + 4, huv =>
            have hGe : 4 ≤ (⟨uv + 4, huv⟩ : Fin 8).val := by change 4 ≤ uv + 4; omega0
            exact False.elim (Nat.not_le.mpr hu4 hGe)
      · rw [dite_eq_right hu4]
        let iu : Fin 4 := ⟨u.val - 4, by have := u.isLt; omega0⟩
        have huEq : u = ⟨4 + iu.val, by have := iu.isLt; omega0⟩ := Fin.ext (by change u.val = 4 + (u.val - 4); omega0)
        change (smoothInv D' sId).forward (edgeInvFwd D' (loc u)) = _
        have hE : edgeInvFwd D' (loc u) = edgeInvFwd D' (loc ⟨4 + iu.val, by have := iu.isLt; omega0⟩) :=
          congrArg (edgeInvFwd D') (congrArg loc huEq)
        rw [hE]
        have hEI : edgeInvFwd D' (loc ⟨4 + iu.val, by have := iu.isLt; omega0⟩) =
            loc ⟨4 + (bigonIntEdge iu).val, by have := (bigonIntEdge iu).isLt; omega0⟩ := hIntE iu
        rw [hEI, hSmoothLoc]; rfl
    have hTargetPreserve : ∀ u : Fin 8, (hu : ¬ (u.val < 4)) →
        targetOf (bigonIdNextSlot antiParallel ⟨u.val - 4, by have := u.isLt; omega0⟩) = targetOf u := by
      intro u hu
      let iu : Fin 4 := ⟨u.val - 4, by have := u.isLt; omega0⟩
      have huEq : u = ⟨4 + iu.val, by have := iu.isLt; omega0⟩ :=
        Fin.ext (by change u.val = 4 + (u.val - 4); omega0)
      unfold targetOf
      rw [bigonIdNextSlot_target antiParallel iu, ← huEq]
    have hReachToEmb : ∀ u : Fin 8, ∃ t : Nat, iterateForward f' t (loc u) = emb (targetOf u) := by
      intro u
      by_cases hu4 : u.val < 4
      · refine ⟨1, ?_⟩
        change f'.forward (loc u) = emb (targetOf u)
        rw [hStepLoc u, dite_eq_left hu4]
      · let iu : Fin 4 := ⟨u.val - 4, by have := u.isLt; omega0⟩
        let nextU := bigonIdNextSlot antiParallel iu
        have hNextLt : nextU.val < 4 := bigonIdNextSlot_lt antiParallel iu
        refine ⟨2, ?_⟩
        change f'.forward (f'.forward (loc u)) = emb (targetOf u)
        rw [hStepLoc u, dite_eq_right hu4, hStepLoc nextU, dite_eq_left hNextLt, hTargetPreserve u hu4]
    have hEntryOf : ∀ x : Fin (4 * n),
        (x = hO1 ∨ x = hI1 ∨ x = hO2 ∨ x = hI2) →
        ∃ u : Fin 8, f'.forward (emb x) = loc u ∧ targetOf u = f.forward x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine ⟨bigonLocalSmooth antiParallel (!antiParallel) (!antiParallel) ⟨0, by decide⟩, ?_,
            congrArg targetOfIdx (bigonIdTarget_s0 antiParallel)⟩
        change (smoothInv D' sId).forward (edgeInvFwd D' (emb hO1)) = _
        rw [hE_O1, hSmoothLoc]
      · refine ⟨bigonLocalSmooth antiParallel (!antiParallel) (!antiParallel) ⟨2, by decide⟩, ?_,
            congrArg targetOfIdx (bigonIdTarget_s2 antiParallel)⟩
        change (smoothInv D' sId).forward (edgeInvFwd D' (emb hI1)) = _
        rw [hE_I1, hSmoothLoc]
      · refine ⟨bigonLocalSmooth antiParallel (!antiParallel) (!antiParallel) (bigonO2Slot antiParallel), ?_,
            congrArg targetOfIdx (bigonIdTarget_o2 antiParallel)⟩
        change (smoothInv D' sId).forward (edgeInvFwd D' (emb hO2)) = _
        rw [hE_O2, hSmoothLoc]
      · refine ⟨bigonLocalSmooth antiParallel (!antiParallel) (!antiParallel) (bigonI2Slot antiParallel), ?_,
            congrArg targetOfIdx (bigonIdTarget_i2 antiParallel)⟩
        change (smoothInv D' sId).forward (edgeInvFwd D' (emb hI2)) = _
        rw [hE_I2, hSmoothLoc]
    have hLocSlotOfNew : ∀ y : Fin (4 * D'.crossings), ¬ (y.val < 4 * n) →
        ∃ u : Fin 8, loc u = y := by
      intro y hy
      let raw := y.val - 4 * n
      have hraw : raw < 8 := by have := y.isLt; omega0
      refine ⟨bigonLocalSlot antiParallel raw, ?_⟩
      apply Fin.ext
      change 4 * n + bigonLocalPos antiParallel (bigonLocalSlot antiParallel raw) = y.val
      rw [bigonLocalPos_slot antiParallel ⟨raw, hraw⟩]
      change 4 * n + (y.val - 4 * n) = y.val; omega0
    have hSlotOfLoc : ∀ u : Fin 8, bigonLocalSlot antiParallel ((loc u).val - 4 * n) = u := by
      intro u
      have hSub : (loc u).val - 4 * n = bigonLocalPos antiParallel u := by
        change 4 * n + bigonLocalPos antiParallel u - 4 * n = _; omega0
      rw [hSub, bigonLocalSlot_pos antiParallel u]
    let B : OrbitBridge f f' 0 0 :=
      { toTwo := fun x => Sum.inl (emb x)
        toOne := fun y =>
          if h : y.val < 4 * n then Sum.inl ⟨y.val, h⟩
          else Sum.inl (targetOf (bigonLocalSlot antiParallel (y.val - 4 * n)))
        rep₁ := fun r => False.elim (Nat.not_lt_zero r.val r.isLt)
        rep₂ := fun r => False.elim (Nat.not_lt_zero r.val r.isLt)
        toTwo_rep₁ := fun r => False.elim (Nat.not_lt_zero r.val r.isLt)
        toOne_rep₂ := fun r => False.elim (Nat.not_lt_zero r.val r.isLt)
        step₁ := fun x => by
          refine ⟨emb (f.forward x), rfl, ?_⟩
          by_cases h1 : x = hO1
          · rcases hEntryOf x (Or.inl h1) with ⟨u, huStep, huTgt⟩
            rcases hReachToEmb u with ⟨t, ht⟩
            refine ⟨1 + t, ?_⟩
            rw [iterateForward_add]
            change iterateForward f' t (f'.forward (emb x)) = emb (f.forward x)
            rw [huStep, ht, huTgt]
          · by_cases h2 : x = hI1
            · rcases hEntryOf x (Or.inr (Or.inl h2)) with ⟨u, huStep, huTgt⟩
              rcases hReachToEmb u with ⟨t, ht⟩
              refine ⟨1 + t, ?_⟩
              rw [iterateForward_add]
              change iterateForward f' t (f'.forward (emb x)) = emb (f.forward x)
              rw [huStep, ht, huTgt]
            · by_cases h3 : x = hO2
              · rcases hEntryOf x (Or.inr (Or.inr (Or.inl h3))) with ⟨u, huStep, huTgt⟩
                rcases hReachToEmb u with ⟨t, ht⟩
                refine ⟨1 + t, ?_⟩
                rw [iterateForward_add]
                change iterateForward f' t (f'.forward (emb x)) = emb (f.forward x)
                rw [huStep, ht, huTgt]
              · by_cases h4 : x = hI2
                · rcases hEntryOf x (Or.inr (Or.inr (Or.inr h4))) with ⟨u, huStep, huTgt⟩
                  rcases hReachToEmb u with ⟨t, ht⟩
                  refine ⟨1 + t, ?_⟩
                  rw [iterateForward_add]
                  change iterateForward f' t (f'.forward (emb x)) = emb (f.forward x)
                  rw [huStep, ht, huTgt]
                · refine ⟨1, ?_⟩
                  change smoothInvFwd D' sId (edgeInvFwd D' (emb x)) = emb (smoothInvFwd D s (edgeInvFwd D x))
                  rw [hExtE x h1 h2 h3 h4, hSmoothOld]
        step₂ := fun y => by
          by_cases hy : y.val < 4 * n
          · let x : Fin (4 * n) := ⟨y.val, hy⟩
            have hyEq : y = emb x := Fin.ext rfl
            rw [hyEq, dite_eq_left hy]
            by_cases h1 : x = hO1
            · rcases hEntryOf x (Or.inl h1) with ⟨u, huStep, huTgt⟩
              refine ⟨f.forward x, ?_, 1, rfl⟩
              rw [huStep, dite_eq_right (by change ¬ (4 * n + bigonLocalPos antiParallel u < 4 * n); omega0)]
              rw [hSlotOfLoc u, huTgt]
            · by_cases h2 : x = hI1
              · rcases hEntryOf x (Or.inr (Or.inl h2)) with ⟨u, huStep, huTgt⟩
                refine ⟨f.forward x, ?_, 1, rfl⟩
                rw [huStep, dite_eq_right (by change ¬ (4 * n + bigonLocalPos antiParallel u < 4 * n); omega0)]
                rw [hSlotOfLoc u, huTgt]
              · by_cases h3 : x = hO2
                · rcases hEntryOf x (Or.inr (Or.inr (Or.inl h3))) with ⟨u, huStep, huTgt⟩
                  refine ⟨f.forward x, ?_, 1, rfl⟩
                  rw [huStep, dite_eq_right (by change ¬ (4 * n + bigonLocalPos antiParallel u < 4 * n); omega0)]
                  rw [hSlotOfLoc u, huTgt]
                · by_cases h4 : x = hI2
                  · rcases hEntryOf x (Or.inr (Or.inr (Or.inr h4))) with ⟨u, huStep, huTgt⟩
                    refine ⟨f.forward x, ?_, 1, rfl⟩
                    rw [huStep, dite_eq_right (by change ¬ (4 * n + bigonLocalPos antiParallel u < 4 * n); omega0)]
                    rw [hSlotOfLoc u, huTgt]
                  · refine ⟨f.forward x, ?_, 1, rfl⟩
                    have hStep : f'.forward (emb x) = emb (f.forward x) := by
                      change smoothInvFwd D' sId (edgeInvFwd D' (emb x)) = emb (smoothInvFwd D s (edgeInvFwd D x))
                      rw [hExtE x h1 h2 h3 h4, hSmoothOld]
                    rw [hStep, dite_eq_left (f.forward x).isLt]
          · rcases hLocSlotOfNew y hy with ⟨u, huEq⟩
            have hSlot : bigonLocalSlot antiParallel (y.val - 4 * n) = u := by
              rw [← huEq, hSlotOfLoc u]
            rw [dite_eq_right hy, hSlot, ← huEq]
            refine ⟨targetOf u, ?_, 0, rfl⟩
            by_cases hu4 : u.val < 4
            · rw [hStepLoc u, dite_eq_left hu4, dite_eq_left (targetOf u).isLt]
            · let nextU := bigonIdNextSlot antiParallel ⟨u.val - 4, by have := u.isLt; omega0⟩
              rw [hStepLoc u, dite_eq_right hu4,
                  dite_eq_right (by change ¬ (4 * n + bigonLocalPos antiParallel nextU < 4 * n); omega0)]
              rw [hSlotOfLoc nextU, hTargetPreserve u hu4]
        round₁ := fun x => ⟨x, dite_eq_left x.isLt, 0, rfl⟩
        round₂ := fun y => by
          by_cases hy : y.val < 4 * n
          · rw [dite_eq_left hy]; exact ⟨y, rfl, 0, rfl⟩
          · rcases hLocSlotOfNew y hy with ⟨u, huEq⟩
            have hSlot : bigonLocalSlot antiParallel (y.val - 4 * n) = u := by
              rw [← huEq, hSlotOfLoc u]
            rw [dite_eq_right hy, hSlot, ← huEq]
            exact ⟨emb (targetOf u), rfl, hReachToEmb u⟩ }
    have hC := stateCircles_of_bridge (L₁ := 0) (L₂ := 0) B
    change stateCircles D' sId = stateCircles D s
    omega0
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Bigon circle-count case split (top-level so `match` never captures local hypotheses). -/
private def bigonCircVal (ap o₁ o₂ : Bool) (r0 rU : Nat) : Nat :=
  match ap, o₁, o₂ with
  | true, false, false => r0
  | true, true, true => rU + 1
  | true, _, _ => rU
  | false, true, true => r0
  | false, false, false => rU + 1
  | false, _, _ => rU

/-- Matches the 4 bigon-state circle counts to `bigonCircVal`. -/
private theorem bigonCircMatch (t : Nat) (f : Bool → Bool → Nat) (ap : Bool) (c0 : Nat)
    (hId : f (!ap) (!ap) = c0)
    (hEqTF : f true false = f false true)
    (hLoop : f ap ap = f true false + 1)
    (o₁ o₂ : Bool) :
    t + f o₁ o₂ = bigonCircVal ap o₁ o₂ (t + c0) (t + f true false) := by
  cases ap <;> cases o₁ <;> cases o₂ <;> unfold bigonCircVal
  · rw [hLoop, Nat.add_assoc]
  · rw [hEqTF]
  · rfl
  · exact congrArg (t + ·) hId
  · exact congrArg (t + ·) hId
  · rw [hEqTF]
  · rfl
  · rw [hLoop, Nat.add_assoc]

/-- Reidemeister II on two distinct edges (parallel or anti-parallel) preserves the Kauffman bracket identically. -/
theorem bracket_addBigon (D : LinkDiagram) (e₁ e₂ : Fin (2 * D.crossings)) (hNe : e₁ ≠ e₂)
    (sign : CrossingSign) (antiParallel : Bool) :
    bracket (addBigon D e₁ e₂ hNe sign antiParallel) = bracket D := by
  have hPosC : 0 < D.crossings := by have := e₁.isLt; omega0
  unfold bracket
  change add
      (add (sumStates D.crossings
              (fun s => stateTerm (addBigon D e₁ e₂ hNe sign antiParallel) (snocBool (snocBool s false) false)))
           (sumStates D.crossings
              (fun s => stateTerm (addBigon D e₁ e₂ hNe sign antiParallel) (snocBool (snocBool s true) false))))
      (add (sumStates D.crossings
              (fun s => stateTerm (addBigon D e₁ e₂ hNe sign antiParallel) (snocBool (snocBool s false) true)))
           (sumStates D.crossings
              (fun s => stateTerm (addBigon D e₁ e₂ hNe sign antiParallel) (snocBool (snocBool s true) true)))) =
    sumStates D.crossings (stateTerm D)
  rw [← sumStates_add, ← sumStates_add, ← sumStates_add]
  refine sumStates_congr (fun s => ?_)
  unfold stateTerm totalCircles
  let D' := addBigon D e₁ e₂ hNe sign antiParallel
  have hTriv : D'.trivialCircles = D.trivialCircles := rfl
  let st (o₁ o₂ : Bool) : Fin (D.crossings + 2) → Bool :=
    snocBool (snocBool s (if sign == .positive then !o₁ else o₁))
      (if sign.reverse == .positive then !o₂ else o₂)
  have ⟨hId, hEqTF, hLoop⟩ := addBigon_stateCircles_all D e₁ e₂ hNe sign antiParallel s
  let f (o₁ o₂ : Bool) : Nat := stateCircles D' (st o₁ o₂)
  have hId' : f (!antiParallel) (!antiParallel) = stateCircles D s := hId
  have hEqTF' : f true false = f false true := hEqTF
  have hLoop' : f antiParallel antiParallel = f true false + 1 := hLoop
  let r0 := D.trivialCircles + stateCircles D s
  let rU := D.trivialCircles + f true false
  have hR0 : 0 < r0 := by have := stateCircles_pos_of_crossings_pos D hPosC s; omega0
  have hRU : 0 < rU := by
    have := stateCircles_pos_of_crossings_pos D' (by change 0 < D.crossings + 2; omega0) (st true false)
    dsimp only [rU, f]; omega0
  have hStateMatch : ∀ b₁ b₂ : Bool,
      stateCircles D' (snocBool (snocBool s b₁) b₂) =
        f (isOrientedSmoothing sign b₁) (isOrientedSmoothing sign.reverse b₂) := by
    intro b₁ b₂
    refine stateCircles_congr D' (fun i => ?_)
    have hB1 : (if sign == .positive then !(isOrientedSmoothing sign b₁)
        else isOrientedSmoothing sign b₁) = b₁ := by
      cases sign <;> cases b₁ <;> rfl
    have hB2 : (if sign.reverse == .positive then !(isOrientedSmoothing sign.reverse b₂)
        else isOrientedSmoothing sign.reverse b₂) = b₂ := by
      cases sign <;> cases b₂ <;> rfl
    unfold st
    rw [hB1, hB2]
  have hTermEq : ∀ b₁ b₂ : Bool,
      stateTerm D' (snocBool (snocBool s b₁) b₂) =
      mul (varPow (stateExp D.crossings s + (if b₁ then -1 else 1) + (if b₂ then -1 else 1)))
        (pow kauffmanD (bigonCircVal antiParallel (isOrientedSmoothing sign b₁)
          (isOrientedSmoothing sign.reverse b₂) r0 rU - 1)) := by
    intro b₁ b₂
    unfold stateTerm totalCircles
    change mul (varPow (stateExp (D.crossings + 2) (snocBool (snocBool s b₁) b₂)))
        (pow kauffmanD (D'.trivialCircles + stateCircles D' (snocBool (snocBool s b₁) b₂) - 1)) = _
    rw [stateExp_snocBool, stateExp_snocBool, hTriv, hStateMatch b₁ b₂]
    have hM := bigonCircMatch D.trivialCircles f antiParallel (stateCircles D s)
      hId' hEqTF' hLoop' (isOrientedSmoothing sign b₁) (isOrientedSmoothing sign.reverse b₂)
    rw [hM]
  change add (add (stateTerm D' (snocBool (snocBool s false) false))
                  (stateTerm D' (snocBool (snocBool s true) false)))
             (add (stateTerm D' (snocBool (snocBool s false) true))
                  (stateTerm D' (snocBool (snocBool s true) true))) =
    mul (varPow (stateExp D.crossings s)) (pow kauffmanD (r0 - 1))
  rw [hTermEq false false, hTermEq true false, hTermEq false true, hTermEq true true]
  exact cancel_pair_sum (stateExp D.crossings s) r0 rU hR0 hRU sign antiParallel

end

end Purelib.Topology.Knot.Invariants.KauffmanBracket.Reidemeister
