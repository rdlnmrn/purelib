module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Braid.TemperleyLieb
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Diagram.Reidemeister
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.SpanBound
import Purelib.Data.Fin.Cardinality
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Knot.Invariants.KauffmanBracket.Reidemeister
import Purelib.Topology.Knot.Invariants.KauffmanBracket.SlideR3

/-!
# Constructive Jones polynomial on oriented planar link diagrams

Defines the writhe-normalized Kauffman-bracket Jones polynomial
`jones D = (-A³)^{-writhe(D)} · bracket(D)` in `ℤ[A, A⁻¹]` (with `t = A⁻⁴`), proves full
invariance under all elementary Reidemeister moves (`iso`, `r1Edge`, `r1Circle`, `r2Edges`,
`r2Circles`, `r3`) and `Equivalent`, proves the mirror-reflection law
`jones D.mirror = invertVar (jones D)`, and derives constructive knot/link separation and
chirality obstructions.
-/

namespace Purelib.Topology.Knot.Invariants.Jones

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Nat
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.SpanBound
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Reidemeister
open Purelib.Topology.Knot.Invariants.KauffmanBracket.SlideR3

public section

/-- The Jones polynomial of an oriented planar link diagram in the Kauffman variable `A`
(`t = A⁻⁴`), defined as `(-A³)^{-writhe(D)} · bracket(D)`. -/
@[expose] def jones (D : LinkDiagram) : LaurentInt :=
  mul (negA3Pow (-D.writhe)) (bracket D)

/-- The Jones polynomial of a braid closure evaluated via its canonical planar link diagram. -/
@[expose] def braidDiagramJones (closure : Closure) : LaurentInt :=
  jones (ofBraidClosure closure)

/-- The unknot has Jones polynomial `1`. -/
theorem jones_unknot : jones LinkDiagram.unknot = one := by
  unfold jones
  have hW : LinkDiagram.unknot.writhe = 0 := rfl
  rw [hW, bracket_unknot]
  exact mul_one one

/-- The `k`-component unlink has Jones polynomial `d^{k - 1}` where `d = -A² - A⁻²`. -/
theorem jones_unlink (k : Nat) : jones (LinkDiagram.unlink k) = pow kauffmanD (k - 1) := by
  unfold jones
  have hW : (LinkDiagram.unlink k).writhe = 0 := rfl
  rw [hW, bracket_unlink]
  exact one_mul _

/-- Adding one disjoint unknotted circle multiplies the Jones polynomial by `d = -A² - A⁻²`. -/
theorem jones_addCircle (D : LinkDiagram) (hNonEmpty : 0 < D.crossings ∨ 0 < D.trivialCircles) :
    jones D.addCircle = mul kauffmanD (jones D) := by
  unfold jones
  rw [LinkDiagram.addCircle_writhe, bracket_addCircle D hNonEmpty,
      ← mul_assoc, mul_comm (negA3Pow (-D.writhe)) kauffmanD, mul_assoc]

/-- Relates `LinkDiagram.sumWeights` to `stateExp` by encoding `.positive ↦ false`, `.negative ↦ true`. -/
private theorem sumWeights_eq_stateExp :
    ∀ (n : Nat) (f : Fin n → CrossingSign),
      LinkDiagram.sumWeights n f =
        stateExp n (fun i => match f i with | .positive => false | .negative => true)
  | 0, _ => rfl
  | n + 1, f => by
      change LinkDiagram.sumWeights n (fun i => f i.castSucc) + (f (Fin.last n)).weight =
        stateExp n (fun i => match f i.castSucc with | .positive => false | .negative => true) +
          (if (match f (Fin.last n) with | .positive => false | .negative => true) = true
            then (-1 : Int) else 1)
      rw [sumWeights_eq_stateExp n (fun i => f i.castSucc)]
      cases f (Fin.last n) <;> rfl

/-- Any diagram isomorphism preserves crossing writhe. -/
theorem iso_writhe_eq {D₁ D₂ : LinkDiagram} (iso : LinkDiagram.Iso D₁ D₂) :
    D₁.writhe = D₂.writhe := by
  have hCross : D₁.crossings = D₂.crossings :=
    Nat.le_antisymm
      (Cardinality.fin_card_le_of_injective_direct iso.crossingPerm.forward (fun x y h => by
        have hB := congrArg iso.crossingPerm.backward h
        rw [iso.crossingPerm.backward_forward, iso.crossingPerm.backward_forward] at hB
        exact hB))
      (Cardinality.fin_card_le_of_injective_direct iso.crossingPerm.backward (fun x y h => by
        have hF := congrArg iso.crossingPerm.forward h
        rw [iso.crossingPerm.forward_backward, iso.crossingPerm.forward_backward] at hF
        exact hF))
  cases D₁ with
  | mk c₁ t₁ s₁ g₁ =>
      cases D₂ with
      | mk c₂ t₂ s₂ g₂ =>
          dsimp only at hCross
          subst hCross
          unfold LinkDiagram.writhe
          rw [sumWeights_eq_stateExp, sumWeights_eq_stateExp]
          have hStep :
              stateExp c₁ (fun i => match s₁ i with | .positive => false | .negative => true) =
                stateExp c₁ (fun i =>
                  match s₂ (iso.crossingPerm.forward i) with
                  | .positive => false | .negative => true) :=
            stateExp_congr (fun i => by
              have hS : s₂ (iso.crossingPerm.forward i) = s₁ i := iso.signsEq i
              rw [hS])
          rw [hStep]
          exact stateExp_perm iso.crossingPerm
            (fun i => match s₂ i with | .positive => false | .negative => true)

/-- Isomorphic planar link diagrams have identical Jones polynomials. -/
theorem jones_iso {D₁ D₂ : LinkDiagram} (iso : LinkDiagram.Iso D₁ D₂) :
    jones D₁ = jones D₂ := by
  unfold jones
  rw [iso_writhe_eq iso, bracket_iso iso]

/-- Mirror reflection inverts the variable `A ↦ A⁻¹` in the Jones polynomial. -/
theorem jones_mirror (D : LinkDiagram) : jones D.mirror = invertVar (jones D) := by
  unfold jones
  rw [LinkDiagram.mirror_writhe, bracket_mirror, invertVar_mul, invertVar_negA3Pow]

/-- Elementary Reidemeister I cancellation algebra: `(-A³)^{-(w + s)} · ((-A³)^s · P) = (-A³)^{-w} · P`. -/
private theorem negA3Pow_r1_cancel (w s : Int) (P : LaurentInt) :
    mul (negA3Pow (-(w + s))) (mul (negA3Pow s) P) = mul (negA3Pow (-w)) P := by
  rw [← mul_assoc, negA3Pow_add]
  have hExp : -(w + s) + s = -w := by omega0
  rw [hExp]

/-- Every elementary Reidemeister move preserves the Jones polynomial identically. -/
theorem jones_move {D₁ D₂ : LinkDiagram} (move : Move D₁ D₂) :
    jones D₁ = jones D₂ := by
  cases move with
  | iso h => exact jones_iso h
  | r1Edge e s =>
      symm
      unfold jones
      rw [addCurlOnEdge_writhe, bracket_addCurlOnEdge]
      exact negA3Pow_r1_cancel D₁.writhe s.weight (bracket D₁)
  | r1Circle hPos s =>
      symm
      unfold jones
      rw [addCurlOnCircle_writhe, bracket_addCurlOnCircle]
      exact negA3Pow_r1_cancel D₁.writhe s.weight (bracket D₁)
  | r2Edges e₁ e₂ hNe s ap =>
      symm
      unfold jones
      rw [addBigon_writhe, bracket_addBigon]
  | r2Circles hTwo s =>
      symm
      unfold jones
      rw [addBigonTwoCircles_writhe, bracket_addBigonTwoCircles]
  | r3 cfg =>
      symm
      unfold jones
      rw [slideR3_writhe, bracket_slideR3]

/-- Full Reidemeister invariance: Reidemeister-equivalent planar link diagrams have identical
Jones polynomials. -/
theorem jones_equivalent {D₁ D₂ : LinkDiagram} (equiv : Equivalent D₁ D₂) :
    jones D₁ = jones D₂ := by
  induction equiv with
  | refl _ => rfl
  | step m => exact jones_move m
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Distinct Jones polynomials constructively certify Reidemeister non-equivalence. -/
theorem not_equivalent_of_jones_ne {D₁ D₂ : LinkDiagram} (hNe : jones D₁ ≠ jones D₂) :
    ¬ Equivalent D₁ D₂ :=
  fun hEq => hNe (jones_equivalent hEq)

/-- Constructive chirality obstruction: if `jones D ≠ invertVar (jones D)`, then `D` is
provably chiral (not Reidemeister-equivalent to its mirror image `D.mirror`). -/
theorem not_amphichiral_of_jones_ne_invertVar {D : LinkDiagram}
    (hNe : jones D ≠ invertVar (jones D)) :
    ¬ Equivalent D D.mirror := by
  intro hEq
  have hJ := jones_equivalent hEq
  rw [jones_mirror] at hJ
  exact hNe hJ

/-- Support bound for the Jones polynomial of any planar link diagram `D`. -/
theorem jones_hasSupportIn (D : LinkDiagram) :
    HasSupportIn (jones D)
      (-3 * D.writhe - Int.ofNat D.crossings - 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings))
      (-3 * D.writhe + Int.ofNat D.crossings + 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) := by
  unfold jones
  have hBr := bracket_hasSupportIn D
  have hNeg : HasSupportIn (negA3Pow (-D.writhe)) (-3 * D.writhe) (-3 * D.writhe) := by
    unfold negA3Pow
    have hExp : 3 * -D.writhe = -3 * D.writhe := by omega0
    rw [hExp]
    exact hasSupportIn_monomial (fun _ => by omega0) (fun _ => by omega0)
  have hMul := hasSupportIn_mul hNeg hBr
  intro e he
  have ⟨hLo, hHi⟩ := hMul e he
  exact ⟨by omega0, by omega0⟩

/-- The Laurent span of the Jones polynomial equals the Laurent span of the Kauffman bracket. -/
theorem span_jones_eq_span_bracket (D : LinkDiagram) :
    span (jones D) = span (bracket D) := by
  unfold jones negA3Pow
  dsimp only
  have hSignNe : (if (-D.writhe) % 2 = 0 then (1 : Int) else -1) ≠ 0 := by
    by_cases h : (-D.writhe) % 2 = 0
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; decide
  exact span_mul_monomial hSignNe (3 * -D.writhe) (bracket D)

/-- Upper bound on the Laurent span of the Jones polynomial of any diagram `D`. -/
theorem jones_span_le (D : LinkDiagram) :
    span (jones D) ≤ 10 * D.crossings + 4 * D.trivialCircles := by
  have hSpan := span_le_of_hasSupportIn (jones_hasSupportIn D)
  have hDiff :
      ((-3 * D.writhe + Int.ofNat D.crossings +
          2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) -
        (-3 * D.writhe - Int.ofNat D.crossings -
          2 * Int.ofNat (D.trivialCircles + 2 * D.crossings))).toNat =
        10 * D.crossings + 4 * D.trivialCircles := by
    have hEq :
        (-3 * D.writhe + Int.ofNat D.crossings +
            2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) -
          (-3 * D.writhe - Int.ofNat D.crossings -
            2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) =
          Int.ofNat (10 * D.crossings + 4 * D.trivialCircles) := by
      change (-3 * D.writhe + (D.crossings : Int) + 2 * ((D.trivialCircles + 2 * D.crossings : Nat) : Int)) -
          (-3 * D.writhe - (D.crossings : Int) - 2 * ((D.trivialCircles + 2 * D.crossings : Nat) : Int)) =
        ((10 * D.crossings + 4 * D.trivialCircles : Nat) : Int)
      omega0
    rw [hEq]; rfl
  rw [hDiff] at hSpan
  exact hSpan

/-- **Sharp Kauffman–Murasugi–Thistlethwaite span bound**: for any connected planar link diagram
(`crossingComponents D ≤ 1`) with no free trivial circles, `span (jones D) ≤ 4 * D.crossings`. -/
theorem span_jones_le_four_crossings (D : LinkDiagram)
    (hConn : crossingComponents D ≤ 1) (hTriv : D.trivialCircles = 0) :
    span (jones D) ≤ 4 * D.crossings := by
  rw [span_jones_eq_span_bracket]
  exact bracket_span_le_four_crossings D hConn hTriv

/-- **Disjoint union formula for the Jones polynomial**: for any two nonempty planar link diagrams
`D₁` and `D₂`, `jones (disjointUnion D₁ D₂) = d · jones D₁ · jones D₂`. -/
theorem jones_disjointUnion (D₁ D₂ : LinkDiagram)
    (h1 : 0 < D₁.crossings ∨ 0 < D₁.trivialCircles)
    (h2 : 0 < D₂.crossings ∨ 0 < D₂.trivialCircles) :
    jones (LinkDiagram.disjointUnion D₁ D₂) = mul kauffmanD (mul (jones D₁) (jones D₂)) := by
  unfold jones
  rw [LinkDiagram.disjointUnion_writhe, bracket_disjointUnion D₁ D₂ h1 h2]
  have hNeg : -(D₁.writhe + D₂.writhe) = -D₁.writhe + -D₂.writhe := by omega0
  rw [hNeg, ← negA3Pow_add]
  have hMoveD :
      mul (mul (negA3Pow (-D₁.writhe)) (negA3Pow (-D₂.writhe)))
          (mul kauffmanD (mul (bracket D₁) (bracket D₂))) =
        mul kauffmanD
          (mul (mul (negA3Pow (-D₁.writhe)) (negA3Pow (-D₂.writhe)))
               (mul (bracket D₁) (bracket D₂))) := by
    rw [← mul_assoc, mul_comm (mul (negA3Pow _) (negA3Pow _)) kauffmanD, mul_assoc]
  rw [hMoveD]
  congr 1
  rw [mul_assoc (negA3Pow (-D₁.writhe)),
      ← mul_assoc (negA3Pow (-D₂.writhe)),
      mul_comm (negA3Pow (-D₂.writhe)) (bracket D₁),
      mul_assoc (bracket D₁),
      ← mul_assoc (negA3Pow (-D₁.writhe))]

end

end Purelib.Topology.Knot.Invariants.Jones
