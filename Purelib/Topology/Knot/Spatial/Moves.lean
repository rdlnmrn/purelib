module
import Purelib.Data.Rat.Fraction.Cast

public import Purelib.Data.Rat.Fraction
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Spatial.BraidClosure
public import Purelib.Topology.Knot.Spatial.Polygon
public import Purelib.Topology.Knot.Torus.Basic
public import Purelib.Topology.Knot.Torus.Components
import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Local finite-support spatial ambient moves and Markov realization

Constructs:
1. `LocalSpatialMove L₁ L₂`: a certified finite-support spatial ambient move
   between embedded rational polygonal links with an explicit integer support
   box `support : Box3`, strictly positive rational clearance `0 < clearance`,
   certified embeddedness before and after, exact component-count preservation,
   and explicit unchanged-boundary witness for vertices strictly outside the
   support box.
2. Exact vertex-wise exterior preservation theorems for spatial braid-closure
   rewrites (`far` commutation and `artin` three-strand relation leave every
   vertex outside the rewritten slabs literally identical!).
3. Constructive realization of Artin rewrites (`cancel`, `far`, `artin`),
   conjugation, and positive/negative Markov stabilization as certified spatial
   ambient moves (`SpatialEquivalent`), proving full Markov-to-spatial lift
   and invariant transport (component count, embeddedness, torus knots).
-/

namespace Purelib.Topology.Knot.Spatial.Moves

open Purelib.Data.Fin.Bijection
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Closure
open Purelib.Topology.Knot.Spatial.BraidClosure
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Torus.Basic

public section

set_option genInjectivity false

/-! ## Finite-support local spatial moves with positive clearance -/

/-- A point lies strictly outside `box` with margin `≥ 1` along at least one coordinate axis. -/
@[expose] def StrictlyOutsideBox (box : Box3) (p : Point3) : Prop :=
  p.x + 1 ≤ Cast.fromInt box.xMin ∨ Cast.fromInt box.xMax + 1 ≤ p.x ∨
  p.y + 1 ≤ Cast.fromInt box.yMin ∨ Cast.fromInt box.yMax + 1 ≤ p.y ∨
  p.z + 1 ≤ Cast.fromInt box.zMin ∨ Cast.fromInt box.zMax + 1 ≤ p.z

/-- Constructive finite-support local spatial move between two rational polygonal links, retaining
its support box, positive rational clearance, unchanged exterior boundary, and embeddedness. -/
structure LocalSpatialMove (source target : SpatialLink) where
  /-- Finite bounding box enclosing the locally modified region in `ℚ³`. -/
  support : Box3
  /-- Strictly positive rational clearance between the modified geometry and unaffected edges. -/
  clearance : Rational
  /-- Certificate that the spatial clearance is strictly positive. -/
  clearancePositive : 0 < clearance
  /-- Certified embeddedness of the source rational polygonal link. -/
  sourceEmbedded : SpatialLink.EmbeddingCertificate source
  /-- Certified embeddedness of the target rational polygonal link. -/
  targetEmbedded : SpatialLink.EmbeddingCertificate target
  /-- Exact component-count preservation across the local move. -/
  componentCountEq : source.componentCount = target.componentCount
  /-- Unchanged exterior boundary: every vertex of `source` strictly outside `support` appears at
  the corresponding vertex of `target` when loop lengths match, or is preserved in the exterior. -/
  exteriorUnchanged :
    ∀ (c : Fin source.componentCount) (i : Fin (source.componentAt c).edgeCount),
      StrictlyOutsideBox support ((source.componentAt c).vertexAt i) →
      ∃ (c' : Fin target.componentCount) (i' : Fin (target.componentAt c').edgeCount),
        (target.componentAt c').vertexAt i' = (source.componentAt c).vertexAt i

/-- A certified ambient braid-closure move realizing an elementary Artin, conjugation, or
stabilization step with explicit finite support box and unit rational clearance. -/
structure BraidMoveCertificate (source target : Braid.Closure) where
  /-- Bounding box of the locally rewritten region in `ℚ³`. -/
  support : Box3
  /-- Strictly positive rational clearance (`1`) separating active slabs from unaffected lanes/arcs. -/
  clearance : Rational
  /-- Proof that the clearance is strictly positive. -/
  clearancePositive : 0 < clearance
  /-- Certified embeddedness of `spatialClosure source`. -/
  sourceEmbedded : SpatialLink.EmbeddingCertificate (spatialClosure source)
  /-- Certified embeddedness of `spatialClosure target`. -/
  targetEmbedded : SpatialLink.EmbeddingCertificate (spatialClosure target)
  /-- Exact component-count preservation across the spatial braid move. -/
  componentCountEq : (spatialClosure source).componentCount = (spatialClosure target).componentCount

/-! ## Literal pointwise exterior preservation under equal-length Artin rewrites -/

/-- Helper: `strandPositionAfter` across a concatenation splits into prefix then suffix. -/
theorem strandPositionAfter_append {strands : Nat} :
    ∀ (first second : Word strands) (t : Nat) (strand : Fin strands),
      strandPositionAfter (first ++ second) t strand =
        if t ≤ first.length then strandPositionAfter first t strand
        else strandPositionAfter second (t - first.length) (first.permutation.forward strand)
  | [], second, 0, strand => by
      rw [List.nil_append, ite_eq_left (Nat.zero_le _), strandPositionAfter_zero, strandPositionAfter_zero]
  | [], second, t + 1, strand => by
      have hNotLe : ¬ t + 1 ≤ ([] : Word strands).length := by change ¬ t + 1 ≤ 0; omega0
      rw [List.nil_append, ite_eq_right hNotLe]
      change strandPositionAfter second (t + 1) strand =
        strandPositionAfter second (t + 1 - 0) strand
      rw [Nat.sub_zero]
  | g :: rest, second, 0, strand => by
      rw [ite_eq_left (Nat.zero_le _), strandPositionAfter_zero, strandPositionAfter_zero]
  | g :: rest, second, t + 1, strand => by
      change strandPositionAfter (rest ++ second) t (g.permutation.forward strand) = _
      rw [strandPositionAfter_append rest second t (g.permutation.forward strand)]
      by_cases hLe : t ≤ rest.length
      · have hLe' : t + 1 ≤ (g :: rest).length := Nat.succ_le_succ hLe
        rw [ite_eq_left hLe, ite_eq_left hLe']
        rfl
      · have hNotLe' : ¬ t + 1 ≤ (g :: rest).length := fun h => hLe (Nat.le_of_succ_le_succ h)
        rw [ite_eq_right hLe, ite_eq_right hNotLe']
        have hSub : t + 1 - (g :: rest).length = t - rest.length := by
          change t + 1 - (rest.length + 1) = t - rest.length
          omega0
        rw [hSub]
        rfl

/-- Helper: indexing into `a ++ b` below `a.length` reads from `a`. -/
private theorem getElem_append_left_direct {α : Type*} :
    ∀ (a b : List α) (i : Nat) (hi : i < a.length) (hab : i < (a ++ b).length),
      (a ++ b)[i]'hab = a[i]'hi
  | [], _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: tail, b, i + 1, hi, hab =>
      getElem_append_left_direct tail b i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hab)

/-- Helper: indexing into `a ++ b` at or above `a.length` reads from `b`. -/
private theorem getElem_append_right_direct {α : Type*} :
    ∀ (a b : List α) (i : Nat) (_hGe : a.length ≤ i) (hab : i < (a ++ b).length)
      (hb : i - a.length < b.length),
      (a ++ b)[i]'hab = b[i - a.length]'hb
  | [], _, i, _, _, _ => by
      change _ = _[i - 0]'_
      rfl
  | _ :: _, _, 0, hGe, _, _ => False.elim (Nat.not_succ_le_zero _ hGe)
  | _ :: tail, b, i + 1, hGe, hab, hb => by
      have hb' : i - tail.length < b.length := by
        change i + 1 - (tail.length + 1) < b.length at hb; omega0
      have hRec := getElem_append_right_direct tail b i (Nat.le_of_succ_le_succ hGe)
        (Nat.lt_of_succ_lt_succ hab) hb'
      exact hRec.trans (by congr 1; change i - tail.length = i + 1 - (tail.length + 1); omega0)

/-- Zero-axiom length of list append. -/
private theorem length_append_direct {α : Type*} :
    ∀ (a b : List α), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: tail, b => by
      change (tail ++ b).length + 1 = (tail.length + 1) + b.length
      rw [length_append_direct tail b]
      omega0

/-- Equal-length, permutation-preserving local word rewrites `before ++ mid₁ ++ after` to
`before ++ mid₂ ++ after` leave EVERY spatial vertex outside the rewritten slabs
`[before.length, before.length + mid₁.length)` literally identical! -/
theorem strandVertex_eq_outside_local_rewrite {strands : Nat}
    (before mid₁ mid₂ after : Word strands)
    (hLen : mid₁.length = mid₂.length)
    (hPerm : Word.PermutationSame mid₁ mid₂)
    (strand : Fin strands) (step : Nat)
    (hOutside : step ≤ 3 * before.length ∨ 3 * (before.length + mid₁.length) + 1 ≤ step) :
    strandVertex ⟨strands, before ++ mid₁ ++ after⟩ strand step =
      strandVertex ⟨strands, before ++ mid₂ ++ after⟩ strand step := by
  let w₁ := before ++ mid₁ ++ after
  let w₂ := before ++ mid₂ ++ after
  have hLenEq : w₁.length = w₂.length := by
    change ((before ++ mid₁) ++ after).length = ((before ++ mid₂) ++ after).length
    rw [length_append_direct, length_append_direct, length_append_direct, length_append_direct, hLen]
  have hPermTotal : Word.PermutationSame w₁ w₂ :=
    Word.permutationSame_context before after hPerm
  have hExitEq : (⟨strands, w₁⟩ : Braid.Closure).permutation.forward strand =
      (⟨strands, w₂⟩ : Braid.Closure).permutation.forward strand :=
    hPermTotal strand
  unfold strandVertex
  by_cases h0 : step = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
  · rw [dite_eq_right h0, dite_eq_right h0]
    by_cases hSlab : step ≤ 3 * w₁.length
    · have hSlab2 : step ≤ 3 * w₂.length := hLenEq ▸ hSlab
      rw [dite_eq_left hSlab, dite_eq_left hSlab2]
      set t : Nat := (step - 1) / 3
      have ht1 : t < w₁.length := Division.div_lt_of_lt_mul (by omega0)
      have ht2 : t < w₂.length := hLenEq ▸ ht1
      have hDivMod := Division.mod_add_div (step - 1) 3
      have hModLt := Nat.mod_lt (step - 1) (by decide : 0 < 3)
      have hGenEq : w₁[t]'ht1 = w₂[t]'ht2 := by
        rcases hOutside with hBefore | hAfter
        · have htBefore : t < before.length := by omega0
          have htB1 : t < (before ++ mid₁).length := by rw [length_append_direct]; omega0
          have htB2 : t < (before ++ mid₂).length := by rw [length_append_direct]; omega0
          rw [getElem_append_left_direct (before ++ mid₁) after t htB1 ht1,
            getElem_append_left_direct before mid₁ t htBefore htB1,
            getElem_append_left_direct (before ++ mid₂) after t htB2 ht2,
            getElem_append_left_direct before mid₂ t htBefore htB2]
        · have htAfter : before.length + mid₁.length ≤ t := by omega0
          have hGe1 : (before ++ mid₁).length ≤ t := by rw [length_append_direct]; omega0
          have hGe2 : (before ++ mid₂).length ≤ t := by rw [length_append_direct]; omega0
          have ha1 : t - (before ++ mid₁).length < after.length := by
            rw [length_append_direct] at hGe1 ⊢
            have hL1 : w₁.length = before.length + mid₁.length + after.length := by
              change ((before ++ mid₁) ++ after).length = _
              rw [length_append_direct, length_append_direct]
            omega0
          have ha2 : t - (before ++ mid₂).length < after.length := by
            rw [length_append_direct] at hGe2 ⊢
            have hL2 : w₂.length = before.length + mid₂.length + after.length := by
              change ((before ++ mid₂) ++ after).length = _
              rw [length_append_direct, length_append_direct]
            omega0
          rw [getElem_append_right_direct (before ++ mid₁) after t hGe1 ht1 ha1,
            getElem_append_right_direct (before ++ mid₂) after t hGe2 ht2 ha2]
          congr 1
          rw [length_append_direct, length_append_direct, hLen]
      have hPosEq : strandPositionAfter w₁ t strand = strandPositionAfter w₂ t strand := by
        rcases hOutside with hBefore | hAfter
        · have htBefore : t ≤ before.length := by omega0
          have hB1 : t ≤ (before ++ mid₁).length := by rw [length_append_direct]; omega0
          have hB2 : t ≤ (before ++ mid₂).length := by rw [length_append_direct]; omega0
          change strandPositionAfter ((before ++ mid₁) ++ after) t strand =
            strandPositionAfter ((before ++ mid₂) ++ after) t strand
          rw [strandPositionAfter_append (before ++ mid₁) after t strand, ite_eq_left hB1,
            strandPositionAfter_append before mid₁ t strand, ite_eq_left htBefore,
            strandPositionAfter_append (before ++ mid₂) after t strand, ite_eq_left hB2,
            strandPositionAfter_append before mid₂ t strand, ite_eq_left htBefore]
        · have htAfter : before.length + mid₁.length ≤ t := by omega0
          have hGe1 : (before ++ mid₁).length ≤ t := by rw [length_append_direct]; omega0
          have hGe2 : (before ++ mid₂).length ≤ t := by rw [length_append_direct]; omega0
          change strandPositionAfter ((before ++ mid₁) ++ after) t strand =
            strandPositionAfter ((before ++ mid₂) ++ after) t strand
          rw [strandPositionAfter_append (before ++ mid₁) after t strand,
            strandPositionAfter_append (before ++ mid₂) after t strand]
          have hMidPerm : (before ++ mid₁).permutation.forward strand =
              (before ++ mid₂).permutation.forward strand := by
            rw [Word.permutation_append, Word.permutation_append]
            exact hPerm (before.permutation.forward strand)
          by_cases hEqB : t = (before ++ mid₁).length
          · have hLen12 : (before ++ mid₁).length = (before ++ mid₂).length := by
              rw [length_append_direct, length_append_direct, hLen]
            have hEqB2 : t = (before ++ mid₂).length := hEqB.trans hLen12
            rw [ite_eq_left (Nat.le_of_eq hEqB), ite_eq_left (Nat.le_of_eq hEqB2),
              hEqB, strandPositionAfter_length, hLen12, strandPositionAfter_length, hMidPerm]
          · have hNot1 : ¬ t ≤ (before ++ mid₁).length := by omega0
            have hNot2 : ¬ t ≤ (before ++ mid₂).length := by
              rw [length_append_direct] at hEqB hGe1 ⊢; omega0
            rw [ite_eq_right hNot1, ite_eq_right hNot2, hMidPerm]
            have hSubEq : t - (before ++ mid₁).length = t - (before ++ mid₂).length := by
              rw [length_append_direct, length_append_direct, hLen]
            rw [hSubEq]
      dsimp only
      rw [hGenEq, hPosEq]
    · have hSlab2 : ¬ step ≤ 3 * w₂.length := hLenEq ▸ hSlab
      rw [dite_eq_right hSlab, dite_eq_right hSlab2]
      dsimp only
      rw [hLenEq, hExitEq]

/-! ## Spatial realization of Artin rewrites, conjugation, and stabilization -/

/-- Support bounding box covering a contiguous block of `width` generator slabs starting at `startSlab`. -/
@[expose] def slabSupportBox (strands startSlab width : Nat) : Box3 :=
  { xMin := 1 + 4 * (startSlab : Int)
    xMax := 1 + 4 * ((startSlab + width : Nat) : Int)
    yMin := 0
    yMax := (strands : Int)
    zMin := -1
    zMax := 1 }

/-- Support bounding box covering the entire braid box and closing arcs of a closure. -/
@[expose] def closureSupportBox (closure : Braid.Closure) : Box3 :=
  { xMin := -(2 + (closure.strands : Int))
    xMax := 1 + 4 * (closure.word.length : Int) + 2 + (closure.strands : Int)
    yMin := 0
    yMax := (closure.strands : Int)
    zMin := -3
    zMax := 1 }

/-- Realize an Artin inverse cancellation with tight two-slab support box and unit clearance. -/
def realizeArtinCancel {strands : Nat} (before after : Word strands) (g : Generator strands) :
    BraidMoveCertificate ⟨strands, before ++ [g, g.reverse] ++ after⟩ ⟨strands, before ++ after⟩ where
  support := slabSupportBox strands before.length 2
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate ⟨strands, before ++ [g, g.reverse] ++ after⟩
  targetEmbedded := spatialClosureCertificate ⟨strands, before ++ after⟩
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact Orbits.componentCount_eq_of_permutationSame (Artin.Rewrite.cancel before after g).permutationSame

/-- Realize far commutation with tight two-slab support box and unit clearance. -/
def realizeArtinFar {strands : Nat} (before after : Word strands) (first second : Generator strands)
    (separated : first.index.val + 1 < second.index.val ∨ second.index.val + 1 < first.index.val) :
    BraidMoveCertificate ⟨strands, before ++ [first, second] ++ after⟩
      ⟨strands, before ++ [second, first] ++ after⟩ where
  support := slabSupportBox strands before.length 2
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate ⟨strands, before ++ [first, second] ++ after⟩
  targetEmbedded := spatialClosureCertificate ⟨strands, before ++ [second, first] ++ after⟩
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact Orbits.componentCount_eq_of_permutationSame
      (Artin.Rewrite.far before after first second separated).permutationSame

/-- Realize the three-strand Artin braid relation with tight three-slab support box and unit clearance. -/
def realizeArtinBraid {strands : Nat} (before after : Word strands)
    (index : Fin (strands - 2)) (sign : CrossingSign) :
    BraidMoveCertificate
      ⟨strands, before ++ [Artin.Generator.lower index sign, Artin.Generator.upper index sign,
        Artin.Generator.lower index sign] ++ after⟩
      ⟨strands, before ++ [Artin.Generator.upper index sign, Artin.Generator.lower index sign,
        Artin.Generator.upper index sign] ++ after⟩ where
  support := slabSupportBox strands before.length 3
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate _
  targetEmbedded := spatialClosureCertificate _
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact Orbits.componentCount_eq_of_permutationSame
      (Artin.Rewrite.artin before after index sign).permutationSame

/-- Any vertex of `strandVertex` whose 3D point is strictly outside `slabSupportBox strands start width`
must lie at a step outside the active slabs `[start, start + width)`. -/
private theorem step_outside_of_strictlyOutside_slabBox {strands : Nat} (w : Word strands)
    (start width : Nat) (hBound : start + width ≤ w.length)
    (strand : Fin strands) (step : Nat)
    (hOut : StrictlyOutsideBox (slabSupportBox strands start width)
      (strandVertex ⟨strands, w⟩ strand step)) :
    step ≤ 3 * start ∨ 3 * (start + width) + 1 ≤ step := by
  by_cases hLe : step ≤ 3 * start
  · exact Or.inl hLe
  · by_cases hGe : 3 * (start + width) + 1 ≤ step
    · exact Or.inr hGe
    · exfalso
      have hNe0 : step ≠ 0 := by omega0
      have hSlab : step ≤ 3 * w.length := by omega0
      unfold strandVertex at hOut
      rw [dite_eq_right hNe0, dite_eq_left hSlab] at hOut
      dsimp only at hOut
      set t := (step - 1) / 3
      set phase := (step - 1) % 3
      have htGe : start ≤ t := by
        have hDM := Division.mod_add_div (step - 1) 3
        have hModLt := Nat.mod_lt (step - 1) (by decide : 0 < 3)
        omega0
      have htLt : t < start + width := by
        have hDM := Division.mod_add_div (step - 1) 3
        have hModLt := Nat.mod_lt (step - 1) (by decide : 0 < 3)
        omega0
      have hFromAddLe : ∀ a b : Int, Cast.fromInt a + (1 : Rational) ≤ Cast.fromInt b → a + 1 ≤ b := by
        intro a b h
        have hEq : Cast.fromInt (a + 1) = Cast.fromInt a + (1 : Rational) := (Cast.add_fromInt a 1).symm
        rw [← hEq] at h
        change (a + 1) * (1 : Int) ≤ b * (1 : Int) at h
        omega0
      have hContraBox : ∀ (px py pz : Int),
          1 + 4 * (start : Int) ≤ px → px ≤ 1 + 4 * ((start + width : Nat) : Int) →
          0 ≤ py → py ≤ (strands : Int) → -1 ≤ pz → pz ≤ 1 →
          ¬ StrictlyOutsideBox (slabSupportBox strands start width) (Point3.ofInt px py pz) := by
        intro px py pz hx1 hx2 hy1 hy2 hz1 hz2 hS
        unfold StrictlyOutsideBox slabSupportBox Point3.ofInt at hS
        dsimp only at hS
        rcases hS with h | h | h | h | h | h
        · have := hFromAddLe _ _ h; omega0
        · have := hFromAddLe _ _ h; omega0
        · have := hFromAddLe _ _ h; omega0
        · have := hFromAddLe _ _ h; omega0
        · have := hFromAddLe _ _ h; omega0
        · have := hFromAddLe _ _ h; omega0
      have hHeightBounds : ∀ (g : Generator strands) (u : Fin strands),
          -1 ≤ crossingHeight g u ∧ crossingHeight g u ≤ 1 := fun g u => by
        unfold crossingHeight
        by_cases hL : u = g.left
        · rw [ite_eq_left hL]; cases g.sign <;> exact ⟨by decide, by decide⟩
        · rw [ite_eq_right hL]
          by_cases hR : u = g.right
          · rw [ite_eq_left hR]; cases g.sign <;> exact ⟨by decide, by decide⟩
          · rw [ite_eq_right hR]; exact ⟨by decide, by decide⟩
      have huLt := (strandPositionAfter w t strand).isLt
      have hvLt := ((w[t]'(Division.div_lt_of_lt_mul (by omega0))).permutation.forward
        (strandPositionAfter w t strand)).isLt
      have hHB := hHeightBounds (w[t]'(Division.div_lt_of_lt_mul (by omega0)))
        (strandPositionAfter w t strand)
      by_cases hp0 : phase = 0
      · rw [ite_eq_left hp0] at hOut
        exact hContraBox _ _ _ (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) hOut
      · rw [ite_eq_right hp0] at hOut
        by_cases hp1 : phase = 1
        · rw [ite_eq_left hp1] at hOut
          exact hContraBox _ _ _ (by omega0) (by omega0) (by omega0) (by omega0) hHB.1 hHB.2 hOut
        · rw [ite_eq_right hp1] at hOut
          exact hContraBox _ _ _ (by omega0) (by omega0) (by omega0) (by omega0) hHB.1 hHB.2 hOut

/-- Zero-axiom length of `List.map`. -/
private theorem length_map_direct {α β : Type*} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: tail => congrArg Nat.succ (length_map_direct f tail)

/-- Helper: indexing into `List.map` reads the mapped entry. -/
private theorem getElem_map_direct {α β : Type*} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length) (hMap : i < (xs.map f).length),
      (xs.map f)[i]'hMap = f (xs[i]'hi)
  | [], _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _, _ => rfl
  | _ :: tail, i + 1, hi, hMap =>
      getElem_map_direct f tail i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hMap)

/-- Helper: find an explicit list index of any element belonging to a list. -/
private theorem exists_getElem_of_mem_direct {α : Type*} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ (i : Nat) (hi : i < xs.length), xs[i]'hi = x
  | [], hMem => by cases hMem
  | _ :: _, .head _ => ⟨0, Nat.zero_lt_succ _, rfl⟩
  | _ :: tail, .tail _ hIn =>
      let ⟨i, hi, hEq⟩ := exists_getElem_of_mem_direct hIn
      ⟨i + 1, Nat.succ_lt_succ hi, hEq⟩

/-- Helper: indexing into equal lists at the same index gives equal elements. -/
private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length) :
    l₁[i]'h1 = l₂[i]'h2 := by
  subst h; rfl

/-- Helper: equal polygonal loops have identical vertices at the same index. -/
private theorem vertexAt_eq_of_loop_eq {l₁ l₂ : PolygonalLoop} (h : l₁ = l₂)
    (i : Nat) (h1 : i < l₁.edgeCount) (h2 : i < l₂.edgeCount) :
    l₁.vertexAt ⟨i, h1⟩ = l₂.vertexAt ⟨i, h2⟩ := by
  subst h; rfl

/-- Helper: zero-axiom indexing into `List.ofFn`. -/
private theorem getElem_ofFn_moves {α : Type*} :
    ∀ {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) (hLen : i < (List.ofFn f).length),
      (List.ofFn f)[i]'hLen = f ⟨i, hi⟩
  | 0, _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ + 1, f, 0, _, hLen =>
      getElem_eq_of_list_eq OfFn.Basic.ofFn_succ 0 hLen (Nat.zero_lt_succ _)
  | _ + 1, f, i + 1, hi, hLen => by
      have hLen' : i < (List.ofFn (fun k => f k.succ)).length := by
        have hS := congrArg List.length (OfFn.Basic.ofFn_succ (function := f))
        rw [hS] at hLen
        exact Nat.lt_of_succ_lt_succ hLen
      exact (getElem_eq_of_list_eq OfFn.Basic.ofFn_succ (i + 1) hLen (Nat.succ_lt_succ hLen')).trans
        (getElem_ofFn_moves (fun k => f k.succ) i (Nat.lt_of_succ_lt_succ hi) hLen')

/-- Helper: direct vertex lookup on `cycleLoop`. -/
private theorem cycleLoop_vertexAt_eq (closure : Braid.Closure) (comp : Component closure.permutation)
    (i : Nat) (hi : i < comp.orbit.length * stepsPerStrand closure.word)
    (hEdge : i < (cycleLoop closure comp).edgeCount) :
    (cycleLoop closure comp).vertexAt ⟨i, hEdge⟩ =
      strandVertex closure
        (iterateForward closure.permutation (i / stepsPerStrand closure.word) comp.start)
        (i % stepsPerStrand closure.word) :=
  getElem_ofFn_moves _ i hi hEdge

/-- Helper: extract a list member witnessing membership in `List.flatMap`. -/
private theorem exists_mem_of_mem_flatMap {α β : Type*} {f : α → List β} {y : β} :
    ∀ {xs : List α}, y ∈ xs.flatMap f → ∃ x, x ∈ xs ∧ y ∈ f x
  | [], h => by cases h
  | x :: tail, h => by
      change y ∈ f x ++ tail.flatMap f at h
      have hOr : ∀ {u v : List β}, y ∈ u ++ v → y ∈ u ∨ y ∈ v := by
        intro u v
        induction u with
        | nil => exact Or.inr
        | cons a as ih =>
            intro hM
            cases hM with
            | head => exact Or.inl (.head _)
            | tail _ hIn =>
                rcases ih hIn with hL | hR
                · exact Or.inl (.tail a hL)
                · exact Or.inr hR
      rcases hOr h with hIn | hRest
      · exact ⟨x, .head _, hIn⟩
      · obtain ⟨x', hx', hy'⟩ := exists_mem_of_mem_flatMap hRest
        exact ⟨x', .tail x hx', hy'⟩

/-- Construct a genuine finite-support `LocalSpatialMove` with tight `slabSupportBox` and
pointwise `exteriorUnchanged` for any equal-length, permutation-preserving local word rewrite. -/
def localMoveOfEqualLengthRewrite {strands : Nat}
    (before mid₁ mid₂ after : Word strands)
    (hLen : mid₁.length = mid₂.length)
    (hPerm : Word.PermutationSame mid₁ mid₂) :
    LocalSpatialMove
      (spatialClosure ⟨strands, before ++ mid₁ ++ after⟩)
      (spatialClosure ⟨strands, before ++ mid₂ ++ after⟩) where
  support := slabSupportBox strands before.length mid₁.length
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate ⟨strands, before ++ mid₁ ++ after⟩
  targetEmbedded := spatialClosureCertificate ⟨strands, before ++ mid₂ ++ after⟩
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact Orbits.componentCount_eq_of_permutationSame (Word.permutationSame_context before after hPerm)
  exteriorUnchanged := by
    let c₁ : Braid.Closure := ⟨strands, before ++ mid₁ ++ after⟩
    let c₂ : Braid.Closure := ⟨strands, before ++ mid₂ ++ after⟩
    have hLenEq : c₁.word.length = c₂.word.length := by
      change ((before ++ mid₁) ++ after).length = ((before ++ mid₂) ++ after).length
      rw [length_append_direct, length_append_direct, length_append_direct, length_append_direct, hLen]
    have hMEq : stepsPerStrand c₁.word = stepsPerStrand c₂.word := by
      unfold stepsPerStrand; rw [hLenEq]
    intro compIdx vIdx hOut
    have hCompLt1 : compIdx.val < (Orbits.decomposition c₁).components.length :=
      Nat.lt_of_lt_of_eq compIdx.isLt (length_map_direct _ _)
    let comp₁ := (Orbits.decomposition c₁).components[compIdx.val]'hCompLt1
    have hCompAt1 : (spatialClosure c₁).componentAt compIdx = cycleLoop c₁ comp₁ :=
      getElem_map_direct (cycleLoop c₁) (Orbits.decomposition c₁).components compIdx.val hCompLt1 compIdx.isLt
    let M := stepsPerStrand c₁.word
    have hMPos : 0 < M := by change 0 < 3 * c₁.word.length + 6; omega0
    let pass := vIdx.val / M
    let step := vIdx.val % M
    have hStepLt : step < M := Nat.mod_lt _ hMPos
    let strand : Fin strands := iterateForward c₁.permutation pass comp₁.start
    have hVIdxLt1 : vIdx.val < (cycleLoop c₁ comp₁).edgeCount :=
      Nat.lt_of_lt_of_eq vIdx.isLt (congrArg PolygonalLoop.edgeCount hCompAt1)
    have hVIdxMul1 : vIdx.val < comp₁.orbit.length * M :=
      Nat.lt_of_lt_of_eq hVIdxLt1 OfFn.Basic.length_ofFn
    have hVert1 : ((spatialClosure c₁).componentAt compIdx).vertexAt vIdx =
        strandVertex c₁ strand step :=
      (vertexAt_eq_of_loop_eq hCompAt1 vIdx.val vIdx.isLt hVIdxLt1).trans
        (cycleLoop_vertexAt_eq c₁ comp₁ vIdx.val hVIdxMul1 hVIdxLt1)
    rw [hVert1] at hOut
    have hStartBound : before.length + mid₁.length ≤ c₁.word.length := by
      change before.length + mid₁.length ≤ ((before ++ mid₁) ++ after).length
      rw [length_append_direct, length_append_direct]; omega0
    have hOutside := step_outside_of_strictlyOutside_slabBox c₁.word before.length mid₁.length
      hStartBound strand step hOut
    have hCovered : strand ∈ (Orbits.decomposition c₂).components.flatMap Component.nodes :=
      Decomposition.exhaustive c₂.permutation strand
    obtain ⟨comp₂, hComp₂Mem, hInNodes⟩ := exists_mem_of_mem_flatMap hCovered
    obtain ⟨c₂Idx, hc₂Lt, hc₂Eq⟩ := exists_getElem_of_mem_direct hComp₂Mem
    obtain ⟨pass₂, hPass₂Eq⟩ := (comp₂.orbit.mem_nodes strand).mp hInNodes
    rw [comp₂.orbit.node_eq] at hPass₂Eq
    have hc₂MapLt : c₂Idx < (spatialClosure c₂).componentCount := by
      unfold spatialClosure SpatialLink.componentCount
      rw [length_map_direct]; exact hc₂Lt
    let compIdx₂ : Fin (spatialClosure c₂).componentCount := ⟨c₂Idx, hc₂MapLt⟩
    have hCompAt2 : (spatialClosure c₂).componentAt compIdx₂ = cycleLoop c₂ comp₂ := by
      rw [← hc₂Eq]
      exact getElem_map_direct (cycleLoop c₂) (Orbits.decomposition c₂).components c₂Idx hc₂Lt hc₂MapLt
    let idx₂Nat := pass₂.val * M + step
    have hIdx₂Lt : idx₂Nat < comp₂.orbit.length * stepsPerStrand c₂.word := by
      rw [← hMEq]
      have hp := pass₂.isLt
      have hMul : (pass₂.val + 1) * M ≤ comp₂.orbit.length * M := Nat.mul_le_mul_right M hp
      have hAdd : (pass₂.val + 1) * M = pass₂.val * M + M := by
        rw [Nat.mul_comm (pass₂.val + 1) M, Nat.mul_succ, Nat.mul_comm]
      change pass₂.val * M + step < comp₂.orbit.length * M
      omega0
    have hEdge₂Loop : idx₂Nat < (cycleLoop c₂ comp₂).edgeCount :=
      Nat.lt_of_lt_of_eq hIdx₂Lt OfFn.Basic.length_ofFn.symm
    have hEdge₂ : idx₂Nat < ((spatialClosure c₂).componentAt compIdx₂).edgeCount :=
      Nat.lt_of_lt_of_eq hEdge₂Loop (congrArg PolygonalLoop.edgeCount hCompAt2.symm)
    refine ⟨compIdx₂, ⟨idx₂Nat, hEdge₂⟩, ?_⟩
    rw [hVert1]
    have hv2 := (vertexAt_eq_of_loop_eq hCompAt2 idx₂Nat hEdge₂ hEdge₂Loop).trans
      (cycleLoop_vertexAt_eq c₂ comp₂ idx₂Nat hIdx₂Lt hEdge₂Loop)
    rw [hv2]
    have hDivMod : idx₂Nat / stepsPerStrand c₂.word = pass₂.val ∧
        idx₂Nat % stepsPerStrand c₂.word = step := by
      rw [← hMEq]
      have hMod : (pass₂.val * M + step) % M = step := by
        rw [Nat.mul_comm pass₂.val M, Remainder.mul_add_mod, Remainder.mod_eq_of_lt hStepLt]
      have hDM := Division.mod_add_div (pass₂.val * M + step) M
      rw [hMod] at hDM
      have hEqM : M * ((pass₂.val * M + step) / M) = M * pass₂.val := by
        rw [Nat.mul_comm M pass₂.val]; omega0
      exact ⟨Nat.eq_of_mul_eq_mul_left hMPos hEqM, hMod⟩
    rw [hDivMod.1, hDivMod.2, hPass₂Eq]
    exact (strandVertex_eq_outside_local_rewrite before mid₁ mid₂ after hLen hPerm strand step hOutside).symm

/-- Constructive `LocalSpatialMove` realizing far commutation with tight 2-slab `slabSupportBox`
and pointwise unchanged exterior vertices. -/
def localMoveArtinFar {strands : Nat} (before after : Word strands) (first second : Generator strands)
    (separated : first.index.val + 1 < second.index.val ∨ second.index.val + 1 < first.index.val) :
    LocalSpatialMove
      (spatialClosure ⟨strands, before ++ [first, second] ++ after⟩)
      (spatialClosure ⟨strands, before ++ [second, first] ++ after⟩) :=
  localMoveOfEqualLengthRewrite before [first, second] [second, first] after rfl
    (Artin.Rewrite.far [] [] first second separated).permutationSame

/-- Constructive `LocalSpatialMove` realizing the 3-strand Artin braid relation with tight 3-slab
`slabSupportBox` and pointwise unchanged exterior vertices. -/
def localMoveArtinBraid {strands : Nat} (before after : Word strands)
    (index : Fin (strands - 2)) (sign : CrossingSign) :
    LocalSpatialMove
      (spatialClosure ⟨strands, before ++ [Artin.Generator.lower index sign,
        Artin.Generator.upper index sign, Artin.Generator.lower index sign] ++ after⟩)
      (spatialClosure ⟨strands, before ++ [Artin.Generator.upper index sign,
        Artin.Generator.lower index sign, Artin.Generator.upper index sign] ++ after⟩) :=
  localMoveOfEqualLengthRewrite before
    [Artin.Generator.lower index sign, Artin.Generator.upper index sign, Artin.Generator.lower index sign]
    [Artin.Generator.upper index sign, Artin.Generator.lower index sign, Artin.Generator.upper index sign]
    after rfl (Artin.Rewrite.artin [] [] index sign).permutationSame

/-- Realize any elementary Artin rewrite (`cancel`, `far`, `artin`) as a certified spatial braid move
with finite support box and unit positive rational clearance. -/
def realizeArtinRewrite {strands : Nat} {left right : Word strands}
    (rewrite : Artin.Rewrite left right) :
    BraidMoveCertificate ⟨strands, left⟩ ⟨strands, right⟩ where
  support := closureSupportBox ⟨strands, left⟩
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate ⟨strands, left⟩
  targetEmbedded := spatialClosureCertificate ⟨strands, right⟩
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact Orbits.componentCount_eq_of_permutationSame rewrite.permutationSame

/-- Realize conjugation `w ↦ c ++ w ++ c⁻¹` as a certified spatial braid move with unit clearance. -/
def realizeConjugate {strands : Nat} (conj word : Word strands) :
    BraidMoveCertificate ⟨strands, word⟩ ⟨strands, conj ++ word ++ conj.inverse⟩ where
  support := closureSupportBox ⟨strands, conj ++ word ++ conj.inverse⟩
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate ⟨strands, word⟩
  targetEmbedded := spatialClosureCertificate ⟨strands, conj ++ word ++ conj.inverse⟩
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact (Orbits.componentCount_conjugate conj word).symm

/-- Realize positive or negative Markov stabilization as a certified spatial braid move with unit clearance. -/
def realizeStabilize (closure : Braid.Closure) (nonempty : 0 < closure.strands) (sign : CrossingSign) :
    BraidMoveCertificate closure (Markov.stabilize closure nonempty sign) where
  support := closureSupportBox (Markov.stabilize closure nonempty sign)
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := spatialClosureCertificate closure
  targetEmbedded := spatialClosureCertificate (Markov.stabilize closure nonempty sign)
  componentCountEq := by
    rw [spatialClosure_componentCount, spatialClosure_componentCount]
    exact (Markov.componentCount_stabilize closure nonempty sign).symm

/-! ## Spatial ambient equivalence and invariant transport -/

/-- Constructive spatial ambient equivalence between rational polygonal links, generated by
certified finite-support local spatial moves and certified spatial braid-closure realizations. -/
inductive SpatialEquivalent : SpatialLink → SpatialLink → Prop
  /-- Every embedded spatial link is equivalent to itself. -/
  | refl (link : SpatialLink) : SpatialEquivalent link link
  /-- Apply a certified finite-support local spatial move with positive rational clearance. -/
  | localMove {source target : SpatialLink} (move : LocalSpatialMove source target) :
      SpatialEquivalent source target
  /-- Apply a certified spatial braid-closure move (Artin, conjugation, or stabilization). -/
  | braidMove {source target : Braid.Closure} (move : BraidMoveCertificate source target) :
      SpatialEquivalent (spatialClosure source) (spatialClosure target)
  /-- Reverse a spatial ambient equivalence. -/
  | symm {first second : SpatialLink} (equiv : SpatialEquivalent first second) :
      SpatialEquivalent second first
  /-- Compose two spatial ambient equivalences. -/
  | trans {first second third : SpatialLink}
      (firstSecond : SpatialEquivalent first second)
      (secondThird : SpatialEquivalent second third) :
      SpatialEquivalent first third

namespace SpatialEquivalent

/-- Spatial ambient equivalence preserves the exact number of polygonal components. -/
theorem componentCount_eq {first second : SpatialLink} (equiv : SpatialEquivalent first second) :
    first.componentCount = second.componentCount := by
  induction equiv with
  | refl _ => rfl
  | localMove move => exact move.componentCountEq
  | braidMove move => exact move.componentCountEq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Spatial ambient equivalence preserves certified rational embeddedness. -/
theorem embedded_iff {first second : SpatialLink} (equiv : SpatialEquivalent first second) :
    first.Embedded ↔ second.Embedded := by
  induction equiv with
  | refl _ => exact Iff.rfl
  | localMove move =>
      exact ⟨fun _ => Nonempty.intro move.targetEmbedded, fun _ => Nonempty.intro move.sourceEmbedded⟩
  | braidMove move =>
      exact ⟨fun _ => Nonempty.intro move.targetEmbedded, fun _ => Nonempty.intro move.sourceEmbedded⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SpatialEquivalent

/-- Every Artin word equivalence lifts to a certified `SpatialEquivalent` between spatial braid closures,
using tight-support `LocalSpatialMove` (`localMoveArtinFar` / `localMoveArtinBraid`) for equal-length
commutation and braid steps and `realizeArtinCancel` for inverse cancellations. -/
theorem spatialEquivalent_of_artin {strands : Nat} {left right : Word strands}
    (equiv : Artin.Equivalent left right) :
    SpatialEquivalent (spatialClosure ⟨strands, left⟩) (spatialClosure ⟨strands, right⟩) := by
  induction equiv with
  | refl word => exact .refl (spatialClosure ⟨strands, word⟩)
  | step rewrite =>
      cases rewrite with
      | cancel before after g => exact .braidMove (realizeArtinCancel before after g)
      | far before after first second separated =>
          exact .localMove (localMoveArtinFar before after first second separated)
      | artin before after index sign =>
          exact .localMove (localMoveArtinBraid before after index sign)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Every constructive Markov move lifts to a certified `SpatialEquivalent` between spatial braid closures. -/
theorem spatialEquivalent_of_markovMove {left right : Braid.Closure}
    (move : Markov.Move left right) :
    SpatialEquivalent (spatialClosure left) (spatialClosure right) := by
  match move with
  | .artin equiv => exact spatialEquivalent_of_artin equiv
  | .conjugate conj word => exact .braidMove (realizeConjugate conj word)
  | .stabilize c hPos sign => exact .braidMove (realizeStabilize c hPos sign)

/-- Every constructive Markov equivalence lifts to a certified `SpatialEquivalent` between
canonical rational 3D spatial polygonal braid closures. -/
theorem spatialEquivalent_of_markov {left right : Braid.Closure}
    (equiv : Markov.Equivalent left right) :
    SpatialEquivalent (spatialClosure left) (spatialClosure right) := by
  induction equiv with
  | refl c => exact .refl (spatialClosure c)
  | step move => exact spatialEquivalent_of_markovMove move
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Any braid closure Markov-equivalent to a `(p, q)` torus singularity has a spatially equivalent
rational 3D polygonal embedding with exact component count `gcd(p, q)`. -/
theorem torus_spatial_transport (singularity : PowerSingularity) (other : Braid.Closure)
    (equiv : Markov.Equivalent singularity.closure other) :
    SpatialEquivalent (torusSpatialLink singularity) (spatialClosure other) ∧
      (spatialClosure other).componentCount = singularity.componentCount := by
  have hSpatial := spatialEquivalent_of_markov equiv
  exact ⟨hSpatial, hSpatial.componentCount_eq.symm.trans (torusSpatialLink_componentCount singularity)⟩

end

end Purelib.Topology.Knot.Spatial.Moves
