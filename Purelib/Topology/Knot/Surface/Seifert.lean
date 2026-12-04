module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Polynomial.Laurent.IntegerMatrix
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive braid Seifert surfaces, canonical genus, and Seifert matrix

Constructs the canonical Bennequin–Seifert surface of any closed braid `c : Closure` from its
`c.strands` Seifert disks and `c.word.length` half-twisted bands, computes its Euler
characteristic `χ = n - m`, connectedness, and canonical Seifert genus, and builds the exact
integral Seifert matrix `V` in the Collins consecutive-band cycle basis of `H₁(S; ℤ)` along
with the symmetrized matrix `V + Vᵀ`, Seifert Alexander polynomial `det(t V - Vᵀ)`, and exact
mirror-reflection entry law `(-1)^{gap_i + gap_j} (V + Vᵀ)(mirror c)_{i, j} = -(V + Vᵀ)(c)_{i, j}`.
-/

namespace Purelib.Topology.Knot.Surface.Seifert

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.List
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Polynomial.Laurent.IntegerMatrix
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Closure.Labeling
open Purelib.Topology.Knot.Closure.Orbits
open Purelib.Topology.Knot.Invariants.Alexander

public section

/-! ## Braid Seifert surface data and Euler / genus invariants -/

set_option genInjectivity false in
/-- Canonical homology basis cycle `γ = (gap, r₁, r₂)` on the braid Seifert surface,
formed by two consecutive bands `r₁ < r₂` connecting disk `gap` to disk `gap + 1`. -/
structure SeifertCycle where
  /-- Adjacent-disk gap index (`0 ≤ gap < n - 1`). -/
  gap : Nat
  /-- Position of the first band in the braid word. -/
  firstBand : Nat
  /-- Position of the consecutive second band in the braid word. -/
  secondBand : Nat
  /-- Crossing sign (`+1` or `-1`) of `firstBand`. -/
  firstSign : Int
  /-- Crossing sign (`+1` or `-1`) of `secondBand`. -/
  secondSign : Int
deriving DecidableEq

/-- Mirror image of a `SeifertCycle`: same gap and band positions, negated band signs. -/
@[expose] def SeifertCycle.mirror (γ : SeifertCycle) : SeifertCycle :=
  { γ with firstSign := -γ.firstSign, secondSign := -γ.secondSign }

/-- Helper collecting `(position, weight)` of all bands on a given `gap` in a braid word. -/
@[expose] def gapBandsAux {n : Nat} (gap : Nat) (idx : Nat) : Word n → List (Nat × Int)
  | [] => []
  | g :: rest =>
      if g.index.val = gap then
        (idx, g.sign.weight) :: gapBandsAux gap (idx + 1) rest
      else
        gapBandsAux gap (idx + 1) rest

/-- All `(wordPosition, sign)` bands on adjacent-disk `gap` in braid word `w`. -/
@[expose] def gapBands {n : Nat} (w : Word n) (gap : Nat) : List (Nat × Int) :=
  gapBandsAux gap 0 w

/-- Form consecutive-band `SeifertCycle`s from the ordered band list on a single `gap`. -/
@[expose] def consecutiveCycles (gap : Nat) : List (Nat × Int) → List SeifertCycle
  | (r1, e1) :: (r2, e2) :: rest =>
      ⟨gap, r1, r2, e1, e2⟩ :: consecutiveCycles gap ((r2, e2) :: rest)
  | _ => []

/-- Collect all canonical `SeifertCycle`s across gaps `0 .. k - 1` of braid word `w`. -/
@[expose] def collectCyclesAux {n : Nat} (w : Word n) : Nat → List SeifertCycle
  | 0 => []
  | k + 1 => collectCyclesAux w k ++ consecutiveCycles k (gapBands w k)

/-- Canonical ordered list of basis cycles of `H₁(S(c); ℤ)` for a braid closure `c`. -/
@[expose] def seifertCycles (c : Closure) : List SeifertCycle :=
  collectCyclesAux c.word (c.strands - 1)

/-- Euler characteristic `χ(S(c)) = n - m` of the canonical braid Seifert surface (`n` disks,
`m = c.word.length` half-twisted bands). -/
@[expose] def seifertEulerChar (c : Closure) : Int :=
  (c.strands : Int) - (c.word.length : Int)

/-- Check whether every adjacent-disk gap `0 .. k - 1` has at least one band. -/
@[expose] def allGapsHitAux {n : Nat} (w : Word n) : Nat → Bool
  | 0 => true
  | k + 1 => !(gapBands w k).isEmpty && allGapsHitAux w k

/-- Check whether the canonical braid Seifert surface `S(c)` is connected (`c.strands ≥ 1` and
every gap `0 .. c.strands - 2` carries at least one band). -/
@[expose] def isConnectedSurface (c : Closure) : Bool :=
  decide (0 < c.strands) && allGapsHitAux c.word (c.strands - 1)

/-- First Betti number `b₁(S(c))` of the canonical braid Seifert surface (equals the number of
canonical basis cycles when `S(c)` is connected). -/
@[expose] def seifertBetti1 (c : Closure) : Nat :=
  (seifertCycles c).length

/-- Canonical Seifert genus upper bound `g(S(c)) = (b₁(S) + 1 - μ) / 2` for a connected braid
Seifert surface with `μ = componentCount c` boundary components. -/
@[expose] def seifertGenus (c : Closure) : Nat :=
  let b1 := seifertBetti1 c
  let mu := componentCount c
  if mu ≤ b1 + 1 then (b1 + 1 - mu) / 2 else 0

/-! ## Exact Seifert pairing and symmetrized Seifert matrix -/

/-- Exact integer Seifert form entry `V(γ₁, γ₂) = lk(γ₁⁺, γ₂)` in the canonical braid
Seifert basis (Collins formula):
- diagonal (`γ₁ = γ₂`): `-(e₁ + e₂) / 2` (exact since `e₁, e₂ ∈ {±1}`),
- same gap, `γ₁` immediately precedes `γ₂` (`r₂ = s₁`): `1` if shared band is positive, else `0`,
- same gap, `γ₂` immediately precedes `γ₁` (`s₂ = r₁`): `-1` if shared band is negative, else `0`,
- adjacent gaps (`γ₂.gap = γ₁.gap + 1`): `-1` if `r₁ < s₁ < r₂ < s₂`, `+1` if `s₁ < r₁ < s₂ < r₂`,
- all other pairs: `0`. -/
@[expose] def seifertEntry (c1 c2 : SeifertCycle) : Int :=
  if c1.gap = c2.gap then
    if c1.firstBand = c2.firstBand ∧ c1.secondBand = c2.secondBand then
      if c1.firstSign = 1 ∧ c1.secondSign = 1 then -1
      else if c1.firstSign = -1 ∧ c1.secondSign = -1 then 1
      else 0
    else if c1.secondBand = c2.firstBand then
      if c1.secondSign = 1 then 1 else 0
    else if c2.secondBand = c1.firstBand then
      if c2.secondSign = -1 then -1 else 0
    else 0
  else if c2.gap = c1.gap + 1 then
    if c1.firstBand < c2.firstBand ∧ c2.firstBand < c1.secondBand ∧ c1.secondBand < c2.secondBand then -1
    else if c2.firstBand < c1.firstBand ∧ c1.firstBand < c2.secondBand ∧ c2.secondBand < c1.secondBand then 1
    else 0
  else 0

/-- Symmetrized Seifert form entry `(V + Vᵀ)(γ₁, γ₂) = V(γ₁, γ₂) + V(γ₂, γ₁)`. -/
@[expose] def symSeifertEntry (c1 c2 : SeifertCycle) : Int :=
  seifertEntry c1 c2 + seifertEntry c2 c1

/-- Skew-symmetric Seifert form entry `(Vᵀ - V)(γ₁, γ₂) = V(γ₂, γ₁) - V(γ₁, γ₂)`. -/
@[expose] def skewSeifertEntry (c1 c2 : SeifertCycle) : Int :=
  seifertEntry c2 c1 - seifertEntry c1 c2

/-- Parity sign `(-1)^{gap}` (`+1` if `gap` is even, `-1` if `gap` is odd). -/
@[expose] def gapParitySign (gap : Nat) : Int :=
  if gap % 2 = 0 then 1 else -1

/-- `symSeifertEntry` is manifestly symmetric. -/
theorem symSeifertEntry_symm (c1 c2 : SeifertCycle) :
    symSeifertEntry c1 c2 = symSeifertEntry c2 c1 := by
  unfold symSeifertEntry; omega0

/-- `skewSeifertEntry` is manifestly skew-symmetric. -/
theorem skewSeifertEntry_skew (c1 c2 : SeifertCycle) :
    skewSeifertEntry c1 c2 = -skewSeifertEntry c2 c1 := by
  unfold skewSeifertEntry; omega0

/-- Exact mirror-reflection identity for `seifertEntry` on the same gap:
`V(c1*, c2*) = -V(c2, c1)`. -/
theorem seifertEntry_mirror_sameGap (c1 c2 : SeifertCycle)
    (hGap : c1.gap = c2.gap)
    (hSame : c1.firstBand = c2.firstBand ∧ c1.secondBand = c2.secondBand →
      c1.firstSign = c2.firstSign ∧ c1.secondSign = c2.secondSign)
    (hNoSwap : ¬ (c1.secondBand = c2.firstBand ∧ c2.secondBand = c1.firstBand)) :
    seifertEntry c1.mirror c2.mirror = -seifertEntry c2 c1 := by
  unfold seifertEntry SeifertCycle.mirror
  dsimp only
  rw [ite_eq_left hGap, ite_eq_left hGap.symm]
  by_cases hEq : c1.firstBand = c2.firstBand ∧ c1.secondBand = c2.secondBand
  · have hEq' : c2.firstBand = c1.firstBand ∧ c2.secondBand = c1.secondBand :=
      ⟨hEq.1.symm, hEq.2.symm⟩
    rw [ite_eq_left hEq, ite_eq_left hEq']
    have ⟨hS1, hS2⟩ := hSame hEq
    rw [hS1, hS2]
    by_cases hPos : c2.firstSign = 1 ∧ c2.secondSign = 1
    · rw [hPos.1, hPos.2]; rfl
    · by_cases hNeg : c2.firstSign = -1 ∧ c2.secondSign = -1
      · rw [hNeg.1, hNeg.2]; rfl
      · have hnPos : ¬ (-c2.firstSign = 1 ∧ -c2.secondSign = 1) :=
          fun h => hNeg ⟨by omega0, by omega0⟩
        have hnNeg : ¬ (-c2.firstSign = -1 ∧ -c2.secondSign = -1) :=
          fun h => hPos ⟨by omega0, by omega0⟩
        rw [ite_eq_right hnPos, ite_eq_right hnNeg, ite_eq_right hPos, ite_eq_right hNeg]; rfl
  · have hEq' : ¬ (c2.firstBand = c1.firstBand ∧ c2.secondBand = c1.secondBand) :=
      fun h => hEq ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_right hEq, ite_eq_right hEq']
    by_cases h12 : c1.secondBand = c2.firstBand <;> by_cases h21 : c2.secondBand = c1.firstBand
    · exact False.elim (hNoSwap ⟨h12, h21⟩)
    · rw [ite_eq_left h12, ite_eq_right h21, ite_eq_left h12]
      by_cases hs : c1.secondSign = -1
      · rw [hs]; rfl
      · have hns : -c1.secondSign ≠ 1 := by omega0
        rw [ite_eq_right hns, ite_eq_right hs]; rfl
    · rw [ite_eq_right h12, ite_eq_left h21, ite_eq_left h21]
      by_cases hs : c2.secondSign = 1
      · rw [hs]; rfl
      · have hns : -c2.secondSign ≠ -1 := by omega0
        rw [ite_eq_right hns, ite_eq_right hs]; rfl
    · rw [ite_eq_right h12, ite_eq_right h21, ite_eq_right h21, ite_eq_right h12]; rfl

/-- Exact mirror-reflection identity for `seifertEntry` on distinct gaps:
`V(c1*, c2*) = V(c1, c2)` (crossing-sign independent). -/
theorem seifertEntry_mirror_diffGap (c1 c2 : SeifertCycle) (hGap : c1.gap ≠ c2.gap) :
    seifertEntry c1.mirror c2.mirror = seifertEntry c1 c2 := by
  unfold seifertEntry SeifertCycle.mirror
  dsimp only
  rw [ite_eq_right hGap, ite_eq_right hGap]

/-- Exact mirror-reflection identity for `skewSeifertEntry`: `K(c1*, c2*) = K(c1, c2)` whenever
same-band pairs share signs and `(firstBand, secondBand)` are not swapped. -/
theorem skewSeifertEntry_mirror (c1 c2 : SeifertCycle)
    (hSame : c1.firstBand = c2.firstBand ∧ c1.secondBand = c2.secondBand →
      c1.firstSign = c2.firstSign ∧ c1.secondSign = c2.secondSign)
    (hNoSwap : ¬ (c1.secondBand = c2.firstBand ∧ c2.secondBand = c1.firstBand)) :
    skewSeifertEntry c1.mirror c2.mirror = skewSeifertEntry c1 c2 := by
  unfold skewSeifertEntry
  by_cases hGap : c1.gap = c2.gap
  · have hSame' : c2.firstBand = c1.firstBand ∧ c2.secondBand = c1.secondBand →
        c2.firstSign = c1.firstSign ∧ c2.secondSign = c1.secondSign :=
      fun h => let r := hSame ⟨h.1.symm, h.2.symm⟩; ⟨r.1.symm, r.2.symm⟩
    have hNoSwap' : ¬ (c2.secondBand = c1.firstBand ∧ c1.secondBand = c2.firstBand) :=
      fun h => hNoSwap ⟨h.2, h.1⟩
    rw [seifertEntry_mirror_sameGap c1 c2 hGap hSame hNoSwap,
        seifertEntry_mirror_sameGap c2 c1 hGap.symm hSame' hNoSwap']
    omega0
  · have hGap' : c2.gap ≠ c1.gap := fun h => hGap h.symm
    rw [seifertEntry_mirror_diffGap c1 c2 hGap, seifertEntry_mirror_diffGap c2 c1 hGap']

/-- Exact mirror-reflection identity for the symmetrized Seifert pairing:
`gapParitySign c1.gap * gapParitySign c2.gap * symSeifertEntry c1.mirror c2.mirror = -symSeifertEntry c1 c2`,
valid for all cycle pairs not swapping `(firstBand, secondBand)` (in particular whenever
`c1.firstBand < c1.secondBand` and `c2.firstBand < c2.secondBand`). This certifies that
`(V + Vᵀ)(mirror c)` is integrally congruent (via a diagonal `±1` matrix) to `-(V + Vᵀ)(c)`. -/
theorem symSeifertEntry_mirror (c1 c2 : SeifertCycle)
    (hNoSwap : ¬ (c1.secondBand = c2.firstBand ∧ c2.secondBand = c1.firstBand)) :
    gapParitySign c1.gap * gapParitySign c2.gap * symSeifertEntry c1.mirror c2.mirror =
      -symSeifertEntry c1 c2 := by
  have hSignFlip : ∀ s : Int,
      ((if -s = 1 then (1 : Int) else 0) + if -s = -1 then -1 else 0) =
        -((if s = 1 then (1 : Int) else 0) + if s = -1 then -1 else 0) := fun s => by
    by_cases h1 : s = 1
    · rw [h1]; rfl
    · by_cases h2 : s = -1
      · rw [h2]; rfl
      · have hn1 : -s ≠ 1 := by omega0
        have hn2 : -s ≠ -1 := by omega0
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hn1, ite_eq_right hn2]; rfl
  have hDiagFlip : ∀ s1 s2 : Int,
      (if -s1 = 1 ∧ -s2 = 1 then (-1 : Int) else if -s1 = -1 ∧ -s2 = -1 then 1 else 0) =
        -(if s1 = 1 ∧ s2 = 1 then (-1 : Int) else if s1 = -1 ∧ s2 = -1 then 1 else 0) := fun s1 s2 => by
    by_cases hPos : s1 = 1 ∧ s2 = 1
    · rw [hPos.1, hPos.2]; rfl
    · by_cases hNeg : s1 = -1 ∧ s2 = -1
      · rw [hNeg.1, hNeg.2]; rfl
      · have hnPos : ¬ (-s1 = 1 ∧ -s2 = 1) := fun h => hNeg ⟨by omega0, by omega0⟩
        have hnNeg : ¬ (-s1 = -1 ∧ -s2 = -1) := fun h => hPos ⟨by omega0, by omega0⟩
        rw [ite_eq_right hPos, ite_eq_right hNeg, ite_eq_right hnPos, ite_eq_right hnNeg]; rfl
  unfold symSeifertEntry seifertEntry SeifertCycle.mirror gapParitySign
  dsimp only
  by_cases hGap : c1.gap = c2.gap
  · have hGap' : c2.gap = c1.gap := hGap.symm
    repeat rw [ite_eq_left hGap]
    repeat rw [ite_eq_left hGap']
    rw [hGap]
    have hSignSq : (if c2.gap % 2 = 0 then (1 : Int) else -1) *
        (if c2.gap % 2 = 0 then (1 : Int) else -1) = 1 := by
      by_cases hMod : c2.gap % 2 = 0
      · rw [ite_eq_left hMod]; rfl
      · rw [ite_eq_right hMod]; rfl
    rw [hSignSq, Int.one_mul]
    by_cases hSame : c1.firstBand = c2.firstBand ∧ c1.secondBand = c2.secondBand
    · have hSame' : c2.firstBand = c1.firstBand ∧ c2.secondBand = c1.secondBand :=
        ⟨hSame.1.symm, hSame.2.symm⟩
      repeat rw [ite_eq_left hSame]
      repeat rw [ite_eq_left hSame']
      rw [hDiagFlip c1.firstSign c1.secondSign, hDiagFlip c2.firstSign c2.secondSign]
      omega0
    · have hSame' : ¬(c2.firstBand = c1.firstBand ∧ c2.secondBand = c1.secondBand) :=
        fun h => hSame ⟨h.1.symm, h.2.symm⟩
      repeat rw [ite_eq_right hSame]
      repeat rw [ite_eq_right hSame']
      by_cases h12 : c1.secondBand = c2.firstBand <;> by_cases h21 : c2.secondBand = c1.firstBand
      · exact False.elim (hNoSwap ⟨h12, h21⟩)
      · repeat rw [ite_eq_left h12]
        repeat rw [ite_eq_right h21]
        rw [hSignFlip c1.secondSign]
      · repeat rw [ite_eq_right h12]
        repeat rw [ite_eq_left h21]
        rw [Int.add_comm, hSignFlip c2.secondSign, Int.add_comm]
      · repeat rw [ite_eq_right h12]
        repeat rw [ite_eq_right h21]
        rfl
  · have hGap' : c2.gap ≠ c1.gap := fun h => hGap h.symm
    repeat rw [ite_eq_right hGap]
    repeat rw [ite_eq_right hGap']
    by_cases hAdj1 : c2.gap = c1.gap + 1
    · have hAdj2 : c1.gap ≠ c2.gap + 1 := by omega0
      repeat rw [ite_eq_left hAdj1]
      repeat rw [ite_eq_right hAdj2]
      have hSignProd : (if c1.gap % 2 = 0 then (1 : Int) else -1) *
          (if c2.gap % 2 = 0 then (1 : Int) else -1) = -1 := by
        rw [hAdj1]
        by_cases hMod : c1.gap % 2 = 0
        · have hMod' : (c1.gap + 1) % 2 ≠ 0 := by omega0
          rw [ite_eq_left hMod, ite_eq_right hMod']; rfl
        · have hMod' : (c1.gap + 1) % 2 = 0 := by omega0
          rw [ite_eq_right hMod, ite_eq_left hMod']; rfl
      rw [hSignProd]
      by_cases hI1 : c1.firstBand < c2.firstBand ∧ c2.firstBand < c1.secondBand ∧
          c1.secondBand < c2.secondBand
      · repeat rw [ite_eq_left hI1]; rfl
      · repeat rw [ite_eq_right hI1]
        by_cases hI2 : c2.firstBand < c1.firstBand ∧ c1.firstBand < c2.secondBand ∧
            c2.secondBand < c1.secondBand
        · repeat rw [ite_eq_left hI2]; rfl
        · repeat rw [ite_eq_right hI2]; rfl
    · repeat rw [ite_eq_right hAdj1]
      by_cases hAdj2 : c1.gap = c2.gap + 1
      · repeat rw [ite_eq_left hAdj2]
        have hSignProd : (if c1.gap % 2 = 0 then (1 : Int) else -1) *
            (if c2.gap % 2 = 0 then (1 : Int) else -1) = -1 := by
          rw [hAdj2]
          by_cases hMod : c2.gap % 2 = 0
          · have hMod' : (c2.gap + 1) % 2 ≠ 0 := by omega0
            rw [ite_eq_right hMod', ite_eq_left hMod]; rfl
          · have hMod' : (c2.gap + 1) % 2 = 0 := by omega0
            rw [ite_eq_left hMod', ite_eq_right hMod]; rfl
        rw [hSignProd]
        by_cases hI1 : c2.firstBand < c1.firstBand ∧ c1.firstBand < c2.secondBand ∧
            c2.secondBand < c1.secondBand
        · repeat rw [ite_eq_left hI1]; rfl
        · repeat rw [ite_eq_right hI1]
          by_cases hI2 : c1.firstBand < c2.firstBand ∧ c2.firstBand < c1.secondBand ∧
              c1.secondBand < c2.secondBand
          · repeat rw [ite_eq_left hI2]; rfl
          · repeat rw [ite_eq_right hI2]; rfl
      · repeat rw [ite_eq_right hAdj2]; omega0

/-! ## Seifert Alexander polynomial `det(t V - Vᵀ)` and determinant -/

/-- Exact Seifert polynomial matrix `t · V - Vᵀ` over `LaurentInt` for braid closure `c`. -/
@[expose] def seifertPolyMatrix (c : Closure) : Mat (seifertCycles c).length :=
  let cs := seifertCycles c
  Mat.ofFn (fun i j =>
    let ci := cs[i.val]'i.isLt
    let cj := cs[j.val]'j.isLt
    let vij := seifertEntry ci cj
    let vji := seifertEntry cj ci
    Integer.sub (Integer.monomial vij 1) (Integer.monomial vji 0))

/-- Normalized Alexander polynomial computed directly from the Seifert matrix `det(t V - Vᵀ)`. -/
@[expose] def seifertAlexanderPoly (c : Closure) : LaurentInt :=
  if isConnectedSurface c then
    normalizePositive (Mat.det (seifertPolyMatrix c))
  else
    Integer.zero

/-- Knot determinant `|det(V + Vᵀ)|` computed from the Seifert Alexander polynomial at `t = -1`. -/
@[expose] def seifertDet (c : Closure) : Nat :=
  (Integer.evalNegOne (seifertAlexanderPoly c)).natAbs

/-- Unknot `⟨1, []⟩` has connected Seifert surface of genus `0`, Euler characteristic `1`,
and `b₁ = 0`. -/
theorem unknot_seifert_invariants :
    isConnectedSurface ⟨1, []⟩ = true ∧
    seifertEulerChar ⟨1, []⟩ = 1 ∧
    seifertBetti1 ⟨1, []⟩ = 0 ∧
    seifertGenus ⟨1, []⟩ = 0 ∧
    seifertAlexanderPoly ⟨1, []⟩ = Integer.one := by
  decide

/-! ## Euler–Betti relation, cycle ordering, and mirror symmetry of Seifert invariants -/

private theorem consecutiveCycles_length (gap : Nat) :
    ∀ bs : List (Nat × Int), (consecutiveCycles gap bs).length = bs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      change (consecutiveCycles gap (b :: rest)).length + 1 = (rest.length + 1 + 1) - 1
      rw [consecutiveCycles_length gap (b :: rest)]
      change (rest.length + 1 - 1) + 1 = (rest.length + 1 + 1) - 1
      omega0

private def countGapLt {n : Nat} (k : Nat) : Word n → Nat
  | [] => 0
  | g :: rest => (if g.index.val < k then 1 else 0) + countGapLt k rest

private theorem gapBandsAux_length_indep {n : Nat} (gap : Nat) :
    ∀ (w : Word n) (idx₁ idx₂ : Nat),
      (gapBandsAux gap idx₁ w).length = (gapBandsAux gap idx₂ w).length
  | [], _, _ => rfl
  | g :: rest, idx₁, idx₂ => by
      unfold gapBandsAux
      cases decEq g.index.val gap with
      | isTrue h =>
          rw [ite_eq_left h, ite_eq_left h]
          exact congrArg Nat.succ (gapBandsAux_length_indep gap rest (idx₁ + 1) (idx₂ + 1))
      | isFalse h =>
          rw [ite_eq_right h, ite_eq_right h]
          exact gapBandsAux_length_indep gap rest (idx₁ + 1) (idx₂ + 1)

private theorem countGapLt_succ {n : Nat} (k : Nat) :
    ∀ (w : Word n), countGapLt (k + 1) w = countGapLt k w + (gapBands w k).length
  | [] => rfl
  | g :: rest => by
      have ih := countGapLt_succ k rest
      unfold gapBands gapBandsAux
      change (if g.index.val < k + 1 then 1 else 0) + countGapLt (k + 1) rest =
        ((if g.index.val < k then 1 else 0) + countGapLt k rest) +
        (if g.index.val = k then (0, g.sign.weight) :: gapBandsAux k 1 rest
          else gapBandsAux k 1 rest).length
      rw [ih]
      cases Nat.decLt g.index.val k with
      | isTrue hLt =>
          have hLt1 : g.index.val < k + 1 := by omega0
          have hNe : g.index.val ≠ k := by omega0
          rw [ite_eq_left hLt1, ite_eq_left hLt, ite_eq_right hNe,
              gapBandsAux_length_indep k rest 1 0]
          change 1 + (countGapLt k rest + (gapBands rest k).length) =
            (1 + countGapLt k rest) + (gapBands rest k).length
          omega0
      | isFalse hGe =>
          cases decEq g.index.val k with
          | isTrue hEq =>
              have hLt1 : g.index.val < k + 1 := by omega0
              rw [ite_eq_left hLt1, ite_eq_right hGe, ite_eq_left hEq]
              change 1 + (countGapLt k rest + (gapBands rest k).length) =
                (0 + countGapLt k rest) + ((gapBandsAux k 1 rest).length + 1)
              rw [gapBandsAux_length_indep k rest 1 0]
              change 1 + (countGapLt k rest + (gapBands rest k).length) =
                (0 + countGapLt k rest) + ((gapBands rest k).length + 1)
              omega0
          | isFalse hNe =>
              have hNotLt1 : ¬ (g.index.val < k + 1) := by omega0
              rw [ite_eq_right hNotLt1, ite_eq_right hGe, ite_eq_right hNe,
                  gapBandsAux_length_indep k rest 1 0]
              change 0 + (countGapLt k rest + (gapBands rest k).length) =
                (0 + countGapLt k rest) + (gapBands rest k).length
              omega0

private theorem countGapLt_all {n : Nat} :
    ∀ (w : Word n), countGapLt (n - 1) w = w.length
  | [] => rfl
  | g :: rest => by
      change (if g.index.val < n - 1 then 1 else 0) + countGapLt (n - 1) rest = rest.length + 1
      rw [ite_eq_left g.index.isLt, countGapLt_all rest]
      omega0

private theorem bool_and_eq_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | true =>
      cases b with
      | false => exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
      | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem countGapLt_zero {n : Nat} :
    ∀ (w : Word n), countGapLt 0 w = 0
  | [] => rfl
  | g :: rest => by
      change (if g.index.val < 0 then 1 else 0) + countGapLt 0 rest = 0
      rw [ite_eq_right (Nat.not_lt_zero g.index.val), countGapLt_zero rest]

private theorem collectCyclesAux_length_add_of_allGapsHit {n : Nat} (w : Word n) :
    ∀ (k : Nat), allGapsHitAux w k = true →
      (collectCyclesAux w k).length + k = countGapLt k w
  | 0, _ => (countGapLt_zero w).symm
  | k + 1, hHit => by
      have ⟨hNonEmpty, hRest⟩ := bool_and_eq_true.mp hHit
      have hPos : 1 ≤ (gapBands w k).length := by
        cases hGB : gapBands w k with
        | nil => rw [hGB] at hNonEmpty; cases hNonEmpty
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      change (collectCyclesAux w k ++ consecutiveCycles k (gapBands w k)).length + (k + 1) =
        countGapLt (k + 1) w
      rw [List.length_append, consecutiveCycles_length, countGapLt_succ]
      have ih := collectCyclesAux_length_add_of_allGapsHit w k hRest
      omega0

/-- **Euler–Betti identity for connected braid Seifert surfaces**: whenever `S(c)` is connected,
`seifertEulerChar c = 1 - seifertBetti1 c`. -/
theorem seifertEulerChar_eq_one_sub_betti1 {c : Closure}
    (hConn : isConnectedSurface c = true) :
    seifertEulerChar c = 1 - (seifertBetti1 c : Int) := by
  have ⟨hPosB, hHit⟩ := bool_and_eq_true.mp hConn
  have hPos : 0 < c.strands := of_decide_eq_true hPosB
  have hSum := collectCyclesAux_length_add_of_allGapsHit c.word (c.strands - 1) hHit
  rw [countGapLt_all] at hSum
  unfold seifertEulerChar seifertBetti1 seifertCycles
  omega0

private theorem gapBandsAux_ge {n : Nat} (gap : Nat) :
    ∀ (idx : Nat) (w : Word n) (p : Nat × Int),
      p ∈ gapBandsAux gap idx w → idx ≤ p.1
  | _, [], _, hMem => by cases hMem
  | idx, g :: rest, p, hMem => by
      unfold gapBandsAux at hMem
      cases decEq g.index.val gap with
      | isTrue h =>
          rw [ite_eq_left h] at hMem
          cases hMem with
          | head => exact Nat.le_refl idx
          | tail _ hTail =>
              have hRec := gapBandsAux_ge gap (idx + 1) rest p hTail
              omega0
      | isFalse h =>
          rw [ite_eq_right h] at hMem
          have hRec := gapBandsAux_ge gap (idx + 1) rest p hMem
          omega0

private def strictlyIncBands : List (Nat × Int) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.1 < b.1 ∧ strictlyIncBands (b :: rest)

private theorem gapBandsAux_strictlyInc {n : Nat} (gap : Nat) :
    ∀ (idx : Nat) (w : Word n), strictlyIncBands (gapBandsAux gap idx w)
  | _, [] => trivial
  | idx, g :: rest => by
      unfold gapBandsAux
      cases decEq g.index.val gap with
      | isTrue h =>
          rw [ite_eq_left h]
          have hRec := gapBandsAux_strictlyInc gap (idx + 1) rest
          cases hTail : gapBandsAux gap (idx + 1) rest with
          | nil => trivial
          | cons b bs =>
              rw [hTail] at hRec
              have hGe : idx + 1 ≤ b.1 :=
                gapBandsAux_ge gap (idx + 1) rest b (by rw [hTail]; exact List.mem_cons_self)
              exact ⟨by omega0, hRec⟩
      | isFalse h =>
          rw [ite_eq_right h]
          exact gapBandsAux_strictlyInc gap (idx + 1) rest

private theorem consecutiveCycles_ordered (gap : Nat) :
    ∀ (bs : List (Nat × Int)), strictlyIncBands bs →
      ∀ γ, γ ∈ consecutiveCycles gap bs → γ.firstBand < γ.secondBand
  | [], _, _, hMem => by cases hMem
  | [_], _, _, hMem => by cases hMem
  | a :: b :: rest, hInc, γ, hMem => by
      cases hMem with
      | head => exact hInc.1
      | tail _ hTail => exact consecutiveCycles_ordered gap (b :: rest) hInc.2 γ hTail

private theorem mem_append_elim_s {α : Type} {x : α} :
    ∀ {as bs : List α}, x ∈ as ++ bs → x ∈ as ∨ x ∈ bs
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hIn =>
          rcases mem_append_elim_s hIn with hL | hR
          · exact Or.inl (List.mem_cons_of_mem _ hL)
          · exact Or.inr hR

private theorem collectCyclesAux_ordered {n : Nat} (w : Word n) :
    ∀ (k : Nat) (γ : SeifertCycle), γ ∈ collectCyclesAux w k → γ.firstBand < γ.secondBand
  | 0, _, hMem => by cases hMem
  | k + 1, γ, hMem => by
      rcases mem_append_elim_s hMem with hL | hR
      · exact collectCyclesAux_ordered w k γ hL
      · exact consecutiveCycles_ordered k (gapBands w k) (gapBandsAux_strictlyInc k 0 w) γ hR

/-- Every canonical Seifert basis cycle of any braid closure `c` has strictly ordered bands
`γ.firstBand < γ.secondBand`. -/
theorem seifertCycles_ordered (c : Closure) (γ : SeifertCycle) (hMem : γ ∈ seifertCycles c) :
    γ.firstBand < γ.secondBand :=
  collectCyclesAux_ordered c.word (c.strands - 1) γ hMem

private theorem consecutiveCycles_gap (gap : Nat) :
    ∀ (bs : List (Nat × Int)) (γ : SeifertCycle),
      γ ∈ consecutiveCycles gap bs → γ.gap = gap
  | [], _, hMem => by cases hMem
  | [_], _, hMem => by cases hMem
  | _ :: b :: rest, γ, hMem => by
      cases hMem with
      | head => rfl
      | tail _ hTail => exact consecutiveCycles_gap gap (b :: rest) γ hTail

private theorem collectCyclesAux_gap_lt {n : Nat} (w : Word n) :
    ∀ (k : Nat) (γ : SeifertCycle), γ ∈ collectCyclesAux w k → γ.gap < k
  | 0, _, hMem => by cases hMem
  | k + 1, γ, hMem => by
      rcases mem_append_elim_s hMem with hL | hR
      · exact Nat.lt_succ_of_lt (collectCyclesAux_gap_lt w k γ hL)
      · rw [consecutiveCycles_gap k (gapBands w k) γ hR]
        exact Nat.lt_succ_self k

/-- Every canonical Seifert basis cycle of `c` has `γ.gap < c.strands`. -/
theorem seifertCycles_gap_lt (c : Closure) (γ : SeifertCycle) (hMem : γ ∈ seifertCycles c) :
    γ.gap < c.strands := by
  have hLt := collectCyclesAux_gap_lt c.word (c.strands - 1) γ hMem
  omega0

private theorem list_getElem_idx_eq {α : Type} {xs : List α} {i j : Nat}
    (h : i = j) (h1 : i < xs.length) (h2 : j < xs.length) : xs[i]'h1 = xs[j]'h2 := by
  cases h; rfl

private theorem gapBandsAux_sign_at {n : Nat} (gap : Nat) :
    ∀ (idx : Nat) (w : Word n) (p : Nat × Int),
      p ∈ gapBandsAux gap idx w →
        ∃ hLt : p.1 - idx < w.length, (w[p.1 - idx]'hLt).sign.weight = p.2
  | _, [], _, hMem => by cases hMem
  | idx, g :: rest, p, hMem => by
      unfold gapBandsAux at hMem
      cases decEq g.index.val gap with
      | isTrue hEq =>
          rw [ite_eq_left hEq] at hMem
          cases hMem with
          | head =>
              have h0 : idx - idx = 0 := by omega0
              refine ⟨by rw [h0]; exact Nat.zero_lt_succ _, ?_⟩
              have hGet : (g :: rest)[idx - idx]'(by rw [h0]; exact Nat.zero_lt_succ _) =
                  (g :: rest)[0]'(Nat.zero_lt_succ _) :=
                list_getElem_idx_eq h0 _ _
              rw [hGet]; rfl
          | tail _ hTail =>
              have hGe := gapBandsAux_ge gap (idx + 1) rest p hTail
              rcases gapBandsAux_sign_at gap (idx + 1) rest p hTail with ⟨hLt, hW⟩
              have hSub : p.1 - idx = (p.1 - (idx + 1)) + 1 := by omega0
              refine ⟨by rw [hSub]; exact Nat.succ_lt_succ hLt, ?_⟩
              have hGet : (g :: rest)[p.1 - idx]'(by rw [hSub]; exact Nat.succ_lt_succ hLt) =
                  (g :: rest)[(p.1 - (idx + 1)) + 1]'(Nat.succ_lt_succ hLt) :=
                list_getElem_idx_eq hSub _ _
              rw [hGet]; exact hW
      | isFalse hNe =>
          rw [ite_eq_right hNe] at hMem
          have hGe := gapBandsAux_ge gap (idx + 1) rest p hMem
          rcases gapBandsAux_sign_at gap (idx + 1) rest p hMem with ⟨hLt, hW⟩
          have hSub : p.1 - idx = (p.1 - (idx + 1)) + 1 := by omega0
          refine ⟨by rw [hSub]; exact Nat.succ_lt_succ hLt, ?_⟩
          have hGet : (g :: rest)[p.1 - idx]'(by rw [hSub]; exact Nat.succ_lt_succ hLt) =
              (g :: rest)[(p.1 - (idx + 1)) + 1]'(Nat.succ_lt_succ hLt) :=
            list_getElem_idx_eq hSub _ _
          rw [hGet]; exact hW

private theorem consecutiveCycles_mem_bands (gap : Nat) :
    ∀ (bs : List (Nat × Int)) (γ : SeifertCycle),
      γ ∈ consecutiveCycles gap bs →
        (γ.firstBand, γ.firstSign) ∈ bs ∧ (γ.secondBand, γ.secondSign) ∈ bs
  | [], _, hMem => by cases hMem
  | [_], _, hMem => by cases hMem
  | _ :: b :: rest, γ, hMem => by
      cases hMem with
      | head => exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | tail _ hTail =>
          have ⟨h1, h2⟩ := consecutiveCycles_mem_bands gap (b :: rest) γ hTail
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem collectCyclesAux_bands_sign {n : Nat} (w : Word n) :
    ∀ (k : Nat) (γ : SeifertCycle), γ ∈ collectCyclesAux w k →
      (∃ h1 : γ.firstBand < w.length, (w[γ.firstBand]'h1).sign.weight = γ.firstSign) ∧
      (∃ h2 : γ.secondBand < w.length, (w[γ.secondBand]'h2).sign.weight = γ.secondSign)
  | 0, _, hMem => by cases hMem
  | k + 1, γ, hMem => by
      rcases mem_append_elim_s hMem with hL | hR
      · exact collectCyclesAux_bands_sign w k γ hL
      · have ⟨h1, h2⟩ := consecutiveCycles_mem_bands k (gapBands w k) γ hR
        exact ⟨gapBandsAux_sign_at k 0 w _ h1, gapBandsAux_sign_at k 0 w _ h2⟩

/-- Any two canonical Seifert cycles of `c` sharing `(firstBand, secondBand)` also share
`(firstSign, secondSign)`. -/
theorem seifertCycles_sameBand_signs (c : Closure) (c1 c2 : SeifertCycle)
    (h1 : c1 ∈ seifertCycles c) (h2 : c2 ∈ seifertCycles c)
    (hBand : c1.firstBand = c2.firstBand ∧ c1.secondBand = c2.secondBand) :
    c1.firstSign = c2.firstSign ∧ c1.secondSign = c2.secondSign := by
  have ⟨⟨hf1, hsf1⟩, ⟨hs1, hss1⟩⟩ := collectCyclesAux_bands_sign c.word (c.strands - 1) c1 h1
  have ⟨⟨hf2, hsf2⟩, ⟨hs2, hss2⟩⟩ := collectCyclesAux_bands_sign c.word (c.strands - 1) c2 h2
  have hF : (c.word[c1.firstBand]'hf1).sign.weight = (c.word[c2.firstBand]'hf2).sign.weight :=
    congrArg (fun g => g.sign.weight) (list_getElem_idx_eq hBand.1 hf1 hf2)
  have hS : (c.word[c1.secondBand]'hs1).sign.weight = (c.word[c2.secondBand]'hs2).sign.weight :=
    congrArg (fun g => g.sign.weight) (list_getElem_idx_eq hBand.2 hs1 hs2)
  exact ⟨hsf1.symm.trans (hF.trans hsf2), hss1.symm.trans (hS.trans hss2)⟩

private theorem map_append_s {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: rest, ys => congrArg (f x :: ·) (map_append_s f rest ys)

private theorem gapBandsAux_mirror {n : Nat} (gap : Nat) :
    ∀ (idx : Nat) (w : Word n),
      gapBandsAux gap idx (mirrorWord w) =
        (gapBandsAux gap idx w).map (fun p => (p.1, -p.2))
  | _, [] => rfl
  | idx, g :: rest => by
      change gapBandsAux gap idx (g.reverse :: mirrorWord rest) = _
      unfold gapBandsAux
      have hIdx : g.reverse.index.val = g.index.val := rfl
      have hW : g.reverse.sign.weight = -g.sign.weight := by
        rcases g with ⟨_, sG⟩; cases sG <;> rfl
      cases decEq g.index.val gap with
      | isTrue h =>
          rw [ite_eq_left h, hIdx, ite_eq_left h, hW, gapBandsAux_mirror gap (idx + 1) rest]
          rfl
      | isFalse h =>
          rw [ite_eq_right h, hIdx, ite_eq_right h]
          exact gapBandsAux_mirror gap (idx + 1) rest

private theorem consecutiveCycles_negSign (gap : Nat) :
    ∀ bs : List (Nat × Int),
      consecutiveCycles gap (bs.map (fun p => (p.1, -p.2))) =
        (consecutiveCycles gap bs).map SeifertCycle.mirror
  | [] => rfl
  | [_] => rfl
  | (r1, e1) :: (r2, e2) :: rest => by
      change (⟨gap, r1, r2, -e1, -e2⟩ : SeifertCycle) ::
          consecutiveCycles gap (((r2, e2) :: rest).map (fun p => (p.1, -p.2))) =
        (⟨gap, r1, r2, e1, e2⟩ : SeifertCycle).mirror ::
          (consecutiveCycles gap ((r2, e2) :: rest)).map SeifertCycle.mirror
      rw [consecutiveCycles_negSign gap ((r2, e2) :: rest)]
      rfl

private theorem collectCyclesAux_mirror {n : Nat} (w : Word n) :
    ∀ k : Nat, collectCyclesAux (mirrorWord w) k =
      (collectCyclesAux w k).map SeifertCycle.mirror
  | 0 => rfl
  | k + 1 => by
      change collectCyclesAux (mirrorWord w) k ++ consecutiveCycles k (gapBands (mirrorWord w) k) =
        (collectCyclesAux w k ++ consecutiveCycles k (gapBands w k)).map SeifertCycle.mirror
      rw [collectCyclesAux_mirror w k, map_append_s, gapBands, gapBands,
          gapBandsAux_mirror, consecutiveCycles_negSign]

/-- Mirroring a braid closure maps its canonical Seifert cycles via `SeifertCycle.mirror`. -/
theorem seifertCycles_mirror (c : Closure) :
    seifertCycles (Markov.mirror c) = (seifertCycles c).map SeifertCycle.mirror :=
  collectCyclesAux_mirror c.word (c.strands - 1)

private theorem allGapsHitAux_mirror {n : Nat} (w : Word n) :
    ∀ k : Nat, allGapsHitAux (mirrorWord w) k = allGapsHitAux w k
  | 0 => rfl
  | k + 1 => by
      change (!(gapBands (mirrorWord w) k).isEmpty && allGapsHitAux (mirrorWord w) k) =
        (!(gapBands w k).isEmpty && allGapsHitAux w k)
      rw [allGapsHitAux_mirror w k]
      have hGB : gapBands (mirrorWord w) k = (gapBands w k).map (fun p => (p.1, -p.2)) :=
        gapBandsAux_mirror k 0 w
      rw [hGB]
      cases gapBands w k <;> rfl

/-- Mirroring a braid closure preserves connectedness of its canonical Seifert surface. -/
theorem isConnectedSurface_mirror (c : Closure) :
    isConnectedSurface (Markov.mirror c) = isConnectedSurface c := by
  unfold isConnectedSurface Markov.mirror
  dsimp only
  rw [allGapsHitAux_mirror]

private theorem mirrorWord_permutation_eq {n : Nat} :
    ∀ (w : Word n), (mirrorWord w).permutation = w.permutation
  | [] => rfl
  | g :: rest => by
      change Word.permutation (g.reverse :: mirrorWord rest) = Word.permutation (g :: rest)
      unfold Word.permutation
      rw [mirrorWord_permutation_eq rest]
      rfl

/-- Mirroring a braid closure preserves its link component count. -/
theorem componentCount_mirror (c : Closure) :
    componentCount (Markov.mirror c) = componentCount c := by
  let L := canonicalLabeling c
  have hPerm : (Markov.mirror c).permutation = c.permutation := mirrorWord_permutation_eq c.word
  let L' : ComponentLabeling (Markov.mirror c) (componentCount c) :=
    { componentOfStrand := L.componentOfStrand
      preserved := fun s => by
        rw [hPerm]
        exact L.preserved s
      represented := L.represented
      separated := fun a b hab => by
        change ∃ steps : Fin c.strands,
          iterateForward (Markov.mirror c).permutation steps.val a = b
        rw [hPerm]
        exact L.separated a b hab }
  exact (labeling_count_eq L').symm

/-- Mirroring a braid closure preserves its canonical Seifert genus `seifertGenus`. -/
theorem seifertGenus_mirror (c : Closure) :
    seifertGenus (Markov.mirror c) = seifertGenus c := by
  unfold seifertGenus seifertBetti1
  rw [seifertCycles_mirror, Map.length_map, componentCount_mirror]

end

end Purelib.Topology.Knot.Surface.Seifert
