module

public import Purelib.Polynomial.Laurent.BivariateInt
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Invariants.Homfly
import Purelib.Topology.Knot.Invariants.Homfly.Markov
import Purelib.Tactic.QuotientFreeOmega

/-!
# Morton–Franks–Williams (MFW) braid index lower bound

Implements the `v`-degree bounds (`bivVMin`, `bivVMax`, `bivVSpan`) on the bivariate HOMFLY-PT
Laurent polynomial `P_L(v, z) ∈ ℤ[v^{±1}, z^{±1}]` and the Morton–Franks–Williams (1986/1987)
braid index lower bound `mfwLowerBound c = (homflyVSpan c) / 2 + 1`.

Proves Artin invariance (`mfwLowerBound_artin`) and the unknot normalization
`mfwLowerBound ⟨1, []⟩ = 1`.
-/

namespace Purelib.Topology.Knot.Invariants.MortonFranksWilliams

open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.Homfly.Markov

public section

/-! ## `v`-degree bounds and span on `BivLaurentInt` -/

/-- Minimum `v`-exponent appearing in a canonical `BivLaurentInt` term list (`0` if empty).
Because `BivLaurentInt` terms are ordered lexicographically with `v`-exponent first, the
head term carries the exact minimum `v`-exponent. -/
@[expose] def bivVMin (p : BivLaurentInt) : Int :=
  match p.terms with
  | [] => 0
  | ((ev, _), _) :: _ => ev

/-- Maximum `v`-exponent appearing in a canonical `BivLaurentInt` term list (`0` if empty).
Because `BivLaurentInt` terms are ordered lexicographically with `v`-exponent first, the
last term carries the exact maximum `v`-exponent. -/
@[expose] def bivVMax (p : BivLaurentInt) : Int :=
  match p.terms with
  | [] => 0
  | ((ev, _), _) :: rest => rest.foldl (fun _ t => t.1.1) ev

/-- Exact `v`-exponent span `maxDeg_v(p) - minDeg_v(p)` of a bivariate Laurent polynomial. -/
@[expose] def bivVSpan (p : BivLaurentInt) : Nat :=
  (bivVMax p - bivVMin p).toNat

/-- Minimum `v`-exponent `e(c)` of `homflyPoly c`. -/
@[expose] def homflyVMin (c : Closure) : Int :=
  bivVMin (homflyPoly c)

/-- Maximum `v`-exponent `E(c)` of `homflyPoly c`. -/
@[expose] def homflyVMax (c : Closure) : Int :=
  bivVMax (homflyPoly c)

/-- Exact `v`-span `E(c) - e(c)` of `homflyPoly c`. -/
@[expose] def homflyVSpan (c : Closure) : Nat :=
  bivVSpan (homflyPoly c)

/-- **Morton–Franks–Williams braid index lower bound** `⌊(E(c) - e(c)) / 2⌋ + 1`.
For every knot or link `L`, the minimum braid index `b(L)` satisfies `mfwLowerBound c ≤ b(L)`. -/
@[expose] def mfwLowerBound (c : Closure) : Nat :=
  homflyVSpan c / 2 + 1

/-- Artin invariance of `homflyVMin`. -/
theorem homflyVMin_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    homflyVMin ⟨n, w₁⟩ = homflyVMin ⟨n, w₂⟩ := by
  unfold homflyVMin
  rw [homflyPoly_artin hEq]

/-- Artin invariance of `homflyVMax`. -/
theorem homflyVMax_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    homflyVMax ⟨n, w₁⟩ = homflyVMax ⟨n, w₂⟩ := by
  unfold homflyVMax
  rw [homflyPoly_artin hEq]

/-- Artin invariance of `homflyVSpan`. -/
theorem homflyVSpan_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    homflyVSpan ⟨n, w₁⟩ = homflyVSpan ⟨n, w₂⟩ := by
  unfold homflyVSpan
  rw [homflyPoly_artin hEq]

/-- Artin invariance of the Morton–Franks–Williams braid index lower bound `mfwLowerBound`. -/
theorem mfwLowerBound_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    mfwLowerBound ⟨n, w₁⟩ = mfwLowerBound ⟨n, w₂⟩ := by
  unfold mfwLowerBound
  rw [homflyVSpan_artin hEq]

/-- The 1-strand unknot has `mfwLowerBound ⟨1, []⟩ = 1`. -/
theorem mfwLowerBound_unknot : mfwLowerBound ⟨1, []⟩ = 1 := by
  decide

/-! ## Morton–Franks–Williams braid index inequality and full Markov invariance -/

private theorem foldl_last_v_mem :
    ∀ (xs : List ((Int × Int) × Int)) (init : Int) (t0 : (Int × Int) × Int),
      t0.1.1 = init →
      ∃ t : (Int × Int) × Int, (t = t0 ∨ t ∈ xs) ∧ t.1.1 = xs.foldl (fun _ u => u.1.1) init
  | [], _, t0, h0 => ⟨t0, Or.inl rfl, h0⟩
  | hd :: tl, _, _, _ => by
      rcases foldl_last_v_mem tl hd.1.1 hd rfl with ⟨t, htMem, htEq⟩
      refine ⟨t, ?_, htEq⟩
      rcases htMem with rfl | hIn
      · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem hd hIn)

private theorem bivVSpan_le_of_hasVSupportIn {p : BivLaurentInt} {lo hi : Int}
    (hSup : HasVSupportIn p lo hi) (hLoHi : lo ≤ hi) :
    bivVSpan p ≤ (hi - lo).toNat := by
  unfold bivVSpan bivVMin bivVMax
  cases hT : p.terms with
  | nil =>
      change (0 - 0 : Int).toNat ≤ (hi - lo).toNat
      exact Nat.zero_le _
  | cons hd rest =>
      rcases hd with ⟨⟨ev0, ez0⟩, c0⟩
      dsimp only
      have hMem0 : ((ev0, ez0), c0) ∈ p.terms := by rw [hT]; exact List.mem_cons_self
      have ⟨hEq0, hNe0⟩ := coeff_eq_of_mem_terms hMem0
      have ⟨hGe0, _⟩ := hSup ev0 ez0 (by rw [hEq0]; exact hNe0)
      rcases foldl_last_v_mem rest ev0 ((ev0, ez0), c0) rfl with ⟨t, htMem, htEq⟩
      have hMemT : t ∈ p.terms := by
        rw [hT]
        rcases htMem with rfl | hIn
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hIn
      rcases t with ⟨⟨evL, ezL⟩, cL⟩
      dsimp only at htEq
      have ⟨hEqL, hNeL⟩ := coeff_eq_of_mem_terms hMemT
      have ⟨_, hLeL⟩ := hSup evL ezL (by rw [hEqL]; exact hNeL)
      rw [← htEq]
      have hDiffLe : evL - ev0 ≤ hi - lo := by omega0
      cases hD1 : evL - ev0 with
      | negSucc _ => exact Nat.zero_le _
      | ofNat n1 =>
          cases hD2 : hi - lo with
          | negSucc _ => exact False.elim (by omega0)
          | ofNat n2 =>
              change n1 ≤ n2
              exact Int.ofNat_le.mp (show Int.ofNat n1 ≤ Int.ofNat n2 by
                rw [← hD1, ← hD2]; exact hDiffLe)

/-- **Morton–Franks–Williams `v`-span bound**: for every nonempty braid closure `c`,
`homflyVSpan c ≤ 2 * (c.strands - 1)`. -/
theorem homflyVSpan_le (c : Closure) (hn : 0 < c.strands) :
    homflyVSpan c ≤ 2 * (c.strands - 1) := by
  unfold homflyVSpan
  have hSup := homflyPoly_hasVSupportIn c hn
  have hLe := bivVSpan_le_of_hasVSupportIn hSup (by omega0)
  have hToNat :
      ((c.word.writhe + ((c.strands - 1 : Nat) : Int)) -
        (c.word.writhe - ((c.strands - 1 : Nat) : Int))).toNat = 2 * (c.strands - 1) := by
    have hEq :
        (c.word.writhe + ((c.strands - 1 : Nat) : Int)) -
          (c.word.writhe - ((c.strands - 1 : Nat) : Int)) =
        ((2 * (c.strands - 1) : Nat) : Int) := by omega0
    rw [hEq]; rfl
  rw [hToNat] at hLe
  exact hLe

/-- **Morton–Franks–Williams braid index inequality**: for every nonempty braid closure `c`,
`mfwLowerBound c ≤ c.strands`. -/
theorem mfwLowerBound_le_strands (c : Closure) (hn : 0 < c.strands) :
    mfwLowerBound c ≤ c.strands := by
  unfold mfwLowerBound
  have hSpan := homflyVSpan_le c hn
  omega0

/-- Full Markov invariance of `homflyVMin`. -/
theorem homflyVMin_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    homflyVMin c₁ = homflyVMin c₂ := by
  unfold homflyVMin
  rw [homflyPoly_markov hEq]

/-- Full Markov invariance of `homflyVMax`. -/
theorem homflyVMax_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    homflyVMax c₁ = homflyVMax c₂ := by
  unfold homflyVMax
  rw [homflyPoly_markov hEq]

/-- Full Markov invariance of `homflyVSpan`. -/
theorem homflyVSpan_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    homflyVSpan c₁ = homflyVSpan c₂ := by
  unfold homflyVSpan
  rw [homflyPoly_markov hEq]

/-- Full Markov invariance of the Morton–Franks–Williams braid index lower bound. -/
theorem mfwLowerBound_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    mfwLowerBound c₁ = mfwLowerBound c₂ := by
  unfold mfwLowerBound
  rw [homflyVSpan_markov hEq]

/-- **Universal Morton–Franks–Williams braid index theorem**: if `c₁` is Markov-equivalent to any
nonempty braid closure `c₂`, then `mfwLowerBound c₁ ≤ c₂.strands`. -/
theorem mfwLowerBound_le_strands_of_markov {c₁ c₂ : Closure}
    (hEq : Markov.Equivalent c₁ c₂) (hn : 0 < c₂.strands) :
    mfwLowerBound c₁ ≤ c₂.strands := by
  rw [mfwLowerBound_markov hEq]
  exact mfwLowerBound_le_strands c₂ hn

end

end Purelib.Topology.Knot.Invariants.MortonFranksWilliams
