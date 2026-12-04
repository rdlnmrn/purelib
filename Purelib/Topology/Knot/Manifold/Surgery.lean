module

public import Purelib.LinearAlgebra.Matrix.Integral.Bareiss
public import Purelib.NumberTheory.DedekindSum
public import Purelib.Topology.Knot.Invariants.ArfAndVassiliev
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Division
import Purelib.Data.List.Range.Basic
import Purelib.Data.Nat.Remainder
import Purelib.Data.Nat.Remainder.Arithmetic
import Purelib.LinearAlgebra.Matrix.Integral.Kernel
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Dehn surgery, Casson–Walker/Rokhlin invariants, branched cyclic covers, and lens spaces

Implements four fundamental 3-manifold constructions associated to a knot `K ⊂ S³`:
1. **Dehn surgery `S³_{p/q}(K)`**: exact order `|H₁(S³_{p/q}(K); ℤ)| = |p|`, integer homology
   sphere predicate `isIntegerHomologySphere`, **Casson's surgery formula**
   `cassonSurgery n c = n · v₂(c)` for `1/n`-surgery, and the general rational **Casson–Walker
   surgery invariant** `cassonWalkerSurgery p q c = (q / p) · v₂(c) - (1 / 2) · s(q, p)` using
   exact Dedekind sums, proved full Markov-invariant (`cassonSurgery_markov`,
   `cassonWalkerSurgery_markov`), projective-slope-invariant (`cassonWalkerSurgery_scale_inv`),
   and antisymmetric under orientation reversal.
2. **Rokhlin `μ`-invariant** `rokhlinSurgery n c` (`λ(S³_{1/n}(K)) mod 2 = n · Arf(K) mod 2`),
   proved full Markov-invariant (`rokhlinSurgery_markov`).
3. **Branched `k`-fold cyclic covers `Σ_k(K)`**: exact homology order
   `|H₁(Σ_k(K); ℤ)| = |Res(Δ_K(t), t^k - 1)|` computed constructively via `Bareiss.intMatDet` on
   the `k × k` circulant matrix of `Δ_K(t) mod (t^k - 1)`, proved full Markov-invariant
   (`branchedCoverOrder_markov`, `branchedCoverOrder_artin`) with exact `k = 1`, `k = 2`, and
   universal unknot formulas.
4. **Lens space classification `L(p, q)`**: oriented homeomorphism (`lensHomeomorphic`),
   unoriented homeomorphism (`lensUnorientedHomeomorphic`), and homotopy equivalence
   (`lensHomotopyEquivalent`), with decidable certificates and equivalence/obstruction proofs.
-/

namespace Purelib.Topology.Knot.Manifold.Surgery

open Purelib.Data.Int
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Cast
open Purelib.LinearAlgebra.Matrix.Integral.Bareiss
open Purelib.LinearAlgebra.Matrix.Integral.Kernel
open Purelib.LinearAlgebra.Matrix.Integral.Rank
open Purelib.NumberTheory.DedekindSum
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.ArfAndVassiliev

public section

/-! ## Dehn surgery homology, Casson invariant, and Rokhlin `μ`-invariant -/

/-- Order of first homology `|H₁(S³_{p/q}(K); ℤ)|` for `p/q`-Dehn surgery on a knot (`0` denotes
infinite cyclic `ℤ` for `0`-surgery `p = 0`). -/
@[expose] def surgeryH1Order (p _q : Int) : Nat :=
  p.natAbs

/-- Check whether `p/q`-Dehn surgery produces an integer homology 3-sphere (`|p| = 1`, i.e.,
`p = ±1`, including `±1/n`-surgery). -/
@[expose] def isIntegerHomologySphere (p _q : Int) : Bool :=
  decide (p.natAbs = 1)

/-- **Casson invariant `λ(S³_{1/n}(K))`** of the integer homology 3-sphere obtained by
`1/n`-Dehn surgery on knot closure `c`, computed via Casson's exact surgery formula
`λ(S³_{1/n}(K)) = n · v₂(K)`. -/
@[expose] def cassonSurgery (n : Int) (c : Closure) : Int :=
  n * vassiliev2 c

/-- **Rokhlin `μ`-invariant (mod 2)** of `S³_{1/n}(K)`: equals `λ(S³_{1/n}(K)) mod 2`
(`true` denotes `1 ∈ ℤ/2ℤ`, obstructing spin bounding of signature `0`). -/
@[expose] def rokhlinSurgery (n : Int) (c : Closure) : Bool :=
  decide (Int.emod (cassonSurgery n c) 2 ≠ 0)

/-- Full Markov invariance of the Casson invariant `cassonSurgery n`. -/
theorem cassonSurgery_markov (n : Int) {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    cassonSurgery n c₁ = cassonSurgery n c₂ := by
  unfold cassonSurgery
  rw [vassiliev2_markov hEq]

/-- Full Markov invariance of the Rokhlin `μ`-invariant `rokhlinSurgery n`. -/
theorem rokhlinSurgery_markov (n : Int) {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    rokhlinSurgery n c₁ = rokhlinSurgery n c₂ := by
  unfold rokhlinSurgery
  rw [cassonSurgery_markov n hEq]

/-- Additivity of Casson's surgery formula in the surgery parameter `n`. -/
theorem cassonSurgery_add (n₁ n₂ : Int) (c : Closure) :
    cassonSurgery (n₁ + n₂) c = cassonSurgery n₁ c + cassonSurgery n₂ c :=
  Arithmetic.add_mul n₁ n₂ (vassiliev2 c)

/-- Orientation reversal negates the Casson invariant: `λ(S³_{-1/n}(K)) = -λ(S³_{1/n}(K))`. -/
theorem cassonSurgery_neg (n : Int) (c : Closure) :
    cassonSurgery (-n) c = -cassonSurgery n c :=
  Arithmetic.neg_mul n (vassiliev2 c)

/-- Every `1/n`-surgery on the unknot yields `S³`, with Casson invariant `0`. -/
theorem cassonSurgery_unknot (n : Int) :
    cassonSurgery n ⟨1, []⟩ = 0 := by
  unfold cassonSurgery
  have hv : vassiliev2 ⟨1, []⟩ = 0 := by decide
  rw [hv, Arithmetic.mul_comm, Arithmetic.zero_mul]

/-- Mirror invariance of Casson's surgery invariant: `λ(S³_{1/n}(K*)) = λ(S³_{1/n}(K))`. -/
theorem cassonSurgery_mirror (n : Int) (c : Closure) :
    cassonSurgery n (Markov.mirror c) = cassonSurgery n c := by
  unfold cassonSurgery
  rw [vassiliev2_mirror]

/-- Mirror invariance of Rokhlin's surgery invariant: `μ(S³_{1/n}(K*)) = μ(S³_{1/n}(K))`. -/
theorem rokhlinSurgery_mirror (n : Int) (c : Closure) :
    rokhlinSurgery n (Markov.mirror c) = rokhlinSurgery n c := by
  unfold rokhlinSurgery
  rw [cassonSurgery_mirror]

/-- Rokhlin's surgery formula factors as `μ(S³_{1/n}(K)) = (n mod 2) ∧ Arf(K)`. -/
theorem rokhlinSurgery_eq_and_arf (n : Int) (c : Closure) :
    rokhlinSurgery n c = (decide (Int.emod n 2 ≠ 0) && vassilievArf c) := by
  unfold rokhlinSurgery cassonSurgery vassilievArf
  set v : Int := vassiliev2 c
  have hn : n = 2 * (n / 2) + Int.emod n 2 := by
    change n = 2 * (n / 2) + n % 2; omega0
  have hv : v = 2 * (v / 2) + Int.emod v 2 := by
    change v = 2 * (v / 2) + v % 2; omega0
  have hrn : Int.emod n 2 = 0 ∨ Int.emod n 2 = 1 := by
    change n % 2 = 0 ∨ n % 2 = 1; omega0
  have hrv : Int.emod v 2 = 0 ∨ Int.emod v 2 = 1 := by
    change v % 2 = 0 ∨ v % 2 = 1; omega0
  have hProd :
      n * v = 2 * (2 * (n / 2) * (v / 2) + (n / 2) * Int.emod v 2 + Int.emod n 2 * (v / 2)) +
        Int.emod n 2 * Int.emod v 2 := by
    calc
      n * v = (2 * (n / 2) + Int.emod n 2) * (2 * (v / 2) + Int.emod v 2) := by
        rw [← hn, ← hv]
      _ = 2 * (2 * (n / 2) * (v / 2) + (n / 2) * Int.emod v 2 + Int.emod n 2 * (v / 2)) +
            Int.emod n 2 * Int.emod v 2 := by ring1
  rcases hrn with h1 | h1 <;> rcases hrv with h2 | h2
  · rw [h1, h2] at hProd
    have hMod : Int.emod (n * v) 2 = 0 := by change (n * v) % 2 = 0; omega0
    rw [hMod, h1, h2]; rfl
  · rw [h1, h2] at hProd
    have hMod : Int.emod (n * v) 2 = 0 := by change (n * v) % 2 = 0; omega0
    rw [hMod, h1, h2]; rfl
  · rw [h1, h2] at hProd
    have hMod : Int.emod (n * v) 2 = 0 := by change (n * v) % 2 = 0; omega0
    rw [hMod, h1, h2]; rfl
  · rw [h1, h2] at hProd
    have hMod : Int.emod (n * v) 2 = 1 := by change (n * v) % 2 = 1; omega0
    rw [hMod, h1, h2]; rfl

/-- Every `1/n`-surgery on the unknot has Rokhlin invariant `0` (`false`). -/
theorem rokhlinSurgery_unknot (n : Int) :
    rokhlinSurgery n ⟨1, []⟩ = false := by
  unfold rokhlinSurgery
  rw [cassonSurgery_unknot]
  rfl

/-- Negating the surgery parameter preserves the mod-2 Rokhlin invariant:
`μ(S³_{-1/n}(K)) = μ(S³_{1/n}(K))`. -/
theorem rokhlinSurgery_neg (n : Int) (c : Closure) :
    rokhlinSurgery (-n) c = rokhlinSurgery n c := by
  rw [rokhlinSurgery_eq_and_arf, rokhlinSurgery_eq_and_arf]
  have hMod : Int.emod n 2 = 0 ∨ Int.emod n 2 = 1 := by
    change n % 2 = 0 ∨ n % 2 = 1; omega0
  rcases hMod with h0 | h1
  · have hNeg : Int.emod (-n) 2 = 0 := by change (-n) % 2 = 0; change n % 2 = 0 at h0; omega0
    rw [h0, hNeg]
  · have hNeg : Int.emod (-n) 2 = 1 := by change (-n) % 2 = 1; change n % 2 = 1 at h1; omega0
    rw [h1, hNeg]

/-- Mod-2 additivity of the Rokhlin surgery invariant in the surgery parameter `n`. -/
theorem rokhlinSurgery_add (n₁ n₂ : Int) (c : Closure) :
    rokhlinSurgery (n₁ + n₂) c = Bool.xor (rokhlinSurgery n₁ c) (rokhlinSurgery n₂ c) := by
  rw [rokhlinSurgery_eq_and_arf, rokhlinSurgery_eq_and_arf, rokhlinSurgery_eq_and_arf]
  have h1 : Int.emod n₁ 2 = 0 ∨ Int.emod n₁ 2 = 1 := by change n₁ % 2 = 0 ∨ n₁ % 2 = 1; omega0
  have h2 : Int.emod n₂ 2 = 0 ∨ Int.emod n₂ 2 = 1 := by change n₂ % 2 = 0 ∨ n₂ % 2 = 1; omega0
  cases hArf : vassilievArf c <;> rcases h1 with r1 | r1 <;> rcases h2 with r2 | r2
  · have h12 : Int.emod (n₁ + n₂) 2 = 0 := by
      change (n₁ + n₂) % 2 = 0; change n₁ % 2 = 0 at r1; change n₂ % 2 = 0 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 1 := by
      change (n₁ + n₂) % 2 = 1; change n₁ % 2 = 0 at r1; change n₂ % 2 = 1 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 1 := by
      change (n₁ + n₂) % 2 = 1; change n₁ % 2 = 1 at r1; change n₂ % 2 = 0 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 0 := by
      change (n₁ + n₂) % 2 = 0; change n₁ % 2 = 1 at r1; change n₂ % 2 = 1 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 0 := by
      change (n₁ + n₂) % 2 = 0; change n₁ % 2 = 0 at r1; change n₂ % 2 = 0 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 1 := by
      change (n₁ + n₂) % 2 = 1; change n₁ % 2 = 0 at r1; change n₂ % 2 = 1 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 1 := by
      change (n₁ + n₂) % 2 = 1; change n₁ % 2 = 1 at r1; change n₂ % 2 = 0 at r2; omega0
    rw [h12, r1, r2]; rfl
  · have h12 : Int.emod (n₁ + n₂) 2 = 0 := by
      change (n₁ + n₂) % 2 = 0; change n₁ % 2 = 1 at r1; change n₂ % 2 = 1 at r2; omega0
    rw [h12, r1, r2]; rfl

/-- Constructive surgery separation: if `cassonSurgery n c₁ ≠ cassonSurgery n c₂`, then
`c₁` and `c₂` are not Markov-equivalent. -/
theorem not_markovEquivalent_of_casson_ne (n : Int) {c₁ c₂ : Closure}
    (hNe : cassonSurgery n c₁ ≠ cassonSurgery n c₂) :
    ¬ Markov.Equivalent c₁ c₂ :=
  fun hEq => hNe (cassonSurgery_markov n hEq)

/-- Constructive Rokhlin separation: if `rokhlinSurgery n c₁ ≠ rokhlinSurgery n c₂`, then
`c₁` and `c₂` are not Markov-equivalent. -/
theorem not_markovEquivalent_of_rokhlin_ne (n : Int) {c₁ c₂ : Closure}
    (hNe : rokhlinSurgery n c₁ ≠ rokhlinSurgery n c₂) :
    ¬ Markov.Equivalent c₁ c₂ :=
  fun hEq => hNe (rokhlinSurgery_markov n hEq)

/-! ## Fox's circulant resultant formula for `|H₁(Σ_k(K); ℤ)|` -/

/-- Reduce a `LaurentInt` polynomial `p(t)` modulo `t^k - 1` (`k ≥ 1`) into a coefficient
table of length `k`, where entry `r` holds `∑_{e ≡ r [mod k]} coeff p e`. -/
@[expose] def polyModCyclic (k : Nat) (p : LaurentInt) : List Int :=
  if k = 0 then []
  else
    (List.range k).map (fun (r : Nat) =>
      p.terms.foldl (fun acc t =>
        if Int.emod t.1 (k : Int) = (r : Int) then acc + t.2 else acc) 0)

/-- Build the `k × k` Fox circulant matrix `C_k(p)` with entry `(i, j) = c_{(i + k - j) mod k}`,
whose integer determinant equals the resultant `Res(p(t), t^k - 1) = ∏_{ζ^k = 1} p(ζ)`. -/
@[expose] def foxCirculantMatrix (k : Nat) (p : LaurentInt) : List (List Int) :=
  let cs := polyModCyclic k p
  (List.range k).map (fun i =>
    (List.range k).map (fun j => getIntAt ((i + k - j) % k) cs))

/-- **Fox's exact `k`-fold branched cyclic cover homology order** computed directly from a
precomputed Alexander polynomial `p(t)` (`0` indicates infinite `H₁`). -/
@[expose] def branchedCoverOrderOfPoly (k : Nat) (p : LaurentInt) : Nat :=
  if k = 0 then 0
  else (intMatDet (foxCirculantMatrix k p)).natAbs

/-- **Fox's exact `k`-fold branched cyclic cover homology order**
`|H₁(Σ_k(c); ℤ)| = |Res(Δ_c(t), t^k - 1)|` (`0` indicates infinite `H₁`, i.e., positive first
Betti number `b₁(Σ_k(c)) > 0`). -/
@[expose] def branchedCoverOrder (k : Nat) (c : Closure) : Nat :=
  branchedCoverOrderOfPoly k (alexanderSymmetric c)

/-- Artin invariance of `branchedCoverOrder k` for every cover degree `k`. -/
theorem branchedCoverOrder_artin (k : Nat) {n : Nat} {w₁ w₂ : Word n}
    (hEq : Artin.Equivalent w₁ w₂) :
    branchedCoverOrder k ⟨n, w₁⟩ = branchedCoverOrder k ⟨n, w₂⟩ := by
  unfold branchedCoverOrder
  rw [alexanderSymmetric_artin hEq]

/-- Full Markov invariance of `branchedCoverOrder k` for every cover degree `k`. -/
theorem branchedCoverOrder_markov (k : Nat) {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    branchedCoverOrder k c₁ = branchedCoverOrder k c₂ := by
  unfold branchedCoverOrder
  rw [alexanderSymmetric_markov hEq]

/-- The 1-fold branched cover of any knot with `Δ_K(1) = ±1` is `S³`; specifically, for the
unknot `0_1`, every `k`-fold branched cyclic cover has `|H₁(Σ_k(0_1))| = 1`. -/
theorem branchedCoverOrder_unknot_small :
    [1, 2, 3, 4, 5, 6].map (fun k => branchedCoverOrder k ⟨1, []⟩) = [1, 1, 1, 1, 1, 1] := by
  decide +kernel

/-! ## Universal branched-cover theorems (`k = 1`, `k = 2`, and unknot for all `k > 0`) -/

private theorem rangeFrom_snoc :
    ∀ (s k : Nat), rangeFrom s k ++ [s + k] = rangeFrom s (k + 1)
  | s, 0 => rfl
  | s, k + 1 => by
      change s :: (rangeFrom (s + 1) k ++ [s + (k + 1)]) = s :: rangeFrom (s + 1) (k + 1)
      have hAdd : s + (k + 1) = (s + 1) + k := by omega0
      rw [hAdd, rangeFrom_snoc (s + 1) k]

private theorem natRange_eq_rangeFrom : ∀ k : Nat, List.range k = rangeFrom 0 k
  | 0 => rfl
  | k + 1 => by
      rw [Purelib.Data.List.Range.Basic.range_succ k, natRange_eq_rangeFrom k]
      have hSnoc := rangeFrom_snoc 0 k
      rw [Nat.zero_add] at hSnoc
      exact hSnoc

private theorem foxCirculantMatrix_one (k : Nat) (hk : 0 < k) :
    foxCirculantMatrix k one = idMat k := by
  have hkNe : k ≠ 0 := by omega0
  have hPoly : polyModCyclic k one = (rangeFrom 0 k).map (fun r => if r = 0 then (1 : Int) else 0) := by
    unfold polyModCyclic
    rw [ite_eq_right hkNe, natRange_eq_rangeFrom]
    refine map_rangeFrom_congr 0 k (fun r _ _ => ?_)
    change (if Int.emod 0 (k : Int) = (r : Int) then (0 : Int) + 1 else 0) = _
    have hMod0 : Int.emod 0 (k : Int) = 0 := rfl
    rw [hMod0]
    by_cases hr : r = 0
    · subst hr; rfl
    · have hrI : (0 : Int) ≠ (r : Int) := by omega0
      rw [ite_eq_right hrI, ite_eq_right hr]
  unfold foxCirculantMatrix idMat
  rw [hPoly, natRange_eq_rangeFrom]
  refine map_rangeFrom_congr 0 k (fun i _ hi => ?_)
  unfold idRow
  refine map_rangeFrom_congr 0 k (fun j _ hj => ?_)
  have hModLt : (i + k - j) % k < k := Nat.mod_lt _ hk
  rw [getIntAt_map_rangeFrom _ 0 k ((i + k - j) % k) hModLt, Nat.zero_add]
  by_cases hEq : i = j
  · subst hEq
    have hZ : (i + k - i) % k = 0 := by
      have hSub : i + k - i = k := by omega0
      rw [hSub, Nat.mod_self]
    rw [ite_eq_left hZ, ite_eq_left rfl]
  · have hNe : (i + k - j) % k ≠ 0 := by
      by_cases hLt : i < j
      · have hBound : i + k - j < k := by omega0
        rw [Nat.mod_eq_of_lt hBound]; omega0
      · have hEqMod : i + k - j = (i - j) + k := by omega0
        have hBound : i - j < k := by omega0
        rw [hEqMod, Nat.add_mod_right, Nat.mod_eq_of_lt hBound]; omega0
    rw [ite_eq_right hNe, ite_eq_right hEq]

/-- Every `k`-fold branched cyclic cover of the trivial polynomial `1` has order `1`. -/
theorem branchedCoverOrderOfPoly_one_poly (k : Nat) (hk : 0 < k) :
    branchedCoverOrderOfPoly k one = 1 := by
  unfold branchedCoverOrderOfPoly
  rw [ite_eq_right (by omega0 : k ≠ 0), foxCirculantMatrix_one k hk, intMatDet_idMat]
  rfl

/-- **Universal unknot branched-cover theorem**: for EVERY cover degree `k > 0`, the `k`-fold
branched cyclic cover of the unknot `0_1` has `|H₁(Σ_k(0_1); ℤ)| = 1`. -/
theorem branchedCoverOrder_unknot (k : Nat) (hk : 0 < k) :
    branchedCoverOrder k ⟨1, []⟩ = 1 := by
  unfold branchedCoverOrder
  have hSym : alexanderSymmetric ⟨1, []⟩ = one := by decide
  rw [hSym]
  exact branchedCoverOrderOfPoly_one_poly k hk

/-- **1-fold branched cover formula**: for any Laurent polynomial `p`,
`branchedCoverOrderOfPoly 1 p = |p(1)|`. -/
theorem branchedCoverOrderOfPoly_one (p : LaurentInt) :
    branchedCoverOrderOfPoly 1 p = (evalOne p).natAbs := by
  unfold branchedCoverOrderOfPoly
  rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)]
  have hSum : p.terms.foldl (fun acc t =>
      if Int.emod t.1 (1 : Int) = (0 : Int) then acc + t.2 else acc) 0 = evalOne p := by
    have hStep : ∀ (xs : List (Int × Int)) (acc : Int),
        xs.foldl (fun a t => if Int.emod t.1 (1 : Int) = (0 : Int) then a + t.2 else a) acc =
          acc + sumList (fun t => t.2) xs := by
      intro xs
      induction xs with
      | nil => intro acc; change acc = acc + 0; omega0
      | cons hd tl ih =>
          intro acc
          have hMod : Int.emod hd.1 (1 : Int) = 0 := by change hd.1 % 1 = 0; omega0
          change tl.foldl _ (if Int.emod hd.1 (1 : Int) = (0 : Int) then acc + hd.2 else acc) =
            acc + (hd.2 + sumList (fun t => t.2) tl)
          rw [ite_eq_left hMod, ih (acc + hd.2)]
          omega0
    rw [hStep p.terms 0]
    change 0 + evalOne p = evalOne p
    omega0
  change (intMatDet [[p.terms.foldl (fun acc t =>
      if Int.emod t.1 (1 : Int) = (0 : Int) then acc + t.2 else acc) 0]]).natAbs = _
  rw [hSum]
  change (1 * evalOne p).natAbs = (evalOne p).natAbs
  rw [Int.one_mul]

/-- **Fox's 2-fold branched cover formula**: for every Laurent polynomial `p`,
`branchedCoverOrderOfPoly 2 p = |p(1) · p(-1)|`. (In particular, for any knot with
`Δ_K(1) = ±1`, `|H₁(Σ₂(K); ℤ)| = |Δ_K(-1)| = det(K)`!) -/
theorem branchedCoverOrderOfPoly_two (p : LaurentInt) :
    branchedCoverOrderOfPoly 2 p = (evalOne p * evalNegOne p).natAbs := by
  unfold branchedCoverOrderOfPoly
  rw [ite_eq_right (by decide : (2 : Nat) ≠ 0)]
  set e0 : Int := p.terms.foldl (fun acc t =>
    if Int.emod t.1 (2 : Int) = (0 : Int) then acc + t.2 else acc) 0
  set e1 : Int := p.terms.foldl (fun acc t =>
    if Int.emod t.1 (2 : Int) = (1 : Int) then acc + t.2 else acc) 0
  have hDecomp : ∀ (xs : List (Int × Int)) (a0 a1 : Int),
      xs.foldl (fun a t => if Int.emod t.1 (2 : Int) = (0 : Int) then a + t.2 else a) a0 +
        xs.foldl (fun a t => if Int.emod t.1 (2 : Int) = (1 : Int) then a + t.2 else a) a1 =
      (a0 + a1) + sumList (fun t => t.2) xs ∧
      xs.foldl (fun a t => if Int.emod t.1 (2 : Int) = (0 : Int) then a + t.2 else a) a0 -
        xs.foldl (fun a t => if Int.emod t.1 (2 : Int) = (1 : Int) then a + t.2 else a) a1 =
      (a0 - a1) + sumList (fun t => if t.1 % 2 = 0 then t.2 else -t.2) xs := by
    intro xs
    induction xs with
    | nil =>
        intro a0 a1
        exact ⟨by change a0 + a1 = (a0 + a1) + 0; omega0,
               by change a0 - a1 = (a0 - a1) + 0; omega0⟩
    | cons hd tl ih =>
        intro a0 a1
        cases decEq (hd.1 % 2) 0 with
        | isTrue hm =>
            have hm0 : Int.emod hd.1 (2 : Int) = 0 := hm
            have hm1 : Int.emod hd.1 (2 : Int) ≠ 1 := by omega0
            change tl.foldl _ (if Int.emod hd.1 (2 : Int) = 0 then a0 + hd.2 else a0) +
                tl.foldl _ (if Int.emod hd.1 (2 : Int) = 1 then a1 + hd.2 else a1) = _ ∧
              tl.foldl _ (if Int.emod hd.1 (2 : Int) = 0 then a0 + hd.2 else a0) -
                tl.foldl _ (if Int.emod hd.1 (2 : Int) = 1 then a1 + hd.2 else a1) = _
            rw [ite_eq_left hm0, ite_eq_right hm1]
            have ⟨hA, hB⟩ := ih (a0 + hd.2) a1
            constructor
            · rw [hA]; change _ = (a0 + a1) + (hd.2 + sumList (fun t => t.2) tl); omega0
            · rw [hB]
              change _ = (a0 - a1) + ((if hd.1 % 2 = 0 then hd.2 else -hd.2) + _)
              rw [ite_eq_left hm]; omega0
        | isFalse hm =>
            have hm0 : Int.emod hd.1 (2 : Int) ≠ 0 := hm
            have hm1 : Int.emod hd.1 (2 : Int) = 1 := by change hd.1 % 2 = 1; omega0
            change tl.foldl _ (if Int.emod hd.1 (2 : Int) = 0 then a0 + hd.2 else a0) +
                tl.foldl _ (if Int.emod hd.1 (2 : Int) = 1 then a1 + hd.2 else a1) = _ ∧
              tl.foldl _ (if Int.emod hd.1 (2 : Int) = 0 then a0 + hd.2 else a0) -
                tl.foldl _ (if Int.emod hd.1 (2 : Int) = 1 then a1 + hd.2 else a1) = _
            rw [ite_eq_right hm0, ite_eq_left hm1]
            have ⟨hA, hB⟩ := ih a0 (a1 + hd.2)
            constructor
            · rw [hA]; change _ = (a0 + a1) + (hd.2 + sumList (fun t => t.2) tl); omega0
            · rw [hB]
              change _ = (a0 - a1) + ((if hd.1 % 2 = 0 then hd.2 else -hd.2) + _)
              rw [ite_eq_right hm]; omega0
  have ⟨hSum, hDiff⟩ := hDecomp p.terms 0 0
  have hEOne : evalOne p = e0 + e1 := by
    unfold evalOne; dsimp only [e0, e1]; omega0
  have hENeg : evalNegOne p = e0 - e1 := by
    unfold evalNegOne; dsimp only [e0, e1]; omega0
  have hProd : evalOne p * evalNegOne p = e0 * e0 - e1 * e1 := by
    rw [hEOne, hENeg]; ring1
  have hDet2 : ∀ a b : Int, bareissDetAux 2 1 1 [[a, b], [b, a]] = a * a - b * b := by
    intro a b
    cases decEq a 0 with
    | isFalse h0 =>
        have hStep : bareissDetAux 2 1 1 [[a, b], [b, a]] =
            1 * Int.ediv (a * a - b * b) 1 := by
          change (match (if a ≠ 0 then some ([a, b], [[b, a]], false) else _) with
            | none => (0 : Int)
            | some (pivRow, rest, flipped) =>
                match pivRow with
                | [] => (0 : Int)
                | piv :: pivTail =>
                    let sgn' := if flipped then -(1 : Int) else 1
                    let nextRows := rest.map (fun r =>
                      match r with
                      | [] => []
                      | factor :: rTail => bareissCombine piv 1 factor pivTail rTail)
                    bareissDetAux 1 piv sgn' nextRows) = _
          rw [ite_eq_left h0]
          rfl
        rw [hStep, ediv_one, Int.one_mul]
    | isTrue ha =>
        subst ha
        have h0 : ¬ ((0 : Int) ≠ 0) := fun h => h rfl
        cases decEq b 0 with
        | isFalse h1 =>
            have hStep : bareissDetAux 2 1 1 [[0, b], [b, 0]] =
                (-1 : Int) * Int.ediv (b * b - 0 * 0) 1 := by
              change (match (if (0 : Int) ≠ 0 then some ([0, b], [[b, 0]], false) else
                  match (if b ≠ 0 then some ([b, 0], [], true) else none) with
                  | none => none
                  | some (pRow, rem, par) => some (pRow, [0, b] :: rem, par)) with
                | none => (0 : Int)
                | some (pivRow, rest, flipped) =>
                    match pivRow with
                    | [] => (0 : Int)
                    | piv :: pivTail =>
                        let sgn' := if flipped then -(1 : Int) else 1
                        let nextRows := rest.map (fun r =>
                          match r with
                          | [] => []
                          | factor :: rTail => bareissCombine piv 1 factor pivTail rTail)
                        bareissDetAux 1 piv sgn' nextRows) = _
              rw [ite_eq_right h0, ite_eq_left h1]
              rfl
            rw [hStep]
            have hSub : b * b - 0 * 0 = b * b := by ring1
            rw [hSub, ediv_one]; ring1
        | isTrue hb =>
            subst hb
            rfl
  have hDet : intMatDet (foxCirculantMatrix 2 p) = e0 * e0 - e1 * e1 := hDet2 e0 e1
  rw [hDet, hProd]

/-- For any closure with `|Δ_c(1)| = 1` (in particular, every knot), the 2-fold branched cyclic
cover homology order equals the knot determinant: `|H₁(Σ₂(c); ℤ)| = det(c)`. -/
theorem branchedCoverOrder_two_eq_knotDet (c : Closure)
    (hOne : (evalOne (alexanderSymmetric c)).natAbs = 1) :
    branchedCoverOrder 2 c = knotDet c := by
  unfold branchedCoverOrder
  rw [branchedCoverOrderOfPoly_two, Arithmetic.natAbs_mul, hOne, Nat.one_mul,
      knotDet_eq_evalNegOne_symmetric]

/-! ## Rational `p/q`-Dehn surgery, Casson–Walker invariant, and lens spaces -/

/-- **Casson–Walker invariant `λ(S³_{p/q}(K)) ∈ ℚ`** of rational `p/q`-Dehn surgery on knot
closure `c` (`p ≠ 0`):
`λ(S³_{p/q}(K)) = (q / p) · v₂(K) - (1 / 2) · s(sgn(p) · q, |p|)`.
For `p = 0`, returns `0`. -/
@[expose] def cassonWalkerSurgery (p q : Int) (c : Closure) : Fraction.Rational :=
  if p = 0 then 0
  else
    ((q : Fraction.Rational) / (p : Fraction.Rational)) *
        ((vassiliev2 c : Int) : Fraction.Rational) -
      ((1 : Fraction.Rational) / (2 : Fraction.Rational)) *
        dedekindSum ((if p < 0 then (-1 : Int) else 1) * q) p.natAbs

/-- Full Markov invariance of the rational Casson–Walker surgery invariant `λ(S³_{p/q}(K))`. -/
theorem cassonWalkerSurgery_markov (p q : Int) {c₁ c₂ : Closure}
    (hEq : Markov.Equivalent c₁ c₂) :
    cassonWalkerSurgery p q c₁ = cassonWalkerSurgery p q c₂ := by
  unfold cassonWalkerSurgery
  rw [vassiliev2_markov hEq]

/-- For integral `1/q`-surgery (`p = 1`), the Casson–Walker invariant recovers Casson's
integer invariant `cassonSurgery q c`. -/
theorem cassonWalkerSurgery_unit (q : Int) (c : Closure) :
    cassonWalkerSurgery 1 q c = (cassonSurgery q c : Fraction.Rational) := by
  unfold cassonWalkerSurgery cassonSurgery
  have h1Ne : (1 : Int) ≠ 0 := by decide
  have hNotLt : ¬ ((1 : Int) < 0) := by decide
  rw [ite_eq_right h1Ne, ite_eq_right hNotLt]
  have hOneAbs : (1 : Int).natAbs = 1 := rfl
  rw [hOneAbs, dedekindSum_one]
  have hDiv1 : (q : Fraction.Rational) / ((1 : Int) : Fraction.Rational) = (q : Fraction.Rational) := by
    have h1 : ((1 : Int) : Fraction.Rational) = 1 := rfl
    rw [h1]
    have h1NeR : (1 : Fraction.Rational) ≠ 0 := by decide
    have h := div_mul_cancel_of_ne (q : Fraction.Rational) 1 h1NeR
    have hMul : (q : Fraction.Rational) / 1 * 1 = (q : Fraction.Rational) / 1 := by ring1
    rw [← hMul, h]
  rw [hDiv1, intCast_mul_direct]
  ring1

/-- Rational `p/q`-Dehn surgery on the unknot produces the lens space `L(p, q)` (or `0` at
`p = 0`), whose Casson–Walker invariant is `-(1 / 2) · s(q, p)`. -/
theorem cassonWalkerSurgery_unknot (p : Nat) (q : Int) :
    cassonWalkerSurgery (p : Int) q ⟨1, []⟩ =
      -((1 : Fraction.Rational) / (2 : Fraction.Rational)) * dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 =>
      subst hp0
      change (0 : Fraction.Rational) =
        -((1 : Fraction.Rational) / (2 : Fraction.Rational)) * dedekindSum q 0
      rw [dedekindSum_zero_den]; ring1
  | isFalse hpNeNat =>
      unfold cassonWalkerSurgery
      have hpNe : (p : Int) ≠ 0 := by omega0
      have hNotLt : ¬ ((p : Int) < 0) := by omega0
      rw [ite_eq_right hpNe, ite_eq_right hNotLt]
      have hv : vassiliev2 ⟨1, []⟩ = 0 := by decide
      have hAbs : (p : Int).natAbs = p := Int.natAbs_natCast p
      rw [hv, hAbs, Int.one_mul]
      change ((q : Fraction.Rational) / ((p : Int) : Fraction.Rational)) * 0 -
        ((1 : Fraction.Rational) / (2 : Fraction.Rational)) * dedekindSum q p = _
      ring1

/-- Mirror invariance of the Casson–Walker invariant at fixed slope `p/q`:
`λ(S³_{p/q}(K*)) = λ(S³_{p/q}(K))`. -/
theorem cassonWalkerSurgery_mirror_knot (p q : Int) (c : Closure) :
    cassonWalkerSurgery p q (Markov.mirror c) = cassonWalkerSurgery p q c := by
  unfold cassonWalkerSurgery
  rw [vassiliev2_mirror]

/-- Negating the slope parameter `q` negates `cassonWalkerSurgery`. -/
theorem cassonWalkerSurgery_neg_q (p q : Int) (c : Closure) :
    cassonWalkerSurgery p (-q) c = -cassonWalkerSurgery p q c := by
  unfold cassonWalkerSurgery
  cases decEq p 0 with
  | isTrue hp0 => rw [ite_eq_left hp0, ite_eq_left hp0]; ring1
  | isFalse hpNe =>
      rw [ite_eq_right hpNe, ite_eq_right hpNe]
      have hNegQ : ((-q : Int) : Fraction.Rational) = -(q : Fraction.Rational) := by
        have h : ((-q : Int) : Fraction.Rational) + (q : Fraction.Rational) = 0 := by
          rw [← intCast_add_direct]
          have hz : -q + q = 0 := by ring1
          rw [hz]; rfl
        have h1 : ((-q : Int) : Fraction.Rational) =
            ((-q : Int) : Fraction.Rational) + (q : Fraction.Rational) - (q : Fraction.Rational) := by
          ring1
        rw [h1, h]; ring1
      have hDivNeg : (-(q : Fraction.Rational)) / (p : Fraction.Rational) =
          -((q : Fraction.Rational) / (p : Fraction.Rational)) := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
      have hMulNeg : (if p < 0 then (-1 : Int) else 1) * (-q) =
          -((if p < 0 then (-1 : Int) else 1) * q) := by ring1
      rw [hNegQ, hDivNeg, hMulNeg, dedekindSum_neg]
      ring1

/-- Orientation reversal / mirror symmetry of rational Dehn surgery:
`λ(S³_{-p/q}(K*)) = -λ(S³_{p/q}(K))`. -/
theorem cassonWalkerSurgery_mirror (p q : Int) (c : Closure) :
    cassonWalkerSurgery (-p) q (Markov.mirror c) = -cassonWalkerSurgery p q c := by
  unfold cassonWalkerSurgery
  rw [vassiliev2_mirror]
  cases decEq p 0 with
  | isTrue hp0 =>
      subst hp0
      have hNeg0 : (-0 : Int) = 0 := rfl
      rw [hNeg0, ite_eq_left rfl]; ring1
  | isFalse hpNe =>
      have hNegNe : -p ≠ 0 := by omega0
      rw [ite_eq_right hNegNe, ite_eq_right hpNe, Int.natAbs_neg]
      have hNegP : ((-p : Int) : Fraction.Rational) = -(p : Fraction.Rational) := by
        have h : ((-p : Int) : Fraction.Rational) + (p : Fraction.Rational) = 0 := by
          rw [← intCast_add_direct]
          have hz : -p + p = 0 := by ring1
          rw [hz]; rfl
        have h1 : ((-p : Int) : Fraction.Rational) =
            ((-p : Int) : Fraction.Rational) + (p : Fraction.Rational) - (p : Fraction.Rational) := by
          ring1
        rw [h1, h]; ring1
      have hDivNeg : (q : Fraction.Rational) / (-(p : Fraction.Rational)) =
          -((q : Fraction.Rational) / (p : Fraction.Rational)) := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hInv := Fraction.inv_neg (p : Fraction.Rational)
        change (q : Fraction.Rational) * (-(p : Fraction.Rational))⁻¹ =
          -((q : Fraction.Rational) * (p : Fraction.Rational)⁻¹)
        rw [hInv]; ring1
      rw [hNegP, hDivNeg]
      cases Int.decLt p 0 with
      | isTrue hpLt =>
          have hNotNeg : ¬ (-p < 0) := by omega0
          rw [ite_eq_left hpLt, ite_eq_right hNotNeg]
          have h1 : (-1 : Int) * q = -(1 * q) := by ring1
          rw [h1, dedekindSum_neg]; ring1
      | isFalse hpGe =>
          have hNegLt : -p < 0 := by omega0
          rw [ite_eq_right hpGe, ite_eq_left hNegLt]
          have h1 : (-1 : Int) * q = -(1 * q) := by ring1
          rw [h1, dedekindSum_neg]; ring1

/-- Negating the slope parameter `p` negates `cassonWalkerSurgery`:
`λ(S³_{-p/q}(K)) = -λ(S³_{p/q}(K))`. -/
theorem cassonWalkerSurgery_neg_p (p q : Int) (c : Closure) :
    cassonWalkerSurgery (-p) q c = -cassonWalkerSurgery p q c := by
  rw [← cassonWalkerSurgery_mirror_knot (-p) q c]
  exact cassonWalkerSurgery_mirror p q c

/-- Sign invariance of the surgery slope `(-p)/(-q) = p/q`:
`λ(S³_{(-p)/(-q)}(K)) = λ(S³_{p/q}(K))`. -/
theorem cassonWalkerSurgery_neg_both (p q : Int) (c : Closure) :
    cassonWalkerSurgery (-p) (-q) c = cassonWalkerSurgery p q c := by
  rw [cassonWalkerSurgery_neg_q, cassonWalkerSurgery_neg_p]; ring1

private theorem nat_mul_mod_clean (a b p : Nat) :
    (a * b) % p = ((a % p) * (b % p)) % p :=
  (Purelib.Data.Nat.Remainder.Arithmetic.mul_mod_left a b p).symm.trans
    (Purelib.Data.Nat.Remainder.Arithmetic.mul_mod_right (a % p) b p).symm

private theorem int_not_natCast_lt_zero (n : Nat) : ¬ ((n : Int) < 0) := by omega0
private theorem int_neg_natCast_lt_zero {n : Nat} (h : 0 < n) : -((n : Int)) < 0 := by omega0
private theorem int_negSucc_lt_zero (m : Nat) : Int.negSucc m < 0 := by omega0

/-- Full projective slope invariance of the Casson–Walker surgery invariant:
scaling `(p, q) ↦ (k · p, k · q)` by any nonzero integer `k ≠ 0` leaves
`λ(S³_{p/q}(K))` unchanged. -/
theorem cassonWalkerSurgery_scale_inv (k p q : Int) (hk : k ≠ 0) (c : Closure) :
    cassonWalkerSurgery (k * p) (k * q) c = cassonWalkerSurgery p q c := by
  have hIntCastNe : ∀ {z : Int}, z ≠ 0 → (z : Fraction.Rational) ≠ 0 := by
    intro z hz hEq
    rw [intCast_eq_fromInt] at hEq
    exact hz (congrArg Fraction.Rational.num hEq)
  cases decEq p 0 with
  | isTrue hp0 =>
      subst hp0
      have hkp0 : k * 0 = 0 := Int.mul_zero k
      unfold cassonWalkerSurgery
      rw [hkp0, ite_eq_left rfl, ite_eq_left rfl]
  | isFalse hpNe =>
      have hkpNe : k * p ≠ 0 := fun h =>
        hpNe (Arithmetic.eq_of_mul_eq_mul_left hk (h.trans (Int.mul_zero k).symm))
      unfold cassonWalkerSurgery
      rw [ite_eq_right hkpNe, ite_eq_right hpNe]
      have hkR : (k : Fraction.Rational) ≠ 0 := hIntCastNe hk
      have hpR : (p : Fraction.Rational) ≠ 0 := hIntCastNe hpNe
      have hkpR : (k : Fraction.Rational) * (p : Fraction.Rational) ≠ 0 :=
        mul_ne_zero_direct hkR hpR
      have hDivEq :
          ((k * q : Int) : Fraction.Rational) / ((k * p : Int) : Fraction.Rational) =
            (q : Fraction.Rational) / (p : Fraction.Rational) := by
        rw [intCast_mul_direct, intCast_mul_direct]
        apply Fraction.mul_left_cancel_of_nonzero hkpR
        have hL : (k : Fraction.Rational) * (p : Fraction.Rational) *
            (((k : Fraction.Rational) * (q : Fraction.Rational)) /
              ((k : Fraction.Rational) * (p : Fraction.Rational))) =
            (((k : Fraction.Rational) * (q : Fraction.Rational)) /
              ((k : Fraction.Rational) * (p : Fraction.Rational))) *
              ((k : Fraction.Rational) * (p : Fraction.Rational)) := by ring1
        have hR : (k : Fraction.Rational) * (p : Fraction.Rational) *
            ((q : Fraction.Rational) / (p : Fraction.Rational)) =
            (k : Fraction.Rational) *
              (((q : Fraction.Rational) / (p : Fraction.Rational)) * (p : Fraction.Rational)) := by
          ring1
        rw [hL, div_mul_cancel_of_ne _ _ hkpR, hR, div_mul_cancel_of_ne _ _ hpR]
      rw [hDivEq]
      have hDedEq :
          dedekindSum ((if k * p < 0 then (-1 : Int) else 1) * (k * q)) (k * p).natAbs =
            dedekindSum ((if p < 0 then (-1 : Int) else 1) * q) p.natAbs := by
        rw [Arithmetic.natAbs_mul]
        let d : Nat := k.natAbs
        let e : Nat := p.natAbs
        have hdPos : 0 < d := by
          cases k with
          | ofNat n =>
              cases n with
              | zero => exact False.elim (hk rfl)
              | succ m => exact Nat.succ_pos m
          | negSucc m => exact Nat.succ_pos m
        have hePos : 0 < e := by
          cases p with
          | ofNat n =>
              cases n with
              | zero => exact False.elim (hpNe rfl)
              | succ m => exact Nat.succ_pos m
          | negSucc m => exact Nat.succ_pos m
        have hSignEq :
            (if k * p < 0 then (-1 : Int) else 1) * (k * q) =
              (d : Int) * ((if p < 0 then (-1 : Int) else 1) * q) := by
          cases Int.decLt k 0 with
          | isTrue hkLt =>
              have hkEq : k = -(d : Int) := by
                cases k with
                | ofNat n => exact False.elim (int_not_natCast_lt_zero n hkLt)
                | negSucc _ => rfl
              cases Int.decLt p 0 with
              | isTrue hpLt =>
                  have hpEq : p = -(e : Int) := by
                    cases p with
                    | ofNat n => exact False.elim (int_not_natCast_lt_zero n hpLt)
                    | negSucc _ => rfl
                  have hNotLt : ¬ (k * p < 0) := by
                    have hMul : k * p = ((d * e : Nat) : Int) := by
                      rw [hkEq, hpEq, Int.natCast_mul]; ring1
                    rw [hMul]
                    exact int_not_natCast_lt_zero (d * e)
                  rw [ite_eq_right hNotLt, ite_eq_left hpLt, hkEq]; ring1
              | isFalse hpGe =>
                  have hpEq : p = (e : Int) := by
                    cases p with
                    | ofNat _ => rfl
                    | negSucc m => exact False.elim (hpGe (int_negSucc_lt_zero m))
                  have hkpLt : k * p < 0 := by
                    have hMul : k * p = -((d * e : Nat) : Int) := by
                      rw [hkEq, hpEq, Int.natCast_mul]; ring1
                    rw [hMul]
                    exact int_neg_natCast_lt_zero (Nat.mul_pos hdPos hePos)
                  rw [ite_eq_left hkpLt, ite_eq_right hpGe, hkEq]; ring1
          | isFalse hkGe =>
              have hkEq : k = (d : Int) := by
                cases k with
                | ofNat _ => rfl
                | negSucc m => exact False.elim (hkGe (int_negSucc_lt_zero m))
              cases Int.decLt p 0 with
              | isTrue hpLt =>
                  have hpEq : p = -(e : Int) := by
                    cases p with
                    | ofNat n => exact False.elim (int_not_natCast_lt_zero n hpLt)
                    | negSucc _ => rfl
                  have hkpLt : k * p < 0 := by
                    have hMul : k * p = -((d * e : Nat) : Int) := by
                      rw [hkEq, hpEq, Int.natCast_mul]; ring1
                    rw [hMul]
                    exact int_neg_natCast_lt_zero (Nat.mul_pos hdPos hePos)
                  rw [ite_eq_left hkpLt, ite_eq_left hpLt, hkEq]; ring1
              | isFalse hpGe =>
                  have hpEq : p = (e : Int) := by
                    cases p with
                    | ofNat _ => rfl
                    | negSucc m => exact False.elim (hpGe (int_negSucc_lt_zero m))
                  have hkpGe : ¬ (k * p < 0) := by
                    have hMul : k * p = ((d * e : Nat) : Int) := by
                      rw [hkEq, hpEq, Int.natCast_mul]
                    rw [hMul]
                    exact int_not_natCast_lt_zero (d * e)
                  rw [ite_eq_right hkpGe, ite_eq_right hpGe, hkEq]; ring1
        rw [hSignEq]
        exact dedekindSum_mul_cancel ((if p < 0 then (-1 : Int) else 1) * q) e d hdPos
      rw [hDedEq]

/-- Walker's rational surgery difference formula: for every `p ≠ 0`,
`λ(S³_{p/q}(K)) - λ(S³_{p/q}(0_1)) = (q / p) · v₂(K)`. -/
theorem cassonWalkerSurgery_sub_unknot (p q : Int) (hp : p ≠ 0) (c : Closure) :
    cassonWalkerSurgery p q c - cassonWalkerSurgery p q ⟨1, []⟩ =
      ((q : Fraction.Rational) / (p : Fraction.Rational)) *
        ((vassiliev2 c : Int) : Fraction.Rational) := by
  unfold cassonWalkerSurgery
  rw [ite_eq_right hp, ite_eq_right hp]
  have hv : vassiliev2 ⟨1, []⟩ = 0 := by decide
  rw [hv]
  change ((q : Fraction.Rational) / (p : Fraction.Rational)) *
      ((vassiliev2 c : Int) : Fraction.Rational) -
      ((1 : Fraction.Rational) / (2 : Fraction.Rational)) *
        dedekindSum ((if p < 0 then (-1 : Int) else 1) * q) p.natAbs -
    (((q : Fraction.Rational) / (p : Fraction.Rational)) * 0 -
      ((1 : Fraction.Rational) / (2 : Fraction.Rational)) *
        dedekindSum ((if p < 0 then (-1 : Int) else 1) * q) p.natAbs) = _
  ring1

/-- Constructive Casson–Walker separation: if `cassonWalkerSurgery p q c₁ ≠ cassonWalkerSurgery p q c₂`,
then `c₁` and `c₂` are not Markov-equivalent. -/
theorem not_markovEquivalent_of_cassonWalker_ne (p q : Int) {c₁ c₂ : Closure}
    (hNe : cassonWalkerSurgery p q c₁ ≠ cassonWalkerSurgery p q c₂) :
    ¬ Markov.Equivalent c₁ c₂ :=
  fun hEq => hNe (cassonWalkerSurgery_markov p q hEq)

/-! ## Lens space homeomorphism and homotopy classification -/

/-- Oriented homeomorphism criterion for lens spaces `L(p₁, q₁) ≅₊ L(p₂, q₂)` (Reidemeister–Brody):
`p₁ = p₂` and either `q₁ ≡ q₂ (mod p₁)` or `q₁ · q₂ ≡ 1 (mod p₁)`. -/
@[expose] def lensHomeomorphic (p₁ q₁ p₂ q₂ : Nat) : Prop :=
  p₁ = p₂ ∧ (q₁ % p₁ = q₂ % p₁ ∨ (q₁ * q₂) % p₁ = 1 % p₁)

/-- Unoriented homeomorphism criterion for lens spaces `L(p₁, q₁) ≅ L(p₂, q₂)` (allowing
orientation reversal `q₂ ↦ -q₂ mod p₁`): `p₁ = p₂` and `q₁ ≡ ±q₂` or `q₁ · q₂ ≡ ±1 (mod p₁)`. -/
@[expose] def lensUnorientedHomeomorphic (p₁ q₁ p₂ q₂ : Nat) : Prop :=
  p₁ = p₂ ∧
    (q₁ % p₁ = q₂ % p₁ ∨ (q₁ + q₂) % p₁ = 0 ∨
      (q₁ * q₂) % p₁ = 1 % p₁ ∨ (q₁ * q₂ + 1) % p₁ = 0)

/-- Homotopy equivalence criterion for lens spaces `L(p₁, q₁) ≃ L(p₂, q₂)` (Whitehead):
`p₁ = p₂` and `q₁ · q₂ ≡ ±k² (mod p₁)` for some `k < p₁`. -/
@[expose] def lensHomotopyEquivalent (p₁ q₁ p₂ q₂ : Nat) : Prop :=
  p₁ = p₂ ∧ ∃ k : Nat, k < p₁ ∧
    ((q₁ * q₂) % p₁ = (k * k) % p₁ ∨ (q₁ * q₂ + k * k) % p₁ = 0)

/-- Reflexivity of oriented lens-space homeomorphism. -/
theorem lensHomeomorphic_refl (p q : Nat) : lensHomeomorphic p q p q :=
  ⟨rfl, Or.inl rfl⟩

/-- Symmetry of oriented lens-space homeomorphism. -/
theorem lensHomeomorphic_symm {p₁ q₁ p₂ q₂ : Nat}
    (h : lensHomeomorphic p₁ q₁ p₂ q₂) : lensHomeomorphic p₂ q₂ p₁ q₁ := by
  rcases h with ⟨hp, hEq | hInv⟩
  · subst hp; exact ⟨rfl, Or.inl hEq.symm⟩
  · subst hp; exact ⟨rfl, Or.inr (by rw [Nat.mul_comm]; exact hInv)⟩

/-- Transitivity of oriented lens-space homeomorphism. -/
theorem lensHomeomorphic_trans {p₁ q₁ p₂ q₂ p₃ q₃ : Nat}
    (h12 : lensHomeomorphic p₁ q₁ p₂ q₂) (h23 : lensHomeomorphic p₂ q₂ p₃ q₃) :
    lensHomeomorphic p₁ q₁ p₃ q₃ := by
  rcases h12 with ⟨hp12, h12c⟩
  rcases h23 with ⟨hp23, h23c⟩
  subst hp12; subst hp23
  refine ⟨rfl, ?_⟩
  rcases h12c with hEq12 | hInv12 <;> rcases h23c with hEq23 | hInv23
  · exact Or.inl (hEq12.trans hEq23)
  · refine Or.inr ?_
    rw [nat_mul_mod_clean, hEq12, ← nat_mul_mod_clean]
    exact hInv23
  · refine Or.inr ?_
    rw [nat_mul_mod_clean, ← hEq23, ← nat_mul_mod_clean]
    exact hInv12
  · refine Or.inl ?_
    calc
      q₁ % p₁ = (q₁ * 1) % p₁ := by rw [Nat.mul_one]
      _ = ((q₁ % p₁) * (1 % p₁)) % p₁ := nat_mul_mod_clean q₁ 1 p₁
      _ = ((q₁ % p₁) * ((q₂ * q₃) % p₁)) % p₁ := by rw [← hInv23]
      _ = (q₁ * (q₂ * q₃)) % p₁ := (nat_mul_mod_clean q₁ (q₂ * q₃) p₁).symm
      _ = ((q₁ * q₂) * q₃) % p₁ := by rw [Nat.mul_assoc]
      _ = (((q₁ * q₂) % p₁) * (q₃ % p₁)) % p₁ := nat_mul_mod_clean (q₁ * q₂) q₃ p₁
      _ = ((1 % p₁) * (q₃ % p₁)) % p₁ := by rw [hInv12]
      _ = (1 * q₃) % p₁ := (nat_mul_mod_clean 1 q₃ p₁).symm
      _ = q₃ % p₁ := by rw [Nat.one_mul]

/-- Every oriented lens-space homeomorphism with `p₁ > 0` is a homotopy equivalence. -/
theorem lensHomeomorphic_implies_homotopy {p₁ q₁ p₂ q₂ : Nat} (hp : 0 < p₁)
    (hHomeo : lensHomeomorphic p₁ q₁ p₂ q₂) :
    lensHomotopyEquivalent p₁ q₁ p₂ q₂ := by
  rcases hHomeo with ⟨hpEq, hMod | hInv⟩
  · subst hpEq
    refine ⟨rfl, q₁ % p₁, Nat.mod_lt q₁ hp, Or.inl ?_⟩
    calc
      (q₁ * q₂) % p₁ = ((q₁ % p₁) * (q₂ % p₁)) % p₁ := nat_mul_mod_clean q₁ q₂ p₁
      _ = ((q₁ % p₁) * (q₁ % p₁)) % p₁ := by rw [hMod]
  · subst hpEq
    refine ⟨rfl, 1 % p₁, Nat.mod_lt 1 hp, Or.inl ?_⟩
    rw [hInv, nat_mul_mod_clean, Purelib.Data.Nat.Remainder.mod_eq_of_lt (Nat.mod_lt 1 hp),
        ← nat_mul_mod_clean, Nat.one_mul]

/-- Dedekind sums are invariant under oriented lens space homeomorphism (for all `p₁`,
including `p₁ = 0`). -/
theorem dedekindSum_lensHomeomorphic {p₁ q₁ p₂ q₂ : Nat}
    (hHomeo : lensHomeomorphic p₁ q₁ p₂ q₂) :
    dedekindSum (q₁ : Int) p₁ = dedekindSum (q₂ : Int) p₂ := by
  rcases hHomeo with ⟨hpEq, hCase⟩
  subst hpEq
  cases decEq p₁ 0 with
  | isTrue hp0 => subst hp0; rfl
  | isFalse hpNe =>
      have hp : 0 < p₁ := by omega0
      have hNatCastMod : ∀ n : Nat, Int.emod (n : Int) (p₁ : Int) = ((n % p₁ : Nat) : Int) := by
        intro n
        have hCast := Division.remNat_cast (n : Int) hp
        have hEq : Division.remNat (n : Int) p₁ = n % p₁ := by
          unfold Division.remNat
          cases p₁ with
          | zero => exact False.elim (Nat.not_lt_zero 0 hp)
          | succ _ => rfl
        rw [← hEq]; exact hCast
      rcases hCase with hMod | hInv
      · rw [← dedekindSum_emod (q₁ : Int) p₁, ← dedekindSum_emod (q₂ : Int) p₁,
            hNatCastMod q₁, hNatCastMod q₂, hMod]
      · have hIntInv : Int.emod ((q₁ : Int) * (q₂ : Int)) (p₁ : Int) = Int.emod 1 (p₁ : Int) := by
          rw [← Int.natCast_mul]
          change Int.emod ((q₁ * q₂ : Nat) : Int) (p₁ : Int) = Int.emod ((1 : Nat) : Int) (p₁ : Int)
          rw [hNatCastMod (q₁ * q₂), hNatCastMod 1, hInv]
        exact (dedekindSum_inv (q₁ : Int) (q₂ : Int) p₁ hIntInv).symm

/-- Under unoriented lens-space homeomorphism `L(p₁, q₁) ≅ L(p₂, q₂)`, the Dedekind sum is
preserved up to sign: `s(q₁, p₁) = ±s(q₂, p₂)`. -/
theorem dedekindSum_lensUnorientedHomeomorphic {p₁ q₁ p₂ q₂ : Nat}
    (hHomeo : lensUnorientedHomeomorphic p₁ q₁ p₂ q₂) :
    dedekindSum (q₁ : Int) p₁ = dedekindSum (q₂ : Int) p₂ ∨
      dedekindSum (q₁ : Int) p₁ = -dedekindSum (q₂ : Int) p₂ := by
  rcases hHomeo with ⟨hpEq, hCase⟩
  subst hpEq
  cases decEq p₁ 0 with
  | isTrue hp0 => subst hp0; exact Or.inl rfl
  | isFalse hpNe =>
      have hp : 0 < p₁ := by omega0
      rcases hCase with hMod | hAdd | hInv | hNegInv
      · exact Or.inl (dedekindSum_lensHomeomorphic ⟨rfl, Or.inl hMod⟩)
      · right
        have hDiv : (q₁ + q₂) = p₁ * ((q₁ + q₂) / p₁) := by
          have h := Purelib.Data.Nat.Division.mod_add_div (q₁ + q₂) p₁
          rw [hAdd, Nat.zero_add] at h
          exact h.symm
        have hInt : (q₁ : Int) = -(q₂ : Int) + (((q₁ + q₂) / p₁ : Nat) : Int) * (p₁ : Int) := by
          have hCast : ((q₁ + q₂ : Nat) : Int) = ((p₁ * ((q₁ + q₂) / p₁) : Nat) : Int) :=
            congrArg Nat.cast hDiv
          rw [Int.natCast_add, Int.natCast_mul] at hCast
          have hComm : (p₁ : Int) * (((q₁ + q₂) / p₁ : Nat) : Int) =
              (((q₁ + q₂) / p₁ : Nat) : Int) * (p₁ : Int) := by ring1
          omega0
        rw [hInt, dedekindSum_mod, dedekindSum_neg]
      · exact Or.inl (dedekindSum_lensHomeomorphic ⟨rfl, Or.inr hInv⟩)
      · right
        have hDiv : (q₁ * q₂ + 1) = p₁ * ((q₁ * q₂ + 1) / p₁) := by
          have h := Purelib.Data.Nat.Division.mod_add_div (q₁ * q₂ + 1) p₁
          rw [hNegInv, Nat.zero_add] at h
          exact h.symm
        have hmPos : 0 < (q₁ * q₂ + 1) / p₁ := by
          cases h : (q₁ * q₂ + 1) / p₁ with
          | zero => rw [h, Nat.mul_zero] at hDiv; omega0
          | succ m => exact Nat.succ_pos m
        have hSplit : q₁ * q₂ = p₁ * ((q₁ * q₂ + 1) / p₁ - 1) + (p₁ - 1) := by
          have hMul : p₁ * ((q₁ * q₂ + 1) / p₁) = p₁ * ((q₁ * q₂ + 1) / p₁ - 1) + p₁ := by
            cases h : (q₁ * q₂ + 1) / p₁ with
            | zero => rw [h] at hmPos; exact False.elim (Nat.not_lt_zero 0 hmPos)
            | succ m => rw [Nat.mul_succ]; rfl
          omega0
        have hModNat : (q₁ * q₂) % p₁ = p₁ - 1 := by
          rw [hSplit, Purelib.Data.Nat.Remainder.mul_add_mod,
              Purelib.Data.Nat.Remainder.mod_eq_of_lt (by omega0 : p₁ - 1 < p₁)]
        have hNatCastMod : Int.emod ((q₁ : Int) * (q₂ : Int)) (p₁ : Int) = ((p₁ - 1 : Nat) : Int) := by
          rw [← Int.natCast_mul]
          have hCast := Division.remNat_cast ((q₁ * q₂ : Nat) : Int) hp
          have hRemEq : Division.remNat ((q₁ * q₂ : Nat) : Int) p₁ = (q₁ * q₂) % p₁ := by
            unfold Division.remNat
            cases p₁ with
            | zero => exact False.elim (Nat.not_lt_zero 0 hp)
            | succ _ => rfl
          change ((q₁ * q₂ : Nat) : Int) % (p₁ : Int) = ((p₁ - 1 : Nat) : Int)
          rw [hCast, hRemEq, hModNat]; rfl
        have hNegOneMod : Int.emod (-1 : Int) (p₁ : Int) = ((p₁ - 1 : Nat) : Int) := by
          have hCast := Division.remNat_cast (-1 : Int) hp
          have hRemEq : Division.remNat (-1 : Int) p₁ = p₁ - 1 := by
            have hDiv := Division.ediv_add_remNat (-1 : Int) hp
            have hEdiv : (-1 : Int) / (p₁ : Int) = -1 := by
              cases p₁ with
              | zero => exact False.elim (Nat.not_lt_zero 0 hp)
              | succ p' =>
                  change Int.negSucc (0 / (p' + 1)) = Int.negSucc 0
                  rw [Purelib.Data.Nat.Division.zero_div]
            rw [hEdiv] at hDiv
            have hMul : (p₁ : Int) * (-1) = -(p₁ : Int) := by ring1
            rw [hMul] at hDiv
            change -(p₁ : Int) + (Division.remNat (-1) p₁ : Int) = -1 at hDiv
            omega0
          change (-1 : Int) % (p₁ : Int) = ((p₁ - 1 : Nat) : Int)
          rw [hCast, hRemEq]; rfl
        have hModEq : Int.emod ((q₁ : Int) * (q₂ : Int)) (p₁ : Int) = Int.emod (-1) (p₁ : Int) :=
          hNatCastMod.trans hNegOneMod.symm
        have hNeg := dedekindSum_neg_inv (q₁ : Int) (q₂ : Int) p₁ hModEq
        have hFlip : dedekindSum (q₁ : Int) p₁ = -(-dedekindSum (q₁ : Int) p₁) := by ring1
        rw [hFlip, ← hNeg]

/-- The Casson–Walker invariant of lens spaces `L(p, q) = S³_{p/q}(0_1)` is invariant under
oriented homeomorphism (for all `p₁`). -/
theorem cassonWalker_lensHomeomorphic {p₁ q₁ p₂ q₂ : Nat}
    (hHomeo : lensHomeomorphic p₁ q₁ p₂ q₂) :
    cassonWalkerSurgery (p₁ : Int) (q₁ : Int) ⟨1, []⟩ =
      cassonWalkerSurgery (p₂ : Int) (q₂ : Int) ⟨1, []⟩ := by
  rw [cassonWalkerSurgery_unknot p₁ (q₁ : Int),
      cassonWalkerSurgery_unknot p₂ (q₂ : Int),
      dedekindSum_lensHomeomorphic hHomeo]

/-- The lens spaces `L(7, 1)` and `L(7, 2)` are homotopy equivalent (`1 · 2 ≡ 3² (mod 7)`). -/
theorem lens_7_1_homotopy_7_2 : lensHomotopyEquivalent 7 1 7 2 :=
  ⟨rfl, 3, by decide, Or.inl (by decide)⟩

/-- The lens spaces `L(7, 1)` and `L(7, 2)` are NOT orientation-preservingly homeomorphic,
certified constructively via their distinct Dedekind sums `s(1, 7) = 5/14 ≠ 1/14 = s(2, 7)`. -/
theorem lens_7_1_not_homeomorphic_7_2 : ¬ lensHomeomorphic 7 1 7 2 := by
  intro hHomeo
  have hEq := dedekindSum_lensHomeomorphic hHomeo
  have hNe : dedekindSum 1 7 ≠ dedekindSum 2 7 := by decide
  exact hNe hEq

/-- Even allowing orientation reversal, `L(7, 1)` and `L(7, 2)` are NOT homeomorphic:
`s(1, 7) = 5/14 ≠ ±1/14 = ±s(2, 7)`. -/
theorem lens_7_1_not_unorientedHomeomorphic_7_2 : ¬ lensUnorientedHomeomorphic 7 1 7 2 := by
  intro hHomeo
  rcases dedekindSum_lensUnorientedHomeomorphic hHomeo with hPos | hNeg
  · exact (by decide : dedekindSum 1 7 ≠ dedekindSum 2 7) hPos
  · exact (by decide : dedekindSum 1 7 ≠ -dedekindSum 2 7) hNeg

end

end Purelib.Topology.Knot.Manifold.Surgery
