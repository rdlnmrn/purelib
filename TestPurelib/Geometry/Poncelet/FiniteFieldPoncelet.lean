module

import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Field.Finite.Five
import Purelib.Algebra.Field.Finite.Seven
import Purelib.Algebra.Field.Finite.Eleven
import Purelib.Algebra.Field.Finite.Thirteen
import Purelib.Curves.Elliptic.Weierstrass
import Purelib.Geometry.Projective.Plane.Basic
import Purelib.Geometry.Projective.Plane.Conic
import Purelib.Geometry.Poncelet
import Purelib.LinearAlgebra.Coordinates3.Vector

/-!
# Exhaustive finite-field Poncelet porism regressions over `𝔽₅`, `𝔽₇`, `𝔽₁₁`, and `𝔽₁₃`

Enumerates EVERY canonical projective point in `ℙ²(𝔽_p)` and EVERY Poncelet flag in
`ℰ(C, D)(𝔽_p)` for confocal conic pairs over `𝔽₅`, `𝔽₇`, `𝔽₁₁`, and `𝔽₁₃`, verifying by
kernel `decide +kernel` that:
1. every single `𝔽_p`-flag closes at the exact predicted minimal period `n` and fails to close at
   every `1 ≤ k < n`;
2. the number of `𝔽_p`-flags equals the elliptic-curve order `|E_pencil(𝔽_p)|`;
3. `n ∣ |E_pencil(𝔽_p)|`;
4. `ponceletDivPoly` and `ponceletCayleyDet` vanish at `n`.
-/

namespace TestPurelib.Geometry.Poncelet.FiniteFieldPoncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Field.Finite
open Purelib.Curves.Elliptic (WeierstrassCurve)
open Purelib.Geometry.Projective.Plane
open Purelib.Geometry.Poncelet
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

/-- Structural list of all `k` elements `0, 1, ..., k - 1` of `Fin p` (zero axioms, avoiding
`List.finRange`'s `Fin.instLinearOrderPackage`). -/
def finRangeAux (p : Nat) : ∀ k : Nat, k ≤ p → List (Fin p)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: finRangeAux p k (Nat.le_of_succ_le hk)

/-- All `p` elements of `Fin p` as a quotient-free structural list. -/
def allFin (p : Nat) : List (Fin p) :=
  finRangeAux p p (Nat.le_refl p)

/-- All `p² + p + 1` canonical projective representatives in `ℙ²(Fin p)`. -/
def allP2Vecs (p : Nat) (hp : 0 < p) : List (Vec3 (Fin p)) :=
  let elems : List (Fin p) := allFin p
  let z0 : Fin p := ⟨0, hp⟩
  let z1 : Fin p := ⟨1 % p, Nat.mod_lt 1 hp⟩
  let p001 : List (Vec3 (Fin p)) := [⟨z0, z0, z1⟩]
  let p01 : List (Vec3 (Fin p)) := elems.map fun s => ⟨z0, z1, s⟩
  let p1 : List (Vec3 (Fin p)) := elems.flatMap fun r => elems.map fun s => ⟨z1, r, s⟩
  p001 ++ p01 ++ p1

/-- Exhaustive list of all canonical `(P, ℓ)` flags in `ℰ(C, D)(Fin p)` for a conic pair `(C, D)`. -/
def allFlags (p : Nat) (hp : 0 < p) [ExplicitField (Fin p)]
    (C D : SmoothConic (Fin p)) : List (PonceletFlag C D) :=
  let pts : List (P2Point (Fin p)) :=
    (allP2Vecs p hp).filterMap fun v =>
      if hNe : v ≠ Vec3.zero then
        let P : P2Point (Fin p) := ⟨v, hNe⟩
        if C.mat.qform P.coords = 0 then some P else none
      else none
  let lines : List (P2Line (Fin p)) :=
    (allP2Vecs p hp).filterMap fun v =>
      if hNe : v ≠ Vec3.zero then
        let L : P2Line (Fin p) := ⟨v, hNe⟩
        if D.mat.adj.qform L.coords = 0 then some L else none
      else none
  pts.flatMap fun (P : P2Point (Fin p)) =>
    lines.filterMap fun (L : P2Line (Fin p)) =>
      if hOn : C.mat.qform P.coords = 0 then
        if hTan : D.mat.adj.qform L.coords = 0 then
          if hInc : Vec3.dot P.coords L.coords = 0 then
            let q : PonceletFlag C D :=
              { point := P, line := L, onOuter := hOn, tangentInner := hTan, incident := hInc }
            some q
          else none
        else none
      else none

/-- Exact point count `|E(Fin p)|` (including the point at infinity `𝒪`). -/
def ellipticOrder (p : Nat) [ExplicitField (Fin p)]
    (E : WeierstrassCurve (Fin p)) : Nat :=
  let elems : List (Fin p) := allFin p
  1 + (elems.flatMap fun x => elems.filter fun y => decide (y ^ 2 = E.evalCubic x)).length

/-- Decidable check that a flag `q` has exact minimal period `n` (`q.iterateStep n ≃ q` and
not for any `1 ≤ k < n`). -/
def hasExactPeriod {K : Type*} [ExplicitField K] [DecidableEq K]
    (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K} (n : Nat) (q : PonceletFlag C D) : Bool :=
  (q.iterateStep hTwo n).beq q &&
    (List.range n).all fun k =>
      if k == 0 then true else !(q.iterateStep hTwo k).beq q

/-- Exhaustive check on a smooth confocal pair over `Fin p`:
every flag in `ℰ(C, D)(Fin p)` has exact minimal period `n`, the flag list is nonempty and has
length equal to `|E_pencil(Fin p)|`, `n ∣ |E_pencil(Fin p)|`, and both `ponceletDivPoly` and
`ponceletCayleyDet` vanish at `n`. -/
def checkExhaustivePorism (p : Nat) (hp : 0 < p) [ExplicitField (Fin p)]
    (hTwo : (2 : Fin p) ≠ 0) (C D : SmoothConic (Fin p)) (hSm : PencilSmooth C D)
    (n : Nat) : Bool :=
  let flags := allFlags p hp C D
  let ord := ellipticOrder p (pencilCurve C D hSm)
  (!flags.isEmpty) &&
    (flags.length == ord) &&
    (ord % n == 0) &&
    (flags.all (hasExactPeriod hTwo n)) &&
    (decide (ponceletDivPoly C D hSm n = 0)) &&
    (decide (ponceletCayleyDet C D n = 0))

/-! ## Exhaustive kernel-checked finite-field porisms over `𝔽₅`, `𝔽₇`, `𝔽₁₁`, `𝔽₁₃` -/

/-- `𝔽₅`: confocal `(1, 2, 3)` has 8 flags, `|E(𝔽₅)| = 8`, and EVERY flag has exact minimal
period `n = 4` (`4 ∣ 8`). -/
theorem exhaustive_f5_period4 :
    let C : SmoothConic Five.Element := confocalOuter 1 2 (by decide +kernel) (by decide +kernel)
    let D : SmoothConic Five.Element := confocalInner 1 2 3 (by decide +kernel) (by decide +kernel)
    checkExhaustivePorism 5 (by decide +kernel) (by decide +kernel) C D
      (by unfold PencilSmooth; decide +kernel) 4 = true := by
  decide +kernel

/-- `𝔽₇`: confocal `(1, 3, 4)` (period 3, 12 flags), `(1, 2, 3)` (period 4, 8 flags), and
`(1, 2, 4)` (period 6, 12 flags) — EVERY flag has the exact predicted minimal period! -/
theorem exhaustive_f7_periods_3_4_6 :
    let C3 : SmoothConic Seven.Element := confocalOuter 1 3 (by decide +kernel) (by decide +kernel)
    let D3 : SmoothConic Seven.Element := confocalInner 1 3 4 (by decide +kernel) (by decide +kernel)
    let C4 : SmoothConic Seven.Element := confocalOuter 1 2 (by decide +kernel) (by decide +kernel)
    let D4 : SmoothConic Seven.Element := confocalInner 1 2 3 (by decide +kernel) (by decide +kernel)
    let D6 : SmoothConic Seven.Element := confocalInner 1 2 4 (by decide +kernel) (by decide +kernel)
    checkExhaustivePorism 7 (by decide +kernel) (by decide +kernel) C3 D3
      (by unfold PencilSmooth; decide +kernel) 3 = true ∧
    checkExhaustivePorism 7 (by decide +kernel) (by decide +kernel) C4 D4
      (by unfold PencilSmooth; decide +kernel) 4 = true ∧
    checkExhaustivePorism 7 (by decide +kernel) (by decide +kernel) C4 D6
      (by unfold PencilSmooth; decide +kernel) 6 = true := by
  decide +kernel

/-- `𝔽₁₁`: confocal `(1, 2, 3)` (period 3, 12 flags), `(1, 2, 8)` (period 4, 8 flags), and
`(1, 3, 2)` (period 6, 12 flags) — EVERY flag has the exact predicted minimal period! -/
theorem exhaustive_f11_periods_3_4_6 :
    let C1 : SmoothConic Eleven.Element := confocalOuter 1 2 (by decide +kernel) (by decide +kernel)
    let D3 : SmoothConic Eleven.Element := confocalInner 1 2 3 (by decide +kernel) (by decide +kernel)
    let D4 : SmoothConic Eleven.Element := confocalInner 1 2 8 (by decide +kernel) (by decide +kernel)
    let C6 : SmoothConic Eleven.Element := confocalOuter 1 3 (by decide +kernel) (by decide +kernel)
    let D6 : SmoothConic Eleven.Element := confocalInner 1 3 2 (by decide +kernel) (by decide +kernel)
    checkExhaustivePorism 11 (by decide +kernel) (by decide +kernel) C1 D3
      (by unfold PencilSmooth; decide +kernel) 3 = true ∧
    checkExhaustivePorism 11 (by decide +kernel) (by decide +kernel) C1 D4
      (by unfold PencilSmooth; decide +kernel) 4 = true ∧
    checkExhaustivePorism 11 (by decide +kernel) (by decide +kernel) C6 D6
      (by unfold PencilSmooth; decide +kernel) 6 = true := by
  decide +kernel

/-- `𝔽₁₃`: confocal `(1, 2, 4)` (period 3, 12 flags), `(1, 3, 2)` (period 5, 20 flags!), and
`(1, 2, 7)` (period 6, 12 flags) — EVERY flag has the exact predicted minimal period! -/
theorem exhaustive_f13_periods_3_5_6 :
    let C1 : SmoothConic Thirteen.Element := confocalOuter 1 2 (by decide +kernel) (by decide +kernel)
    let D3 : SmoothConic Thirteen.Element := confocalInner 1 2 4 (by decide +kernel) (by decide +kernel)
    let C5 : SmoothConic Thirteen.Element := confocalOuter 1 3 (by decide +kernel) (by decide +kernel)
    let D5 : SmoothConic Thirteen.Element := confocalInner 1 3 2 (by decide +kernel) (by decide +kernel)
    let D6 : SmoothConic Thirteen.Element := confocalInner 1 2 7 (by decide +kernel) (by decide +kernel)
    checkExhaustivePorism 13 (by decide +kernel) (by decide +kernel) C1 D3
      (by unfold PencilSmooth; decide +kernel) 3 = true ∧
    checkExhaustivePorism 13 (by decide +kernel) (by decide +kernel) C5 D5
      (by unfold PencilSmooth; decide +kernel) 5 = true ∧
    checkExhaustivePorism 13 (by decide +kernel) (by decide +kernel) C1 D6
      (by unfold PencilSmooth; decide +kernel) 6 = true := by
  decide +kernel

end TestPurelib.Geometry.Poncelet.FiniteFieldPoncelet
