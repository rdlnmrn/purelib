module

public import Purelib.LinearAlgebra.Matrix.Integral.Sylvester
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Surface.Seifert
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Murasugi–Trotter knot signature and nullity

Defines the symmetrized Seifert matrix `symSeifertMatrix c = V + Vᵀ`, Murasugi–Trotter
knot inertia `knotInertia`, signature `knotSignature`, and nullity `knotNullity` on top of
`Purelib.LinearAlgebra.Matrix.Integral.Sylvester`, and proves the Murasugi genus inequality
and general mirror antisymmetry (`knotInertia_mirror`, `knotSignature_mirror`,
`knotNullity_mirror`).
-/

namespace Purelib.Topology.Knot.Invariants.Signature

open Purelib.Data.Int
open Purelib.LinearAlgebra.Matrix.Integral.Sylvester
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Surface.Seifert

public section

private theorem list_getElem_congr {α : Type} {xs ys : List α} (h : xs = ys)
    (j : Nat) (h1 : j < xs.length) (h2 : j < ys.length) : xs[j]'h1 = ys[j]'h2 := by
  cases h; rfl

/-! ## Murasugi–Trotter knot signature and nullity from the braid Seifert matrix -/

/-- Symmetrized integer Seifert matrix `V + Vᵀ` of a braid closure `c : Closure`. -/
@[expose] def symSeifertMatrix (c : Closure) : IntMat (seifertCycles c).length :=
  let cs := seifertCycles c
  IntMat.ofFn (fun i j => symSeifertEntry (cs[i.val]'i.isLt) (cs[j.val]'j.isLt))

/-- `symSeifertMatrix c` is always symmetric. -/
theorem isSymmetric_symSeifertMatrix (c : Closure) : IsSymmetric (symSeifertMatrix c) := fun i j => by
  unfold symSeifertMatrix
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  exact symSeifertEntry_symm _ _

/-- Sylvester inertia `(pos, neg, nullity)` of the symmetrized Seifert matrix `V + Vᵀ` of `c`. -/
@[expose] def knotInertia (c : Closure) : Inertia :=
  sylvesterInertia (symSeifertMatrix c)

/-- Murasugi–Trotter knot signature `σ(c) = σ(V + Vᵀ) ∈ ℤ` of a braid closure `c`.
Under our crossing convention (`σ_i` positive = right-handed crossing), right-handed torus
knots have negative signature (`σ(3_1) = -2`, `σ(5_1) = -4`, `σ(T(3,4)) = -6`, `σ(T(3,5)) = -8`),
left-handed mirrors have negated signature (`σ(3_1*) = +2`), and amphichiral knots have
`σ(4_1) = σ(6_3) = 0`. -/
@[expose] def knotSignature (c : Closure) : Int :=
  matrixSignature (symSeifertMatrix c)

/-- Murasugi–Trotter knot nullity `η(c) = dim ker(V + Vᵀ)` of a braid closure `c`. -/
@[expose] def knotNullity (c : Closure) : Nat :=
  matrixNullity (symSeifertMatrix c)

/-- The unknot `⟨1, []⟩` has signature `0` and nullity `0`. -/
theorem unknot_signature : knotSignature ⟨1, []⟩ = 0 ∧ knotNullity ⟨1, []⟩ = 0 := by
  decide


/-- **Murasugi signature-nullity bound on the braid Seifert surface**:
`|σ(c)| + η(c) ≤ b₁(S(c))` for every braid closure `c`. -/
theorem abs_knotSignature_add_nullity_le (c : Closure) :
    (knotSignature c).natAbs + knotNullity c ≤ seifertBetti1 c :=
  abs_signature_add_nullity_le (symSeifertMatrix c)

/-- **Murasugi genus bound for knots**: for every braid closure `c` with `componentCount c = 1`,
`|σ(c)| / 2 ≤ seifertGenus c`. -/
theorem abs_knotSignature_div_two_le_seifertGenus {c : Closure}
    (hComp : Closure.Orbits.componentCount c = 1) :
    (knotSignature c).natAbs / 2 ≤ seifertGenus c := by
  unfold seifertGenus
  rw [hComp]
  have hLe : 1 ≤ seifertBetti1 c + 1 := Nat.succ_le_succ (Nat.zero_le _)
  rw [ite_eq_left hLe]
  have hBound := abs_knotSignature_add_nullity_le c
  have hLeBetti : (knotSignature c).natAbs ≤ seifertBetti1 c :=
    Nat.le_trans (Nat.le_add_right _ _) hBound
  change (knotSignature c).natAbs / 2 ≤ (seifertBetti1 c + 1 - 1) / 2
  rw [Nat.add_sub_cancel]
  exact Data.Nat.Division.div_le_div_right hLeBetti 2


private theorem sylvesterInertia_cast {k₁ k₂ : Nat} (h : k₁ = k₂)
    (A : IntMat k₁) (B : IntMat k₂)
    (hEntry : ∀ i j : Fin k₁, A.get i j = B.get ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩) :
    sylvesterInertia A = sylvesterInertia B := by
  cases h
  exact congrArg sylvesterInertia (IntMat.ext hEntry)

private theorem list_getElem_mem_s {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs[i]'hi ∈ xs
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: rest, i + 1, hi => List.mem_cons_of_mem _ (list_getElem_mem_s rest i (Nat.lt_of_succ_lt_succ hi))

private theorem list_getElem_map_s {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (h1 : i < (xs.map f).length) (h2 : i < xs.length),
      (xs.map f)[i]'h1 = f (xs[i]'h2)
  | [], _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, h1, h2 =>
      list_getElem_map_s f rest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- **General mirror-reflection inertia law**: mirroring any braid closure `c` flips the
Sylvester inertia `(pos, neg, nullity) ↦ (neg, pos, nullity)` of its symmetrized Seifert matrix. -/
theorem knotInertia_mirror (c : Closure) :
    knotInertia (Markov.mirror c) = (knotInertia c).flip := by
  unfold knotInertia
  let cs := seifertCycles c
  have hMap : seifertCycles (Markov.mirror c) = cs.map SeifertCycle.mirror :=
    seifertCycles_mirror c
  have hLen : (seifertCycles (Markov.mirror c)).length = cs.length := by
    rw [hMap]; exact Data.List.Map.length_map SeifertCycle.mirror cs
  let s : Fin cs.length → Int := fun i => gapParitySign (cs[i.val]'i.isLt).gap
  have hSign : ∀ i : Fin cs.length, s i = 1 ∨ s i = -1 := fun i => by
    change (if (cs[i.val]'i.isLt).gap % 2 = 0 then (1 : Int) else -1) = 1 ∨
      (if (cs[i.val]'i.isLt).gap % 2 = 0 then (1 : Int) else -1) = -1
    cases decEq ((cs[i.val]'i.isLt).gap % 2) 0 with
    | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
    | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl
  have hSq : ∀ i : Fin cs.length, s i * s i = 1 := fun i => by
    cases hSign i with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
  have hCast : sylvesterInertia (symSeifertMatrix (Markov.mirror c)) =
      sylvesterInertia ((symSeifertMatrix c).neg.diagSignConj s) := by
    refine sylvesterInertia_cast hLen _ _ (fun i j => ?_)
    let i' : Fin cs.length := ⟨i.val, hLen ▸ i.isLt⟩
    let j' : Fin cs.length := ⟨j.val, hLen ▸ j.isLt⟩
    unfold symSeifertMatrix
    rw [IntMat.get_ofFn, IntMat.get_diagSignConj, IntMat.get_neg, IntMat.get_ofFn]
    have hCi : (seifertCycles (Markov.mirror c))[i.val]'i.isLt = (cs[i'.val]'i'.isLt).mirror :=
      (list_getElem_congr hMap i.val i.isLt (by rw [← hMap]; exact i.isLt)).trans
        (list_getElem_map_s SeifertCycle.mirror cs i.val _ i'.isLt)
    have hCj : (seifertCycles (Markov.mirror c))[j.val]'j.isLt = (cs[j'.val]'j'.isLt).mirror :=
      (list_getElem_congr hMap j.val j.isLt (by rw [← hMap]; exact j.isLt)).trans
        (list_getElem_map_s SeifertCycle.mirror cs j.val _ j'.isLt)
    rw [hCi, hCj]
    have hOrd1 := seifertCycles_ordered c (cs[i'.val]'i'.isLt) (list_getElem_mem_s cs i'.val i'.isLt)
    have hOrd2 := seifertCycles_ordered c (cs[j'.val]'j'.isLt) (list_getElem_mem_s cs j'.val j'.isLt)
    have hNoSwap : ¬ ((cs[i'.val]'i'.isLt).secondBand = (cs[j'.val]'j'.isLt).firstBand ∧
        (cs[j'.val]'j'.isLt).secondBand = (cs[i'.val]'i'.isLt).firstBand) := fun ⟨h1, h2⟩ => by
      omega0
    have hMirror := symSeifertEntry_mirror (cs[i'.val]'i'.isLt) (cs[j'.val]'j'.isLt) hNoSwap
    have hMul := congrArg (fun z => (s i' * s j') * z) hMirror
    rw [← Arithmetic.mul_assoc (s i' * s j') (s i' * s j'),
        Arithmetic.mul_assoc (s i') (s j') (s i' * s j'),
        ← Arithmetic.mul_assoc (s j') (s i') (s j'),
        Arithmetic.mul_comm (s j') (s i'),
        Arithmetic.mul_assoc (s i') (s j') (s j'),
        hSq j', Arithmetic.mul_one, hSq i', Int.one_mul] at hMul
    exact hMul
  rw [hCast,
      sylvesterInertia_diagSignConj s (symSeifertMatrix c).neg
        (fun i j => by rw [IntMat.get_neg, IntMat.get_neg, isSymmetric_symSeifertMatrix c i j]) hSign,
      sylvesterInertia_neg (symSeifertMatrix c) (isSymmetric_symSeifertMatrix c)]

/-- **General Murasugi–Trotter mirror antisymmetry**: for every braid closure `c`,
`knotSignature (Markov.mirror c) = -knotSignature c`. -/
theorem knotSignature_mirror (c : Closure) :
    knotSignature (Markov.mirror c) = -knotSignature c := by
  change ((knotInertia (Markov.mirror c)).pos : Int) - ((knotInertia (Markov.mirror c)).neg : Int) =
    -(((knotInertia c).pos : Int) - ((knotInertia c).neg : Int))
  rw [knotInertia_mirror c]
  unfold Inertia.flip
  dsimp only
  omega0

/-- **General Murasugi–Trotter mirror nullity invariance**: for every braid closure `c`,
`knotNullity (Markov.mirror c) = knotNullity c`. -/
theorem knotNullity_mirror (c : Closure) :
    knotNullity (Markov.mirror c) = knotNullity c := by
  change (knotInertia (Markov.mirror c)).nullity = (knotInertia c).nullity
  rw [knotInertia_mirror c]
  rfl

end

end Purelib.Topology.Knot.Invariants.Signature
