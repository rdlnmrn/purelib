module

public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Invariants.Quandle
public import Purelib.Topology.Knot.Operations.ConnectedSum
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Knot groups, Wirtinger representations, and finite-group conjugation quandles

Constructs finite groups `FiniteGroup m` on `Fin m` together with the general conjugation
quandle functor `FiniteGroup.toQuandle : FiniteGroup m → FiniteQuandle m` (`a ▷ b = b⁻¹ a b`,
`a ▷⁻¹ b = b a b⁻¹`). Under Artin's braid presentation of the knot group
`π₁(S³ \ c) = ⟨x_0, ..., x_{n-1} | β(x_i) = x_i⟩`, homomorphisms `π₁(S³ \ c) → G` correspond
bijectively to fixed tuples of `actWord G.toQuandle c.word`, giving immediate full Markov
invariance `knotGroupHomCount_markov` of `|Hom(π₁(S³ \ c), G)|`.

Provides explicit certified finite groups (`s3Group`, `a4Group`) and conjugacy-class quandles
(`s4TranspositionQuandle` of size 6 and the icosahedral 5-cycle class `a5Class5Quandle` of size
12 inside the simple group `A₅`, which detects the determinant-1 Poincaré knot `T(3,5) = 10_{124}`),
plus explicit `KnotGroupHom` certificates for constructive proofs of non-abelian knot groups.
-/

namespace Purelib.Topology.Knot.Group.Wirtinger

open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.Quandle
open Purelib.Topology.Knot.Operations.ConnectedSum

public section

/-! ## Constructive finite groups and conjugation quandle functor -/

set_option genInjectivity false in
/-- A constructive finite group on `Fin m` with explicit unit, multiplication, inverse, and
group axioms. -/
structure FiniteGroup (m : Nat) where
  /-- Identity element `1 ∈ G`. -/
  one : Fin m
  /-- Group multiplication `a * b`. -/
  mul : Fin m → Fin m → Fin m
  /-- Group inverse `a⁻¹`. -/
  inv : Fin m → Fin m
  /-- Associativity `(a * b) * c = a * (b * c)`. -/
  mul_assoc : ∀ a b c : Fin m, mul (mul a b) c = mul a (mul b c)
  /-- Left identity `1 * a = a`. -/
  one_mul : ∀ a : Fin m, mul one a = a
  /-- Right identity `a * 1 = a`. -/
  mul_one : ∀ a : Fin m, mul a one = a
  /-- Right inverse `a * a⁻¹ = 1`. -/
  mul_inv_cancel : ∀ a : Fin m, mul a (inv a) = one
  /-- Left inverse `a⁻¹ * a = 1`. -/
  inv_mul_cancel : ∀ a : Fin m, mul (inv a) a = one

namespace FiniteGroup

/-- Inverse of a product `(a * b)⁻¹ = b⁻¹ * a⁻¹` in any `FiniteGroup m`. -/
theorem inv_mul {m : Nat} (G : FiniteGroup m) (a b : Fin m) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have hProd : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv_cancel, G.one_mul, G.mul_inv_cancel]
  calc
    G.inv (G.mul a b) = G.mul (G.inv (G.mul a b)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by
      rw [hProd]
    _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
      (G.mul_assoc _ _ _).symm
    _ = G.mul G.one (G.mul (G.inv b) (G.inv a)) := by rw [G.inv_mul_cancel]
    _ = G.mul (G.inv b) (G.inv a) := G.one_mul _

/-- Double inverse `(a⁻¹)⁻¹ = a` in any `FiniteGroup m`. -/
theorem inv_inv {m : Nat} (G : FiniteGroup m) (a : Fin m) :
    G.inv (G.inv a) = a := by
  calc
    G.inv (G.inv a) = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul_cancel]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.inv_mul_cancel]
    _ = a := G.one_mul a

/-- Conjugation quandle `Conj(G)` of any `FiniteGroup m`, with right action `a ▷ b = b⁻¹ * a * b`
and inverse action `a ▷⁻¹ b = b * a * b⁻¹`. -/
@[expose] def toQuandle {m : Nat} (G : FiniteGroup m) : FiniteQuandle m where
  op a b := G.mul (G.mul (G.inv b) a) b
  invOp a b := G.mul (G.mul b a) (G.inv b)
  idempotent a := by
    rw [G.inv_mul_cancel, G.one_mul]
  inv_right a b := by
    rw [G.mul_assoc b (G.mul (G.mul (G.inv b) a) b) (G.inv b),
        G.mul_assoc (G.mul (G.inv b) a) b (G.inv b), G.mul_inv_cancel, G.mul_one,
        ← G.mul_assoc b (G.inv b) a, G.mul_inv_cancel, G.one_mul]
  right_inv a b := by
    rw [G.mul_assoc (G.inv b) (G.mul (G.mul b a) (G.inv b)) b,
        G.mul_assoc (G.mul b a) (G.inv b) b, G.inv_mul_cancel, G.mul_one,
        ← G.mul_assoc (G.inv b) b a, G.inv_mul_cancel, G.one_mul]
  selfDist a b c := by
    have hInv : G.inv (G.mul (G.mul (G.inv c) b) c) =
        G.mul (G.mul (G.inv c) (G.inv b)) c := by
      rw [G.inv_mul, G.inv_mul, G.inv_inv, G.mul_assoc]
    rw [hInv]
    -- Simplify RHS: ((c⁻¹ b⁻¹ c) (c⁻¹ a c)) (c⁻¹ b c) = c⁻¹ (b⁻¹ a b) c
    have hMid1 : G.mul (G.mul (G.mul (G.inv c) (G.inv b)) c) (G.mul (G.mul (G.inv c) a) c) =
        G.mul (G.mul (G.inv c) (G.mul (G.inv b) a)) c := by
      rw [G.mul_assoc (G.mul (G.inv c) (G.inv b)) c,
          ← G.mul_assoc c (G.mul (G.inv c) a) c,
          ← G.mul_assoc c (G.inv c) a, G.mul_inv_cancel, G.one_mul,
          ← G.mul_assoc (G.mul (G.inv c) (G.inv b)) a c,
          G.mul_assoc (G.inv c) (G.inv b) a]
    rw [hMid1, G.mul_assoc (G.mul (G.inv c) (G.mul (G.inv b) a)) c,
        ← G.mul_assoc c (G.mul (G.inv c) b) c,
        ← G.mul_assoc c (G.inv c) b, G.mul_inv_cancel, G.one_mul,
        ← G.mul_assoc (G.mul (G.inv c) (G.mul (G.inv b) a)) b c,
        G.mul_assoc (G.inv c) (G.mul (G.inv b) a) b]

end FiniteGroup

/-! ## Knot group homomorphisms `Hom(π₁(S³ \ c), G)` and full Markov invariance -/

/-- Exact count `|Hom(π₁(S³ \ c), G)|` of knot group homomorphisms from the Wirtinger/Artin
presentation of `π₁(S³ \ c)` into `G`. -/
@[expose] def knotGroupHomCount {m : Nat} (G : FiniteGroup m) (c : Closure) : Nat :=
  coloringCount G.toQuandle c

/-- **Full Markov invariance** of the knot group homomorphism count `|Hom(π₁(S³ \ c), G)|`
for every constructive finite group `G`. -/
theorem knotGroupHomCount_markov {m : Nat} (G : FiniteGroup m)
    {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    knotGroupHomCount G c₁ = knotGroupHomCount G c₂ :=
  coloringCount_markov G.toQuandle hEq

/-- Constructive non-equivalence certificate from distinct knot-group homomorphism counts. -/
theorem not_markovEquivalent_of_homCount_ne {m : Nat} (G : FiniteGroup m)
    {c₁ c₂ : Closure} (hNe : knotGroupHomCount G c₁ ≠ knotGroupHomCount G c₂) :
    ¬ Markov.Equivalent c₁ c₂ :=
  fun hEq => hNe (knotGroupHomCount_markov G hEq)

set_option genInjectivity false in
/-- Explicit certified homomorphism `φ : π₁(S³ \ c) → G` sending each braid meridian `x_i` to
`meridian i` and satisfying every Artin–Wirtinger relation `β_c(meridian) = meridian`. -/
structure KnotGroupHom {m : Nat} (G : FiniteGroup m) (c : Closure) where
  /-- Image of the `i`-th meridian generator `x_i`. -/
  meridian : Fin c.strands → Fin m
  /-- Proof that the tuple satisfies every Wirtinger relation `β_c(x_i) = x_i`. -/
  respectsRelations : ∀ i : Fin c.strands,
    actWord G.toQuandle c.word meridian i = meridian i

/-- Check whether two meridians of `h : KnotGroupHom G c` fail to commute in `G`, witnessing
that `π₁(S³ \ c)` is non-abelian. -/
@[expose] def KnotGroupHom.isNonAbelian {m : Nat} {G : FiniteGroup m} {c : Closure}
    (h : KnotGroupHom G c) : Prop :=
  ∃ i j : Fin c.strands, G.mul (h.meridian i) (h.meridian j) ≠ G.mul (h.meridian j) (h.meridian i)

/-- The unknot `⟨1, []⟩` admits exactly `m` knot group homomorphisms into any finite group `G`
of order `m`. -/
theorem knotGroupHomCount_unknot {m : Nat} (G : FiniteGroup m) :
    knotGroupHomCount G ⟨1, []⟩ = m :=
  coloringCount_unknot G.toQuandle

/-- **Non-abelian knot group obstructs unknottedness**: if a braid closure `c` admits any
non-abelian homomorphism `h : KnotGroupHom G c` into a finite group `G`, then `c` is not
Markov-equivalent to the unknot `⟨1, []⟩`. -/
theorem not_unknot_of_isNonAbelian {m : Nat} {G : FiniteGroup m} {c : Closure}
    (h : KnotGroupHom G c) (hNA : h.isNonAbelian) :
    ¬ Markov.Equivalent c ⟨1, []⟩ := by
  rcases hNA with ⟨i₀, j₀, hNonComm⟩
  have hPos : 0 < c.strands := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hGe : m + 1 ≤ knotGroupHomCount G c := by
    rw [← countPred_const_true (m + 1)]
    unfold knotGroupHomCount coloringCount
    let mapEl (k : Fin (m + 1)) (_ : true = true) :
        { j : Fin (m ^ c.strands) // isFixedTuple G.toQuandle c.word (decodeTuple c.strands j) = true } :=
      if hk : k.val < m then
        let a : Fin m := ⟨k.val, hk⟩
        ⟨encodeTuple c.strands (fun _ => a),
          (isFixedTuple_eq_true_iff G.toQuandle c.word _).mpr (fun i => by
            rw [actWord_congr G.toQuandle c.word (decodeTuple_encodeTuple c.strands (fun _ => a)) i,
                decodeTuple_encodeTuple c.strands (fun _ => a) i]
            exact actWord_const G.toQuandle c.word a i)⟩
      else
        ⟨encodeTuple c.strands h.meridian,
          (isFixedTuple_eq_true_iff G.toQuandle c.word _).mpr (fun i => by
            rw [actWord_congr G.toQuandle c.word (decodeTuple_encodeTuple c.strands h.meridian) i,
                decodeTuple_encodeTuple c.strands h.meridian i]
            exact h.respectsRelations i)⟩
    refine countPred_le_of_inj mapEl (fun k₁ k₂ _ _ hEq => ?_)
    dsimp only [mapEl] at hEq
    cases Nat.decLt k₁.val m with
    | isTrue h1 =>
        rw [dite_eq_left h1] at hEq
        cases Nat.decLt k₂.val m with
        | isTrue h2 =>
            rw [dite_eq_left h2] at hEq
            have hDec := congrArg (fun x => decodeTuple c.strands x ⟨0, hPos⟩) hEq
            rw [decodeTuple_encodeTuple c.strands _ ⟨0, hPos⟩,
                decodeTuple_encodeTuple c.strands _ ⟨0, hPos⟩] at hDec
            exact Fin.ext (show k₁.val = k₂.val from @congrArg (Fin m) Nat _ _ Fin.val hDec)
        | isFalse h2 =>
            rw [dite_eq_right h2] at hEq
            have hI := congrArg (fun x => decodeTuple c.strands x i₀) hEq
            have hJ := congrArg (fun x => decodeTuple c.strands x j₀) hEq
            rw [decodeTuple_encodeTuple c.strands _ i₀,
                decodeTuple_encodeTuple c.strands _ i₀] at hI
            rw [decodeTuple_encodeTuple c.strands _ j₀,
                decodeTuple_encodeTuple c.strands _ j₀] at hJ
            rw [← hI, ← hJ] at hNonComm
            exact False.elim (hNonComm rfl)
    | isFalse h1 =>
        rw [dite_eq_right h1] at hEq
        cases Nat.decLt k₂.val m with
        | isTrue h2 =>
            rw [dite_eq_left h2] at hEq
            have hI := congrArg (fun x => decodeTuple c.strands x i₀) hEq
            have hJ := congrArg (fun x => decodeTuple c.strands x j₀) hEq
            rw [decodeTuple_encodeTuple c.strands _ i₀,
                decodeTuple_encodeTuple c.strands _ i₀] at hI
            rw [decodeTuple_encodeTuple c.strands _ j₀,
                decodeTuple_encodeTuple c.strands _ j₀] at hJ
            rw [hI, hJ] at hNonComm
            exact False.elim (hNonComm rfl)
        | isFalse h2 =>
            have hk1 := k₁.isLt; have hk2 := k₂.isLt
            exact Fin.ext (by clear hNonComm; omega0)
  have hNe : knotGroupHomCount G c ≠ knotGroupHomCount G ⟨1, []⟩ := by
    rw [knotGroupHomCount_unknot G]
    clear hNonComm
    omega0
  exact not_markovEquivalent_of_homCount_ne G hNe

private theorem exists_nonComm_of_not_all {m n : Nat} (G : FiniteGroup m) (v : Fin n → Fin m) :
    (¬ ∀ i j : Fin n, G.mul (v i) (v j) = G.mul (v j) (v i)) →
    ∃ i j : Fin n, G.mul (v i) (v j) ≠ G.mul (v j) (v i) := by
  have findJ : ∀ (i : Fin n) (r : Nat), r ≤ n →
      (∀ j : Fin n, j.val < r → G.mul (v i) (v j) = G.mul (v j) (v i)) ∨
      ∃ j : Fin n, G.mul (v i) (v j) ≠ G.mul (v j) (v i) := by
    intro i r
    induction r with
    | zero => intro _; exact Or.inl (fun j hj => False.elim (Nat.not_lt_zero j.val hj))
    | succ r ih =>
        intro hr
        cases ih (Nat.le_of_succ_le hr) with
        | inr hEx => exact Or.inr hEx
        | inl hAll =>
            cases decEq (G.mul (v i) (v ⟨r, hr⟩)) (G.mul (v ⟨r, hr⟩) (v i)) with
            | isTrue hEq =>
                refine Or.inl (fun j hj => ?_)
                cases Nat.decLt j.val r with
                | isTrue hLt => exact hAll j hLt
                | isFalse hGe =>
                    have hJ : j = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega0)
                    rw [hJ]; exact hEq
            | isFalse hNe => exact Or.inr ⟨⟨r, hr⟩, hNe⟩
  have findI : ∀ (r : Nat), r ≤ n →
      (∀ i j : Fin n, i.val < r → G.mul (v i) (v j) = G.mul (v j) (v i)) ∨
      ∃ i j : Fin n, G.mul (v i) (v j) ≠ G.mul (v j) (v i) := by
    intro r
    induction r with
    | zero => intro _; exact Or.inl (fun i _ hi => False.elim (Nat.not_lt_zero i.val hi))
    | succ r ih =>
        intro hr
        cases ih (Nat.le_of_succ_le hr) with
        | inr hEx => exact Or.inr hEx
        | inl hAll =>
            cases findJ ⟨r, hr⟩ n (Nat.le_refl n) with
            | inr hEx =>
                rcases hEx with ⟨j, hj⟩
                exact Or.inr ⟨⟨r, hr⟩, j, hj⟩
            | inl hAllJ =>
                refine Or.inl (fun i j hi => ?_)
                cases Nat.decLt i.val r with
                | isTrue hLt => exact hAll i j hLt
                | isFalse hGe =>
                    have hI : i = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega0)
                    rw [hI]; exact hAllJ j j.isLt
  intro hNotAll
  cases findI n (Nat.le_refl n) with
  | inl hAll => exact False.elim (hNotAll (fun i j => hAll i j i.isLt))
  | inr hEx => exact hEx

private theorem actGenerator_comm_preserved {m n : Nat} (G : FiniteGroup m) (g : Generator n)
    (v : Fin n → Fin m) (hComm : ∀ i j : Fin n, G.mul (v i) (v j) = G.mul (v j) (v i)) :
    ∀ i j : Fin n,
      G.mul (actGenerator G.toQuandle g v i) (actGenerator G.toQuandle g v j) =
        G.mul (actGenerator G.toQuandle g v j) (actGenerator G.toQuandle g v i) := by
  have hOp : ∀ a b : Fin n, G.toQuandle.op (v a) (v b) = v a := fun a b => by
    change G.mul (G.mul (G.inv (v b)) (v a)) (v b) = v a
    rw [G.mul_assoc, hComm a b, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
  have hInv : ∀ a b : Fin n, G.toQuandle.invOp (v a) (v b) = v a := fun a b => by
    change G.mul (G.mul (v b) (v a)) (G.inv (v b)) = v a
    rw [hComm b a, G.mul_assoc, G.mul_inv_cancel, G.mul_one]
  have hPerm : ∀ i : Fin n, ∃ k : Fin n, actGenerator G.toQuandle g v i = v k := fun i => by
    unfold actGenerator
    cases g.sign with
    | positive =>
        dsimp only
        cases decEq i g.left with
        | isTrue hL => rw [ite_eq_left hL, hOp]; exact ⟨g.right, rfl⟩
        | isFalse hL =>
            rw [ite_eq_right hL]
            cases decEq i g.right with
            | isTrue hR => rw [ite_eq_left hR]; exact ⟨g.left, rfl⟩
            | isFalse hR => rw [ite_eq_right hR]; exact ⟨i, rfl⟩
    | negative =>
        dsimp only
        cases decEq i g.left with
        | isTrue hL => rw [ite_eq_left hL]; exact ⟨g.right, rfl⟩
        | isFalse hL =>
            rw [ite_eq_right hL]
            cases decEq i g.right with
            | isTrue hR => rw [ite_eq_left hR, hInv]; exact ⟨g.left, rfl⟩
            | isFalse hR => rw [ite_eq_right hR]; exact ⟨i, rfl⟩
  intro i j
  rcases hPerm i with ⟨ki, hki⟩
  rcases hPerm j with ⟨kj, hkj⟩
  rw [hki, hkj]
  exact hComm ki kj

private theorem actWord_comm_preserved {m n : Nat} (G : FiniteGroup m) :
    ∀ (w : Word n) (v : Fin n → Fin m),
      (∀ i j : Fin n, G.mul (v i) (v j) = G.mul (v j) (v i)) →
      ∀ i j : Fin n,
        G.mul (actWord G.toQuandle w v i) (actWord G.toQuandle w v j) =
          G.mul (actWord G.toQuandle w v j) (actWord G.toQuandle w v i)
  | [], _, hComm => hComm
  | g :: rest, v, hComm =>
      actWord_comm_preserved G rest (actGenerator G.toQuandle g v)
        (actGenerator_comm_preserved G g v hComm)

private theorem transport_move {m : Nat} {G : FiniteGroup m} {c₁ c₂ : Closure}
    (move : Markov.Move c₁ c₂) :
    (∀ h : KnotGroupHom G c₁, ∃ h' : KnotGroupHom G c₂, h.isNonAbelian ↔ h'.isNonAbelian) ∧
    (∀ h : KnotGroupHom G c₂, ∃ h' : KnotGroupHom G c₁, h.isNonAbelian ↔ h'.isNonAbelian) := by
  cases move with
  | artin hArtin =>
      refine ⟨fun h => ⟨⟨h.meridian, fun i =>
          (actWord_artinEquiv G.toQuandle hArtin h.meridian i).symm.trans (h.respectsRelations i)⟩,
          Iff.rfl⟩,
        fun h => ⟨⟨h.meridian, fun i =>
          (actWord_artinEquiv G.toQuandle hArtin h.meridian i).trans (h.respectsRelations i)⟩,
          Iff.rfl⟩⟩
  | conjugate conj word =>
      rename_i n
      constructor
      · intro h
        let v' := actWord G.toQuandle conj.inverse h.meridian
        have hRel : ∀ i : Fin n, actWord G.toQuandle (conj ++ word ++ conj.inverse) v' i = v' i := by
          intro i
          rw [actWord_append G.toQuandle (conj ++ word) conj.inverse]
          have hMid : ∀ x, actWord G.toQuandle (conj ++ word) v' x = h.meridian x := fun x => by
            rw [actWord_append G.toQuandle conj word v' x]
            exact (actWord_congr G.toQuandle word
              (actWord_inverse_left G.toQuandle conj h.meridian) x).trans (h.respectsRelations x)
          exact actWord_congr G.toQuandle conj.inverse hMid i
        refine ⟨⟨v', hRel⟩, ⟨fun hNA => ?_, fun hNA' => ?_⟩⟩
        · refine exists_nonComm_of_not_all G v' (fun hAll => ?_)
          rcases hNA with ⟨i, j, hNe⟩
          have hC := actWord_comm_preserved G conj v' hAll i j
          rw [actWord_inverse_left G.toQuandle conj h.meridian i,
              actWord_inverse_left G.toQuandle conj h.meridian j] at hC
          exact hNe hC
        · refine exists_nonComm_of_not_all G h.meridian (fun hAll => ?_)
          rcases hNA' with ⟨i, j, hNe⟩
          exact hNe (actWord_comm_preserved G conj.inverse h.meridian hAll i j)
      · intro h
        let v' := actWord G.toQuandle conj h.meridian
        have hRel : ∀ i : Fin n, actWord G.toQuandle word v' i = v' i := by
          intro i
          have hApply : ∀ x, actWord G.toQuandle conj.inverse (actWord G.toQuandle word v') x =
              h.meridian x := fun x => by
            have hx := h.respectsRelations x
            rw [actWord_append G.toQuandle (conj ++ word) conj.inverse h.meridian x] at hx
            exact (actWord_congr G.toQuandle conj.inverse
              (fun y => (actWord_append G.toQuandle conj word h.meridian y).symm) x).trans hx
          have hUndo := actWord_congr G.toQuandle conj hApply i
          rw [actWord_inverse_left G.toQuandle conj (actWord G.toQuandle word v') i] at hUndo
          exact hUndo
        refine ⟨⟨v', hRel⟩, ⟨fun hNA => ?_, fun hNA' => ?_⟩⟩
        · refine exists_nonComm_of_not_all G v' (fun hAll => ?_)
          rcases hNA with ⟨i, j, hNe⟩
          have hC := actWord_comm_preserved G conj.inverse v' hAll i j
          rw [actWord_inverse_right G.toQuandle conj h.meridian i,
              actWord_inverse_right G.toQuandle conj h.meridian j] at hC
          exact hNe hC
        · refine exists_nonComm_of_not_all G h.meridian (fun hAll => ?_)
          rcases hNA' with ⟨i, j, hNe⟩
          exact hNe (actWord_comm_preserved G conj h.meridian hAll i j)
  | stabilize _ hPos sign =>
      let n := c₁.strands
      let top : Fin n := ⟨n - 1, by omega0⟩
      let stabGen := Markov.stabilizeGenerator n hPos sign
      have hStabL : stabGen.left = top.castSucc := Fin.ext rfl
      have hStabR : stabGen.right = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega0)
      have hStabS : stabGen.sign = sign := rfl
      constructor
      · intro h
        let v' (s : Fin (n + 1)) : Fin m :=
          if hs : s.val < n then h.meridian ⟨s.val, hs⟩ else h.meridian top
        have hCast : ∀ i : Fin n, v' i.castSucc = h.meridian i := fun i => dite_eq_left i.isLt
        have hLast : v' (Fin.last n) = h.meridian top := dite_eq_right (Nat.lt_irrefl n)
        have hRel : ∀ s : Fin (n + 1),
            actWord G.toQuandle (Markov.stabilizeWord hPos sign c₁.word) v' s = v' s := by
          intro s
          change actWord G.toQuandle (Markov.liftWord c₁.word ++ [stabGen]) v' s = v' s
          rw [actWord_append G.toQuandle (Markov.liftWord c₁.word) [stabGen]]
          let u := actWord G.toQuandle (Markov.liftWord c₁.word) v'
          change actGenerator G.toQuandle stabGen u s = v' s
          have huOld : ∀ i : Fin n, u i.castSucc = h.meridian i := fun i =>
            ((actWord_lift G.toQuandle c₁.word v').1 i).trans
              ((actWord_congr G.toQuandle c₁.word hCast i).trans (h.respectsRelations i))
          have huLast : u (Fin.last n) = h.meridian top :=
            (actWord_lift G.toQuandle c₁.word v').2.trans hLast
          cases Nat.decLt s.val n with
          | isTrue hs =>
              let i : Fin n := ⟨s.val, hs⟩
              have hsEq : s = i.castSucc := Fin.ext rfl
              rw [hsEq, hCast i]
              cases decEq i top with
              | isTrue hTop =>
                  rw [hTop]
                  unfold actGenerator
                  rw [hStabS, hStabL, hStabR]
                  cases sign with
                  | positive =>
                      dsimp only; rw [ite_eq_left rfl, huLast, huOld top, G.toQuandle.idempotent]
                  | negative =>
                      dsimp only; rw [ite_eq_left rfl, huLast]
              | isFalse hTop =>
                  have hNotL : i.castSucc ≠ stabGen.left := fun eq =>
                    hTop (Fin.ext (by have hv := congrArg Fin.val eq; rw [hStabL] at hv; exact hv))
                  have hNotR : i.castSucc ≠ stabGen.right := fun eq => by
                    clear hTop hNotL
                    have hv := congrArg Fin.val eq; rw [hStabR] at hv
                    change i.val = n at hv; have := i.isLt; omega0
                  unfold actGenerator
                  cases stabGen.sign <;> (dsimp only; rw [ite_eq_right hNotL, ite_eq_right hNotR, huOld i])
          | isFalse hs =>
              have hsEq : s = Fin.last n := Fin.ext (by have := s.isLt; change s.val = n; omega0)
              rw [hsEq, hLast]
              have hNeLR : Fin.last n ≠ top.castSucc := by
                rw [← hStabL, ← hStabR]; exact stabGen.left_ne_right.symm
              unfold actGenerator
              rw [hStabS, hStabL, hStabR]
              cases sign with
              | positive =>
                  dsimp only; rw [ite_eq_right hNeLR, ite_eq_left rfl, huOld top]
              | negative =>
                  dsimp only
                  rw [ite_eq_right hNeLR, ite_eq_left rfl, huOld top, huLast, G.toQuandle.inv_idempotent]
        refine ⟨⟨v', hRel⟩, ⟨?_, ?_⟩⟩
        · rintro ⟨i, j, hNe⟩
          refine ⟨i.castSucc, j.castSucc, ?_⟩
          change G.mul (v' i.castSucc) (v' j.castSucc) ≠ G.mul (v' j.castSucc) (v' i.castSucc)
          rw [hCast i, hCast j]; exact hNe
        · rintro ⟨s₁, s₂, hNe⟩
          let idxOf (s : Fin (n + 1)) : Fin n := if hs : s.val < n then ⟨s.val, hs⟩ else top
          have hVal : ∀ s : Fin (n + 1), v' s = h.meridian (idxOf s) := fun s => by
            dsimp only [v', idxOf]
            cases Nat.decLt s.val n with
            | isTrue hs => rw [dite_eq_left hs, dite_eq_left hs]
            | isFalse hs => rw [dite_eq_right hs, dite_eq_right hs]
          refine ⟨idxOf s₁, idxOf s₂, ?_⟩
          change G.mul (v' s₁) (v' s₂) ≠ G.mul (v' s₂) (v' s₁) at hNe
          rw [← hVal s₁, ← hVal s₂]; exact hNe
      · intro h
        have ⟨hTopEq, hOldFix, _⟩ :=
          stab_fixed_top_eq G.toQuandle hPos sign c₁.word h.meridian h.respectsRelations
        let v : Fin n → Fin m := fun i => h.meridian i.castSucc
        refine ⟨⟨v, hOldFix⟩, ⟨?_, ?_⟩⟩
        · rintro ⟨s₁, s₂, hNe⟩
          let idxOf (s : Fin (n + 1)) : Fin n := if hs : s.val < n then ⟨s.val, hs⟩ else top
          have hVal : ∀ s : Fin (n + 1), h.meridian s = v (idxOf s) := fun s => by
            dsimp only [v, idxOf]
            cases Nat.decLt s.val n with
            | isTrue hs =>
                rw [dite_eq_left hs]
                have hsEq : s = (⟨s.val, hs⟩ : Fin n).castSucc := Fin.ext rfl
                rw [← hsEq]
            | isFalse hs =>
                rw [dite_eq_right hs]
                have hsEq : s = Fin.last n := Fin.ext (by have := s.isLt; change s.val = n; omega0)
                rw [hsEq]; exact hTopEq
          refine ⟨idxOf s₁, idxOf s₂, ?_⟩
          change G.mul (v (idxOf s₁)) (v (idxOf s₂)) ≠ G.mul (v (idxOf s₂)) (v (idxOf s₁))
          rw [← hVal s₁, ← hVal s₂]; exact hNe
        · rintro ⟨i, j, hNe⟩
          exact ⟨i.castSucc, j.castSucc, hNe⟩

private theorem transport_markov_both {m : Nat} {G : FiniteGroup m} {c₁ c₂ : Closure}
    (hEq : Markov.Equivalent c₁ c₂) :
    (∀ h : KnotGroupHom G c₁, ∃ h' : KnotGroupHom G c₂, h.isNonAbelian ↔ h'.isNonAbelian) ∧
    (∀ h : KnotGroupHom G c₂, ∃ h' : KnotGroupHom G c₁, h.isNonAbelian ↔ h'.isNonAbelian) := by
  induction hEq with
  | refl _ => exact ⟨fun h => ⟨h, Iff.rfl⟩, fun h => ⟨h, Iff.rfl⟩⟩
  | step move => exact transport_move move
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases ih1.1 h with ⟨hMid, h1⟩
        rcases ih2.1 hMid with ⟨hEnd, h2⟩
        exact ⟨hEnd, h1.trans h2⟩
      · rcases ih2.2 h with ⟨hMid, h2⟩
        rcases ih1.2 hMid with ⟨hEnd, h1⟩
        exact ⟨hEnd, h2.trans h1⟩

/-- **Markov transport of knot group homomorphisms**: any knot group homomorphism
`h : KnotGroupHom G c₁` transports along any Markov equivalence `c₁ ~_M c₂` to a homomorphism
`h' : KnotGroupHom G c₂`, preserving non-abelianness (`h.isNonAbelian ↔ h'.isNonAbelian`). -/
theorem KnotGroupHom.transport_markov {m : Nat} {G : FiniteGroup m} {c₁ c₂ : Closure}
    (hEq : Markov.Equivalent c₁ c₂) (h : KnotGroupHom G c₁) :
    ∃ h' : KnotGroupHom G c₂, h.isNonAbelian ↔ h'.isNonAbelian :=
  (transport_markov_both hEq).1 h

/-! ## Multiplicativity of quandle colorings and knot group homomorphisms under disjoint union -/

private theorem actGenerator_embedLeft_lt {m n₁ n : Nat} (Q : FiniteQuandle m)
    (h : n₁ ≤ n) (g : Generator n₁) (v : Fin n → Fin m) (i : Fin n) (hi : i.val < n₁) :
    actGenerator Q (embedGenLeft h g) v i =
      actGenerator Q g (fun j : Fin n₁ => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩) ⟨i.val, hi⟩ := by
  unfold actGenerator
  have hS : (embedGenLeft h g).sign = g.sign := rfl
  rw [hS]
  have hDecL : ∀ (a : Fin n) (ha : a.val < n₁),
      (a = (embedGenLeft h g).left) ↔ (⟨a.val, ha⟩ : Fin n₁) = g.left := fun a ha =>
    ⟨fun eq => Fin.ext (show a.val = g.index.val from congrArg Fin.val eq),
     fun eq => Fin.ext (show a.val = g.index.val from congrArg Fin.val eq)⟩
  have hDecR : ∀ (a : Fin n) (ha : a.val < n₁),
      (a = (embedGenLeft h g).right) ↔ (⟨a.val, ha⟩ : Fin n₁) = g.right := fun a ha =>
    ⟨fun eq => Fin.ext (show a.val = g.index.val + 1 from congrArg Fin.val eq),
     fun eq => Fin.ext (show a.val = g.index.val + 1 from congrArg Fin.val eq)⟩
  cases g.sign with
  | positive =>
      dsimp only
      cases decEq (⟨i.val, hi⟩ : Fin n₁) g.left with
      | isTrue hL =>
          rw [ite_eq_left ((hDecL i hi).mpr hL), ite_eq_left hL]; rfl
      | isFalse hL =>
          rw [ite_eq_right (fun eq => hL ((hDecL i hi).mp eq)), ite_eq_right hL]
          cases decEq (⟨i.val, hi⟩ : Fin n₁) g.right with
          | isTrue hR => rw [ite_eq_left ((hDecR i hi).mpr hR), ite_eq_left hR]; rfl
          | isFalse hR => rw [ite_eq_right (fun eq => hR ((hDecR i hi).mp eq)), ite_eq_right hR]
  | negative =>
      dsimp only
      cases decEq (⟨i.val, hi⟩ : Fin n₁) g.left with
      | isTrue hL =>
          rw [ite_eq_left ((hDecL i hi).mpr hL), ite_eq_left hL]; rfl
      | isFalse hL =>
          rw [ite_eq_right (fun eq => hL ((hDecL i hi).mp eq)), ite_eq_right hL]
          cases decEq (⟨i.val, hi⟩ : Fin n₁) g.right with
          | isTrue hR => rw [ite_eq_left ((hDecR i hi).mpr hR), ite_eq_left hR]; rfl
          | isFalse hR => rw [ite_eq_right (fun eq => hR ((hDecR i hi).mp eq)), ite_eq_right hR]

private theorem actGenerator_embedLeft_ge {m n₁ n : Nat} (Q : FiniteQuandle m)
    (h : n₁ ≤ n) (g : Generator n₁) (v : Fin n → Fin m) (i : Fin n) (hi : n₁ ≤ i.val) :
    actGenerator Q (embedGenLeft h g) v i = v i := by
  have hg := g.index.isLt
  have hL : i ≠ (embedGenLeft h g).left := fun eq => by
    have := congrArg Fin.val eq; change i.val = g.index.val at this; omega0
  have hR : i ≠ (embedGenLeft h g).right := fun eq => by
    clear hL
    have := congrArg Fin.val eq; change i.val = g.index.val + 1 at this; omega0
  unfold actGenerator
  cases (embedGenLeft h g).sign <;> (dsimp only; rw [ite_eq_right hL, ite_eq_right hR])

private theorem actWord_embedLeft {m n₁ n : Nat} (Q : FiniteQuandle m) (h : n₁ ≤ n) :
    ∀ (w : Word n₁) (v : Fin n → Fin m),
      (∀ (i : Fin n) (hi : i.val < n₁),
        actWord Q (embedWordLeft h w) v i =
          actWord Q w (fun j : Fin n₁ => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩) ⟨i.val, hi⟩) ∧
      (∀ (i : Fin n), n₁ ≤ i.val → actWord Q (embedWordLeft h w) v i = v i)
  | [], _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | g :: rest, v => by
      have ih := actWord_embedLeft Q h rest (actGenerator Q (embedGenLeft h g) v)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · change actWord Q (embedWordLeft h rest) (actGenerator Q (embedGenLeft h g) v) i =
          actWord Q rest (actGenerator Q g (fun j => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩))
            ⟨i.val, hi⟩
        rw [ih.1 i hi]
        exact actWord_congr Q rest (fun j => actGenerator_embedLeft_lt Q h g v
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ j.isLt) ⟨i.val, hi⟩
      · change actWord Q (embedWordLeft h rest) (actGenerator Q (embedGenLeft h g) v) i = v i
        rw [ih.2 i hi, actGenerator_embedLeft_ge Q h g v i hi]

private theorem actGenerator_embedShift_lt {m n₂ n : Nat} (Q : FiniteQuandle m)
    (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1) (g : Generator n₂)
    (v : Fin n → Fin m) (i : Fin n) (hi : i.val < offset) :
    actGenerator Q (embedGenShift offset h g) v i = v i := by
  have hL : i ≠ (embedGenShift offset h g).left := fun eq => by
    have := congrArg Fin.val eq; change i.val = g.index.val + offset at this; omega0
  have hR : i ≠ (embedGenShift offset h g).right := fun eq => by
    clear hL
    have := congrArg Fin.val eq; change i.val = g.index.val + offset + 1 at this; omega0
  unfold actGenerator
  cases (embedGenShift offset h g).sign <;> (dsimp only; rw [ite_eq_right hL, ite_eq_right hR])

private theorem actGenerator_embedShift_ge {m n₂ n : Nat} (Q : FiniteQuandle m)
    (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1) (hTop : offset + n₂ ≤ n)
    (g : Generator n₂) (v : Fin n → Fin m) (j : Fin n₂) :
    actGenerator Q (embedGenShift offset h g) v ⟨offset + j.val, by have := j.isLt; omega0⟩ =
      actGenerator Q g (fun k : Fin n₂ => v ⟨offset + k.val, by have := k.isLt; omega0⟩) j := by
  let idx : Fin n := ⟨offset + j.val, by have := j.isLt; omega0⟩
  have hDecL : idx = (embedGenShift offset h g).left ↔ j = g.left :=
    ⟨fun eq => Fin.ext (by
        have hv : offset + j.val = g.index.val + offset := congrArg Fin.val eq
        change j.val = g.index.val; omega0),
     fun eq => Fin.ext (by
        have hv : j.val = g.index.val := congrArg Fin.val eq
        change offset + j.val = g.index.val + offset; omega0)⟩
  have hDecR : idx = (embedGenShift offset h g).right ↔ j = g.right :=
    ⟨fun eq => Fin.ext (by
        have hv : offset + j.val = g.index.val + offset + 1 := congrArg Fin.val eq
        change j.val = g.index.val + 1; omega0),
     fun eq => Fin.ext (by
        have hv : j.val = g.index.val + 1 := congrArg Fin.val eq
        change offset + j.val = g.index.val + offset + 1; omega0)⟩
  have hVLeft : v (embedGenShift offset h g).left =
      v ⟨offset + g.left.val, by have := g.left.isLt; omega0⟩ :=
    congrArg v (Fin.ext (by change g.index.val + offset = offset + g.index.val; omega0))
  have hVRight : v (embedGenShift offset h g).right =
      v ⟨offset + g.right.val, by have := g.right.isLt; omega0⟩ :=
    congrArg v (Fin.ext (by change g.index.val + offset + 1 = offset + (g.index.val + 1); omega0))
  unfold actGenerator
  have hS : (embedGenShift offset h g).sign = g.sign := rfl
  rw [hS]
  cases g.sign with
  | positive =>
      dsimp only
      cases decEq j g.left with
      | isTrue hL =>
          rw [ite_eq_left (hDecL.mpr hL), ite_eq_left hL, hVLeft, hVRight]
      | isFalse hL =>
          rw [ite_eq_right (fun eq => hL (hDecL.mp eq)), ite_eq_right hL]
          cases decEq j g.right with
          | isTrue hR => rw [ite_eq_left (hDecR.mpr hR), ite_eq_left hR, hVLeft]
          | isFalse hR => rw [ite_eq_right (fun eq => hR (hDecR.mp eq)), ite_eq_right hR]
  | negative =>
      dsimp only
      cases decEq j g.left with
      | isTrue hL =>
          rw [ite_eq_left (hDecL.mpr hL), ite_eq_left hL, hVRight]
      | isFalse hL =>
          rw [ite_eq_right (fun eq => hL (hDecL.mp eq)), ite_eq_right hL]
          cases decEq j g.right with
          | isTrue hR => rw [ite_eq_left (hDecR.mpr hR), ite_eq_left hR, hVLeft, hVRight]
          | isFalse hR => rw [ite_eq_right (fun eq => hR (hDecR.mp eq)), ite_eq_right hR]

private theorem actWord_embedShift {m n₂ n : Nat} (Q : FiniteQuandle m)
    (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1) (hTop : offset + n₂ ≤ n) :
    ∀ (w : Word n₂) (v : Fin n → Fin m),
      (∀ (i : Fin n), i.val < offset → actWord Q (embedWordShift offset h w) v i = v i) ∧
      (∀ (j : Fin n₂),
        actWord Q (embedWordShift offset h w) v ⟨offset + j.val, by have := j.isLt; omega0⟩ =
          actWord Q w (fun k : Fin n₂ => v ⟨offset + k.val, by have := k.isLt; omega0⟩) j)
  | [], _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | g :: rest, v => by
      have ih := actWord_embedShift Q offset h hTop rest (actGenerator Q (embedGenShift offset h g) v)
      refine ⟨fun i hi => ?_, fun j => ?_⟩
      · change actWord Q (embedWordShift offset h rest)
            (actGenerator Q (embedGenShift offset h g) v) i = v i
        rw [ih.1 i hi, actGenerator_embedShift_lt Q offset h g v i hi]
      · change actWord Q (embedWordShift offset h rest)
            (actGenerator Q (embedGenShift offset h g) v)
            ⟨offset + j.val, by have := j.isLt; omega0⟩ =
          actWord Q rest (actGenerator Q g (fun k => v ⟨offset + k.val, by have := k.isLt; omega0⟩)) j
        rw [ih.2 j]
        exact actWord_congr Q rest (fun k => actGenerator_embedShift_ge Q offset h hTop g v k) j

private def locateInListLocal {N : Nat} (target : Fin N) :
    (xs : List (Fin N)) → target ∈ xs → { idx : Fin xs.length // xs[idx.val]'idx.isLt = target }
  | [], h => False.elim (by cases h)
  | x :: xs, h =>
      if hEq : x = target then
        ⟨⟨0, Nat.zero_lt_succ xs.length⟩, hEq⟩
      else
        have hTail : target ∈ xs := by
          cases h with
          | head => exact False.elim (hEq rfl)
          | tail _ ht => exact ht
        let sub := locateInListLocal target xs hTail
        ⟨⟨sub.1.val + 1, Nat.succ_lt_succ sub.1.isLt⟩, sub.2⟩

private theorem filter_nodup_local {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx htail => by
      have ih := filter_nodup_local (p := p) htail
      rw [Filter.filter_cons]
      cases p x with
      | false => exact ih
      | true =>
          refine List.Pairwise.cons (fun y hy => ?_) ih
          exact hx y (Filter.mem_filter.mp hy).1

private theorem nodup_getElem_inj_local {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ (i j : Fin xs.length),
      xs[i.val]'i.isLt = xs[j.val]'j.isLt → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, List.Pairwise.cons hx htail, i, j, hEq => by
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
              exact False.elim (hx (xs[j'.val]'j'.isLt) (List.getElem_mem j'.isLt) hEq)
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              exact False.elim (hx (xs[i'.val]'i'.isLt) (List.getElem_mem i'.isLt) hEq.symm)
          | succ j' =>
              exact congrArg Fin.succ (nodup_getElem_inj_local htail i' j' hEq)

private theorem locateInListLocal_eq_of_eq {N : Nat} {x : Fin N} {xs : List (Fin N)}
    (hNodup : xs.Nodup) (hx : x ∈ xs) (r : Fin xs.length) (hEq : x = xs[r.val]'r.isLt) :
    (locateInListLocal x xs hx).1 = r :=
  nodup_getElem_inj_local hNodup (locateInListLocal x xs hx).1 r
    ((locateInListLocal x xs hx).2.trans hEq)

private theorem coloringCount_strands_zero {m : Nat} (Q : FiniteQuandle m) {c : Closure}
    (h0 : c.strands = 0) : coloringCount Q c = 1 := by
  rcases c with ⟨n, w⟩
  dsimp only at h0
  subst h0
  unfold coloringCount
  have hBi : countPred (m ^ 0) (fun k => isFixedTuple Q w (decodeTuple 0 k)) =
      countPred 1 (fun _ => true) :=
    countPred_eq_of_bijection
      (fun k _ => ⟨⟨k.val, Nat.lt_of_lt_of_eq k.isLt (Nat.pow_zero m)⟩, rfl⟩)
      (fun a _ => ⟨⟨a.val, Nat.lt_of_lt_of_eq a.isLt (Nat.pow_zero m).symm⟩,
        (isFixedTuple_eq_true_iff Q w _).mpr (fun i => Fin.elim0 i)⟩)
      (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl)
  exact hBi.trans (countPred_const_true 1)

private theorem div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / b < c := by
  have hb : 0 < b := by
    cases b with
    | zero => rw [Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero a h)
    | succ _ => exact Nat.zero_lt_succ _
  cases Nat.decLt (a / b) c with
  | isTrue hLt => exact hLt
  | isFalse hGe =>
      have hMul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b (by omega0)
      have hDM := Division.mod_add_div a b
      omega0

private theorem add_mul_lt_mul {r q b c : Nat} (hr : r < b) (hq : q < c) : r + b * q < b * c := by
  have hLe : b * (q + 1) ≤ b * c := Nat.mul_le_mul_left b hq
  rw [Nat.mul_succ] at hLe
  omega0

/-- **Multiplicativity of quandle coloring counts under disjoint union**:
`coloringCount Q (c₁ ⊔ c₂) = coloringCount Q c₁ * coloringCount Q c₂`. -/
theorem coloringCount_disjointUnion {m : Nat} (Q : FiniteQuandle m) (c₁ c₂ : Closure) :
    coloringCount Q (disjointUnion c₁ c₂) = coloringCount Q c₁ * coloringCount Q c₂ := by
  cases decEq c₁.strands 0 with
  | isTrue h1 =>
      have hU : disjointUnion c₁ c₂ = c₂ := by unfold disjointUnion; rw [dite_eq_left h1]
      rw [hU, coloringCount_strands_zero Q h1, Nat.one_mul]
  | isFalse h1 =>
      cases decEq c₂.strands 0 with
      | isTrue h2 =>
          have hU : disjointUnion c₁ c₂ = c₁ := by
            unfold disjointUnion; rw [dite_eq_right h1, dite_eq_left h2]
          rw [hU, coloringCount_strands_zero Q h2, Nat.mul_one]
      | isFalse h2 =>
          let n₁ := c₁.strands
          let n₂ := c₂.strands
          let n := n₁ + n₂
          have hL : n₁ ≤ n := by omega0
          have hS : n₁ + (n₂ - 1) ≤ n - 1 := by omega0
          let w := embedWordLeft hL c₁.word ++ embedWordShift n₁ hS c₂.word
          have hU : disjointUnion c₁ c₂ = ⟨n, w⟩ := by
            unfold disjointUnion; rw [dite_eq_right h1, dite_eq_right h2]
          rw [hU]
          let p₁ : Fin (m ^ n₁) → Bool := fun k => isFixedTuple Q c₁.word (decodeTuple n₁ k)
          let p₂ : Fin (m ^ n₂) → Bool := fun k => isFixedTuple Q c₂.word (decodeTuple n₂ k)
          let xs₁ := (List.ofFn fun i : Fin (m ^ n₁) => i).filter p₁
          let xs₂ := (List.ofFn fun i : Fin (m ^ n₂) => i).filter p₂
          have hNodup1 : xs₁.Nodup :=
            filter_nodup_local (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h))
          have hNodup2 : xs₂.Nodup :=
            filter_nodup_local (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h))
          have hFixSplit : ∀ v : Fin n → Fin m,
              (∀ i : Fin n, actWord Q w v i = v i) ↔
              (∀ i : Fin n₁, actWord Q c₁.word (fun a => v ⟨a.val, by have := a.isLt; omega0⟩) i =
                  v ⟨i.val, by have := i.isLt; omega0⟩) ∧
              (∀ j : Fin n₂, actWord Q c₂.word (fun b => v ⟨n₁ + b.val, by have := b.isLt; omega0⟩) j =
                  v ⟨n₁ + j.val, by have := j.isLt; omega0⟩) := by
            intro v
            have hAct1 := actWord_embedLeft Q hL c₁.word v
            have hAct2 := actWord_embedShift Q n₁ hS (Nat.le_refl n) c₂.word
              (actWord Q (embedWordLeft hL c₁.word) v)
            constructor
            · intro hFix
              refine ⟨fun i => ?_, fun j => ?_⟩
              · have hi := hFix ⟨i.val, by have := i.isLt; omega0⟩
                rw [actWord_append Q (embedWordLeft hL c₁.word) (embedWordShift n₁ hS c₂.word) v,
                    hAct2.1 _ i.isLt, hAct1.1 _ i.isLt] at hi
                exact hi
              · have hj := hFix ⟨n₁ + j.val, by have := j.isLt; omega0⟩
                rw [actWord_append Q (embedWordLeft hL c₁.word) (embedWordShift n₁ hS c₂.word) v,
                    hAct2.2 j] at hj
                rw [actWord_congr Q c₂.word (fun k => hAct1.2 ⟨n₁ + k.val, by have := k.isLt; omega0⟩
                    (by dsimp only; omega0)) j] at hj
                exact hj
            · rintro ⟨hFix1, hFix2⟩ i
              rw [actWord_append Q (embedWordLeft hL c₁.word) (embedWordShift n₁ hS c₂.word) v]
              cases Nat.decLt i.val n₁ with
              | isTrue hi =>
                  rw [hAct2.1 i hi, hAct1.1 i hi]
                  exact hFix1 ⟨i.val, hi⟩
              | isFalse hi =>
                  let j : Fin n₂ := ⟨i.val - n₁, by have := i.isLt; omega0⟩
                  have hiEq : i = ⟨n₁ + j.val, by have := j.isLt; omega0⟩ :=
                    Fin.ext (by dsimp only [j]; omega0)
                  rw [hiEq, hAct2.2 j,
                      actWord_congr Q c₂.word (fun k => hAct1.2 ⟨n₁ + k.val, by have := k.isLt; omega0⟩
                        (by dsimp only; omega0)) j]
                  exact hFix2 j
          let glue (v₁ : Fin n₁ → Fin m) (v₂ : Fin n₂ → Fin m) (i : Fin n) : Fin m :=
            if hi : i.val < n₁ then v₁ ⟨i.val, hi⟩
            else v₂ ⟨i.val - n₁, by have := i.isLt; omega0⟩
          have hGlueL (v₁ : Fin n₁ → Fin m) (v₂ : Fin n₂ → Fin m) (a : Fin n₁) :
              glue v₁ v₂ ⟨a.val, by have := a.isLt; omega0⟩ = v₁ a := dite_eq_left a.isLt
          have hGlueR (v₁ : Fin n₁ → Fin m) (v₂ : Fin n₂ → Fin m) (b : Fin n₂) :
              glue v₁ v₂ ⟨n₁ + b.val, by have := b.isLt; omega0⟩ = v₂ b := by
            dsimp only [glue]
            rw [dite_eq_right (by omega0 : ¬ n₁ + b.val < n₁)]
            exact congrArg v₂ (Fin.ext (by dsimp only; omega0))
          let fwd (idx : Fin (xs₁.length * xs₂.length)) (_ : true = true) :
              { k : Fin (m ^ n) // isFixedTuple Q w (decodeTuple n k) = true } :=
            have hPos1 : 0 < xs₁.length := by
              cases hZ : xs₁.length with
              | zero =>
                  have hLt : idx.val < 0 :=
                    Nat.lt_of_lt_of_eq idx.isLt (by rw [hZ, Nat.zero_mul])
                  exact False.elim (Nat.not_lt_zero idx.val hLt)
              | succ _ => exact Nat.zero_lt_succ _
            let r : Fin xs₁.length := ⟨idx.val % xs₁.length, Nat.mod_lt idx.val hPos1⟩
            let q : Fin xs₂.length := ⟨idx.val / xs₁.length, div_lt_of_lt_mul idx.isLt⟩
            let k₁ := xs₁[r.val]'r.isLt
            let k₂ := xs₂[q.val]'q.isLt
            let v := glue (decodeTuple n₁ k₁) (decodeTuple n₂ k₂)
            ⟨encodeTuple n v, (isFixedTuple_eq_true_iff Q w _).mpr (by
              have hp1 : p₁ k₁ = true := (Filter.mem_filter.mp (List.getElem_mem r.isLt)).2
              have hp2 : p₂ k₂ = true := (Filter.mem_filter.mp (List.getElem_mem q.isLt)).2
              have hF1 := (isFixedTuple_eq_true_iff Q c₁.word (decodeTuple n₁ k₁)).mp hp1
              have hF2 := (isFixedTuple_eq_true_iff Q c₂.word (decodeTuple n₂ k₂)).mp hp2
              intro i
              rw [actWord_congr Q w (decodeTuple_encodeTuple n v) i, decodeTuple_encodeTuple n v i]
              refine ((hFixSplit v).mpr ⟨fun a => ?_, fun b => ?_⟩) i
              · dsimp only [v]; rw [actWord_congr Q c₁.word (hGlueL _ _) a, hGlueL]; exact hF1 a
              · dsimp only [v]; rw [actWord_congr Q c₂.word (hGlueR _ _) b, hGlueR]; exact hF2 b)⟩
          let bwd (k : Fin (m ^ n)) (hk : isFixedTuple Q w (decodeTuple n k) = true) :
              { idx : Fin (xs₁.length * xs₂.length) // true = true } :=
            let v := decodeTuple n k
            have hSplit := (hFixSplit v).mp ((isFixedTuple_eq_true_iff Q w v).mp hk)
            let k₁ := encodeTuple n₁ (fun a : Fin n₁ => v ⟨a.val, by have := a.isLt; omega0⟩)
            let k₂ := encodeTuple n₂ (fun b : Fin n₂ => v ⟨n₁ + b.val, by have := b.isLt; omega0⟩)
            have hp1 : p₁ k₁ = true := (isFixedTuple_eq_true_iff Q c₁.word _).mpr (fun a => by
              rw [actWord_congr Q c₁.word (decodeTuple_encodeTuple n₁ _) a,
                  decodeTuple_encodeTuple n₁ _ a]
              exact hSplit.1 a)
            have hp2 : p₂ k₂ = true := (isFixedTuple_eq_true_iff Q c₂.word _).mpr (fun b => by
              rw [actWord_congr Q c₂.word (decodeTuple_encodeTuple n₂ _) b,
                  decodeTuple_encodeTuple n₂ _ b]
              exact hSplit.2 b)
            have hM1 : k₁ ∈ xs₁ :=
              Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨k₁, rfl⟩, hp1⟩
            have hM2 : k₂ ∈ xs₂ :=
              Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨k₂, rfl⟩, hp2⟩
            let r := (locateInListLocal k₁ xs₁ hM1).1
            let q := (locateInListLocal k₂ xs₂ hM2).1
            ⟨⟨r.val + xs₁.length * q.val, add_mul_lt_mul r.isLt q.isLt⟩, rfl⟩
          have hBi : countPred (xs₁.length * xs₂.length) (fun _ => true) =
              countPred (m ^ n) (fun k => isFixedTuple Q w (decodeTuple n k)) := by
            refine countPred_eq_of_bijection fwd bwd (fun idx hTrue => ?_) (fun k hk => ?_)
            · apply Fin.ext
              dsimp only [bwd]
              have hPos1 : 0 < xs₁.length := by
                cases hZ : xs₁.length with
                | zero =>
                    have hLt : idx.val < 0 :=
                      Nat.lt_of_lt_of_eq idx.isLt (by rw [hZ, Nat.zero_mul])
                    exact False.elim (Nat.not_lt_zero idx.val hLt)
                | succ _ => exact Nat.zero_lt_succ _
              let r₀ : Fin xs₁.length := ⟨idx.val % xs₁.length, Nat.mod_lt idx.val hPos1⟩
              let q₀ : Fin xs₂.length := ⟨idx.val / xs₁.length, div_lt_of_lt_mul idx.isLt⟩
              have hFwdVal : (fwd idx hTrue).1 = encodeTuple n
                  (glue (decodeTuple n₁ (xs₁[r₀.val]'r₀.isLt))
                        (decodeTuple n₂ (xs₂[q₀.val]'q₀.isLt))) := rfl
              have hK1 : encodeTuple n₁ (fun a => decodeTuple n (fwd idx hTrue).1
                  ⟨a.val, by have := a.isLt; omega0⟩) = xs₁[r₀.val]'r₀.isLt :=
                (encodeTuple_congr n₁ _ _ (fun a => by
                  rw [hFwdVal, decodeTuple_encodeTuple n, hGlueL])).trans
                  (encodeTuple_decodeTuple n₁ (xs₁[r₀.val]'r₀.isLt))
              have hK2 : encodeTuple n₂ (fun b => decodeTuple n (fwd idx hTrue).1
                  ⟨n₁ + b.val, by have := b.isLt; omega0⟩) = xs₂[q₀.val]'q₀.isLt :=
                (encodeTuple_congr n₂ _ _ (fun b => by
                  rw [hFwdVal, decodeTuple_encodeTuple n, hGlueR])).trans
                  (encodeTuple_decodeTuple n₂ (xs₂[q₀.val]'q₀.isLt))
              rw [locateInListLocal_eq_of_eq hNodup1 _ r₀ hK1,
                  locateInListLocal_eq_of_eq hNodup2 _ q₀ hK2]
              exact Division.mod_add_div idx.val xs₁.length
            · dsimp only [fwd, bwd]
              let v := decodeTuple n k
              let k₁ := encodeTuple n₁ (fun a : Fin n₁ => v ⟨a.val, by have := a.isLt; omega0⟩)
              let k₂ := encodeTuple n₂ (fun b : Fin n₂ => v ⟨n₁ + b.val, by have := b.isLt; omega0⟩)
              have hSplit := (hFixSplit v).mp ((isFixedTuple_eq_true_iff Q w v).mp hk)
              have hp1 : p₁ k₁ = true := (isFixedTuple_eq_true_iff Q c₁.word _).mpr (fun a => by
                rw [actWord_congr Q c₁.word (decodeTuple_encodeTuple n₁ _) a,
                    decodeTuple_encodeTuple n₁ _ a]
                exact hSplit.1 a)
              have hp2 : p₂ k₂ = true := (isFixedTuple_eq_true_iff Q c₂.word _).mpr (fun b => by
                rw [actWord_congr Q c₂.word (decodeTuple_encodeTuple n₂ _) b,
                    decodeTuple_encodeTuple n₂ _ b]
                exact hSplit.2 b)
              have hM1 : k₁ ∈ xs₁ := Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨k₁, rfl⟩, hp1⟩
              have hM2 : k₂ ∈ xs₂ := Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨k₂, rfl⟩, hp2⟩
              let r := (locateInListLocal k₁ xs₁ hM1).1
              let q := (locateInListLocal k₂ xs₂ hM2).1
              have hPos1 : 0 < xs₁.length := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
              have hMod : (r.val + xs₁.length * q.val) % xs₁.length = r.val := by
                have hDM := Division.mod_add_div (r.val + xs₁.length * q.val) xs₁.length
                have hLt := Nat.mod_lt (r.val + xs₁.length * q.val) hPos1
                have hQEq : (r.val + xs₁.length * q.val) / xs₁.length = q.val := by
                  cases Nat.decLt ((r.val + xs₁.length * q.val) / xs₁.length) q.val with
                  | isTrue hLtQ =>
                      have hMul := Nat.mul_le_mul_left xs₁.length
                        (show (r.val + xs₁.length * q.val) / xs₁.length + 1 ≤ q.val by omega0)
                      rw [Nat.mul_succ] at hMul; omega0
                  | isFalse hGeQ =>
                      cases Nat.decLt q.val ((r.val + xs₁.length * q.val) / xs₁.length) with
                      | isTrue hGtQ =>
                          have hMul := Nat.mul_le_mul_left xs₁.length
                            (show q.val + 1 ≤ (r.val + xs₁.length * q.val) / xs₁.length by omega0)
                          rw [Nat.mul_succ] at hMul; have := r.isLt; omega0
                      | isFalse hLeQ => omega0
                rw [hQEq] at hDM; omega0
              have hDiv : (r.val + xs₁.length * q.val) / xs₁.length = q.val := by
                have hDM := Division.mod_add_div (r.val + xs₁.length * q.val) xs₁.length
                rw [hMod] at hDM
                exact Nat.eq_of_mul_eq_mul_left hPos1 (by omega0)
              have hE1 : xs₁[(r.val + xs₁.length * q.val) % xs₁.length]'(Nat.mod_lt _ hPos1) = k₁ := by
                have hIdx : (⟨(r.val + xs₁.length * q.val) % xs₁.length,
                    Nat.mod_lt _ hPos1⟩ : Fin xs₁.length) = r := Fin.ext hMod
                exact (congrArg (fun idx : Fin xs₁.length => xs₁[idx.val]'idx.isLt) hIdx).trans
                  (locateInListLocal k₁ xs₁ hM1).2
              have hE2 : xs₂[(r.val + xs₁.length * q.val) / xs₁.length]'(div_lt_of_lt_mul
                  (add_mul_lt_mul r.isLt q.isLt)) = k₂ := by
                have hIdx : (⟨(r.val + xs₁.length * q.val) / xs₁.length,
                    div_lt_of_lt_mul (add_mul_lt_mul r.isLt q.isLt)⟩ : Fin xs₂.length) = q :=
                  Fin.ext hDiv
                exact (congrArg (fun idx : Fin xs₂.length => xs₂[idx.val]'idx.isLt) hIdx).trans
                  (locateInListLocal k₂ xs₂ hM2).2
              have hEq : encodeTuple n (glue
                    (decodeTuple n₁ (xs₁[(r.val + xs₁.length * q.val) % xs₁.length]'(Nat.mod_lt _ hPos1)))
                    (decodeTuple n₂ (xs₂[(r.val + xs₁.length * q.val) / xs₁.length]'(div_lt_of_lt_mul
                      (add_mul_lt_mul r.isLt q.isLt))))) =
                  encodeTuple n v :=
                encodeTuple_congr n _ _ (fun i => by
                  rw [hE1, hE2]
                  dsimp only [glue]
                  cases Nat.decLt i.val n₁ with
                  | isTrue hi =>
                      rw [dite_eq_left hi, decodeTuple_encodeTuple n₁]
                  | isFalse hi =>
                      rw [dite_eq_right hi, decodeTuple_encodeTuple n₂]
                      exact congrArg v (Fin.ext (by dsimp only; omega0)))
              exact hEq.trans (encodeTuple_decodeTuple n k)
          have hCount : coloringCount Q ⟨n, w⟩ = xs₁.length * xs₂.length :=
            hBi.symm.trans (countPred_const_true (xs₁.length * xs₂.length))
          exact hCount

/-- **Multiplicativity of knot group homomorphism counts under disjoint union**:
`|Hom(π₁(S³ \ (c₁ ⊔ c₂)), G)| = |Hom(π₁(S³ \ c₁), G)| · |Hom(π₁(S³ \ c₂), G)|`. -/
theorem knotGroupHomCount_disjointUnion {m : Nat} (G : FiniteGroup m) (c₁ c₂ : Closure) :
    knotGroupHomCount G (disjointUnion c₁ c₂) =
      knotGroupHomCount G c₁ * knotGroupHomCount G c₂ :=
  coloringCount_disjointUnion G.toQuandle c₁ c₂

/-! ## Explicit finite groups (`S₃`, `A₄`) and conjugacy-class quandles (`S₄`, `A₅`) -/

/-- Direct structural list lookup (avoids `GetElem?` / `Option` overhead in kernel reduction). -/
@[expose] def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: rest, k + 1 => listGetD d rest k

/-- Bounded table lookup helper on `List Nat` for finite group and quandle tables. -/
@[expose] def tableAt (m : Nat) (hPos : 0 < m) (tbl : List (List Nat)) (a b : Fin m) : Fin m :=
  let v := listGetD 0 (listGetD [] tbl a.val) b.val
  if hv : v < m then ⟨v, hv⟩ else ⟨0, hPos⟩

/-- Bounded 1D table lookup helper on `List Nat` for group inverse tables. -/
@[expose] def vecAt (m : Nat) (hPos : 0 < m) (vec : List Nat) (a : Fin m) : Fin m :=
  let v := listGetD 0 vec a.val
  if hv : v < m then ⟨v, hv⟩ else ⟨0, hPos⟩

/-- Multiplication table of the symmetric group `S₃` (`|S₃| = 6`). -/
@[expose] def s3MulTable : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5],
   [1, 0, 4, 5, 2, 3],
   [2, 3, 0, 1, 5, 4],
   [3, 2, 5, 4, 0, 1],
   [4, 5, 1, 0, 3, 2],
   [5, 4, 3, 2, 1, 0]]

/-- Inverse table of `S₃`. -/
@[expose] def s3InvTable : List Nat := [0, 1, 2, 4, 3, 5]

/-- Constructive symmetric group `S₃` (`|S₃| = 6`) with kernel-verified group axioms. -/
@[expose] def s3Group : FiniteGroup 6 where
  one := ⟨0, by decide⟩
  mul a b := tableAt 6 (by decide) s3MulTable a b
  inv a := vecAt 6 (by decide) s3InvTable a
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  mul_inv_cancel := by decide +kernel
  inv_mul_cancel := by decide +kernel

/-- Multiplication table of the alternating group `A₄` (`|A₄| = 12`). -/
@[expose] def a4MulTable : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [1, 2, 0, 6, 8, 7, 9, 11, 10, 3, 4, 5],
   [2, 0, 1, 9, 10, 11, 3, 5, 4, 6, 8, 7],
   [3, 5, 4, 0, 2, 1, 10, 9, 11, 7, 6, 8],
   [4, 3, 5, 7, 6, 8, 0, 1, 2, 10, 11, 9],
   [5, 4, 3, 10, 11, 9, 7, 8, 6, 0, 2, 1],
   [6, 7, 8, 1, 0, 2, 4, 3, 5, 11, 9, 10],
   [7, 8, 6, 4, 5, 3, 11, 10, 9, 1, 0, 2],
   [8, 6, 7, 11, 9, 10, 1, 2, 0, 4, 5, 3],
   [9, 11, 10, 2, 1, 0, 8, 6, 7, 5, 3, 4],
   [10, 9, 11, 5, 3, 4, 2, 0, 1, 8, 7, 6],
   [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

/-- Inverse table of `A₄`. -/
@[expose] def a4InvTable : List Nat := [0, 2, 1, 3, 6, 9, 4, 10, 8, 5, 7, 11]

/-- Constructive alternating group `A₄` (`|A₄| = 12`) with kernel-verified group axioms. -/
@[expose] def a4Group : FiniteGroup 12 where
  one := ⟨0, by decide⟩
  mul a b := tableAt 12 (by decide) a4MulTable a b
  inv a := vecAt 12 (by decide) a4InvTable a
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  mul_inv_cancel := by decide +kernel
  inv_mul_cancel := by decide +kernel

/-- Conjugation table `a ▷ b = b⁻¹ a b` on the 6 transpositions of `S₄` (involutory). -/
@[expose] def s4TransTable : List (List Nat) :=
  [[0, 2, 1, 0, 5, 4],
   [2, 1, 0, 4, 3, 1],
   [1, 0, 2, 5, 2, 3],
   [3, 4, 5, 3, 1, 2],
   [5, 3, 4, 1, 4, 0],
   [4, 5, 3, 2, 0, 5]]

/-- Conjugation quandle of the 6 transpositions in `S₄` (octahedral/involutory quandle). -/
@[expose] def s4TranspositionQuandle : FiniteQuandle 6 where
  op a b := tableAt 6 (by decide) s4TransTable a b
  invOp a b := tableAt 6 (by decide) s4TransTable a b
  idempotent := by decide +kernel
  inv_right := by decide +kernel
  right_inv := by decide +kernel
  selfDist := by decide +kernel

/-- Right conjugation table `a ▷ b = b⁻¹ a b` on the 12-element 5-cycle conjugacy class `C₅ ⊂ A₅`. -/
@[expose] def a5Class5OpTable : List (List Nat) :=
  [[0, 10, 11, 11, 10, 4, 4, 6, 3, 0, 3, 6],
   [5, 1, 4, 1, 6, 9, 5, 8, 4, 8, 6, 9],
   [8, 7, 2, 10, 9, 3, 2, 3, 9, 7, 8, 10],
   [10, 3, 7, 3, 2, 0, 10, 11, 7, 11, 2, 0],
   [6, 8, 0, 6, 4, 8, 1, 4, 10, 10, 0, 1],
   [7, 6, 1, 9, 11, 5, 11, 9, 6, 1, 5, 7],
   [11, 4, 6, 5, 0, 1, 6, 1, 0, 4, 11, 5],
   [2, 11, 9, 2, 7, 11, 3, 7, 5, 5, 9, 3],
   [1, 9, 10, 4, 1, 2, 9, 10, 8, 2, 4, 8],
   [9, 5, 8, 8, 5, 7, 7, 2, 1, 9, 1, 2],
   [4, 2, 3, 0, 8, 10, 8, 0, 2, 3, 10, 4],
   [3, 0, 5, 7, 3, 6, 0, 5, 11, 6, 7, 11]]

/-- Inverse conjugation table `a ▷⁻¹ b = b a b⁻¹` on the 12-element 5-cycle class `C₅ ⊂ A₅`. -/
@[expose] def a5Class5InvTable : List (List Nat) :=
  [[0, 11, 4, 10, 6, 3, 11, 10, 6, 0, 4, 3],
   [8, 1, 5, 1, 8, 6, 4, 6, 9, 5, 9, 4],
   [7, 10, 2, 7, 3, 8, 2, 9, 10, 8, 3, 9],
   [11, 3, 10, 3, 11, 2, 7, 2, 0, 10, 0, 7],
   [10, 6, 1, 8, 4, 0, 0, 4, 1, 6, 8, 10],
   [1, 9, 11, 6, 9, 5, 1, 11, 7, 7, 5, 6],
   [4, 5, 6, 4, 1, 11, 6, 0, 5, 11, 1, 0],
   [5, 2, 3, 11, 7, 9, 9, 7, 3, 2, 11, 5],
   [2, 4, 9, 9, 10, 4, 10, 1, 8, 1, 2, 8],
   [9, 8, 7, 5, 2, 1, 8, 5, 2, 9, 7, 1],
   [3, 0, 8, 2, 0, 10, 3, 8, 4, 4, 10, 2],
   [6, 7, 0, 0, 5, 7, 5, 3, 11, 3, 6, 11]]

/-- **Icosahedral 5-cycle conjugation quandle** `C₅ ⊂ A₅` of order 12, whose coloring count
is a full Markov invariant counting meridian-preserving knot group homomorphisms into the
simple alternating group `A₅` (detecting the determinant-1 Poincaré knot `T(3, 5) = 10_{124}`). -/
@[expose] def a5Class5Quandle : FiniteQuandle 12 where
  op a b := tableAt 12 (by decide) a5Class5OpTable a b
  invOp a b := tableAt 12 (by decide) a5Class5InvTable a b
  idempotent := by decide +kernel
  inv_right := by decide +kernel
  right_inv := by decide +kernel
  selfDist := by decide +kernel

end

end Purelib.Topology.Knot.Group.Wirtinger
