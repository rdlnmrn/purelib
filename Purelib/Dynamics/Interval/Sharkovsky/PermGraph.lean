module

public import Purelib.Data.Function.Iterate
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Permutation covering graphs, finite BFS, and Stefan-spiral back-edges

Pure finite combinatorics on a single-cycle permutation `perm : Fin m → Fin m`
and its induced interval adjacency `permAdj perm : Fin (m - 1) → Fin (m - 1) → Bool`,
shared by both real-channel and purely rational Sharkovsky constructions.
-/

public section
namespace Purelib.Dynamics.Interval.Sharkovsky

open Purelib.Data.Function (iterateMap)

/-! ### Finite `Fin` quantifiers, pigeonhole, and pure BFS -/

/-- Executable existential quantifier over `Fin n` by structural recursion. -/
def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => p i.castSucc)

/-- Extract a witness from `anyFin n p = true`. -/
def findFin : (n : Nat) → (p : Fin n → Bool) → anyFin n p = true →
    { i : Fin n // p i = true }
  | 0, _, h => nomatch h
  | n + 1, p, h =>
    match hTop : p ⟨n, Nat.lt_succ_self n⟩ with
    | true => ⟨⟨n, Nat.lt_succ_self n⟩, hTop⟩
    | false =>
      have hRest : anyFin n (fun i => p i.castSucc) = true := by
        dsimp only [anyFin] at h
        rw [hTop] at h
        exact h
      let ⟨i, hi⟩ := findFin n (fun i => p i.castSucc) hRest
      ⟨i.castSucc, hi⟩

/-- Soundness of `anyFin`: if `p i = true` then `anyFin n p = true`. -/
theorem anyFin_of_true : {n : Nat} → {p : Fin n → Bool} →
    (i : Fin n) → p i = true → anyFin n p = true
  | 0, _, i, _ => nomatch i
  | n + 1, p, i, hi => by
    dsimp only [anyFin]
    by_cases hEq : i.val = n
    · have hI : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
      rw [hI] at hi
      rw [hi]; rfl
    · have hLt : i.val < n := by omega0
      have hI : i = (⟨i.val, hLt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hI] at hi
      have hRec := anyFin_of_true (p := fun j : Fin n => p j.castSucc) ⟨i.val, hLt⟩ hi
      rw [hRec, Bool.or_true]

/-- Completeness of `anyFin`: if `anyFin n p = false` then `p i = false` for all `i`. -/
theorem eq_false_of_anyFin_false {n : Nat} {p : Fin n → Bool}
    (hFalse : anyFin n p = false) (i : Fin n) : p i = false := by
  cases h : p i with
  | false => rfl
  | true =>
    have hT := anyFin_of_true i h
    rw [hFalse] at hT
    nomatch hT

/-- Constructive finite pigeonhole: an injection `Fin a → Fin b` implies `a ≤ b`. -/
theorem injective_fin_le : {a b : Nat} → (f : Fin a → Fin b) →
    (∀ i j, f i = f j → i = j) → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => nomatch f ⟨0, Nat.zero_lt_succ a⟩
  | a + 1, b + 1, f, hInj => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let g : Fin a → Fin b := fun i =>
      if hLt : (f i.castSucc).val < (f last).val then
        ⟨(f i.castSucc).val, by have := (f last).isLt; omega0⟩
      else
        ⟨(f i.castSucc).val - 1, by
          have hNe : f i.castSucc ≠ f last := fun h => by
            have hEq := hInj i.castSucc last h
            have hVal : i.val = a := congrArg (fun u : Fin (a + 1) => u.val) hEq
            omega0
          have hNeVal : (f i.castSucc).val ≠ (f last).val := fun h => hNe (Fin.ext h)
          have hBound := (f i.castSucc).isLt
          omega0⟩
    have hGInj : ∀ i j : Fin a, g i = g j → i = j := fun i j hEq => by
      have hVal : (g i).val = (g j).val := congrArg (fun u : Fin b => u.val) hEq
      have hNeI : (f i.castSucc).val ≠ (f last).val := fun h => by
        have hE := hInj i.castSucc last (Fin.ext h)
        have hV : i.val = a := congrArg (fun u : Fin (a + 1) => u.val) hE
        omega0
      have hNeJ : (f j.castSucc).val ≠ (f last).val := fun h => by
        have hE := hInj j.castSucc last (Fin.ext h)
        have hV : j.val = a := congrArg (fun u : Fin (a + 1) => u.val) hE
        omega0
      dsimp only [g] at hVal
      split at hVal <;> split at hVal
      · dsimp only at hVal
        have hF : f i.castSucc = f j.castSucc := Fin.ext hVal
        exact Fin.ext (congrArg (fun u : Fin (a + 1) => u.val) (hInj i.castSucc j.castSucc hF))
      · dsimp only at hVal; exfalso; omega0
      · dsimp only at hVal; exfalso; omega0
      · dsimp only at hVal
        have hF : f i.castSucc = f j.castSucc := Fin.ext (by omega0)
        exact Fin.ext (congrArg (fun u : Fin (a + 1) => u.val) (hInj i.castSucc j.castSucc hF))
    exact Nat.succ_le_succ (injective_fin_le g hGInj)

/-- Constructive finite surjectivity: an injection `Fin n → Fin n` is surjective. -/
theorem surjective_of_injective_fin {n : Nat} (f : Fin n → Fin n)
    (hInj : ∀ i j, f i = f j → i = j) (y : Fin n) : ∃ x : Fin n, f x = y := by
  by_cases hHit : anyFin n (fun x => decide (f x = y)) = true
  · let ⟨x, hx⟩ := findFin n _ hHit
    exact ⟨x, of_decide_eq_true hx⟩
  · exfalso
    have hF : anyFin n (fun x => decide (f x = y)) = false := by
      cases hB : anyFin n (fun x => decide (f x = y))
      · rfl
      · exact False.elim (hHit hB)
    have hMiss : ∀ x : Fin n, f x ≠ y := fun x hEq => by
      have h0 := eq_false_of_anyFin_false hF x
      rw [decide_eq_true hEq] at h0
      nomatch h0
    cases n with
    | zero => exact nomatch y
    | succ n' =>
      let g : Fin (n' + 1) → Fin n' := fun x =>
        if hLt : (f x).val < y.val then
          ⟨(f x).val, by have := y.isLt; omega0⟩
        else
          ⟨(f x).val - 1, by
            have hNeVal : (f x).val ≠ y.val := fun h => hMiss x (Fin.ext h)
            have hLtN := (f x).isLt
            omega0⟩
      have hLe : n' + 1 ≤ n' := injective_fin_le g (fun i j hEq => by
        have hV : (g i).val = (g j).val := congrArg (fun u : Fin n' => u.val) hEq
        have hNeI : (f i).val ≠ y.val := fun h => hMiss i (Fin.ext h)
        have hNeJ : (f j).val ≠ y.val := fun h => hMiss j (Fin.ext h)
        dsimp only [g] at hV
        split at hV <;> split at hV
        · dsimp only at hV; exact hInj i j (Fin.ext hV)
        · dsimp only at hV; exfalso; omega0
        · dsimp only at hV; exfalso; omega0
        · dsimp only at hV; exact hInj i j (Fin.ext (by omega0)))
      omega0

/-- Pure BFS reachability within `d` steps from `c` in a directed graph on `Fin k`. -/
def reachableIn {k : Nat} (adj : Fin k → Fin k → Bool) (c : Fin k) :
    Nat → Fin k → Bool
  | 0, v => decide (v = c)
  | d + 1, v =>
    reachableIn adj c d v || anyFin k (fun u => reachableIn adj c d u && adj u v)

/-- Monotonicity of `reachableIn` in depth. -/
theorem reachableIn_succ {k : Nat} (adj : Fin k → Fin k → Bool) (c : Fin k)
    (d : Nat) (v : Fin k) (h : reachableIn adj c d v = true) :
    reachableIn adj c (d + 1) v = true := by
  dsimp only [reachableIn]
  rw [h, Bool.true_or]

/-- Extending reachability by one directed edge. -/
theorem reachableIn_step {k : Nat} (adj : Fin k → Fin k → Bool) (c : Fin k)
    (d : Nat) {u v : Fin k} (hu : reachableIn adj c d u = true) (hEdge : adj u v = true) :
    reachableIn adj c (d + 1) v = true := by
  dsimp only [reachableIn]
  have hAny : anyFin k (fun w => reachableIn adj c d w && adj w v) = true :=
    anyFin_of_true u (by rw [hu, hEdge]; rfl)
  rw [hAny, Bool.or_true]

/-- Find the least depth `d ≤ bound` where `p d = true`. -/
def leastTrue (p : Nat → Bool) : (bound : Nat) →
    (∃ d ≤ bound, p d = true) → { d : Nat // d ≤ bound ∧ p d = true ∧ ∀ t < d, p t = false }
  | 0, hEx =>
    have h0 : p 0 = true := by
      rcases hEx with ⟨d, hd, hp⟩
      exact (Nat.le_zero.mp hd) ▸ hp
    ⟨0, Nat.le_refl 0, h0, fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
  | bound + 1, hEx =>
    if hLower : anyFin (bound + 1) (fun i => p i.val) = true then
      let ⟨i, hi⟩ := findFin (bound + 1) (fun i => p i.val) hLower
      let ⟨d, hdLe, hdTrue, hdMin⟩ := leastTrue p bound ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩
      ⟨d, Nat.le_succ_of_le hdLe, hdTrue, hdMin⟩
    else
      have hFalseAll : ∀ t < bound + 1, p t = false := fun t ht => by
        have hF : anyFin (bound + 1) (fun i => p i.val) = false := by
          cases hB : anyFin (bound + 1) (fun i => p i.val)
          · rfl
          · exact False.elim (hLower hB)
        exact eq_false_of_anyFin_false hF ⟨t, ht⟩
      have hTop : p (bound + 1) = true := by
        rcases hEx with ⟨d, hd, hp⟩
        by_cases hEq : d = bound + 1
        · exact hEq ▸ hp
        · have hF := hFalseAll d (Nat.lt_of_le_of_ne hd hEq)
          rw [hF] at hp
          nomatch hp
      ⟨bound + 1, Nat.le_refl _, hTop, hFalseAll⟩

set_option genInjectivity false in
/-- A shortest non-trivial return cycle `c = v_0 → v_1 → ... → v_{len-1} → c` in a finite graph. -/
structure ShortestReturnCycle {k : Nat} (adj : Fin k → Fin k → Bool) (c : Fin k) where
  /-- Length `L` of the return cycle. -/
  len : Nat
  /-- Lower bound `2 ≤ len`. -/
  twoLe : 2 ≤ len
  /-- Upper bound `len ≤ k`. -/
  lenLe : len ≤ k
  /-- Vertex sequence `v_0, …, v_{len-1}` of the cycle. -/
  vert : Fin len → Fin k
  /-- The cycle starts at `c`. -/
  start_eq : vert ⟨0, by omega0⟩ = c
  /-- Consecutive vertices are adjacent. -/
  edge_step : (i : Fin len) → (hi : i.val + 1 < len) → adj (vert i) (vert ⟨i.val + 1, hi⟩) = true
  /-- Closing edge from `v_{len-1}` back to `c`. -/
  edge_close : adj (vert ⟨len - 1, by omega0⟩) c = true
  /-- All vertices in the cycle are pairwise distinct. -/
  distinct : ∀ i j : Fin len, vert i = vert j → i = j
  /-- No forward shortcut edges skipping at least one vertex. -/
  no_shortcut : ∀ (i j : Fin len), i.val + 2 ≤ j.val → adj (vert i) (vert j) = false
  /-- No early return edge to `c` before the final vertex. -/
  no_early_return : ∀ (i : Fin len), 1 ≤ i.val → i.val + 1 < len → adj (vert i) c = false

/-- Backtrack a shortest path from `c` to `v` of exact depth `d`. -/
def buildShortestPath {k : Nat} (adj : Fin k → Fin k → Bool) (c : Fin k) :
    (d : Nat) → (v : Fin k) →
    reachableIn adj c d v = true →
    (∀ t < d, reachableIn adj c t v = false) →
    { path : Fin (d + 1) → Fin k //
      path ⟨0, Nat.zero_lt_succ d⟩ = c ∧
      path ⟨d, Nat.lt_succ_self d⟩ = v ∧
      (∀ (i : Nat) (hi : i < d), adj (path ⟨i, by omega0⟩) (path ⟨i + 1, by omega0⟩) = true) ∧
      (∀ (i : Fin (d + 1)), reachableIn adj c i.val (path i) = true) ∧
      (∀ (i : Fin (d + 1)) (t : Nat), t < i.val → reachableIn adj c t (path i) = false) }
  | 0, v, hReach, _ => by
    have hv : v = c := of_decide_eq_true hReach
    refine ⟨fun _ => c, rfl, hv.symm, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun i => by have h0 : i.val = 0 := by have := i.isLt; omega0
                  rw [h0]; exact decide_eq_true rfl,
      fun i t ht => by exfalso; have := i.isLt; omega0⟩
  | d + 1, v, hReach, hMin => by
    have hNotPrev : reachableIn adj c d v = false := hMin d (Nat.lt_succ_self d)
    have hAny : anyFin k (fun u => reachableIn adj c d u && adj u v) = true := by
      dsimp only [reachableIn] at hReach
      rw [hNotPrev, Bool.false_or] at hReach
      exact hReach
    let ⟨u, hu⟩ := findFin k (fun u => reachableIn adj c d u && adj u v) hAny
    have huReach : reachableIn adj c d u = true := by
      cases h1 : reachableIn adj c d u <;> simp only [h1, Bool.false_and] at hu
      · nomatch hu
      · rfl
    have huEdge : adj u v = true := by
      cases h2 : adj u v <;> simp only [huReach, h2, Bool.and_false] at hu
      · nomatch hu
      · rfl
    have huMin : ∀ t < d, reachableIn adj c t u = false := fun t ht => by
      cases hB : reachableIn adj c t u with
      | false => rfl
      | true =>
        have hV := reachableIn_step adj c t hB huEdge
        have hF := hMin (t + 1) (by omega0)
        rw [hF] at hV
        nomatch hV
    let ⟨prev, hStart, hEnd, hEdges, hR, hM⟩ := buildShortestPath adj c d u huReach huMin
    let path : Fin (d + 2) → Fin k := fun i =>
      if h : i.val ≤ d then prev ⟨i.val, by omega0⟩ else v
    refine ⟨path, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [path]
      rw [dite_eq_left (Nat.zero_le d)]
      exact hStart
    · dsimp only [path]
      rw [dite_eq_right (by omega0)]
    · intro i hi
      dsimp only [path]
      rw [dite_eq_left (by omega0)]
      by_cases hEq : i = d
      · subst hEq
        rw [dite_eq_right (by omega0)]
        have hPrevD : prev ⟨i, Nat.lt_succ_self i⟩ = u := hEnd
        rw [hPrevD]
        exact huEdge
      · rw [dite_eq_left (by omega0)]
        exact hEdges i (by omega0)
    · intro i
      dsimp only [path]
      split
      · exact hR ⟨i.val, by omega0⟩
      · have hEq : i.val = d + 1 := by omega0
        rw [hEq]
        exact hReach
    · intro i t ht
      dsimp only [path]
      split
      · exact hM ⟨i.val, by omega0⟩ t ht
      · have hEq : i.val = d + 1 := by omega0
        rw [hEq] at ht
        exact hMin t ht

/-- Build a `ShortestReturnCycle` from `c` whenever some vertex `v ≠ c` is reachable within `bound`
steps and has an edge `v → c`. -/
def findShortestReturnCycle {k : Nat} (adj : Fin k → Fin k → Bool) (c : Fin k)
    (bound : Nat) (hExists : ∃ v : Fin k, v ≠ c ∧ reachableIn adj c bound v = true ∧ adj v c = true) :
    ShortestReturnCycle adj c := by
  let hasReturn : Nat → Bool := fun d =>
    anyFin k (fun v => decide (v ≠ c) && reachableIn adj c d v && adj v c)
  have hExDepth : ∃ d ≤ bound, hasReturn d = true := by
    rcases hExists with ⟨v, hNe, hReach, hEdge⟩
    refine ⟨bound, Nat.le_refl bound, anyFin_of_true v ?_⟩
    rw [decide_eq_true hNe, hReach, hEdge]
    rfl
  let ⟨d, _, hdTrue, hdMin⟩ := leastTrue hasReturn bound hExDepth
  clear hExists hExDepth
  have hdPos : 1 ≤ d := by
    by_cases h0 : d = 0
    · exfalso
      rw [h0] at hdTrue
      let ⟨v, hv⟩ := findFin k _ hdTrue
      have hNe : decide (v ≠ c) = true := by
        cases h1 : decide (v ≠ c) <;> simp only [h1, Bool.false_and] at hv
        · nomatch hv
        · rfl
      have hR0 : reachableIn adj c 0 v = true := by
        cases h2 : reachableIn adj c 0 v <;> simp only [hNe, h2, Bool.true_and, Bool.false_and] at hv
        · nomatch hv
        · rfl
      exact (of_decide_eq_true hNe) (of_decide_eq_true hR0)
    · omega0
  let ⟨v, hv⟩ := findFin k _ hdTrue
  have hvNe : v ≠ c := by
    cases h1 : decide (v ≠ c)
    · simp only [h1, Bool.false_and] at hv; nomatch hv
    · exact of_decide_eq_true h1
  have hvReach : reachableIn adj c d v = true := by
    cases h2 : reachableIn adj c d v
    · simp only [decide_eq_true hvNe, h2, Bool.true_and, Bool.false_and] at hv; nomatch hv
    · rfl
  have hvEdge : adj v c = true := by
    cases h3 : adj v c
    · simp only [decide_eq_true hvNe, hvReach, h3, Bool.and_false] at hv; nomatch hv
    · rfl
  have hvMin : ∀ t < d, reachableIn adj c t v = false := fun t ht => by
    cases hB : reachableIn adj c t v with
    | false => rfl
    | true =>
      have hT : hasReturn t = true := anyFin_of_true v (by rw [decide_eq_true hvNe, hB, hvEdge]; rfl)
      have hF := hdMin t ht
      rw [hF] at hT
      nomatch hT
  let ⟨path, hStart, hEnd, hEdges, hR, hM⟩ := buildShortestPath adj c d v hvReach hvMin
  clear hvNe
  have hDistinct : ∀ i j : Fin (d + 1), path i = path j → i = j := fun i j hEq => by
    by_cases hLt : i.val < j.val
    · exfalso
      have h1 := hR i
      rw [hEq] at h1
      have h2 := hM j i.val hLt
      rw [h2] at h1
      nomatch h1
    · by_cases hGt : j.val < i.val
      · exfalso
        have h1 := hR j
        rw [← hEq] at h1
        have h2 := hM i j.val hGt
        rw [h2] at h1
        nomatch h1
      · exact Fin.ext (by omega0)
  have hLenLe : d + 1 ≤ k := injective_fin_le path hDistinct
  have hNoShort : ∀ (i j : Fin (d + 1)), i.val + 2 ≤ j.val → adj (path i) (path j) = false :=
    fun i j hGap => by
      cases hE : adj (path i) (path j) with
      | false => rfl
      | true =>
        have hReachJ := reachableIn_step adj c i.val (hR i) hE
        have hMinJ := hM j (i.val + 1) (by omega0)
        rw [hMinJ] at hReachJ
        nomatch hReachJ
  have hNoEarly : ∀ (i : Fin (d + 1)), 1 ≤ i.val → i.val + 1 < d + 1 → adj (path i) c = false :=
    fun i hiPos hiLt => by
      cases hE : adj (path i) c with
      | false => rfl
      | true =>
        have hNeC : path i ≠ c := fun hEq => by
          have h0 : path i = path ⟨0, Nat.zero_lt_succ d⟩ := hEq.trans hStart.symm
          have hIdx := hDistinct i ⟨0, Nat.zero_lt_succ d⟩ h0
          have hVal : i.val = 0 := congrArg Fin.val hIdx
          omega0
        have hRet : hasReturn i.val = true :=
          anyFin_of_true (path i) (by rw [decide_eq_true hNeC, hR i, hE]; rfl)
        have hF := hdMin i.val (by omega0)
        rw [hF] at hRet
        nomatch hRet
  exact
    { len := d + 1
      twoLe := by omega0
      lenLe := hLenLe
      vert := path
      start_eq := hStart
      edge_step := fun i hi => hEdges i.val (by omega0)
      edge_close := by
        have hLast : (⟨(d + 1) - 1, by omega0⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext rfl
        rw [hLast, hEnd]
        exact hvEdge
      distinct := hDistinct
      no_shortcut := hNoShort
      no_early_return := hNoEarly }

/-! ### Covering graph properties of a single `m`-cycle permutation `π` -/

/-- Pure covering-graph adjacency on `Fin (m - 1)` induced by a permutation `π : Fin m → Fin m`. -/
@[expose] def permAdj {m : Nat} (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (src dst : Fin (m - 1)) : Bool :=
  decide (((perm src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.succ).val) ∨
          ((perm src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.castSucc).val))

/-- Introduce `permAdj perm src dst = true` from explicit endpoint bounds. -/
theorem permAdj_of_bounds {m : Nat} (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    {src dst : Fin (m - 1)}
    (h : ((perm src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.succ).val) ∨
         ((perm src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.castSucc).val)) :
    permAdj perm src dst = true :=
  decide_eq_true h

/-- Eliminate `permAdj perm src dst = true` to explicit endpoint bounds. -/
theorem bounds_of_permAdj {m : Nat} (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    {src dst : Fin (m - 1)} (h : permAdj perm src dst = true) :
    ((perm src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.succ).val) ∨
    ((perm src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.castSucc).val) :=
  of_decide_eq_true h

/-- Discrete intermediate value theorem (upward) on a finite chain of naturals. -/
private theorem discrete_ivt_up (f : Nat → Nat) :
    (d a j : Nat) → f a ≤ j → j + 1 ≤ f (a + d) →
    ∃ u, a ≤ u ∧ u < a + d ∧ f u ≤ j ∧ j + 1 ≤ f (u + 1)
  | 0, a, j, hLo, hHi => by
    exfalso
    have hHi' : j + 1 ≤ f a := hHi
    omega0
  | d + 1, a, j, hLo, hHi => by
    by_cases hMid : f (a + 1) ≤ j
    · obtain ⟨u, hu1, hu2, h1, h2⟩ := discrete_ivt_up f d (a + 1) j hMid (by
        have hEq : (a + 1) + d = a + (d + 1) := by omega0
        rwa [hEq])
      exact ⟨u, by omega0, by omega0, h1, h2⟩
    · exact ⟨a, Nat.le_refl a, by omega0, hLo, by omega0⟩

/-- Discrete intermediate value theorem (downward) on a finite chain of naturals. -/
private theorem discrete_ivt_down (f : Nat → Nat) :
    (d a j : Nat) → j + 1 ≤ f a → f (a + d) ≤ j →
    ∃ u, a ≤ u ∧ u < a + d ∧ f (u + 1) ≤ j ∧ j + 1 ≤ f u
  | 0, a, j, hHi, hLo => by
    exfalso
    have hLo' : f a ≤ j := hLo
    omega0
  | d + 1, a, j, hHi, hLo => by
    by_cases hMid : j + 1 ≤ f (a + 1)
    · obtain ⟨u, hu1, hu2, h1, h2⟩ := discrete_ivt_down f d (a + 1) j hMid (by
        have hEq : (a + 1) + d = a + (d + 1) := by omega0
        rwa [hEq])
      exact ⟨u, by omega0, by omega0, h1, h2⟩
    · exact ⟨a, Nat.le_refl a, by omega0, by omega0, hHi⟩

/-- Read a `Fin` permutation as a `Nat → Nat` function. -/
private def permNat {m : Nat} (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)) (u : Nat) : Nat :=
  if h : u < (m - 1) + 1 then (perm ⟨u, h⟩).val else 0

private theorem permNat_eq {m : Nat} (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (u : Nat) (hu : u < (m - 1) + 1) : permNat perm u = (perm ⟨u, hu⟩).val := by
  dsimp only [permNat]; exact dite_eq_left hu

/-- Existence of a same-side point implies existence of an edge `v → c` with `v ≠ c`. -/
theorem sameSide_implies_returnEdge {m : Nat} (_hm : 2 ≤ m)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (c : Fin (m - 1))
    (hCUp : c.val + 1 ≤ (perm c.castSucc).val)
    (hCDown : (perm c.succ).val ≤ c.val)
    (hSame : ∃ z : Fin ((m - 1) + 1),
      (z.val ≤ c.val ∧ (perm z).val ≤ c.val) ∨
      (c.val + 1 ≤ z.val ∧ c.val + 1 ≤ (perm z).val)) :
    ∃ v : Fin (m - 1), v ≠ c ∧ permAdj perm v c = true := by
  rcases hSame with ⟨z, ⟨hzLe, hpzLe⟩ | ⟨hzGe, hpzGe⟩⟩
  · have hZLt : z.val < c.val := by
      by_cases hEq : z.val = c.val
      · have hZ : z = c.castSucc := Fin.ext hEq
        rw [hZ] at hpzLe; omega0
      · omega0
    have hLo : permNat perm z.val ≤ c.val := by rw [permNat_eq perm z.val z.isLt]; exact hpzLe
    have hHi : c.val + 1 ≤ permNat perm (z.val + (c.val - z.val)) := by
      have hSum : z.val + (c.val - z.val) = c.val := by omega0
      rw [hSum, permNat_eq perm c.val c.castSucc.isLt]; exact hCUp
    obtain ⟨u, _, huLt, h1, h2⟩ := discrete_ivt_up (permNat perm) (c.val - z.val) z.val c.val hLo hHi
    have huK : u < m - 1 := by omega0
    rw [permNat_eq perm u (by omega0)] at h1
    rw [permNat_eq perm (u + 1) (by omega0)] at h2
    refine ⟨⟨u, huK⟩, fun hEq => by have hV : u = c.val := congrArg Fin.val hEq; omega0, ?_⟩
    exact permAdj_of_bounds perm (Or.inl ⟨h1, h2⟩)
  · have hZGt : c.val + 1 < z.val := by
      by_cases hEq : z.val = c.val + 1
      · have hZ : z = c.succ := Fin.ext hEq
        rw [hZ] at hpzGe; omega0
      · omega0
    have hLo : permNat perm (c.val + 1) ≤ c.val := by rw [permNat_eq perm (c.val + 1) c.succ.isLt]; exact hCDown
    have hHi : c.val + 1 ≤ permNat perm ((c.val + 1) + (z.val - (c.val + 1))) := by
      have hSum : (c.val + 1) + (z.val - (c.val + 1)) = z.val := by omega0
      rw [hSum, permNat_eq perm z.val z.isLt]; exact hpzGe
    obtain ⟨u, huGe, huLt, h1, h2⟩ :=
      discrete_ivt_up (permNat perm) (z.val - (c.val + 1)) (c.val + 1) c.val hLo hHi
    have huK : u < m - 1 := by have := z.isLt; omega0
    rw [permNat_eq perm u (by omega0)] at h1
    rw [permNat_eq perm (u + 1) (by omega0)] at h2
    refine ⟨⟨u, huK⟩, fun hEq => by have hV : u = c.val := congrArg Fin.val hEq; omega0, ?_⟩
    exact permAdj_of_bounds perm (Or.inl ⟨h1, h2⟩)

/-- Every odd-period permutation `π` has a same-side vertex. -/
theorem odd_has_sameSide {m : Nat} (hm : 2 ≤ m) (hOdd : m % 2 = 1)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (hInj : ∀ r1 r2, perm r1 = perm r2 → r1 = r2)
    (c : Fin (m - 1)) :
    ∃ z : Fin ((m - 1) + 1),
      (z.val ≤ c.val ∧ (perm z).val ≤ c.val) ∨
      (c.val + 1 ≤ z.val ∧ c.val + 1 ≤ (perm z).val) := by
  by_cases hLeft : anyFin (c.val + 1) (fun i => decide ((perm ⟨i.val, by omega0⟩).val ≤ c.val)) = true
  · let ⟨i, hi⟩ := findFin (c.val + 1) _ hLeft
    exact ⟨⟨i.val, by omega0⟩, Or.inl ⟨by change i.val ≤ c.val; omega0, of_decide_eq_true hi⟩⟩
  · by_cases hRight : anyFin (m - (c.val + 1))
        (fun i => decide (c.val + 1 ≤ (perm ⟨c.val + 1 + i.val, by omega0⟩).val)) = true
    · let ⟨i, hi⟩ := findFin (m - (c.val + 1)) _ hRight
      exact ⟨⟨c.val + 1 + i.val, by omega0⟩,
        Or.inr ⟨by change c.val + 1 ≤ c.val + 1 + i.val; omega0, of_decide_eq_true hi⟩⟩
    · exfalso
      have hLeftF : anyFin (c.val + 1) (fun i => decide ((perm ⟨i.val, by omega0⟩).val ≤ c.val)) = false := by
        cases hB : anyFin (c.val + 1) (fun i => decide ((perm ⟨i.val, by omega0⟩).val ≤ c.val))
        · rfl
        · exact False.elim (hLeft hB)
      have hRightF : anyFin (m - (c.val + 1))
          (fun i => decide (c.val + 1 ≤ (perm ⟨c.val + 1 + i.val, by omega0⟩).val)) = false := by
        cases hB : anyFin (m - (c.val + 1))
            (fun i => decide (c.val + 1 ≤ (perm ⟨c.val + 1 + i.val, by omega0⟩).val))
        · rfl
        · exact False.elim (hRight hB)
      have hLtoR : ∀ i : Fin (c.val + 1), c.val + 1 ≤ (perm ⟨i.val, by omega0⟩).val := fun i => by
        have hF := eq_false_of_anyFin_false hLeftF i
        by_cases hLe : (perm ⟨i.val, by omega0⟩).val ≤ c.val
        · rw [decide_eq_true hLe] at hF; nomatch hF
        · omega0
      have hRtoL : ∀ i : Fin (m - (c.val + 1)), (perm ⟨c.val + 1 + i.val, by omega0⟩).val ≤ c.val := fun i => by
        have hF := eq_false_of_anyFin_false hRightF i
        by_cases hGe : c.val + 1 ≤ (perm ⟨c.val + 1 + i.val, by omega0⟩).val
        · rw [decide_eq_true hGe] at hF; nomatch hF
        · omega0
      let f1 : Fin (c.val + 1) → Fin (m - (c.val + 1)) := fun i =>
        ⟨(perm ⟨i.val, by omega0⟩).val - (c.val + 1), by
          have hLt := (perm ⟨i.val, by omega0⟩).isLt; omega0⟩
      have h1Le : c.val + 1 ≤ m - (c.val + 1) := injective_fin_le f1 (fun i j hEq => by
        have hV : (perm ⟨i.val, by omega0⟩).val - (c.val + 1) =
            (perm ⟨j.val, by omega0⟩).val - (c.val + 1) := congrArg (fun u : Fin _ => u.val) hEq
        have hi := hLtoR i
        have hj := hLtoR j
        have hP := hInj ⟨i.val, by omega0⟩ ⟨j.val, by omega0⟩ (Fin.ext (by omega0))
        exact Fin.ext (congrArg (fun u : Fin ((m - 1) + 1) => u.val) hP))
      let f2 : Fin (m - (c.val + 1)) → Fin (c.val + 1) := fun i =>
        ⟨(perm ⟨c.val + 1 + i.val, by omega0⟩).val, by have := hRtoL i; omega0⟩
      have h2Le : m - (c.val + 1) ≤ c.val + 1 := injective_fin_le f2 (fun i j hEq => by
        have hP := hInj ⟨c.val + 1 + i.val, by omega0⟩ ⟨c.val + 1 + j.val, by omega0⟩
          (Fin.ext (congrArg (fun u : Fin (c.val + 1) => u.val) hEq))
        have hV : c.val + 1 + i.val = c.val + 1 + j.val := congrArg (fun u : Fin ((m - 1) + 1) => u.val) hP
        exact Fin.ext (by omega0))
      have hEven : m = 2 * (c.val + 1) := by omega0
      rw [hEven] at hOdd
      have hMod := Nat.mul_mod_right 2 (c.val + 1)
      rw [hMod] at hOdd
      nomatch hOdd

set_option genInjectivity false in
/-- An attained value of `f` on `[lo, lo + len]` together with an attaining argument. -/
private structure RangeAttained (f : Nat → Nat) (lo len : Nat) where
  val : Nat
  arg : Nat
  arg_lo : lo ≤ arg
  arg_hi : arg ≤ lo + len
  arg_eq : f arg = val

set_option genInjectivity false in
/-- Concrete min/max values and attaining arguments of `f` on `[lo, lo + len]`. -/
private structure RangeMinMax (f : Nat → Nat) (lo len : Nat) where
  min : RangeAttained f lo len
  max : RangeAttained f lo len
  inRange : ∀ u, lo ≤ u → u ≤ lo + len → min.val ≤ f u ∧ f u ≤ max.val

/-- Compute concrete min and max of `f` on `[lo, lo + len]`. -/
private def minMaxRange (f : Nat → Nat) (lo : Nat) : (len : Nat) → RangeMinMax f lo len
  | 0 =>
    { min :=
        { val := f lo
          arg := lo
          arg_lo := Nat.le_refl lo
          arg_hi := Nat.le_refl lo
          arg_eq := rfl }
      max :=
        { val := f lo
          arg := lo
          arg_lo := Nat.le_refl lo
          arg_hi := Nat.le_refl lo
          arg_eq := rfl }
      inRange := fun u h1 h2 => by
        have hE : u = lo := Nat.le_antisymm h2 h1
        rw [hE]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ }
  | len + 1 =>
    let prev := minMaxRange f lo len
    let top := lo + (len + 1)
    let v := f top
    let lo' := if v < prev.min.val then v else prev.min.val
    let hi' := if prev.max.val < v then v else prev.max.val
    let minA := if v < prev.min.val then top else prev.min.arg
    let maxA := if prev.max.val < v then top else prev.max.arg
    have hLoV : lo' ≤ v := by
      dsimp only [lo']; by_cases h : v < prev.min.val
      · rw [ite_eq_left h]; exact Nat.le_refl _
      · rw [ite_eq_right h]; exact Nat.le_of_not_lt h
    have hLoPrev : lo' ≤ prev.min.val := by
      dsimp only [lo']; by_cases h : v < prev.min.val
      · rw [ite_eq_left h]; exact Nat.le_of_lt h
      · rw [ite_eq_right h]; exact Nat.le_refl _
    have hVHi : v ≤ hi' := by
      dsimp only [hi']; by_cases h : prev.max.val < v
      · rw [ite_eq_left h]; exact Nat.le_refl _
      · rw [ite_eq_right h]; exact Nat.le_of_not_lt h
    have hPrevHi : prev.max.val ≤ hi' := by
      dsimp only [hi']; by_cases h : prev.max.val < v
      · rw [ite_eq_left h]; exact Nat.le_of_lt h
      · rw [ite_eq_right h]; exact Nat.le_refl _
    { min :=
        { val := lo'
          arg := minA
          arg_lo := by
            dsimp only [minA]; by_cases h : v < prev.min.val
            · rw [ite_eq_left h]; exact Nat.le_add_right lo (len + 1)
            · rw [ite_eq_right h]; exact prev.min.arg_lo
          arg_hi := by
            dsimp only [minA]; by_cases h : v < prev.min.val
            · rw [ite_eq_left h]; exact Nat.le_refl _
            · rw [ite_eq_right h]; exact Nat.le_succ_of_le prev.min.arg_hi
          arg_eq := by
            dsimp only [minA, lo']; by_cases h : v < prev.min.val
            · rw [ite_eq_left h, ite_eq_left h]
            · rw [ite_eq_right h, ite_eq_right h]; exact prev.min.arg_eq }
      max :=
        { val := hi'
          arg := maxA
          arg_lo := by
            dsimp only [maxA]; by_cases h : prev.max.val < v
            · rw [ite_eq_left h]; exact Nat.le_add_right lo (len + 1)
            · rw [ite_eq_right h]; exact prev.max.arg_lo
          arg_hi := by
            dsimp only [maxA]; by_cases h : prev.max.val < v
            · rw [ite_eq_left h]; exact Nat.le_refl _
            · rw [ite_eq_right h]; exact Nat.le_succ_of_le prev.max.arg_hi
          arg_eq := by
            dsimp only [maxA, hi']; by_cases h : prev.max.val < v
            · rw [ite_eq_left h, ite_eq_left h]
            · rw [ite_eq_right h, ite_eq_right h]; exact prev.max.arg_eq }
      inRange := fun u h1 h2 =>
        if hTop : u = top then by
          subst hTop; exact ⟨hLoV, hVHi⟩
        else
          have hLe : u ≤ lo + len := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hTop)
          let ⟨hA, hB⟩ := prev.inRange u h1 hLe
          ⟨Nat.le_trans hLoPrev hA, Nat.le_trans hB hPrevHi⟩ }

/-- **Reachability theorem:** For any single `m`-cycle `perm` (`m ≥ 2`), every interval `v : Fin (m - 1)`
is reachable from the center interval `c` within `m - 1` steps in `permAdj perm`. -/
theorem all_reachable_from_center {m : Nat} (hm : 2 ≤ m)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (hSingle : ∀ r1 r2 : Fin ((m - 1) + 1), ∃ t, iterateMap perm t r1 = r2)
    (c : Fin (m - 1))
    (hCUp : c.val + 1 ≤ (perm c.castSucc).val)
    (hCDown : (perm c.succ).val ≤ c.val) :
    ∀ v : Fin (m - 1), reachableIn (permAdj perm) c (m - 1) v = true := by
  have hSpan : ∀ t : Nat,
      ∃ lo hi : Nat, lo ≤ c.val ∧ c.val + 1 ≤ hi ∧ hi < m ∧
        (hi - lo = m - 1 ∨ t + 1 ≤ hi - lo) ∧
        (∀ j : Fin (m - 1), lo ≤ j.val → j.val < hi → reachableIn (permAdj perm) c t j = true) := by
    intro t
    induction t with
    | zero =>
      refine ⟨c.val, c.val + 1, Nat.le_refl _, Nat.le_refl _, by omega0, Or.inr (by omega0), ?_⟩
      intro j h1 h2
      have hEq : j = c := Fin.ext (by omega0)
      rw [hEq]
      exact decide_eq_true rfl
    | succ t ih =>
      rcases ih with ⟨lo, hi, hLoC, hCHi, hHiM, hGrow, hReach⟩
      let mm := minMaxRange (permNat perm) lo (hi - lo)
      let lo' := mm.min.val
      let hi' := mm.max.val
      have hLo'C : lo' ≤ c.val := by
        have h1 := (mm.inRange (c.val + 1) (by omega0) (by omega0)).1
        rw [permNat_eq perm (c.val + 1) c.succ.isLt] at h1
        exact Nat.le_trans h1 hCDown
      have hCHi' : c.val + 1 ≤ hi' := by
        have h2 := (mm.inRange c.val hLoC (by omega0)).2
        rw [permNat_eq perm c.val c.castSucc.isLt] at h2
        exact Nat.le_trans hCUp h2
      have hHi'M : hi' < m := by
        have hu2Le := mm.max.arg_hi
        have hu2Eq : permNat perm mm.max.arg = hi' := mm.max.arg_eq
        rw [← hu2Eq, permNat_eq perm mm.max.arg (by omega0)]
        have hLt := (perm ⟨mm.max.arg, by omega0⟩).isLt
        omega0
      have hReachNext : ∀ j : Fin (m - 1), lo' ≤ j.val → j.val < hi' →
          reachableIn (permAdj perm) c (t + 1) j = true := fun j hJLo hJHi => by
        let u1 := mm.min.arg
        let u2 := mm.max.arg
        have hu1Lo : lo ≤ u1 := mm.min.arg_lo
        have hu1Hi : u1 ≤ lo + (hi - lo) := mm.min.arg_hi
        have hu1Eq : permNat perm u1 = lo' := mm.min.arg_eq
        have hu2Lo : lo ≤ u2 := mm.max.arg_lo
        have hu2Hi : u2 ≤ lo + (hi - lo) := mm.max.arg_hi
        have hu2Eq : permNat perm u2 = hi' := mm.max.arg_eq
        have hU1Le : permNat perm u1 ≤ j.val := by omega0
        have hU2Ge : j.val + 1 ≤ permNat perm u2 := by omega0
        by_cases hOrd : u1 ≤ u2
        · have hU2Ge' : j.val + 1 ≤ permNat perm (u1 + (u2 - u1)) := by
            have hE : u1 + (u2 - u1) = u2 := by omega0
            rw [hE]; exact hU2Ge
          obtain ⟨u, huLo, huLt, h1, h2⟩ := discrete_ivt_up (permNat perm) (u2 - u1) u1 j.val hU1Le hU2Ge'
          have huK : u < m - 1 := by omega0
          rw [permNat_eq perm u (by omega0)] at h1
          rw [permNat_eq perm (u + 1) (by omega0)] at h2
          exact reachableIn_step (permAdj perm) c t
            (hReach ⟨u, huK⟩ (by change lo ≤ u; omega0) (by change u < hi; omega0))
            (permAdj_of_bounds perm (Or.inl ⟨h1, h2⟩))
        · have hU1Le' : permNat perm (u2 + (u1 - u2)) ≤ j.val := by
            have hE : u2 + (u1 - u2) = u1 := by omega0
            rw [hE]; exact hU1Le
          obtain ⟨u, huLo, huLt, h1, h2⟩ := discrete_ivt_down (permNat perm) (u1 - u2) u2 j.val hU2Ge hU1Le'
          have huK : u < m - 1 := by omega0
          rw [permNat_eq perm (u + 1) (by omega0)] at h1
          rw [permNat_eq perm u (by omega0)] at h2
          exact reachableIn_step (permAdj perm) c t
            (hReach ⟨u, huK⟩ (by change lo ≤ u; omega0) (by change u < hi; omega0))
            (permAdj_of_bounds perm (Or.inr ⟨h1, h2⟩))
      let loU := if lo' ≤ lo then lo' else lo
      let hiU := if hi ≤ hi' then hi' else hi
      have hLoU1 : loU ≤ lo' := by
        dsimp only [loU]; by_cases h : lo' ≤ lo
        · rw [ite_eq_left h]; exact Nat.le_refl _
        · rw [ite_eq_right h]; exact Nat.le_of_not_ge h
      have hLoU2 : loU ≤ lo := by
        dsimp only [loU]; by_cases h : lo' ≤ lo
        · rw [ite_eq_left h]; exact h
        · rw [ite_eq_right h]; exact Nat.le_refl _
      have hHiU1 : hi ≤ hiU := by
        dsimp only [hiU]; by_cases h : hi ≤ hi'
        · rw [ite_eq_left h]; exact h
        · rw [ite_eq_right h]; exact Nat.le_refl _
      have hHiU2 : hi' ≤ hiU := by
        dsimp only [hiU]; by_cases h : hi ≤ hi'
        · rw [ite_eq_left h]; exact Nat.le_refl _
        · rw [ite_eq_right h]; exact Nat.le_of_not_ge h
      have hHiUM : hiU < m := by
        dsimp only [hiU]; by_cases h : hi ≤ hi'
        · rw [ite_eq_left h]; exact hHi'M
        · rw [ite_eq_right h]; exact hHiM
      have hLoUOr : loU = lo' ∨ loU = lo := by
        dsimp only [loU]; by_cases h : lo' ≤ lo
        · exact Or.inl (ite_eq_left h)
        · exact Or.inr (ite_eq_right h)
      have hHiUOr : hiU = hi' ∨ hiU = hi := by
        dsimp only [hiU]; by_cases h : hi ≤ hi'
        · exact Or.inl (ite_eq_left h)
        · exact Or.inr (ite_eq_right h)
      have hReachU : ∀ j : Fin (m - 1), loU ≤ j.val → j.val < hiU →
          reachableIn (permAdj perm) c (t + 1) j = true := fun j hJ1 hJ2 => by
        by_cases hIn1 : lo ≤ j.val
        · by_cases hIn2 : j.val < hi
          · exact reachableIn_succ (permAdj perm) c t j (hReach j hIn1 hIn2)
          · have hLo' : lo' ≤ j.val := by rcases hLoUOr with hE | hE <;> omega0
            have hHi' : j.val < hi' := by rcases hHiUOr with hE | hE <;> omega0
            exact hReachNext j hLo' hHi'
        · have hLo' : lo' ≤ j.val := by rcases hLoUOr with hE | hE <;> omega0
          have hHi' : j.val < hi' := by rcases hHiUOr with hE | hE <;> omega0
          exact hReachNext j hLo' hHi'
      refine ⟨loU, hiU, Nat.le_trans hLoU2 hLoC, Nat.le_trans hCHi hHiU1, hHiUM, ?_, hReachU⟩
      by_cases hExpanded : lo' < lo ∨ hi < hi'
      · rcases hGrow with hFull | hSize
        · left; omega0
        · right; rcases hExpanded with h1 | h2 <;> omega0
      · left
        have hInv : ∀ r : Fin ((m - 1) + 1), lo ≤ r.val → r.val ≤ hi →
            lo ≤ (perm r).val ∧ (perm r).val ≤ hi := fun r h1 h2 => by
          have ⟨hb1, hb2⟩ := mm.inRange r.val h1 (by omega0)
          rw [permNat_eq perm r.val r.isLt] at hb1 hb2
          have hREq : (⟨r.val, r.isLt⟩ : Fin ((m - 1) + 1)) = r := Fin.ext rfl
          rw [hREq] at hb1 hb2
          exact ⟨by omega0, by omega0⟩
        have hIterInv : ∀ (s : Nat) (x : Fin ((m - 1) + 1)),
            lo ≤ x.val → x.val ≤ hi →
            lo ≤ (iterateMap perm s x).val ∧ (iterateMap perm s x).val ≤ hi := by
          intro s
          induction s with
          | zero => intro x h1 h2; exact ⟨h1, h2⟩
          | succ s ih =>
            intro x h1 h2
            have hP := hInv x h1 h2
            exact ih (perm x) hP.1 hP.2
        have ⟨t0, ht0⟩ := hSingle c.castSucc ⟨0, by omega0⟩
        have ⟨tM, htM⟩ := hSingle c.castSucc ⟨m - 1, by omega0⟩
        have h0 := (hIterInv t0 c.castSucc hLoC (by change c.val ≤ hi; omega0)).1
        rw [ht0] at h0
        have hM := (hIterInv tM c.castSucc hLoC (by change c.val ≤ hi; omega0)).2
        rw [htM] at hM
        change lo ≤ 0 at h0
        change m - 1 ≤ hi at hM
        omega0
  rcases hSpan (m - 1) with ⟨lo, hi, _, _, hHiM, hSize, hReach⟩
  have hLo0 : lo = 0 := by rcases hSize with h | h <;> omega0
  have hHiMax : hi = m - 1 := by rcases hSize with h | h <;> omega0
  intro v
  exact hReach v (by omega0) (by omega0)


/-! ### Factored Stefan-spiral helpers (fast elaboration, zero heartbeat overhead) -/

/-- Surjectivity of a full-length `ShortestReturnCycle` onto `Fin (m - 1)`. -/
theorem fullCycle_surj {m : Nat} {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)}
    {c : Fin (m - 1)} (cyc : ShortestReturnCycle (permAdj perm) c) (hFull : cyc.len = m - 1)
    (x : Fin (m - 1)) : ∃ idx : Fin cyc.len, cyc.vert idx = x := by
  let f : Fin (m - 1) → Fin (m - 1) := fun i => cyc.vert ⟨i.val, by omega0⟩
  have hfInj : ∀ i j, f i = f j → i = j := fun i j hEq =>
    Fin.ext (congrArg (fun u : Fin cyc.len => u.val)
      (cyc.distinct ⟨i.val, by omega0⟩ ⟨j.val, by omega0⟩ hEq))
  obtain ⟨idx, hIdx⟩ := surjective_of_injective_fin f hfInj x
  exact ⟨⟨idx.val, by omega0⟩, hIdx⟩

/-- Any vertex covered by `cyc.vert i` in a full-length cycle appears at index `≤ i + 1`. -/
theorem fullCycle_adj_bound {m : Nat} {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)}
    {c : Fin (m - 1)} (cyc : ShortestReturnCycle (permAdj perm) c) (hFull : cyc.len = m - 1)
    (i : Fin cyc.len) (x : Fin (m - 1)) (hAdj : permAdj perm (cyc.vert i) x = true) :
    ∃ j : Fin cyc.len, j.val ≤ i.val + 1 ∧ cyc.vert j = x := by
  obtain ⟨j, hjEq⟩ := fullCycle_surj cyc hFull x
  by_cases hLe : j.val ≤ i.val + 1
  · exact ⟨j, hLe, hjEq⟩
  · exfalso
    have hNo := cyc.no_shortcut i j (by omega0)
    rw [hjEq, hAdj] at hNo
    nomatch hNo

/-- Stefan spiral invariant up to pair index `s`. -/
private def StefanInv {m : Nat} (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (c : Fin (m - 1)) (cyc : ShortestReturnCycle (permAdj perm) c) (s : Nat) : Prop :=
  ∀ j : Nat, j ≤ s → (hj : 2 * j + 1 < cyc.len) →
    j + 1 ≤ c.val ∧ c.val + j < m - 1 ∧
    (cyc.vert ⟨2 * j, by omega0⟩).val = c.val + j ∧
    (cyc.vert ⟨2 * j + 1, hj⟩).val = c.val - (j + 1) ∧
    permNat perm (c.val - j) = c.val + j + 1 ∧
    permNat perm (c.val + j + 1) = c.val - (j + 1)

/-- Base step `s = 0` of the Stefan spiral in the left-first orientation (`vert 1 = c - 1`). -/
private theorem stefan_base {m : Nat} (hm3 : 3 ≤ m)
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    (hCUp : c.val + 1 ≤ (perm c.castSucc).val) (hCDown : (perm c.succ).val ≤ c.val)
    (cyc : ShortestReturnCycle (permAdj perm) c) (hFull : cyc.len = m - 1)
    (hLeftFirst : (cyc.vert ⟨1, by omega0⟩).val + 1 = c.val) :
    StefanInv perm c cyc 0 := by
  have hP_c : (perm c.castSucc).val = c.val + 1 := by
    by_cases hGt : c.val + 1 < (perm c.castSucc).val
    · exfalso
      have hC1Lt : c.val + 1 < m - 1 := by have := (perm c.castSucc).isLt; omega0
      have hAdj : permAdj perm (cyc.vert ⟨0, by omega0⟩) ⟨c.val + 1, hC1Lt⟩ = true := by
        rw [cyc.start_eq]
        exact permAdj_of_bounds perm (Or.inr ⟨by change (perm c.succ).val ≤ c.val + 1; omega0,
          by change c.val + 1 + 1 ≤ (perm c.castSucc).val; omega0⟩)
      obtain ⟨j, hjLe, hjEq⟩ := fullCycle_adj_bound cyc hFull ⟨0, by omega0⟩ ⟨c.val + 1, hC1Lt⟩ hAdj
      have hJVal : j.val = 0 ∨ j.val = 1 :=
        if h0 : j.val = 0 then Or.inl h0 else Or.inr (by change j.val ≤ 0 + 1 at hjLe; omega0)
      rcases hJVal with h0 | h1
      · have hJ0 : j = ⟨0, by omega0⟩ := Fin.ext h0
        rw [hJ0, cyc.start_eq] at hjEq
        have hV : c.val = c.val + 1 := congrArg Fin.val hjEq; omega0
      · have hJ1 : j = ⟨1, by omega0⟩ := Fin.ext h1
        rw [hJ1] at hjEq
        have hV : (cyc.vert ⟨1, by omega0⟩).val = c.val + 1 := congrArg Fin.val hjEq; omega0
    · omega0
  have hP_c1 : (perm c.succ).val = c.val - 1 := by
    have hE0 := cyc.edge_step ⟨0, by omega0⟩ (by change 0 + 1 < cyc.len; omega0)
    have h1Idx : (⟨(⟨0, by omega0⟩ : Fin cyc.len).val + 1, by change 0 + 1 < cyc.len; omega0⟩ : Fin cyc.len) =
        ⟨1, by omega0⟩ := Fin.ext rfl
    rw [cyc.start_eq, h1Idx] at hE0
    have hCond := bounds_of_permAdj perm hE0
    have hLe : (perm c.succ).val ≤ c.val - 1 := by
      rcases hCond with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega0
    by_cases hLt : (perm c.succ).val < c.val - 1
    · exfalso
      have hAdj : permAdj perm (cyc.vert ⟨0, by omega0⟩) ⟨c.val - 2, by omega0⟩ = true := by
        rw [cyc.start_eq]
        exact permAdj_of_bounds perm (Or.inr ⟨by change (perm c.succ).val ≤ c.val - 2; omega0,
          by change (c.val - 2) + 1 ≤ (perm c.castSucc).val; omega0⟩)
      obtain ⟨j, hjLe, hjEq⟩ := fullCycle_adj_bound cyc hFull ⟨0, by omega0⟩ ⟨c.val - 2, by omega0⟩ hAdj
      have hJVal : j.val = 0 ∨ j.val = 1 :=
        if h0 : j.val = 0 then Or.inl h0 else Or.inr (by change j.val ≤ 0 + 1 at hjLe; omega0)
      rcases hJVal with h0 | h1
      · have hJ0 : j = ⟨0, by omega0⟩ := Fin.ext h0
        rw [hJ0, cyc.start_eq] at hjEq
        have hV : c.val = c.val - 2 := congrArg Fin.val hjEq; omega0
      · have hJ1 : j = ⟨1, by omega0⟩ := Fin.ext h1
        rw [hJ1] at hjEq
        have hV : (cyc.vert ⟨1, by omega0⟩).val = c.val - 2 := congrArg Fin.val hjEq; omega0
    · omega0
  intro j hjLe hj
  have hJ0 : j = 0 := by omega0
  subst hJ0
  have h01 : (⟨2 * 0 + 1, hj⟩ : Fin cyc.len) = ⟨1, by omega0⟩ := Fin.ext rfl
  refine ⟨by omega0, by omega0, by rw [cyc.start_eq]; omega0, by rw [h01]; omega0, ?_, ?_⟩
  · rw [permNat_eq perm (c.val - 0) (by omega0)]
    have hEq : (⟨c.val - 0, by omega0⟩ : Fin ((m - 1) + 1)) = c.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega0)
    rw [hEq]; omega0
  · rw [permNat_eq perm (c.val + 0 + 1) (by omega0)]
    have hEq : (⟨c.val + 0 + 1, by omega0⟩ : Fin ((m - 1) + 1)) = c.succ :=
      Fin.ext (by change c.val + 0 + 1 = c.val + 1; omega0)
    rw [hEq]; omega0

/-- Helper: every `u ≤ 2 * s + 1` in `StefanInv s` lands inside `[c - (s + 1), c + s]`. -/
private theorem stefan_prefix_range {m s : Nat}
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    {cyc : ShortestReturnCycle (permAdj perm) c}
    (hInv : StefanInv perm c cyc s) (hLen : 2 * s + 1 < cyc.len)
    (u : Fin cyc.len) (huLe : u.val ≤ 2 * s + 1) :
    c.val - (s + 1) ≤ (cyc.vert u).val ∧ (cyc.vert u).val ≤ c.val + s := by
  have hDiv := Data.Nat.Division.mod_add_div u.val 2
  have hModLt := Nat.mod_lt u.val (by decide : 0 < 2)
  generalize hq : u.val / 2 = q at hDiv
  generalize hr : u.val % 2 = r at hDiv hModLt
  have hHalf : q ≤ s := by omega0
  have hQLen : 2 * q + 1 < cyc.len := by omega0
  have hR := hInv q hHalf hQLen
  cases r with
  | zero =>
    have h2q : 2 * q = u.val := by omega0
    have hEq : (⟨2 * q, by omega0⟩ : Fin cyc.len) = u := Fin.ext h2q
    have hV := hR.2.2.1
    rw [hEq] at hV
    exact ⟨by omega0, by omega0⟩
  | succ r' =>
    have hr1 : r' = 0 := by omega0
    subst hr1
    have h2q1 : 2 * q + 1 = u.val := by omega0
    have hEq : (⟨2 * q + 1, hQLen⟩ : Fin cyc.len) = u := Fin.ext h2q1
    have hV := hR.2.2.2.1
    rw [hEq] at hV
    exact ⟨by omega0, by omega0⟩

/-- Helper: every `x ∈ [c - (s + 1), c + s]` already appears among `vert 0, ..., vert (2 * s + 1)`. -/
private theorem stefan_prefix_covers {m s : Nat}
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    {cyc : ShortestReturnCycle (permAdj perm) c}
    (hInv : StefanInv perm c cyc s) (hLen : 2 * s + 1 < cyc.len)
    (x : Fin (m - 1)) (hx1 : c.val - (s + 1) ≤ x.val) (hx2 : x.val ≤ c.val + s) :
    ∃ u : Fin cyc.len, u.val ≤ 2 * s + 1 ∧ cyc.vert u = x := by
  by_cases hGeC : c.val ≤ x.val
  · let r := x.val - c.val
    have hR := hInv r (by omega0) (by omega0)
    exact ⟨⟨2 * r, by omega0⟩, by change 2 * r ≤ 2 * s + 1; omega0,
      Fin.ext (by rw [hR.2.2.1]; omega0)⟩
  · let r := c.val - 1 - x.val
    have hR := hInv r (by omega0) (by omega0)
    exact ⟨⟨2 * r + 1, by omega0⟩, by change 2 * r + 1 ≤ 2 * s + 1; omega0,
      Fin.ext (by rw [hR.2.2.2.1]; omega0)⟩

/-- Helper: vertex `2 * s + 2` cannot lie inside `[c - (s + 1), c + s]`. -/
private theorem stefan_v2_out {m s : Nat}
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    {cyc : ShortestReturnCycle (permAdj perm) c}
    (hInv : StefanInv perm c cyc s) (hj : 2 * (s + 1) + 1 < cyc.len)
    (hIn1 : c.val - (s + 1) ≤ (cyc.vert ⟨2 * s + 2, by omega0⟩).val)
    (hIn2 : (cyc.vert ⟨2 * s + 2, by omega0⟩).val ≤ c.val + s) : False := by
  obtain ⟨u, huLe, huEq⟩ := stefan_prefix_covers hInv (by omega0) _ hIn1 hIn2
  have hIdx := cyc.distinct u ⟨2 * s + 2, by omega0⟩ huEq
  have hV : u.val = 2 * s + 2 := congrArg Fin.val hIdx
  omega0

/-- First half of inductive step (`2*s + 1 → 2*s + 2`): determines `perm (c - (s + 1)) = c + s + 2`
and `vert (2*s + 2) = c + s + 1`. -/
private theorem stefan_step_half1 {m s : Nat}
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    (cyc : ShortestReturnCycle (permAdj perm) c) (hFull : cyc.len = m - 1)
    (hInv : StefanInv perm c cyc s) (hj : 2 * (s + 1) + 1 < cyc.len) :
    c.val + (s + 1) < m - 1 ∧
    (cyc.vert ⟨2 * (s + 1), by omega0⟩).val = c.val + (s + 1) ∧
    permNat perm (c.val - (s + 1)) = c.val + (s + 1) + 1 := by
  have hPrev := hInv s (Nat.le_refl s) (by omega0)
  rcases hPrev with ⟨hS1LeC, hCSLt, _, hV2s1, hPSub, _⟩
  let v1 := cyc.vert ⟨2 * s + 1, by omega0⟩
  have hV1Val : v1.val = c.val - (s + 1) := hV2s1
  have hCS : permNat perm (c.val - (s + 1)) = (perm v1.castSucc).val := by
    rw [permNat_eq perm (c.val - (s + 1)) (by omega0)]
    exact congrArg (fun u : Fin ((m - 1) + 1) => (perm u).val) (Fin.ext (by simp only [Fin.val_castSucc]; omega0))
  have hSC : permNat perm (c.val - s) = (perm v1.succ).val := by
    rw [permNat_eq perm (c.val - s) (by omega0)]
    exact congrArg (fun u : Fin ((m - 1) + 1) => (perm u).val) (Fin.ext (by simp only [Fin.val_succ]; omega0))
  have hV1Succ : (perm v1.succ).val = c.val + s + 1 := hSC.symm.trans hPSub
  have hNoRet : permAdj perm v1 c = false :=
    cyc.no_early_return ⟨2 * s + 1, by omega0⟩ (by change 1 ≤ 2 * s + 1; omega0)
      (by change (2 * s + 1) + 1 < cyc.len; omega0)
  have hGtC : c.val + 1 ≤ (perm v1.castSucc).val := by
    by_cases hLe : (perm v1.castSucc).val ≤ c.val
    · exfalso
      have hCov := permAdj_of_bounds perm (src := v1) (dst := c) (Or.inl ⟨hLe, by omega0⟩)
      rw [hCov] at hNoRet; nomatch hNoRet
    · omega0
  have hEdge := cyc.edge_step ⟨2 * s + 1, by omega0⟩ (by change (2 * s + 1) + 1 < cyc.len; omega0)
  have hNextIdx1 : (⟨(⟨2 * s + 1, by omega0⟩ : Fin cyc.len).val + 1,
      by change (2 * s + 1) + 1 < cyc.len; omega0⟩ : Fin cyc.len) = ⟨2 * s + 2, by omega0⟩ := Fin.ext rfl
  rw [hNextIdx1] at hEdge
  change permAdj perm v1 (cyc.vert ⟨2 * s + 2, by omega0⟩) = true at hEdge
  have hGe : c.val + s + 2 ≤ (perm v1.castSucc).val := by
    rcases bounds_of_permAdj perm hEdge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; exact stefan_v2_out hInv hj (by omega0) (by omega0)
    · by_cases hSmall : (perm v1.castSucc).val ≤ c.val + s + 1
      · exfalso; exact stefan_v2_out hInv hj (by omega0) (by omega0)
      · omega0
  have hCS1Lt : c.val + (s + 1) < m - 1 := by have := (perm v1.castSucc).isLt; omega0
  have hEqTop : (perm v1.castSucc).val = c.val + s + 2 := by
    by_cases hBig : c.val + s + 3 ≤ (perm v1.castSucc).val
    · exfalso
      have hC2Lt : c.val + s + 2 < m - 1 := by have := (perm v1.castSucc).isLt; omega0
      have hCov1 := permAdj_of_bounds perm (src := v1) (dst := ⟨c.val + s + 1, hCS1Lt⟩)
        (Or.inr ⟨by change (perm v1.succ).val ≤ c.val + s + 1; omega0,
                 by change (c.val + s + 1) + 1 ≤ (perm v1.castSucc).val; omega0⟩)
      have hCov2 := permAdj_of_bounds perm (src := v1) (dst := ⟨c.val + s + 2, hC2Lt⟩)
        (Or.inr ⟨by change (perm v1.succ).val ≤ c.val + s + 2; omega0,
                 by change (c.val + s + 2) + 1 ≤ (perm v1.castSucc).val; omega0⟩)
      obtain ⟨j1, hj1Le, hj1Eq⟩ := fullCycle_adj_bound cyc hFull ⟨2 * s + 1, by omega0⟩ _ hCov1
      obtain ⟨j2, hj2Le, hj2Eq⟩ := fullCycle_adj_bound cyc hFull ⟨2 * s + 1, by omega0⟩ _ hCov2
      have hJ1Bound : j1.val ≤ (2 * s + 1) + 1 := hj1Le
      have hJ2Bound : j2.val ≤ (2 * s + 1) + 1 := hj2Le
      have hJ1 : j1.val = 2 * s + 2 := by
        by_cases hL : j1.val ≤ 2 * s + 1
        · have hB := (stefan_prefix_range hInv (by omega0) j1 hL).2
          rw [hj1Eq] at hB; change c.val + s + 1 ≤ c.val + s at hB; omega0
        · omega0
      have hJ2 : j2.val = 2 * s + 2 := by
        by_cases hL : j2.val ≤ 2 * s + 1
        · have hB := (stefan_prefix_range hInv (by omega0) j2 hL).2
          rw [hj2Eq] at hB; change c.val + s + 2 ≤ c.val + s at hB; omega0
        · omega0
      have hSame : j1 = j2 := Fin.ext (by omega0)
      rw [hSame] at hj1Eq
      have hV : c.val + s + 1 = c.val + s + 2 := congrArg Fin.val (hj1Eq.symm.trans hj2Eq)
      omega0
    · omega0
  have hV2Val : (cyc.vert ⟨2 * (s + 1), by omega0⟩).val = c.val + (s + 1) := by
    have hIdx : (⟨2 * (s + 1), by omega0⟩ : Fin cyc.len) = ⟨2 * s + 2, by omega0⟩ :=
      Fin.ext (by change 2 * (s + 1) = 2 * s + 2; omega0)
    rw [hIdx]
    rcases bounds_of_permAdj perm hEdge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; exact stefan_v2_out hInv hj (by omega0) (by omega0)
    · by_cases hLe : (cyc.vert ⟨2 * s + 2, by omega0⟩).val ≤ c.val + s
      · exfalso; exact stefan_v2_out hInv hj (by omega0) hLe
      · omega0
  exact ⟨hCS1Lt, hV2Val, by omega0⟩

/-- Helper: vertex `2 * (s + 1) + 1` cannot lie inside `[c - (s + 1), c + s + 1]`. -/
private theorem stefan_v3_out {m s : Nat}
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    {cyc : ShortestReturnCycle (permAdj perm) c}
    (hInv : StefanInv perm c cyc s) (hj : 2 * (s + 1) + 1 < cyc.len)
    (hV2Val : (cyc.vert ⟨2 * (s + 1), by omega0⟩).val = c.val + (s + 1))
    (hIn1 : c.val - (s + 1) ≤ (cyc.vert ⟨2 * (s + 1) + 1, hj⟩).val)
    (hIn2 : (cyc.vert ⟨2 * (s + 1) + 1, hj⟩).val ≤ c.val + s + 1) : False := by
  by_cases hTop : (cyc.vert ⟨2 * (s + 1) + 1, hj⟩).val = c.val + s + 1
  · have hEqV : cyc.vert ⟨2 * (s + 1) + 1, hj⟩ = cyc.vert ⟨2 * (s + 1), by omega0⟩ :=
      Fin.ext (by omega0)
    have hIdx := cyc.distinct _ _ hEqV
    have hV : 2 * (s + 1) + 1 = 2 * (s + 1) := congrArg Fin.val hIdx
    omega0
  · obtain ⟨u, huLe, huEq⟩ := stefan_prefix_covers hInv (by omega0) _ hIn1 (by omega0)
    have hIdx := cyc.distinct u ⟨2 * (s + 1) + 1, hj⟩ huEq
    have hV : u.val = 2 * (s + 1) + 1 := congrArg Fin.val hIdx
    omega0

/-- Second half of inductive step (`2*s + 2 → 2*s + 3`): determines `perm (c + s + 2) = c - (s + 2)`
and `vert (2*s + 3) = c - (s + 2)`. -/
private theorem stefan_step_half2 {m s : Nat}
    {perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)} {c : Fin (m - 1)}
    (cyc : ShortestReturnCycle (permAdj perm) c) (hFull : cyc.len = m - 1)
    (hInv : StefanInv perm c cyc s) (hj : 2 * (s + 1) + 1 < cyc.len)
    (hCS1Lt : c.val + (s + 1) < m - 1)
    (hV2Val : (cyc.vert ⟨2 * (s + 1), by omega0⟩).val = c.val + (s + 1)) :
    (s + 1) + 1 ≤ c.val ∧
    (cyc.vert ⟨2 * (s + 1) + 1, hj⟩).val = c.val - ((s + 1) + 1) ∧
    permNat perm (c.val + (s + 1) + 1) = c.val - ((s + 1) + 1) := by
  have hPrev := hInv s (Nat.le_refl s) (by omega0)
  rcases hPrev with ⟨hS1LeC, _, _, _, _, hPAdd⟩
  let v2 := cyc.vert ⟨2 * (s + 1), by omega0⟩
  have hCS : permNat perm (c.val + s + 1) = (perm v2.castSucc).val := by
    rw [permNat_eq perm (c.val + s + 1) (by omega0)]
    exact congrArg (fun u : Fin ((m - 1) + 1) => (perm u).val) (Fin.ext (by simp only [Fin.val_castSucc]; omega0))
  have hV2Cast : (perm v2.castSucc).val = c.val - (s + 1) := hCS.symm.trans hPAdd
  have hSC : permNat perm (c.val + (s + 1) + 1) = (perm v2.succ).val := by
    rw [permNat_eq perm (c.val + (s + 1) + 1) (by omega0)]
    exact congrArg (fun u : Fin ((m - 1) + 1) => (perm u).val) (Fin.ext (by simp only [Fin.val_succ]; omega0))
  have hNoRet : permAdj perm v2 c = false :=
    cyc.no_early_return ⟨2 * (s + 1), by omega0⟩ (by change 1 ≤ 2 * (s + 1); omega0) hj
  have hLeC : (perm v2.succ).val ≤ c.val := by
    by_cases hGe : c.val + 1 ≤ (perm v2.succ).val
    · exfalso
      have hCov := permAdj_of_bounds perm (src := v2) (dst := c) (Or.inl ⟨by omega0, hGe⟩)
      rw [hCov] at hNoRet; nomatch hNoRet
    · omega0
  have hEdge := cyc.edge_step ⟨2 * (s + 1), by omega0⟩ hj
  have hNextIdx2 : (⟨(⟨2 * (s + 1), by omega0⟩ : Fin cyc.len).val + 1, hj⟩ : Fin cyc.len) =
      ⟨2 * (s + 1) + 1, hj⟩ := Fin.ext rfl
  rw [hNextIdx2] at hEdge
  change permAdj perm v2 (cyc.vert ⟨2 * (s + 1) + 1, hj⟩) = true at hEdge
  have hLeBot : (perm v2.succ).val + (s + 2) ≤ c.val := by
    rcases bounds_of_permAdj perm hEdge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; exact stefan_v3_out hInv hj hV2Val (by omega0) (by omega0)
    · by_cases hBig : c.val - (s + 1) ≤ (perm v2.succ).val
      · exfalso; exact stefan_v3_out hInv hj hV2Val (by omega0) (by omega0)
      · omega0
  have hS2LeC : (s + 1) + 1 ≤ c.val := by omega0
  have hEqBot : (perm v2.succ).val = c.val - (s + 2) := by
    by_cases hLow : (perm v2.succ).val < c.val - (s + 2)
    · exfalso
      have hCov1 := permAdj_of_bounds perm (src := v2) (dst := ⟨c.val - (s + 2), by omega0⟩)
        (Or.inr ⟨by change (perm v2.succ).val ≤ c.val - (s + 2); omega0,
                 by change (c.val - (s + 2)) + 1 ≤ (perm v2.castSucc).val; omega0⟩)
      have hCov2 := permAdj_of_bounds perm (src := v2) (dst := ⟨c.val - (s + 3), by omega0⟩)
        (Or.inr ⟨by change (perm v2.succ).val ≤ c.val - (s + 3); omega0,
                 by change (c.val - (s + 3)) + 1 ≤ (perm v2.castSucc).val; omega0⟩)
      obtain ⟨j1, hj1Le, hj1Eq⟩ := fullCycle_adj_bound cyc hFull ⟨2 * (s + 1), by omega0⟩ _ hCov1
      obtain ⟨j2, hj2Le, hj2Eq⟩ := fullCycle_adj_bound cyc hFull ⟨2 * (s + 1), by omega0⟩ _ hCov2
      have hJ1Bound : j1.val ≤ 2 * (s + 1) + 1 := hj1Le
      have hJ2Bound : j2.val ≤ 2 * (s + 1) + 1 := hj2Le
      have hOldLo : ∀ u : Fin cyc.len, u.val ≤ 2 * (s + 1) → c.val - (s + 1) ≤ (cyc.vert u).val := fun u hu => by
        by_cases hTop : u.val = 2 * (s + 1)
        · have hE : u = ⟨2 * (s + 1), by omega0⟩ := Fin.ext hTop
          rw [hE, hV2Val]; omega0
        · exact (stefan_prefix_range hInv (by omega0) u (by omega0)).1
      have hJ1 : j1.val = 2 * (s + 1) + 1 := by
        by_cases hL : j1.val ≤ 2 * (s + 1)
        · have hB := hOldLo j1 hL; rw [hj1Eq] at hB; change c.val - (s + 1) ≤ c.val - (s + 2) at hB; omega0
        · omega0
      have hJ2 : j2.val = 2 * (s + 1) + 1 := by
        by_cases hL : j2.val ≤ 2 * (s + 1)
        · have hB := hOldLo j2 hL; rw [hj2Eq] at hB; change c.val - (s + 1) ≤ c.val - (s + 3) at hB; omega0
        · omega0
      have hSame : j1 = j2 := Fin.ext (by omega0)
      rw [hSame] at hj1Eq
      have hV : c.val - (s + 2) = c.val - (s + 3) := congrArg Fin.val (hj1Eq.symm.trans hj2Eq)
      omega0
    · omega0
  have hV3Val : (cyc.vert ⟨2 * (s + 1) + 1, hj⟩).val = c.val - ((s + 1) + 1) := by
    rcases bounds_of_permAdj perm hEdge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; exact stefan_v3_out hInv hj hV2Val (by omega0) (by omega0)
    · by_cases hGe : c.val - (s + 1) ≤ (cyc.vert ⟨2 * (s + 1) + 1, hj⟩).val
      · exfalso; exact stefan_v3_out hInv hj hV2Val hGe (by omega0)
      · omega0
  exact ⟨hS2LeC, hV3Val, by omega0⟩

/-- Exact Stefan-spiral lemma in the left-first orientation (`vert 1 = c - 1`). -/
theorem stefan_backEdges_left {m : Nat} (hm3 : 3 ≤ m) (hOdd : m % 2 = 1)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (hInj : ∀ r1 r2, perm r1 = perm r2 → r1 = r2)
    (c : Fin (m - 1))
    (hCUp : c.val + 1 ≤ (perm c.castSucc).val)
    (hCDown : (perm c.succ).val ≤ c.val)
    (cyc : ShortestReturnCycle (permAdj perm) c)
    (hFull : cyc.len = m - 1)
    (hLeftFirst : (cyc.vert ⟨1, by omega0⟩).val + 1 = c.val) :
    ∀ q : Nat, (hq : 2 * q < m - 1) →
      permAdj perm (cyc.vert ⟨m - 2, by omega0⟩) (cyc.vert ⟨2 * q, by omega0⟩) = true := by
  have hInv : ∀ s : Nat, StefanInv perm c cyc s := by
    intro s
    induction s with
    | zero => exact stefan_base hm3 hCUp hCDown cyc hFull hLeftFirst
    | succ s ih =>
      intro j hjLe hj
      by_cases hOld : j ≤ s
      · exact ih j hOld hj
      · have hJ : j = s + 1 := by omega0
        subst hJ
        have ⟨hCS1Lt, hV2, hP1⟩ := stefan_step_half1 cyc hFull ih hj
        have ⟨hS2LeC, hV3, hP2⟩ := stefan_step_half2 cyc hFull ih hj hCS1Lt hV2
        exact ⟨hS2LeC, hCS1Lt, hV2, hV3, hP1, hP2⟩
  let k := (m - 1) / 2
  have hM : m = 2 * k + 1 := by
    have hDiv := Data.Nat.Division.mod_add_div (m - 1) 2
    have hEvenM1 : (m - 1) % 2 = 0 := by omega0
    rw [hEvenM1, Nat.zero_add] at hDiv
    omega0
  have hLast := hInv (k - 1) (k - 1) (Nat.le_refl _) (by omega0)
  have hCEq : c.val = k := by omega0
  have hVertLast : cyc.vert ⟨m - 2, by omega0⟩ = ⟨0, by omega0⟩ := by
    apply Fin.ext
    have hIdx : (⟨m - 2, by omega0⟩ : Fin cyc.len) = ⟨2 * (k - 1) + 1, by omega0⟩ :=
      Fin.ext (by change m - 2 = 2 * (k - 1) + 1; omega0)
    rw [hIdx, hLast.2.2.2.1]
    change c.val - ((k - 1) + 1) = 0; omega0
  have hPerm1 : (perm ⟨1, by omega0⟩).val = m - 1 := by
    have hP := hLast.2.2.2.2.1
    rw [permNat_eq perm (c.val - (k - 1)) (by omega0)] at hP
    have hEq : (⟨c.val - (k - 1), by omega0⟩ : Fin ((m - 1) + 1)) = ⟨1, by omega0⟩ :=
      Fin.ext (by change c.val - (k - 1) = 1; omega0)
    rw [hEq] at hP; omega0
  have hPerm0 : (perm ⟨0, by omega0⟩).val = k := by
    obtain ⟨r0, hr0⟩ := surjective_of_injective_fin perm hInj ⟨k, by omega0⟩
    have hR0Zero : r0.val = 0 := by
      by_cases hPos : 1 ≤ r0.val
      · exfalso
        by_cases hLeK : r0.val ≤ k
        · let j := k - r0.val
          have hJ := hInv (k - 1) j (by omega0) (by omega0)
          have hP := hJ.2.2.2.2.1
          rw [permNat_eq perm (c.val - j) (by omega0)] at hP
          have hEqR : (⟨c.val - j, by omega0⟩ : Fin ((m - 1) + 1)) = r0 :=
            Fin.ext (by change c.val - j = r0.val; omega0)
          rw [hEqR, hr0] at hP; change k = c.val + j + 1 at hP; omega0
        · let j := r0.val - k - 1
          have hJ := hInv (k - 1) j (by omega0) (by omega0)
          have hP := hJ.2.2.2.2.2
          rw [permNat_eq perm (c.val + j + 1) (by omega0)] at hP
          have hEqR : (⟨c.val + j + 1, by omega0⟩ : Fin ((m - 1) + 1)) = r0 :=
            Fin.ext (by change c.val + j + 1 = r0.val; omega0)
          rw [hEqR, hr0] at hP; change k = c.val - (j + 1) at hP; omega0
      · omega0
    have hEq0 : r0 = ⟨0, by omega0⟩ := Fin.ext hR0Zero
    rw [hEq0] at hr0
    exact congrArg Fin.val hr0
  intro q hq
  have hQ := hInv (k - 1) q (by omega0) (by omega0)
  rw [hVertLast]
  exact permAdj_of_bounds perm (Or.inl ⟨by change (perm ⟨0, by omega0⟩).val ≤ (cyc.vert ⟨2 * q, by omega0⟩).val; omega0,
    by change (cyc.vert ⟨2 * q, by omega0⟩).val + 1 ≤ (perm ⟨1, by omega0⟩).val; omega0⟩)

/-- Full Stefan-spiral lemma in BOTH orientations (`vert 1 = c - 1` or `vert 1 = c + 1`). -/
theorem stefan_backEdges {m : Nat} (hm3 : 3 ≤ m) (hOdd : m % 2 = 1)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (hInj : ∀ r1 r2, perm r1 = perm r2 → r1 = r2)
    (c : Fin (m - 1))
    (hCUp : c.val + 1 ≤ (perm c.castSucc).val)
    (hCDown : (perm c.succ).val ≤ c.val)
    (cyc : ShortestReturnCycle (permAdj perm) c)
    (hFull : cyc.len = m - 1) :
    ∀ q : Nat, (hq : 2 * q < m - 1) →
      permAdj perm (cyc.vert ⟨m - 2, by omega0⟩) (cyc.vert ⟨2 * q, by omega0⟩) = true := by
  have hAdj1 : (cyc.vert ⟨1, by omega0⟩).val + 1 = c.val ∨
      (cyc.vert ⟨1, by omega0⟩).val = c.val + 1 := by
    have hE0 := cyc.edge_step ⟨0, by omega0⟩ (by change 0 + 1 < cyc.len; omega0)
    have h1Idx : (⟨(⟨0, by omega0⟩ : Fin cyc.len).val + 1, by change 0 + 1 < cyc.len; omega0⟩ : Fin cyc.len) =
        ⟨1, by omega0⟩ := Fin.ext rfl
    rw [cyc.start_eq, h1Idx] at hE0
    have hV1NeC : (cyc.vert ⟨1, by omega0⟩).val ≠ c.val := fun h => by
      have hEq : cyc.vert ⟨1, by omega0⟩ = cyc.vert ⟨0, by omega0⟩ :=
        Fin.ext (by rw [cyc.start_eq]; exact h)
      have hI := cyc.distinct _ _ hEq
      have hVal : (1 : Nat) = 0 := congrArg Fin.val hI; nomatch hVal
    have hIn01 : ∀ x : Fin (m - 1), permAdj perm c x = true → x = c ∨ x = cyc.vert ⟨1, by omega0⟩ := fun x hx => by
      obtain ⟨idx, hIdx⟩ := fullCycle_surj cyc hFull x
      by_cases hLe : idx.val ≤ 1
      · by_cases h0 : idx.val = 0
        · left; have hE : idx = ⟨0, by omega0⟩ := Fin.ext h0; rw [← hIdx, hE, cyc.start_eq]
        · right; have hE : idx = ⟨1, by omega0⟩ := Fin.ext (by change idx.val = 1; omega0); rw [← hIdx, hE]
      · exfalso
        have hNo := cyc.no_shortcut ⟨0, by omega0⟩ idx (by change 0 + 2 ≤ idx.val; omega0)
        rw [cyc.start_eq, hIdx, hx] at hNo; nomatch hNo
    rcases bounds_of_permAdj perm hE0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; omega0
    · by_cases hLt : (cyc.vert ⟨1, by omega0⟩).val < c.val
      · left
        have hCov := permAdj_of_bounds perm (src := c) (dst := ⟨c.val - 1, by omega0⟩)
          (Or.inr ⟨by change (perm c.succ).val ≤ c.val - 1; omega0,
                   by change (c.val - 1) + 1 ≤ (perm c.castSucc).val; omega0⟩)
        rcases hIn01 ⟨c.val - 1, by omega0⟩ hCov with hEqC | hEq1
        · have hV : c.val - 1 = c.val := congrArg Fin.val hEqC; omega0
        · have hV : c.val - 1 = (cyc.vert ⟨1, by omega0⟩).val := congrArg Fin.val hEq1; omega0
      · right
        have hC1Lt : c.val + 1 < m - 1 := by have := (cyc.vert ⟨1, by omega0⟩).isLt; omega0
        have hCov := permAdj_of_bounds perm (src := c) (dst := ⟨c.val + 1, hC1Lt⟩)
          (Or.inr ⟨by change (perm c.succ).val ≤ c.val + 1; omega0,
                   by change (c.val + 1) + 1 ≤ (perm c.castSucc).val; omega0⟩)
        rcases hIn01 ⟨c.val + 1, hC1Lt⟩ hCov with hEqC | hEq1
        · have hV : c.val + 1 = c.val := congrArg Fin.val hEqC; omega0
        · have hV : c.val + 1 = (cyc.vert ⟨1, by omega0⟩).val := congrArg Fin.val hEq1; omega0
  rcases hAdj1 with hLeft | hRight
  · exact stefan_backEdges_left hm3 hOdd perm hInj c hCUp hCDown cyc hFull hLeft
  · let rev : Fin ((m - 1) + 1) → Fin ((m - 1) + 1) := fun r => ⟨(m - 1) - r.val, by omega0⟩
    let revI : Fin (m - 1) → Fin (m - 1) := fun i => ⟨(m - 2) - i.val, by omega0⟩
    let perm' : Fin ((m - 1) + 1) → Fin ((m - 1) + 1) := fun r => rev (perm (rev r))
    have hRevInv : ∀ r, rev (rev r) = r := fun r => Fin.ext (by dsimp only [rev]; omega0)
    have hInj' : ∀ r1 r2, perm' r1 = perm' r2 → r1 = r2 := fun r1 r2 hEq => by
      have h1 := congrArg rev hEq
      dsimp only [perm'] at h1
      rw [hRevInv, hRevInv] at h1
      have h3 := congrArg rev (hInj (rev r1) (rev r2) h1)
      rw [hRevInv, hRevInv] at h3
      exact h3
    have hAdjMirror : ∀ a b : Fin (m - 1), permAdj perm' (revI a) (revI b) = permAdj perm a b := fun a b => by
      have hCS : (perm' (revI a).castSucc).val = (m - 1) - (perm a.succ).val := by
        dsimp only [perm', rev, revI]
        have hE : (⟨m - 1 - (m - 2 - a.val), by omega0⟩ : Fin ((m - 1) + 1)) = a.succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega0)
        exact congrArg (fun u => (m - 1) - (perm u).val) hE
      have hSC : (perm' (revI a).succ).val = (m - 1) - (perm a.castSucc).val := by
        dsimp only [perm', rev, revI]
        have hE : (⟨m - 1 - (m - 2 - a.val + 1), by omega0⟩ : Fin ((m - 1) + 1)) = a.castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc]; omega0)
        exact congrArg (fun u => (m - 1) - (perm u).val) hE
      have hB : (revI b).val = (m - 2) - b.val := rfl
      have hL1 := (perm a.castSucc).isLt
      have hL2 := (perm a.succ).isLt
      unfold permAdj
      rw [hCS, hSC, hB]
      by_cases hP : ((perm a.castSucc).val ≤ b.val ∧ b.val + 1 ≤ (perm a.succ).val) ∨
          ((perm a.succ).val ≤ b.val ∧ b.val + 1 ≤ (perm a.castSucc).val)
      · rw [decide_eq_true hP, decide_eq_true]
        rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega0, by omega0⟩
        · exact Or.inr ⟨by omega0, by omega0⟩
      · rw [decide_eq_false hP, decide_eq_false]
        intro hQ; apply hP; clear hP
        rcases hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega0, by omega0⟩
        · exact Or.inr ⟨by omega0, by omega0⟩
    let c' := revI c
    have hC'Up : c'.val + 1 ≤ (perm' c'.castSucc).val := by
      have hCS : (perm' (revI c).castSucc).val = (m - 1) - (perm c.succ).val := by
        dsimp only [perm', rev, revI]
        have hE : (⟨m - 1 - (m - 2 - c.val), by omega0⟩ : Fin ((m - 1) + 1)) = c.succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega0)
        exact congrArg (fun u => (m - 1) - (perm u).val) hE
      change (m - 2 - c.val) + 1 ≤ (perm' (revI c).castSucc).val
      rw [hCS]; omega0
    have hC'Down : (perm' c'.succ).val ≤ c'.val := by
      have hSC : (perm' (revI c).succ).val = (m - 1) - (perm c.castSucc).val := by
        dsimp only [perm', rev, revI]
        have hE : (⟨m - 1 - (m - 2 - c.val + 1), by omega0⟩ : Fin ((m - 1) + 1)) = c.castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc]; omega0)
        exact congrArg (fun u => (m - 1) - (perm u).val) hE
      change (perm' (revI c).succ).val ≤ m - 2 - c.val
      rw [hSC]; omega0
    let cyc' : ShortestReturnCycle (permAdj perm') c' :=
      { len := cyc.len
        twoLe := cyc.twoLe
        lenLe := cyc.lenLe
        vert := fun i => revI (cyc.vert i)
        start_eq := congrArg revI cyc.start_eq
        edge_step := fun i hi => by rw [hAdjMirror]; exact cyc.edge_step i hi
        edge_close := by rw [hAdjMirror]; exact cyc.edge_close
        distinct := fun i j hEq =>
          cyc.distinct i j (Fin.ext (by have hV := congrArg Fin.val hEq; dsimp only [revI] at hV; omega0))
        no_shortcut := fun i j hGap => by rw [hAdjMirror]; exact cyc.no_shortcut i j hGap
        no_early_return := fun i h1 h2 => by rw [hAdjMirror]; exact cyc.no_early_return i h1 h2 }
    have hLeft' : (cyc'.vert ⟨1, by change 1 < cyc.len; omega0⟩).val + 1 = c'.val := by
      change ((m - 2) - (cyc.vert ⟨1, by omega0⟩).val) + 1 = (m - 2) - c.val
      have := (cyc.vert ⟨1, by omega0⟩).isLt
      omega0
    intro q hq
    have hRes := stefan_backEdges_left hm3 hOdd perm' hInj' c' hC'Up hC'Down cyc' hFull hLeft' q hq
    dsimp only [cyc'] at hRes
    rw [hAdjMirror] at hRes
    exact hRes


end Purelib.Dynamics.Interval.Sharkovsky
end
