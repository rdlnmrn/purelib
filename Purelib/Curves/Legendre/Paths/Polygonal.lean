module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Legendre.Paths.AffineLeg.Projection
public import Purelib.Curves.Legendre.Paths.Frame
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Segment.Clearance
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Word.Basic

/-! # Intrinsic finite polygonal Legendre path preparation

Prepares any finite sequence of Gaussian-rational affine Legendre legs avoiding
zero and one — including diagonal legs, stationary legs, reversed legs, and
vertices with real-projection ties — into one shared separating chart, certified
vertex frames, and an ordered signed three-strand braid word invariant across
paid separating charts.
-/

public section

namespace Purelib.Curves.Legendre.Paths.Polygonal

open Purelib.Curves.Legendre.Paths
open Purelib.Curves.Legendre.Paths.AffineLeg
open Purelib.Curves.Legendre.Paths.AffineLeg.Projection
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Knot.Braid

set_option genInjectivity false in
/-- Complete prepared data for a finite polygonal Legendre path in one shared separating chart. -/
structure Prepared (size : Nat) (vertices : Fin (size + 1) → Canonical) where
  /-- Whole-leg clearances from zero and one on every original affine leg. -/
  safe : (index : Fin size) → AffineLeg.Safe (vertices index.castSucc) (vertices index.succ)
  /-- Source vertex avoids zero. -/
  sourceNonzero : vertices 0 ≠ 0
  /-- Source vertex avoids one. -/
  sourceNotOne : vertices 0 ≠ 1
  /-- The single separating chart slope computed from all retained vertices. -/
  slope : Rational
  /-- The retained slope is literally the vertex-family separating chart. -/
  slope_eq : slope = Paths.Projection.forParameters vertices
  /-- Certified crossing/gap events on every original affine leg in that shared chart. -/
  events : (index : Fin size) → Events (vertices index.castSucc) (vertices index.succ) slope

constructive_injectivity Prepared

namespace Prepared

variable {size : Nat} {vertices : Fin (size + 1) → Canonical}

/-- Every vertex of a prepared polygonal path avoids zero and one. -/
theorem vertex_regular (prepared : Prepared size vertices) (index : Fin (size + 1)) :
    vertices index ≠ 0 ∧ vertices index ≠ 1 := by
  cases index with
  | mk val isLt =>
    cases val with
    | zero => exact ⟨prepared.sourceNonzero, prepared.sourceNotOne⟩
    | succ k =>
      have hk : k < size := Nat.lt_of_succ_lt_succ isLt
      have legSafe := prepared.safe ⟨k, hk⟩
      have h0 := legSafe.1.avoids 1 (by decide +kernel) (by decide +kernel)
      have h1 := legSafe.2.avoids 1 (by decide +kernel) (by decide +kernel)
      rw [Segment.line_segment_one] at h0 h1
      exact ⟨h0, h1⟩

/-- Construct the certified vertex frame at any vertex index in the shared chart. -/
def frame (prepared : Prepared size vertices) (index : Fin (size + 1)) :
    Frame (vertices index) :=
  (Frame.ofParameters vertices (fun i => (prepared.vertex_regular i).1)
    (fun i => (prepared.vertex_regular i).2)).get index

/-- Each constructed vertex frame uses the shared polygonal chart slope. -/
theorem frame_slope (prepared : Prepared size vertices) (index : Fin (size + 1)) :
    (prepared.frame index).projectionSlope = prepared.slope := by
  rw [frame, Frame.ofParameters_slope, prepared.slope_eq]

/-- The ordered signed braid word of leg `index`. -/
def legWord (prepared : Prepared size vertices) (index : Fin size) : Word 3 :=
  (prepared.events index).word (prepared.safe index)

/-- Each affine leg contributes at most two braid generators. -/
theorem legWord_length_le (prepared : Prepared size vertices) (index : Fin size) :
    (prepared.legWord index).length ≤ 2 :=
  Events.word_length_le (prepared.events index) (prepared.safe index)

/-- Ordered signed three-strand braid word of the complete polygonal path. -/
def word (prepared : Prepared size vertices) : Word 3 :=
  (List.ofFn (fun index : Fin size => prepared.legWord index)).flatten

/-- Helper bounding the flattened length of a list of words of length at most two. -/
private theorem length_flatten_le_two_mul :
    ∀ (words : List (Word 3)), (∀ w ∈ words, w.length ≤ 2) → words.flatten.length ≤ 2 * words.length
  | [], _ => Nat.le_refl 0
  | w :: rest, bound => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hw : w.length ≤ 2 := bound w (List.mem_cons_self)
    have hrest : rest.flatten.length ≤ 2 * rest.length :=
      length_flatten_le_two_mul rest (fun u hu => bound u (List.mem_cons_of_mem w hu))
    omega0

/-- The complete polygonal braid word has at most two generators per input affine leg. -/
theorem word_length_le (prepared : Prepared size vertices) :
    prepared.word.length ≤ 2 * size := by
  unfold word
  have bound := length_flatten_le_two_mul (List.ofFn (fun index : Fin size => prepared.legWord index))
    (fun w hw => by
      rcases OfFn.Basic.mem_ofFn.mp hw with ⟨index, rfl⟩
      exact prepared.legWord_length_le index)
  rw [OfFn.Basic.length_ofFn] at bound
  exact bound

/-- Every leg word agrees with that leg's own independent endpoint chart word. -/
theorem legWord_eq_ofSafe (prepared : Prepared size vertices) (index : Fin size)
    (hEvent : prepared.events index =
      Events.inVertexChart vertices ⟨prepared.slope, prepared.slope_eq⟩ index.castSucc index.succ
        (prepared.safe index)) :
    prepared.legWord index = (Events.ofSafe (prepared.safe index)).2.word (prepared.safe index) := by
  rw [legWord, hEvent]
  exact Events.inVertexChart_word_eq_ofSafe vertices ⟨prepared.slope, prepared.slope_eq⟩
    index.castSucc index.succ (prepared.safe index)

/-- Any two preparations in paid separating charts yield the exact same complete polygonal braid word. -/
theorem word_eq_of_slopeCost {first last : Rational}
    (safe : (index : Fin size) → AffineLeg.Safe (vertices index.castSucc) (vertices index.succ))
    (leftEvents : (index : Fin size) → Events (vertices index.castSucc) (vertices index.succ) first)
    (rightEvents : (index : Fin size) → Events (vertices index.castSucc) (vertices index.succ) last)
    (leftPaid : ∀ index : Fin (size + 1), Paths.Projection.slopeCost (vertices index) < first)
    (rightPaid : ∀ index : Fin (size + 1), Paths.Projection.slopeCost (vertices index) < last) :
    (List.ofFn (fun index : Fin size => (leftEvents index).word (safe index))).flatten =
      (List.ofFn (fun index : Fin size => (rightEvents index).word (safe index))).flatten := by
  congr 1
  apply OfFn.Basic.ofFn_congr
  intro index
  exact Events.word_eq_of_slopeCost (leftEvents index) (rightEvents index) (safe index)
    (leftPaid index.castSucc) (leftPaid index.succ)
    (rightPaid index.castSucc) (rightPaid index.succ)

/-- Two paid-chart leg words with identical endpoints agree regardless of which safety witness is supplied. -/
private theorem word_eq_of_endpoints {s1 f1 s2 f2 : Canonical} {slope1 slope2 : Rational}
    (hs : s1 = s2) (hf : f1 = f2)
    (e1 : Events s1 f1 slope1) (safe1 : AffineLeg.Safe s1 f1)
    (e2 : Events s2 f2 slope2) (safe2 : AffineLeg.Safe s2 f2)
    (p1 : Paths.Projection.slopeCost s1 < slope1) (p2 : Paths.Projection.slopeCost f1 < slope1)
    (q1 : Paths.Projection.slopeCost s2 < slope2) (q2 : Paths.Projection.slopeCost f2 < slope2) :
    e1.word safe1 = e2.word safe2 := by
  subst hs; subst hf
  exact (Events.word_eq_of_safe e1 safe1 safe2).trans
    (Events.word_eq_of_slopeCost e1 e2 safe2 p1 p2 q1 q2)

/-- Reverse a finite sequence of vertices. -/
@[expose] def reverseVertices {n : Nat} (vs : Fin (n + 1) → Canonical) : Fin (n + 1) → Canonical :=
  fun i => vs i.rev

/-- Reversing `index.castSucc` equals `(Fin.rev index).succ`. -/
private theorem rev_castSucc {n : Nat} (index : Fin n) :
    (index.castSucc : Fin (n + 1)).rev = index.rev.succ := by
  apply Fin.ext
  simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]
  omega0

/-- Reversing `index.succ` equals `(Fin.rev index).castSucc`. -/
private theorem rev_succ {n : Nat} (index : Fin n) :
    (index.succ : Fin (n + 1)).rev = index.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]
  omega0

/-- Reversing a list of braid words and inverting each word equals inverting the flattened word. -/
private theorem inverse_flatten :
    ∀ (words : List (Word 3)),
      Word.inverse words.flatten = (words.reverse.map Word.inverse).flatten
  | [] => rfl
  | w :: rest => by
    rw [List.flatten_cons, Word.inverse_append, Reverse.reverse_cons,
      Map.map_append, List.map_cons, List.map_nil,
      Flatten.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, inverse_flatten rest]

/-- Reversing `List.ofFn f` reads `f` in reverse index order. -/
private theorem ofFn_rev {α : Type u} :
    ∀ {n : Nat} (f : Fin n → α),
      List.ofFn (fun i : Fin n => f i.rev) = (List.ofFn f).reverse
  | 0, _ => rfl
  | n + 1, f => by
    rw [OfFn.Basic.ofFn_succ]
    have h0 : (0 : Fin (n + 1)).rev = Fin.last n := by
      apply Fin.ext; simp only [Fin.rev, Fin.val_zero, Fin.val_last]; omega0
    have hstep : List.ofFn (fun i : Fin n => f i.succ.rev) =
        List.ofFn (fun i : Fin n => f i.rev.castSucc) :=
      OfFn.Basic.ofFn_congr (fun i => congrArg f (rev_succ i))
    rw [h0, hstep, ofFn_rev (fun i : Fin n => f i.castSucc),
      OfFn.Basic.ofFn_succ_last (function := f), Reverse.reverse_append]
    rfl

/-- Reverse a prepared polygonal Legendre path, preserving whole-leg safety and shared separating chart. -/
def reverse (prepared : Prepared size vertices) :
    Prepared size (reverseVertices vertices) :=
  let revVerts := reverseVertices vertices
  let revSafe : (index : Fin size) → AffineLeg.Safe (revVerts index.castSucc) (revVerts index.succ) :=
    fun index => by
      change AffineLeg.Safe (vertices index.castSucc.rev) (vertices index.succ.rev)
      rw [rev_castSucc, rev_succ]
      exact (prepared.safe index.rev).reverse
  let slope := Paths.Projection.forParameters revVerts
  let regLast := prepared.vertex_regular (Fin.last size)
  have hrev0 : reverseVertices vertices 0 = vertices (Fin.last size) := by
    change vertices (0 : Fin (size + 1)).rev = vertices (Fin.last size)
    congr 1
  { safe := revSafe
    sourceNonzero := by rw [hrev0]; exact regLast.1
    sourceNotOne := by rw [hrev0]; exact regLast.2
    slope := slope
    slope_eq := rfl
    events := fun index =>
      Events.inVertexChart revVerts ⟨slope, rfl⟩ index.castSucc index.succ (revSafe index) }

/-- Reversing a prepared polygonal Legendre path inverts its complete signed braid word. -/
theorem word_reverse (prepared : Prepared size vertices) :
    prepared.reverse.word = Word.inverse prepared.word := by
  unfold word
  rw [inverse_flatten]
  congr 1
  have hPointwise : ∀ index : Fin size,
      prepared.reverse.legWord index = Word.inverse (prepared.legWord index.rev) := by
    intro index
    have hcs : reverseVertices vertices index.castSucc = vertices index.rev.succ :=
      congrArg vertices (rev_castSucc index)
    have hs : reverseVertices vertices index.succ = vertices index.rev.castSucc :=
      congrArg vertices (rev_succ index)
    have h1 : Paths.Projection.slopeCost (reverseVertices vertices index.castSucc) < prepared.reverse.slope := by
      rw [prepared.reverse.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _
    have h2 : Paths.Projection.slopeCost (reverseVertices vertices index.succ) < prepared.reverse.slope := by
      rw [prepared.reverse.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _
    have h3 : Paths.Projection.slopeCost (vertices index.rev.succ) < prepared.slope := by
      rw [prepared.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _
    have h4 : Paths.Projection.slopeCost (vertices index.rev.castSucc) < prepared.slope := by
      rw [prepared.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _
    exact (word_eq_of_endpoints hcs hs (prepared.reverse.events index) (prepared.reverse.safe index)
      (prepared.events index.rev).reverse (prepared.safe index.rev).reverse h1 h2 h3 h4).trans
      (Events.word_reverse (prepared.events index.rev) (prepared.safe index.rev))
  rw [OfFn.Basic.ofFn_congr hPointwise, ofFn_rev (fun i : Fin size => Word.inverse (prepared.legWord i)),
    Reverse.map_reverse]
  congr 1
  rw [OfFn.Basic.map_ofFn]
  rfl

/-- Concatenate two vertex sequences that meet at the shared middle vertex. -/
@[expose] def appendVertices {m n : Nat} (first : Fin (m + 1) → Canonical)
    (second : Fin (n + 1) → Canonical) : Fin (m + n + 1) → Canonical :=
  fun i =>
    if h : i.val ≤ m then first ⟨i.val, Nat.lt_succ_of_le h⟩
    else second ⟨i.val - m, by omega0⟩

/-- Concatenate two prepared polygonal Legendre paths meeting at a common endpoint. -/
def append {m n : Nat} {firstVerts : Fin (m + 1) → Canonical} {secondVerts : Fin (n + 1) → Canonical}
    (first : Prepared m firstVerts) (second : Prepared n secondVerts)
    (join : firstVerts (Fin.last m) = secondVerts 0) :
    Prepared (m + n) (appendVertices firstVerts secondVerts) :=
  let verts := appendVertices firstVerts secondVerts
  let safeAll : (index : Fin (m + n)) → AffineLeg.Safe (verts index.castSucc) (verts index.succ) :=
    fun index => by
      dsimp only [verts, appendVertices]
      by_cases h : index.val < m
      · have h1 : index.castSucc.val ≤ m := Nat.le_of_lt h
        have h2 : index.succ.val ≤ m := h
        rw [dite_eq_left h1, dite_eq_left h2]
        exact first.safe ⟨index.val, h⟩
      · have h2 : ¬ (index.succ.val ≤ m) := by change ¬ (index.val + 1 ≤ m); omega0
        rw [dite_eq_right h2]
        by_cases heq : index.val = m
        · have h1 : index.castSucc.val ≤ m := by change index.val ≤ m; omega0
          rw [dite_eq_left h1]
          have hfirst : firstVerts ⟨index.castSucc.val, Nat.lt_succ_of_le h1⟩ = secondVerts 0 := by
            have heqFin : (⟨index.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) = Fin.last m := by
              apply Fin.ext; exact heq
            rw [heqFin, join]
          have hsec : (⟨index.succ.val - m, by omega0⟩ : Fin (n + 1)) = (⟨0, by omega0⟩ : Fin n).succ := by
            apply Fin.ext; change index.val + 1 - m = 1; omega0
          rw [hfirst, hsec]
          exact second.safe ⟨0, by omega0⟩
        · have h1 : ¬ (index.castSucc.val ≤ m) := by change ¬ (index.val ≤ m); omega0
          rw [dite_eq_right h1]
          have hidx : index.val - m < n := by omega0
          have hcs : (⟨index.castSucc.val - m, by omega0⟩ : Fin (n + 1)) =
              (⟨index.val - m, hidx⟩ : Fin n).castSucc := by
            apply Fin.ext; rfl
          have hs : (⟨index.succ.val - m, by omega0⟩ : Fin (n + 1)) = (⟨index.val - m, hidx⟩ : Fin n).succ := by
            apply Fin.ext; change index.val + 1 - m = index.val - m + 1; omega0
          rw [hcs, hs]
          exact second.safe ⟨index.val - m, hidx⟩
  let slope := Paths.Projection.forParameters verts
  have h0 : appendVertices firstVerts secondVerts 0 = firstVerts 0 := by
    dsimp only [appendVertices]
    have hz : (0 : Fin (m + n + 1)).val ≤ m := Nat.zero_le m
    rw [dite_eq_left hz]
    rfl
  { safe := safeAll
    sourceNonzero := by rw [h0]; exact first.sourceNonzero
    sourceNotOne := by rw [h0]; exact first.sourceNotOne
    slope := slope
    slope_eq := rfl
    events := fun index =>
      Events.inVertexChart verts ⟨slope, rfl⟩ index.castSucc index.succ (safeAll index) }

/-- Split `List.ofFn` on `Fin (m + n)` into its prefix on `Fin m` and suffix on `Fin n`. -/
private theorem ofFn_add {α : Type u} (m n : Nat) (f : Fin (m + n) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) ++
        List.ofFn (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.append_nil]
    apply OfFn.Basic.ofFn_congr
    intro i
    rfl
  | succ k ih =>
    have h1 := OfFn.Basic.ofFn_succ_last (function := f)
    have h2 := OfFn.Basic.ofFn_succ_last
      (function := fun j : Fin (k + 1) => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)
    have hih := ih (fun i : Fin (m + k) => f i.castSucc)
    exact h1.trans ((congrArg (· ++ [f (Fin.last (m + k))]) hih).trans
      (by rw [List.append_assoc, h2]; rfl))

/-- Concatenating two prepared polygonal Legendre paths concatenates their signed braid words. -/
theorem word_append {m n : Nat} {firstVerts : Fin (m + 1) → Canonical}
    {secondVerts : Fin (n + 1) → Canonical}
    (first : Prepared m firstVerts) (second : Prepared n secondVerts)
    (join : firstVerts (Fin.last m) = secondVerts 0) :
    (first.append second join).word = first.word ++ second.word := by
  unfold word
  rw [ofFn_add m n, Flatten.flatten_append]
  congr 1
  · congr 1
    apply OfFn.Basic.ofFn_congr
    intro index
    have hlt : index.val < m := index.isLt
    let j : Fin (m + n) := ⟨index.val, Nat.lt_of_lt_of_le hlt (Nat.le_add_right m n)⟩
    have eq1 : appendVertices firstVerts secondVerts j.castSucc = firstVerts index.castSucc := by
      dsimp only [appendVertices]
      have h1 : j.castSucc.val ≤ m := Nat.le_of_lt hlt
      rw [dite_eq_left h1]
      rfl
    have eq2 : appendVertices firstVerts secondVerts j.succ = firstVerts index.succ := by
      dsimp only [appendVertices]
      have h2 : j.succ.val ≤ m := hlt
      rw [dite_eq_left h2]
      rfl
    exact word_eq_of_endpoints eq1 eq2
      ((first.append second join).events j) ((first.append second join).safe j)
      (first.events index) (first.safe index)
      (by rw [(first.append second join).slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
      (by rw [(first.append second join).slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
      (by rw [first.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
      (by rw [first.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
  · congr 1
    apply OfFn.Basic.ofFn_congr
    intro index
    let j : Fin (m + n) := ⟨m + index.val, Nat.add_lt_add_left index.isLt m⟩
    have eq1 : appendVertices firstVerts secondVerts j.castSucc = secondVerts index.castSucc := by
      dsimp only [appendVertices]
      by_cases hz : index.val = 0
      · have hle : j.castSucc.val ≤ m := by change m + index.val ≤ m; omega0
        rw [dite_eq_left hle]
        have hf : (⟨j.castSucc.val, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)) = Fin.last m := by
          apply Fin.ext; change m + index.val = m; omega0
        have hs : index.castSucc = 0 := by apply Fin.ext; exact hz
        rw [hf, hs, join]
      · have hgt : ¬ (j.castSucc.val ≤ m) := by change ¬ (m + index.val ≤ m); omega0
        rw [dite_eq_right hgt]
        congr 1; apply Fin.ext; change m + index.val - m = index.val; omega0
    have eq2 : appendVertices firstVerts secondVerts j.succ = secondVerts index.succ := by
      dsimp only [appendVertices]
      have hgt : ¬ (j.succ.val ≤ m) := by change ¬ (m + index.val + 1 ≤ m); omega0
      rw [dite_eq_right hgt]
      congr 1; apply Fin.ext; change m + index.val + 1 - m = index.val + 1; omega0
    exact word_eq_of_endpoints eq1 eq2
      ((first.append second join).events j) ((first.append second join).safe j)
      (second.events index) (second.safe index)
      (by rw [(first.append second join).slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
      (by rw [(first.append second join).slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
      (by rw [second.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)
      (by rw [second.slope_eq]; exact Paths.Projection.slopeCost_lt_forParameters _ _)

end Prepared

/-- Inspect every affine leg of a vertex sequence in order, retaining all clearances or the first collision. -/
private def checkAllLegs :
    (size : Nat) → (vertices : Fin (size + 1) → Canonical) →
    Sum ((index : Fin size) → AffineLeg.Safe (vertices index.castSucc) (vertices index.succ))
      (Σ index : Fin size, AffineLeg.Collision (vertices index.castSucc) (vertices index.succ))
  | 0, _ => .inl (fun index => Fin.elim0 index)
  | n + 1, vertices =>
    match AffineLeg.check (vertices 0) (vertices (Fin.succ 0)) with
    | .inr hit => .inr ⟨0, hit⟩
    | .inl first =>
      match checkAllLegs n (fun i => vertices i.succ) with
      | .inr ⟨idx, hit⟩ => .inr ⟨idx.succ, hit⟩
      | .inl rest =>
        .inl (fun index =>
          match index with
          | ⟨0, _⟩ => first
          | ⟨k + 1, hk⟩ => rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Checked coefficient-first frontend for an arbitrary Gaussian-rational polygonal Legendre path.

Requires no caller clearances, frames, charts, or braid words. Succeeds with a
complete shared-chart preparation or returns either an exact singular source
witness or the first indexed affine collision with `0` or `1`.
-/
def checkPrepare (size : Nat) (vertices : Fin (size + 1) → Canonical) :
    Sum (Prepared size vertices)
      (Sum {excluded : Canonical // (excluded = 0 ∨ excluded = 1) ∧ vertices 0 = excluded}
        (Σ index : Fin size, AffineLeg.Collision (vertices index.castSucc) (vertices index.succ))) :=
  if atZero : vertices 0 = 0 then
    .inr (.inl ⟨0, Or.inl rfl, atZero⟩)
  else if atOne : vertices 0 = 1 then
    .inr (.inl ⟨1, Or.inr rfl, atOne⟩)
  else
    match checkAllLegs size vertices with
    | .inr collision => .inr (.inr collision)
    | .inl safe =>
      let slope := Paths.Projection.forParameters vertices
      .inl {
        safe := safe
        sourceNonzero := atZero
        sourceNotOne := atOne
        slope := slope
        slope_eq := rfl
        events := fun index =>
          Events.inVertexChart vertices ⟨slope, rfl⟩ index.castSucc index.succ (safe index)
      }

/-- Total intrinsic preparation of a polygonal Legendre path avoiding zero and one.

Computes clearances, separating chart, vertex frames, and ordered signed braid
word internally from intrinsic whole-leg avoidance alone.
-/
def prepare (size : Nat) (vertices : Fin (size + 1) → Canonical)
    (avoidsZero : ∀ index : Fin size, Segment.Avoids (vertices index.castSucc) (vertices index.succ) 0)
    (avoidsOne : ∀ index : Fin size, Segment.Avoids (vertices index.castSucc) (vertices index.succ) 1)
    (sourceNonzero : vertices 0 ≠ 0) (sourceNotOne : vertices 0 ≠ 1) :
    Prepared size vertices :=
  let safe : (index : Fin size) → AffineLeg.Safe (vertices index.castSucc) (vertices index.succ) :=
    fun index => AffineLeg.Safe.ofAvoidance (avoidsZero index) (avoidsOne index)
  let slope := Paths.Projection.forParameters vertices
  { safe := safe
    sourceNonzero := sourceNonzero
    sourceNotOne := sourceNotOne
    slope := slope
    slope_eq := rfl
    events := fun index =>
      Events.inVertexChart vertices ⟨slope, rfl⟩ index.castSucc index.succ (safe index) }

/-- Intrinsic avoidance guarantees that `checkPrepare` succeeds without any search hypothesis. -/
theorem checkPrepare_succeeds (size : Nat) (vertices : Fin (size + 1) → Canonical)
    (avoidsZero : ∀ index : Fin size, Segment.Avoids (vertices index.castSucc) (vertices index.succ) 0)
    (avoidsOne : ∀ index : Fin size, Segment.Avoids (vertices index.castSucc) (vertices index.succ) 1)
    (sourceNonzero : vertices 0 ≠ 0) (sourceNotOne : vertices 0 ≠ 1) :
    ∃ prepared : Prepared size vertices, checkPrepare size vertices = .inl prepared := by
  cases h : checkPrepare size vertices with
  | inl prepared => exact ⟨prepared, rfl⟩
  | inr invalid =>
    exfalso
    cases invalid with
    | inl src =>
      rcases src.property.1 with z | o
      · exact sourceNonzero (src.property.2.trans z)
      · exact sourceNotOne (src.property.2.trans o)
    | inr entry =>
      rcases entry with ⟨index, hit⟩
      cases hit with
      | inl hit0 => exact hit0.not_avoids (avoidsZero index)
      | inr hit1 => exact hit1.not_avoids (avoidsOne index)

/-- Any leg colliding with `0` or `1` forces `checkPrepare` to return a certified rejection. -/
theorem checkPrepare_rejects_of_hit (size : Nat) (vertices : Fin (size + 1) → Canonical)
    (index : Fin size) (time : Rational) (nonneg : 0 ≤ time) (atMostOne : time ≤ 1)
    (hits : line (vertices index.castSucc) (vertices index.succ - vertices index.castSucc) time = 0 ∨
      line (vertices index.castSucc) (vertices index.succ - vertices index.castSucc) time = 1) :
    (checkPrepare size vertices).isRight = true := by
  cases h : checkPrepare size vertices with
  | inr _ => rfl
  | inl prepared =>
    exfalso
    rcases hits with h0 | h1
    · exact (prepared.safe index).1.avoids time nonneg atMostOne h0
    · exact (prepared.safe index).2.avoids time nonneg atMostOne h1

end Purelib.Curves.Legendre.Paths.Polygonal

end
