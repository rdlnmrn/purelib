module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
import Purelib.Data.List.Deduplicate.Ordered
import Purelib.Data.List.OfFn.Basic
-- Read the original three cases of the cyclic corner selector.
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Indexed mesh proposals from original cyclic edge-root occurrences -/

namespace Purelib.Geometry.Surfaces.Implicit.MeshProposal

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List
open Purelib.Data.List.Deduplicate
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}

/-- Identifying the retained roots identifies each of their original endpoints. -/
private theorem sameKey_of_eq {left right : EdgeRoot values} (equal : left = right) : SameKey left right := by
  cases equal
  exact ⟨rfl, rfl⟩

/-- Decide original edge-key equality using the same endpoints as the mesh checker. -/
local instance edgeRootDecidableEq : DecidableEq (EdgeRoot values) := fun left right =>
  if equal : left.val.start = right.val.start ∧ left.val.finish = right.val.finish then
    isTrue (sameKey_eq equal)
  else
    isFalse (fun same => equal (sameKey_of_eq same))

/-- Putting three indices in cyclic order preserves all three original corner readings. -/
private theorem indexedCorner {count : Nat} (atCorner : Fin 3 → Fin count) (slot : Fin 3) :
    SewnPrimitiveFaces.corner ⟨atCorner 0, atCorner 1, atCorner 2⟩ slot = atCorner slot := by
  have casesOfSlot : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
  rcases casesOfSlot slot with equal | equal | equal <;> cases equal <;> rfl

/-- Strict lexicographic order on edge-root endpoint indices. -/
private def edgeRootLt (left right : EdgeRoot values) : Bool :=
  if left.val.start.val < right.val.start.val then true
  else if left.val.start.val = right.val.start.val then decide (left.val.finish.val < right.val.finish.val)
  else false

/-- `edgeRootLt` is irreflexive. -/
private theorem edgeRootLt_irrefl (edge : EdgeRoot values) : edgeRootLt edge edge = false := by
  unfold edgeRootLt
  rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  exact decide_eq_false (Nat.lt_irrefl _)

/-- `edgeRootLt` is transitive. -/
private theorem edgeRootLt_trans (first middle last : EdgeRoot values)
    (h1 : edgeRootLt first middle = true) (h2 : edgeRootLt middle last = true) :
    edgeRootLt first last = true := by
  unfold edgeRootLt at h1 h2 ⊢
  by_cases h1s : first.val.start.val < middle.val.start.val
  · by_cases h2s : middle.val.start.val < last.val.start.val
    · exact ite_eq_left (Nat.lt_trans h1s h2s)
    · rw [ite_eq_right h2s] at h2
      by_cases h2e : middle.val.start.val = last.val.start.val
      · exact ite_eq_left (h2e ▸ h1s)
      · rw [ite_eq_right h2e] at h2; cases h2
  · rw [ite_eq_right h1s] at h1
    by_cases h1e : first.val.start.val = middle.val.start.val
    · rw [ite_eq_left h1e] at h1
      have h1f : first.val.finish.val < middle.val.finish.val := of_decide_eq_true h1
      by_cases h2s : middle.val.start.val < last.val.start.val
      · exact ite_eq_left (h1e.symm ▸ h2s)
      · rw [ite_eq_right h2s] at h2
        by_cases h2e : middle.val.start.val = last.val.start.val
        · rw [ite_eq_left h2e] at h2
          have h2f : middle.val.finish.val < last.val.finish.val := of_decide_eq_true h2
          have hne : ¬ first.val.start.val < last.val.start.val := by
            rw [h1e, h2e]; exact Nat.lt_irrefl _
          rw [ite_eq_right hne, ite_eq_left (h1e.trans h2e)]
          exact decide_eq_true (Nat.lt_trans h1f h2f)
        · rw [ite_eq_right h2e] at h2; cases h2
    · rw [ite_eq_right h1e] at h1; cases h1

/-- Retain a unique bank and exact indexed faces, together with the checked original occurrences. -/
private def sourceProposal (source : Fin faceCount → Fin 3 → EdgeRoot values) :
    { proposal : MeshProposal source // (∀ first last, proposal.Separates first last) ∧
      (∀ face slot, proposal.Matches face slot) ∧
      (∀ vertex, ∃ face slot, proposal.keys vertex = source face slot) } := by
  let occurrence (packed : Fin (faceCount * 3)) := source (divNat packed) (modNat packed)
  let dedup := Ordered.deduplicateOrdered edgeRootLt edgeRootLt_irrefl edgeRootLt_trans occurrence
  let corner (face : Fin faceCount) (slot : Fin 3) : Fin dedup.values.size :=
    let packed := Fin.mkDivMod face slot
    dedup.indexOf[packed.val]'(dedup.indexOf_size.symm ▸ packed.isLt)
  let faceAt (face : Fin faceCount) : Stokes.OrientedTriangle dedup.values.size :=
    ⟨corner face 0, corner face 1, corner face 2⟩
  let faceArr := (List.ofFn faceAt).toArray
  have faceArr_size : faceArr.size = faceCount := OfFn.Basic.length_ofFn
  let proposal : MeshProposal source :=
    ⟨dedup.values.size,
      (fun index => dedup.values[index.val]'index.isLt),
      (fun face => faceArr[face.val]'(Nat.lt_of_lt_of_eq face.isLt faceArr_size.symm))⟩
  refine ⟨proposal, ?_, ?_, ?_⟩
  · intro first last same
    exact dedup.unique first last (sameKey_eq same)
  · intro face slot
    apply sameKey_of_eq
    let packed := Fin.mkDivMod face slot
    have faceBound : face.val < (List.ofFn faceAt).length := Nat.lt_of_lt_of_eq face.isLt faceArr_size.symm
    have faceEq : faceArr[face.val]'faceBound = faceAt face :=
      OfFn.Basic.getElem_ofFn faceAt face faceBound
    have corner_eq : SewnPrimitiveFaces.corner (proposal.faces face) slot = corner face slot := by
      change SewnPrimitiveFaces.corner (faceArr[face.val]'faceBound) slot = corner face slot
      rw [faceEq]
      exact indexedCorner (corner face) slot
    change proposal.keys (SewnPrimitiveFaces.corner (proposal.faces face) slot) = source face slot
    rw [corner_eq]
    have hMatch := dedup.matchesSource packed
    refine hMatch.trans ?_
    change source (divNat packed) (modNat packed) = source face slot
    rw [show packed = Fin.mkDivMod face slot from rfl, divNat_mkDivMod, modNat_mkDivMod]
  · intro vertex
    obtain ⟨packed, same⟩ := dedup.origin vertex
    exact ⟨divNat packed, modNat packed, same⟩

/-- Build the original mesh proposal from the cyclic edge keys in face-major order.

The first occurrence of each ambient edge supplies one vertex index.
The cached indices give each original face its original cyclic triple.
The existing preparation checks the resulting incidence and vertex links.
-/
public def ofSource (source : Fin faceCount → Fin 3 → EdgeRoot values) : MeshProposal source :=
  (sourceProposal source).val

/-- Equal original edge keys identify the same generated mesh vertex. -/
public theorem ofSource_separates (source : Fin faceCount → Fin 3 → EdgeRoot values)
    (first last : Fin (ofSource source).vertexCount) : (ofSource source).Separates first last :=
  (sourceProposal source).property.1 first last

/-- Each generated indexed corner has exactly its original cyclic edge key. -/
public theorem ofSource_matches (source : Fin faceCount → Fin 3 → EdgeRoot values)
    (face : Fin faceCount) (slot : Fin 3) : (ofSource source).Matches face slot :=
  (sourceProposal source).property.2.1 face slot

/-- Each generated vertex retains the key of an actual original face corner. -/
public theorem ofSource_key_origin (source : Fin faceCount → Fin 3 → EdgeRoot values)
    (vertex : Fin (ofSource source).vertexCount) :
    ∃ face slot, (ofSource source).keys vertex = source face slot :=
  (sourceProposal source).property.2.2 vertex

/-- Sew the exact generated face bank, reusing its checked original corner indices.

The face-major source enumeration already proves key uniqueness and exact
corner readback. The same proposal proceeds to closedness, incidence and
vertex-link checks with those original certificates.
-/
public def prepareSource (source : Fin faceCount → Fin 3 → EdgeRoot values) :
    Preparation (ofSource source) :=
  let retained := sourceProposal source
  retained.val.prepareWithKeys retained.property.1 retained.property.2.1

end Purelib.Geometry.Surfaces.Implicit.MeshProposal
