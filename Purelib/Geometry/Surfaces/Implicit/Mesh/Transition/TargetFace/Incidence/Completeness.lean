module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding.Support
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Incidence
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Intersection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding.Edges
import Purelib.Geometry.Surfaces.Implicit.Mesh.Partition
import Purelib.Geometry.Space.Tetrahedron.CommonFace
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Triangulation.Link

/-! # Completeness of original section face incidence at a vertex -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceSupport

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index exists_unshared vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric SectionCoordinates)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Coordinates)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {proposal : MeshProposal right.flat.source}
  {firstFace lastFace : Fin right.flat.faceCount} {firstWeights lastWeights : Fin 3 → Rational}

/-- Choose one of four original indices distinct from both endpoints. -/
private theorem outside_endpoints (start finish : Fin 4) : ∃ missing, missing ≠ start ∧ missing ≠ finish := by
  by_cases first : start = 0
  · subst start
    by_cases second : finish = 1
    · subst finish
      exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, fun same => second same.symm⟩
  · by_cases second : finish = 0
    · subst finish
      by_cases next : start = 1
      · subst start
        exact ⟨2, by decide, by decide⟩
      · exact ⟨1, (fun same => next same.symm), by decide⟩
    · exact ⟨0, (fun same => first same.symm), fun same => second same.symm⟩

/-- A unit section row has zero ambient weight outside the actual root edge of its corner. -/
private theorem vertex_omits_ambient (first : FaceLift right firstFace firstWeights) (position : Fin 3)
    (zero : ∀ slot, slot ≠ position → firstWeights slot = 0) : ∃ missing, first.point.weight missing = 0 := by
  obtain ⟨start, finish, _, _, _, _, support⟩ := right.originalCorner_support first.cell first.face position
  obtain ⟨missing, notStart, notFinish⟩ := outside_endpoints start finish
  have inactive (positive : 0 < first.point.weight missing) : False := by
    obtain ⟨slot, active, weight⟩ := (first.ambientWeight_pos_iff missing).mp positive
    have selected : slot = position := by
      by_cases same : slot = position
      · exact same
      · exact (active.trans_eq (zero slot same)).false.elim
    subst slot
    exact (support missing weight.ne').elim notStart notFinish
  exact ⟨missing, Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct inactive)
    (first.point.nonnegative missing)⟩

/-- Equal section keys at two slots of the same original face identify the same slot. -/
private theorem sameFaceSlot_of_key (mesh : SectionMesh proposal) (last : FaceLift right lastFace lastWeights)
    (first second : Fin 3) (same : last.sectionKey first = last.sectionKey second) : first = second := by
  have keys := (last.sectionKey_eq first).symm.trans (same.trans (last.sectionKey_eq second))
  exact Corner.vertex_injective mesh.manifold.incidence.distinctFaces lastFace first second
    (mesh.vertex_of_equal_keys ⟨lastFace, first⟩ ⟨lastFace, second⟩
      ⟨congrArg (fun key => key.val.start) keys, congrArg (fun key => key.val.finish) keys⟩)

/-- A spatial coincidence with an original vertex forces the other row to use that same indexed vertex.

The explicit unit row leaves an inactive original tetrahedral vertex.
The corresponding positive original root in the other row is unique
because one actual mesh face has distinct indexed vertices.
-/
public theorem vertexRow_of_coincidence (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (position : Fin 3) (unit : firstWeights position = 1)
    (zero : ∀ slot, slot ≠ position → firstWeights slot = 0)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    ∃ other, ∃ lastUnit : lastWeights other = 1, ∃ lastZero : ∀ slot, slot ≠ other → lastWeights slot = 0,
      Compatible mesh firstFace lastFace (.vertex position unit zero) (.vertex other lastUnit lastZero) := by
  obtain ⟨missing, inactive⟩ := vertex_omits_ambient first position zero
  have agree := first.activeKeys_agree_of_zero last same missing inactive
  obtain ⟨other, _, selectedKey⟩ := agree.1 position (unit.symm ▸ (by decide : (0 : Rational) < 1))
  have only (slot : Fin 3) (pos : 0 < lastWeights slot) : slot = other := by
    obtain ⟨back, active, key⟩ := agree.2 slot pos
    have back_eq : back = position := by
      by_cases equal : back = position
      · exact equal
      · exact (active.trans_eq (zero back equal)).false.elim
    subst back
    exact sameFaceSlot_of_key mesh last slot other (key.trans selectedKey)
  have remaining (slot : Fin 3) (apart : slot ≠ other) : lastWeights slot = 0 :=
    Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct (fun pos => apart (only slot pos)))
      ((last.weights_eq slot) ▸ (last.coordinates.property.1 slot))
  have total : sumFin lastWeights = 1 :=
    (sumFin_congr last.weights_eq).symm.trans last.coordinates.property.2.1
  have isolated : sumFin lastWeights = lastWeights other := by
    refine (sumFin_congr (right := fun slot => if slot = other then lastWeights slot else 0) (fun slot => ?_)).trans
      (sumFin_ite_eq other lastWeights)
    by_cases equal : slot = other
    · rw [ite_eq_left equal]
    · rw [ite_eq_right equal, remaining slot equal]
  have lastUnit := isolated.symm.trans total
  exact ⟨other, lastUnit, remaining,
    vertexOfCoincidence mesh firstFace lastFace position other unit lastUnit zero remaining same⟩

/-- A unit row forces every exact support classification of the row to be its vertex. -/
private theorem support_eq_vertex {weights : Fin 3 → Rational} (support : FaceSupport weights)
    (position : Fin 3) (unit : weights position = 1) (zero : ∀ slot, slot ≠ position → weights slot = 0) :
    support = .vertex position unit zero := by
  cases support with
  | interior positive =>
    exact ((positive (Corner.nextPosition position)).trans_eq
      (zero _ (Corner.next_position_ne position))).false.elim
  | edge start clock inside exactWeights =>
    have first : weights start = 1 - clock := by
      rw [exactWeights, edgeWeights_apply]
      rw [ite_eq_left rfl, ite_eq_right (Corner.next_position_ne start).symm, add_zero]
    have last : weights (Corner.nextPosition start) = clock := by
      rw [exactWeights, edgeWeights_apply]
      rw [ite_eq_right (Corner.next_position_ne start), ite_eq_left rfl, zero_add]
    by_cases selected : start = position
    · subst position
      exact (inside.1.trans_eq (last.symm.trans (zero _ (Corner.next_position_ne start)))).false.elim
    · exact ((Arithmetic.sub_pos_direct inside.2).trans_eq (first.symm.trans (zero _ selected))).false.elim
  | vertex other otherUnit otherZero =>
    have selected : other = position := by
      by_cases same : other = position
      · exact same
      · exact (((by decide : (0 : Rational) < 1).trans_eq
          (otherUnit.symm.trans (zero other same))).false).elim
    subst other
    rfl

/-- Spatial coincidence with a vertex gives the genuine original incidence for any retained other support. -/
public theorem compatible_of_vertex (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (position : Fin 3) (unit : firstWeights position = 1) (zero : ∀ slot, slot ≠ position → firstWeights slot = 0)
    (otherSupport : FaceSupport lastWeights)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    Compatible mesh firstFace lastFace (.vertex position unit zero) otherSupport := by
  obtain ⟨other, lastUnit, lastZero, shares⟩ := vertexRow_of_coincidence mesh first last position unit zero same
  rw [support_eq_vertex otherSupport other lastUnit lastZero]
  exact shares

/-- The positive support of an open directed edge is exactly its two original cyclic indices. -/
private theorem edge_positive_iff {weights : Fin 3 → Rational} (start : Fin 3)
    (clock : Rational) (inside : 0 < clock ∧ clock < 1)
    (reads : ∀ slot, weights slot = edgeWeights start clock slot) (slot : Fin 3) :
    0 < weights slot ↔ slot = start ∨ slot = Corner.nextPosition start := by
  rw [reads, edgeWeights_apply]
  rcases Corner.cyclic_positions start slot with selected | next | previous
  · subst slot
    rw [ite_eq_left rfl, ite_eq_right (Corner.next_position_ne start).symm, add_zero]
    exact ⟨fun _ => .inl rfl, fun _ => Arithmetic.sub_pos_direct inside.2⟩
  · subst slot
    rw [ite_eq_right (Corner.next_position_ne start), ite_eq_left rfl, zero_add]
    exact ⟨fun _ => .inr rfl, fun _ => inside.1⟩
  · subst slot
    have distinct := Corner.previous_position_ne start
    rw [ite_eq_right distinct.1, ite_eq_right distinct.2, add_zero]
    exact ⟨fun positive => positive.false.elim, fun options => (options.elim distinct.1 distinct.2).elim⟩

/-- Equal original lifted root keys identify the same actual indexed mesh corner vertex. -/
private theorem vertices_of_key (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (a b : Fin 3) (same : first.sectionKey a = last.sectionKey b) :
    (Corner.mk firstFace a : Corner mesh.owner).vertex = (Corner.mk lastFace b : Corner mesh.owner).vertex := by
  have keys := (first.sectionKey_eq a).symm.trans (same.trans (last.sectionKey_eq b))
  exact mesh.vertex_of_equal_keys ⟨firstFace, a⟩ ⟨lastFace, b⟩
    ⟨congrArg (fun key => key.val.start) keys, congrArg (fun key => key.val.finish) keys⟩

/-- Coincident original edge interiors with one inactive ambient vertex have the same indexed ends.

The two original edge orders are compared explicitly. The retained
common-face correspondence is applied to the actual positive roots.
-/
public theorem edgeEndpoints_of_zero (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (a b : Fin 3) (firstClock lastClock : Rational)
    (firstInside : 0 < firstClock ∧ firstClock < 1) (lastInside : 0 < lastClock ∧ lastClock < 1)
    (firstRead : ∀ slot, firstWeights slot = edgeWeights a firstClock slot)
    (lastRead : ∀ slot, lastWeights slot = edgeWeights b lastClock slot)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights)
    (missing : Fin 4) (inactive : first.point.weight missing = 0) :
    let left : Corner mesh.owner := ⟨firstFace, a⟩
    let rightCorner : Corner mesh.owner := ⟨lastFace, b⟩
    left.edge = rightCorner.edge ∨ rightCorner.edge = left.edge.reverse := by
  let left : Corner mesh.owner := ⟨firstFace, a⟩
  let rightCorner : Corner mesh.owner := ⟨lastFace, b⟩
  let key := (first.activeKeys_agree_of_zero last same missing inactive).1
  let indexVertex (slot : Fin 3) := (Corner.mk lastFace slot : Corner mesh.owner).vertex
  obtain ⟨firstMatch, firstPositive, firstKey⟩ :=
    key a ((edge_positive_iff a firstClock firstInside firstRead a).mpr (.inl rfl))
  obtain ⟨lastMatch, lastPositive, lastKey⟩ := key (Corner.nextPosition a)
    ((edge_positive_iff a firstClock firstInside firstRead _).mpr (.inr rfl))
  have firstVertex := vertices_of_key mesh first last a firstMatch firstKey
  have lastVertex := vertices_of_key mesh first last (Corner.nextPosition a) lastMatch lastKey
  have distinct : firstMatch ≠ lastMatch := by
    intro sameSlot
    subst lastMatch
    exact Corner.edge_nonloop mesh.manifold.incidence.distinctFaces left (firstVertex.trans lastVertex.symm)
  have positive := edge_positive_iff b lastClock lastInside lastRead
  rcases (positive firstMatch).mp firstPositive with aStart | aFinish
  · have bFinish := ((positive lastMatch).mp lastPositive).resolve_left (fun same => distinct (aStart.trans same.symm))
    exact .inl (EdgeCancellation.edge_eq_of_endpoints
      (firstVertex.trans (congrArg indexVertex aStart))
      (lastVertex.trans (congrArg indexVertex bFinish)))
  · have bStart := ((positive lastMatch).mp lastPositive).resolve_right
      (fun same => distinct (aFinish.trans same.symm))
    exact .inr (EdgeCancellation.edge_eq_of_endpoints
      ((congrArg indexVertex bStart).symm.trans lastVertex.symm)
      ((congrArg indexVertex aFinish).symm.trans firstVertex.symm))

/-- The uniquely identified original reverse occurrence is the actual closed incidence mate. -/
private theorem mate_of_reverse (mesh : SectionMesh proposal) (left last : Corner mesh.owner)
    (reverse : last.edge = left.edge.reverse) : mesh.manifold.incidence.mate left = some last := by
  let checked := mesh.manifold.incidence
  cases selected : checked.slot left with
  | boundary index =>
    have impossible := Eq.mp (congrArg (fun length => index.val < length) mesh.closed) index.isLt
    exact (Nat.not_lt_zero _ impossible).elim
  | interior index direction =>
    have mate := checked.mate_of_internal left index direction selected
    have agrees := directedEdge_injective (prepared := right) mesh _ last
      ((checked.mate_edge left _ mate).trans reverse.symm)
    exact mate.trans (congrArg some agrees)

/-- The actual original section identifies the genuine mate at an edge coincidence.

The ordered endpoint comparison comes from the retained ambient
common face. Closed incidence supplies an actual opposite occurrence,
and the generated section inventory identifies it with the second row.
The clocks then reverse in their exact original orientation.
-/
public theorem compatible_of_edges_of_zero (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (a b : Fin 3) (firstClock lastClock : Rational)
    (firstInside : 0 < firstClock ∧ firstClock < 1) (lastInside : 0 < lastClock ∧ lastClock < 1)
    (firstRead : ∀ slot, firstWeights slot = edgeWeights a firstClock slot)
    (lastRead : ∀ slot, lastWeights slot = edgeWeights b lastClock slot)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights)
    (missing : Fin 4) (inactive : first.point.weight missing = 0) :
    Compatible mesh firstFace lastFace
      (.edge a firstClock firstInside firstRead) (.edge b lastClock lastInside lastRead) := by
  let left : Corner mesh.owner := ⟨firstFace, a⟩
  let rightCorner : Corner mesh.owner := ⟨lastFace, b⟩
  have unique := directedEdge_injective (prepared := right) mesh
  have reverse : rightCorner.edge = left.edge.reverse :=
    (edgeEndpoints_of_zero mesh first last a b firstClock lastClock firstInside lastInside
      firstRead lastRead same missing inactive).resolve_left (fun aligned =>
        different (congrArg Corner.face (unique left rightCorner aligned)))
  have matched := mate_of_reverse mesh left rightCorner reverse
  have positions := (edge_position right firstFace a firstClock firstRead).symm.trans
    (same.trans (edge_position right lastFace b lastClock lastRead))
  exact ⟨matched, clockOfCoincidence mesh left rightCorner matched firstClock lastClock positions⟩

/-- A checked original ambient vertex outside the common face gives exact edge-mate completeness. -/
public theorem compatible_of_edges_of_unshared (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (a b : Fin 3) (firstClock lastClock : Rational)
    (firstInside : 0 < firstClock ∧ firstClock < 1) (lastInside : 0 < lastClock ∧ lastClock < 1)
    (firstRead : ∀ slot, firstWeights slot = edgeWeights a firstClock slot)
    (lastRead : ∀ slot, lastWeights slot = edgeWeights b lastClock slot)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights)
    (missing : Fin 4) (outside : (right.checkedFaces first.cell last.cell).shared missing = false) :
    Compatible mesh firstFace lastFace
      (.edge a firstClock firstInside firstRead) (.edge b lastClock lastInside lastRead) :=
  compatible_of_edges_of_zero mesh first last different a b firstClock lastClock firstInside lastInside
    firstRead lastRead same missing ((right.checkedFaces first.cell last.cell).firstWeight_eq_zero
      (first.packedPosition_eq.trans (same.trans last.packedPosition_eq.symm)) missing outside)

/-- An edge coincidence across distinct original tetrahedra gives the checked mate and reversed clock.

The packed cell identities supply the omitted ambient vertex. The
original target mesh supplies the directed edge occurrence.
-/
public theorem compatible_of_edges_of_distinct_cells (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (differentCells : first.cell ≠ last.cell)
    (a b : Fin 3) (firstClock lastClock : Rational)
    (firstInside : 0 < firstClock ∧ firstClock < 1) (lastInside : 0 < lastClock ∧ lastClock < 1)
    (firstRead : ∀ slot, firstWeights slot = edgeWeights a firstClock slot)
    (lastRead : ∀ slot, lastWeights slot = edgeWeights b lastClock slot)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    Compatible mesh firstFace lastFace
      (.edge a firstClock firstInside firstRead) (.edge b lastClock lastInside lastRead) := by
  obtain ⟨missing, outside⟩ := exists_unshared right.proper differentCells (right.checkedFaces first.cell last.cell)
  exact compatible_of_edges_of_unshared mesh first last different a b firstClock lastClock
    firstInside lastInside firstRead lastRead same missing outside

/-- One missing ambient vertex rules out a fully positive original section triangle row. -/
private theorem not_interior_of_zero (mesh : SectionMesh proposal) (first : FaceLift right firstFace firstWeights)
    (missing : Fin 4) (zero : first.point.weight missing = 0) (positive : ∀ slot, 0 < firstWeights slot) : False := by
  let ambient := right.ambient.proposal.corner first.cell
  let key := first.sectionKey
  have distinct {a b : Fin 3} {start finish : Fin 4} (different : a ≠ b)
      (aStart : (key a).val.start = ambient start) (bStart : (key b).val.start = ambient start)
      (aFinish : (key a).val.finish = ambient finish) (bFinish : (key b).val.finish = ambient finish) : False :=
    different (sameFaceSlot_of_key mesh first a b (MeshProposal.sameKey_eq
      ⟨aStart.trans bStart.symm, aFinish.trans bFinish.symm⟩))
  obtain ⟨a, x, aStart, aFinish, aActive, xActive⟩ := first.activeKey_endpoints 0 (positive 0)
  obtain ⟨b, y, bStart, bFinish, bActive, yActive⟩ := first.activeKey_endpoints 1 (positive 1)
  obtain ⟨c, z, cStart, cFinish, cActive, zActive⟩ := first.activeKey_endpoints 2 (positive 2)
  have negative {slot : Fin 3} {vertex : Fin 4} (reads : (key slot).val.start = ambient vertex) :
      first.ambientValue vertex < 0 :=
    Eq.mp (congrArg (fun index => right.samples.values.get index < 0) reads) (key slot).property.1
  have positiveEnd {slot : Fin 3} {vertex : Fin 4} (reads : (key slot).val.finish = ambient vertex) :
      0 < first.ambientValue vertex :=
    Eq.mp (congrArg (fun index => 0 < right.samples.values.get index) reads) (key slot).property.2
  have opposed {dark light : Fin 4} (below : first.ambientValue dark < 0)
      (above : 0 < first.ambientValue light) : dark ≠ light := by
    intro same
    subst light
    exact below.2 above.le
  have absent {slot : Fin 4} (mass : 0 < first.point.weight slot) : slot ≠ missing := by
    intro same
    exact (mass.trans_eq ((congrArg first.point.weight same).trans zero)).false
  have four {p q r t : Fin 4} (pq : p ≠ q) (pr : p ≠ r) (pt : p ≠ t) (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
      (pMissing : p ≠ missing) (qMissing : q ≠ missing) (rMissing : r ≠ missing) (tMissing : t ≠ missing) : False :=
    (by decide +kernel : ∀ missing p q r t : Fin 4, p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
      p ≠ missing → q ≠ missing → r ≠ missing → t ≠ missing → False)
      missing p q r t pq pr pt qr qt rt pMissing qMissing rMissing tMissing
  rcases first.uniqueActiveSign_of_zero missing zero with singleStart | singleFinish
  · have sameStart1 := singleStart a b ⟨aActive, negative aStart⟩ ⟨bActive, negative bStart⟩
    have sameStart2 := singleStart a c ⟨aActive, negative aStart⟩ ⟨cActive, negative cStart⟩
    subst b c
    have xy : x ≠ y := fun same => distinct (by decide) aStart bStart aFinish
      (bFinish.trans (congrArg ambient same.symm))
    have xz : x ≠ z := fun same => distinct (by decide) aStart cStart aFinish
      (cFinish.trans (congrArg ambient same.symm))
    have yz : y ≠ z := fun same => distinct (by decide) bStart cStart bFinish
      (cFinish.trans (congrArg ambient same.symm))
    exact four (opposed (negative aStart) (positiveEnd aFinish)) (opposed (negative aStart) (positiveEnd bFinish))
      (opposed (negative aStart) (positiveEnd cFinish)) xy xz yz
      (absent aActive) (absent xActive) (absent yActive) (absent zActive)
  · have sameFinish1 := singleFinish x y ⟨xActive, positiveEnd aFinish⟩ ⟨yActive, positiveEnd bFinish⟩
    have sameFinish2 := singleFinish x z ⟨xActive, positiveEnd aFinish⟩ ⟨zActive, positiveEnd cFinish⟩
    subst y z
    have ab : a ≠ b := fun same => distinct (by decide) aStart
      (bStart.trans (congrArg ambient same.symm)) aFinish bFinish
    have ac : a ≠ c := fun same => distinct (by decide) aStart
      (cStart.trans (congrArg ambient same.symm)) aFinish cFinish
    have bc : b ≠ c := fun same => distinct (by decide) bStart
      (cStart.trans (congrArg ambient same.symm)) bFinish cFinish
    exact four (opposed (negative aStart) (positiveEnd aFinish)).symm
      (opposed (negative bStart) (positiveEnd aFinish)).symm (opposed (negative cStart) (positiveEnd aFinish)).symm
      ab ac bc (absent xActive) (absent aActive) (absent bActive) (absent cActive)

/-- An open edge row cannot also have only one positive coefficient. -/
private theorem edgeRow_not_vertex {weights : Fin 3 → Rational} (start : Fin 3) (clock : Rational)
    (inside : 0 < clock ∧ clock < 1) (read : ∀ slot, weights slot = edgeWeights start clock slot)
    (position : Fin 3) (zero : ∀ slot, slot ≠ position → weights slot = 0) : False := by
  have positive := edge_positive_iff start clock inside read
  by_cases equal : start = position
  · have next : Corner.nextPosition start ≠ position := fun bad => Corner.next_position_ne start (bad.trans equal.symm)
    exact (((positive _).mpr (.inr rfl)).trans_eq (zero _ next)).false
  · exact (((positive start).mpr (.inl rfl)).trans_eq (zero start equal)).false

/-- The genuine indexed support is complete at every coincidence across distinct original tetrahedra.

The common ambient face forces both section rows onto their boundaries.
A vertex coincidence uses its original vertex ID. An edge coincidence
uses the uniquely identified original mate, and the retained affine
positions give reversed clocks.
-/
public theorem compatible_of_distinct_cells (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (differentCells : first.cell ≠ last.cell)
    (firstSupport : FaceSupport firstWeights) (lastSupport : FaceSupport lastWeights)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    Compatible mesh firstFace lastFace firstSupport lastSupport := by
  let common := right.checkedFaces first.cell last.cell
  obtain ⟨missing, outside⟩ := exists_unshared right.proper differentCells common
  have ambient := first.packedPosition_eq.trans (same.trans last.packedPosition_eq.symm)
  have firstZero := common.firstWeight_eq_zero ambient missing outside
  have lastZero := common.lastWeight_eq_zero ambient missing outside
  cases firstSupport with
  | interior positive => exact (not_interior_of_zero mesh first missing firstZero positive).elim
  | vertex a unit zero => exact compatible_of_vertex mesh first last a unit zero lastSupport same
  | edge a firstClock firstInside firstRead =>
    cases lastSupport with
    | interior positive => exact (not_interior_of_zero mesh last _ lastZero positive).elim
    | vertex b unit zero =>
      obtain ⟨position, _, vertexZero, _⟩ := vertexRow_of_coincidence mesh last first b unit zero same.symm
      exact (edgeRow_not_vertex a firstClock firstInside firstRead position vertexZero).elim
    | edge b lastClock lastInside lastRead =>
      exact compatible_of_edges_of_zero mesh first last different a b firstClock lastClock
        firstInside lastInside firstRead lastRead same missing firstZero

/-- The zero opposite slot in an open edge row identifies its original directed edge. -/
private theorem start_eq_of_opposite_zero {weights : Fin 3 → Rational} (start chosen : Fin 3)
    (clock : Rational) (inside : 0 < clock ∧ clock < 1)
    (read : ∀ slot, weights slot = edgeWeights start clock slot)
    (zero : weights (Corner.previousPosition chosen) = 0) : start = chosen := by
  let slot := Corner.previousPosition chosen
  have excluded (member : slot = start ∨ slot = Corner.nextPosition start) : False :=
    (((edge_positive_iff start clock inside read slot).mpr member).trans_eq zero).false
  have opposite : slot = Corner.previousPosition start :=
    (Corner.cyclic_positions start slot).resolve_left (fun front => excluded (.inl front)) |>.resolve_left
      (fun back => excluded (.inr back))
  exact (Corner.next_previous_position start).symm.trans
    ((congrArg Corner.nextPosition opposite).symm.trans (Corner.next_previous_position chosen))

/-- Two coincident convex rows in one packed tetrahedron have only their actual shared diagonal support. -/
private theorem diagonal_of_same_cell
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (cells : first.cell = last.cell)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    ∃ front back : Fin 3, firstWeights (Corner.previousPosition front) = 0 ∧
      lastWeights (Corner.previousPosition back) = 0 ∧
      right.flat.source firstFace front = right.flat.source lastFace (Corner.nextPosition back) ∧
      right.flat.source firstFace (Corner.nextPosition front) = right.flat.source lastFace back := by
  have spatial := first.packedPosition_eq.trans (same.trans last.packedPosition_eq.symm)
  obtain ⟨firstCell, firstLocal, firstPoint, firstRow, firstReads, firstIndex, _⟩ := first
  obtain ⟨lastCell, lastLocal, lastPoint, lastRow, lastReads, lastIndex, _⟩ := last
  change firstCell = lastCell at cells
  subst lastCell
  have distinct : firstLocal ≠ lastLocal := fun equal => different
    (firstIndex.symm.trans ((congrArg (fun face => (right.flat.position firstCell face).val) equal).trans lastIndex))
  let leaf := input.partition.leaves.get (divNat firstCell)
  let index := modNat firstCell
  have packed : vertices input.partition firstCell = leaf.tetrahedronVertices index :=
    (congrArg (vertices input.partition) (mkDivMod_divNat_modNat firstCell)).symm.trans
      (vertices_mkDivMod input.partition (divNat firstCell) index)
  change firstPoint.position (vertices input.partition firstCell) =
    lastPoint.position (vertices input.partition firstCell) at spatial
  rw [packed] at spatial
  have proper := input.partition.leaf_proper right.proper (List.getElem_mem (divNat firstCell).isLt)
  have weights := leaf.tetrahedron_weight_unique_of_position_eq proper index spatial
  have contact :
      let inventory := right.inventories.get firstCell
      ∀ (a b : Fin inventory.faceCount), a ≠ b →
        ∀ (p q : Barycentric) (first : SectionCoordinates p (inventory.originalCorner a))
          (last : SectionCoordinates q (inventory.originalCorner b)),
          (∀ slot, p.weight slot = q.weight slot) → inventory.DiagonalContact a b first.val last.val := by
    rw [right.inventories_eq]
    exact right.samples.sectionInventories_diagonalContact right.proper right.sections
      right.inspection.readings right.sectionsReady firstCell
  obtain ⟨front, back, firstZero, lastZero, start, finish⟩ :=
    contact firstLocal lastLocal distinct firstPoint lastPoint firstRow lastRow weights
  have firstKey (slot : Fin 3) :
      (right.inventories.get firstCell).keys firstLocal slot = right.flat.source firstFace slot :=
    (congrFun (right.flat.position firstCell firstLocal).property.1 slot).symm.trans
      (congrArg (fun face => right.flat.source face slot) firstIndex)
  have lastKey (slot : Fin 3) :
      (right.inventories.get firstCell).keys lastLocal slot = right.flat.source lastFace slot :=
    (congrFun (right.flat.position firstCell lastLocal).property.1 slot).symm.trans
      (congrArg (fun face => right.flat.source face slot) lastIndex)
  exact ⟨front, back, (firstReads _).symm.trans firstZero, (lastReads _).symm.trans lastZero,
    (firstKey _).symm.trans (start.trans (lastKey _)), (firstKey _).symm.trans (finish.trans (lastKey _))⟩

/-- The genuine indexed support is complete for distinct faces from the same original tetrahedron.

The original quadrilateral inverse forces both rows onto their common
diagonal. A vertex uses the same indexed label, and open edge clocks
reverse through the actual original mate.
-/
public theorem compatible_of_same_cell (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (cells : first.cell = last.cell)
    (firstSupport : FaceSupport firstWeights) (lastSupport : FaceSupport lastWeights)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    Compatible mesh firstFace lastFace firstSupport lastSupport := by
  obtain ⟨front, back, firstZero, lastZero, start, finish⟩ := diagonal_of_same_cell first last different cells same
  cases firstSupport with
  | interior positive => exact ((positive _).trans_eq firstZero).false.elim
  | vertex a unit zero => exact compatible_of_vertex mesh first last a unit zero lastSupport same
  | edge a firstClock firstInside firstRead =>
    cases lastSupport with
    | interior positive => exact ((positive _).trans_eq lastZero).false.elim
    | vertex b unit zero =>
      obtain ⟨position, _, vertexZero, _⟩ := vertexRow_of_coincidence mesh last first b unit zero same.symm
      exact (edgeRow_not_vertex a firstClock firstInside firstRead position vertexZero).elim
    | edge b lastClock lastInside lastRead =>
      have firstIsFront := start_eq_of_opposite_zero a front firstClock firstInside firstRead firstZero
      have lastIsBack := start_eq_of_opposite_zero b back lastClock lastInside lastRead lastZero
      subst a b
      let left : Corner mesh.owner := ⟨firstFace, front⟩
      let paired : Corner mesh.owner := ⟨lastFace, back⟩
      have ends := mesh.vertex_of_equal_keys left paired.next
        ⟨congrArg (fun key => key.val.start) start, congrArg (fun key => key.val.finish) start⟩
      have starts := mesh.vertex_of_equal_keys left.next paired
        ⟨congrArg (fun key => key.val.start) finish, congrArg (fun key => key.val.finish) finish⟩
      have reversed : paired.edge = left.edge.reverse :=
        EdgeCancellation.edge_eq_of_endpoints starts.symm ends.symm
      have mate := mate_of_reverse mesh left paired reversed
      have positions := (edge_position right firstFace front firstClock firstRead).symm.trans
        (same.trans (edge_position right lastFace back lastClock lastRead))
      exact ⟨mate, clockOfCoincidence mesh left paired mate firstClock lastClock positions⟩

/-- Any coincidence on distinct original section faces has genuine indexed support. -/
public theorem compatible_of_distinct_faces (mesh : SectionMesh proposal)
    (first : FaceLift right firstFace firstWeights) (last : FaceLift right lastFace lastWeights)
    (different : firstFace ≠ lastFace) (firstSupport : FaceSupport firstWeights) (lastSupport : FaceSupport lastWeights)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    Compatible mesh firstFace lastFace firstSupport lastSupport := by
  by_cases cells : first.cell = last.cell
  · exact compatible_of_same_cell mesh first last different cells firstSupport lastSupport same
  · exact compatible_of_distinct_cells mesh first last different cells firstSupport lastSupport same

/-- Distinct original face rows agree spatially exactly when their checked indexed supports agree. -/
public theorem compatible_iff_point_eq {firstPoint lastPoint : Vector3 Rational} (mesh : SectionMesh proposal)
    (different : firstFace ≠ lastFace)
    (first : Coordinates (rightFaceCorners right firstFace) firstPoint)
    (last : Coordinates (rightFaceCorners right lastFace) lastPoint)
    (firstSupport : FaceSupport first.val.val) (lastSupport : FaceSupport last.val.val) :
    Compatible mesh firstFace lastFace firstSupport lastSupport ↔ firstPoint = lastPoint := by
  constructor
  · exact point_eq mesh firstFace lastFace first last firstSupport lastSupport
  · intro same
    let firstLift := right.liftFace firstFace first.val.val first.val.property.1 first.val.property.2
    let lastLift := right.liftFace lastFace last.val.val last.val.property.1 last.val.property.2
    have firstRead := (right.linearPosition_coordinates firstFace first.val.val).trans first.property
    have lastRead := (right.linearPosition_coordinates lastFace last.val.val).trans last.property
    exact compatible_of_distinct_faces mesh firstLift lastLift different firstSupport lastSupport
      (firstRead.trans (same.trans lastRead.symm))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceSupport
