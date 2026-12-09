module

public import Purelib.Curves.Superelliptic.Topology.Cells.Components
import Purelib.Data.Fin
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Tactic.QuotientFreeOmega

/-!
# Ramification of the retained polygon attachments

A turn is read from the same two lower-hemisphere occurrences used to sew
the polygon. Its bounded orbits classify the vertices of the lifted
polygon. At infinity the classification uses the retained return words
and their original cached positions.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation

open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Topology.BranchedCover

variable {sheets : Nat} {curve : Curve sheets}

/-- Read one link turn from the retained incoming and outgoing lower-edge bijections. -/
def vertexTurn (prepared : curve.CellPreparation) (base : Fin (curve.polynomial.natDegree + 1)) :
    Bijection sheets sheets :=
  Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) prepared.lowers.get base

/-- The lower face selected by the incoming sheet has the specified two edge readings.

The incoming edge identifies the lower face using the saved backward map.
The outgoing edge of that exact lower face supplies the forward turn.
-/
theorem vertexTurn_occurrences (prepared : curve.CellPreparation)
    (base : Fin (curve.polynomial.natDegree + 1)) (sheet : Fin sheets) :
    let previous := Predecessor.cyclicPredecessor (Nat.zero_lt_succ _) base
    let face : Attachment.Face sheets := ⟨.lower, (prepared.lowers.get previous).backward sheet⟩
    let boundary := prepared.complex.faceBoundary face
    (boundary.edgeAt previous).sheet = sheet ∧
      (boundary.edgeAt base).sheet = (prepared.vertexTurn base).forward sheet := by
  let previous := Predecessor.cyclicPredecessor (Nat.zero_lt_succ _) base
  let face : Attachment.Face sheets := ⟨.lower, (prepared.lowers.get previous).backward sheet⟩
  refine ⟨?_, ?_⟩
  · exact (congrArg Attachment.Edge.sheet (prepared.faceBoundary_edgeAt face previous)).trans
      ((prepared.lowers.get previous).forward_backward sheet)
  · exact congrArg Attachment.Edge.sheet (prepared.faceBoundary_edgeAt face base)

/-- A turn at a finite branch is one cycle on the original sheet labels. -/
theorem vertexTurn_finite (prepared : curve.CellPreparation)
    (branch : Fin curve.polynomial.natDegree) :
    Bijection.IsSingleCycle (prepared.vertexTurn branch.succ) :=
  prepared.components.vertexLink_isSingleCycle prepared.lowers (.inl branch)

/-- The closing polygon turn acts as the same saved infinity return on each original sheet label. -/
theorem vertexTurn_infinity (prepared : curve.CellPreparation) (sheet : Fin sheets) :
    (prepared.vertexTurn 0).forward sheet = prepared.components.action.forward sheet := by
  let position := prepared.positions.get sheet
  have read : prepared.components.linkLabel (.inr position.1) position.2 = sheet :=
    prepared.positions.read_get sheet
  have turn := prepared.components.infinityLink_forward prepared.lowers position.1 position.2
  have successor := prepared.components.component_successor position.1 position.2
  exact (congrArg (prepared.vertexTurn 0).forward read).symm.trans
    (turn.symm.trans (successor.symm.trans (congrArg prepared.components.action.forward read)))

/-- Every forward iterate of the closing turn preserves the same original component occurrence. -/
private theorem iterate_component (prepared : curve.CellPreparation)
    (steps : Nat) (sheet : Fin sheets) :
    prepared.components.componentOf prepared.positions
      (Bijection.iterateForward prepared.components.action steps sheet) =
        prepared.components.componentOf prepared.positions sheet := by
  induction steps with
  | zero => rfl
  | succ steps prior =>
    exact (prepared.positions.component_forward
      (Bijection.iterateForward prepared.components.action steps sheet)).trans prior

/-- Iterating inside an original infinity link reads the same iterates of its actual closing turn. -/
private theorem iterate_infinityLink (prepared : curve.CellPreparation)
    (component : Fin prepared.components.components.length)
    (clock : Fin (prepared.components.component component).2.labels.length) (steps : Nat) :
    Bijection.iterateForward (prepared.vertexTurn 0) steps
      (prepared.components.linkLabel (.inr component) clock) =
      prepared.components.linkLabel (.inr component)
        (Bijection.iterateForward (prepared.components.vertexLink prepared.lowers (.inr component)) steps clock) := by
  induction steps with
  | zero => rfl
  | succ steps prior =>
    exact (congrArg (prepared.vertexTurn 0).forward prior).trans
      (prepared.components.infinityLink_forward prepared.lowers component _).symm

/-- Two original sheets in the same saved infinity component are joined by its actual closing turn. -/
private theorem infinityLink_reaches (prepared : curve.CellPreparation) (first last : Fin sheets)
    (same : prepared.components.componentOf prepared.positions first =
      prepared.components.componentOf prepared.positions last) :
    ∃ turns : Fin sheets, Bijection.iterateForward (prepared.vertexTurn 0) turns.val first = last := by
  have firstRead := prepared.positions.read_get first
  have lastRead := prepared.positions.read_get last
  cases firstChoice : prepared.positions.get first with
  | mk component firstClock =>
    cases lastChoice : prepared.positions.get last with
    | mk lastComponent lastClock =>
      change (prepared.positions.get first).1 = (prepared.positions.get last).1 at same
      rewrite [firstChoice, lastChoice] at same
      rewrite [firstChoice] at firstRead
      rewrite [lastChoice] at lastRead
      change component = lastComponent at same
      cases same
      let cycle := prepared.components.vertexLink_isSingleCycle prepared.lowers (.inr component)
      obtain ⟨turns, reaches⟩ := cycle.reaches firstClock lastClock
      have bounded := (prepared.components.component component).2.length_le
      have initial : prepared.components.linkLabel (.inr component) firstClock = first := firstRead
      have terminal : prepared.components.linkLabel (.inr component) lastClock = last := lastRead
      refine ⟨⟨turns.val, Nat.lt_of_lt_of_le turns.isLt bounded⟩, ?_⟩
      exact (congrArg (Bijection.iterateForward (prepared.vertexTurn 0) turns.val) initial).symm.trans
        ((prepared.iterate_infinityLink component firstClock turns.val).trans
          ((congrArg (prepared.components.linkLabel (.inr component)) reaches).trans terminal))

/-- A lifted vertex is exactly one bounded orbit of the turn read from its base attachments.

This classifies the vertices over every base label, including length-one
closing orbits. The forward direction uses the original finite branch
cycle or the original cached infinity positions. The reverse direction
keeps a sheet in the same vertex throughout the original forward turns.
-/
theorem same_vertex_iff_turns (prepared : curve.CellPreparation)
    (base : Fin (curve.polynomial.natDegree + 1)) (first last : Fin sheets) :
    prepared.components.vertexAbove prepared.positions base first =
      prepared.components.vertexAbove prepared.positions base last ↔
    ∃ turns : Fin sheets, Bijection.iterateForward (prepared.vertexTurn base) turns.val first = last := by
  refine cases_induction (motive := fun base =>
    prepared.components.vertexAbove prepared.positions base first =
      prepared.components.vertexAbove prepared.positions base last ↔
    ∃ turns : Fin sheets, Bijection.iterateForward (prepared.vertexTurn base) turns.val first = last) ?_ ?_ base
  · constructor
    · intro same
      exact prepared.infinityLink_reaches first last (Sum.inr.inj same)
    · intro reached
      obtain ⟨turns, reads⟩ := reached
      have iterate := Bijection.Iteration.iterateForward_same prepared.vertexTurn_infinity turns.val first
      have same := prepared.iterate_component turns.val first
      exact congrArg Sum.inr
        (same.symm.trans (congrArg (prepared.components.componentOf prepared.positions) (iterate.symm.trans reads)))
  · intro branch
    exact ⟨fun _ => (prepared.vertexTurn_finite branch).reaches first last, fun _ => rfl⟩

/-- Choose an original sheet flag over any actual lifted polygon vertex.

The first finite sheet represents a finite branch. An infinity vertex uses
the first local label of its own stored nonempty return word.
-/
def vertexFlag (prepared : curve.CellPreparation) (vertex : prepared.components.Vertex) :
    (base : Fin (curve.polynomial.natDegree + 1)) ×
      {sheet : Fin sheets // prepared.components.vertexAbove prepared.positions base sheet = vertex} := by
  cases vertex with
  | inl branch =>
    exact ⟨branch.succ, ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩, rfl⟩
  | inr component =>
    let first : Fin (prepared.components.component component).2.labels.length :=
      ⟨0, (prepared.components.component component).2.labels_positive⟩
    exact ⟨0, prepared.components.linkLabel (.inr component) first,
      prepared.components.infinityLink_vertex prepared.positions component first⟩

/-- The first return of each retained infinity component has the divided degree.

Both the return and the exclusion of every shorter positive return refer
to the actual closing turn at the component's original base sheet.
-/
theorem vertexTurn_infinity_firstReturn (prepared : curve.CellPreparation)
    (component : Fin prepared.components.components.length) :
    let sheet := (prepared.components.component component).1
    let turn := prepared.vertexTurn 0
    Bijection.iterateForward turn curve.infinityBasePower sheet = sheet ∧
      ∀ steps, 0 < steps → steps < curve.infinityBasePower →
        Bijection.iterateForward turn steps sheet ≠ sheet := by
  let representative := prepared.components.component component
  have length := prepared.components.component_length component
  constructor
  · exact (Bijection.Iteration.iterateForward_same prepared.vertexTurn_infinity
      curve.infinityBasePower representative.1).trans
      ((congrArg (fun size => Bijection.iterateForward prepared.components.action size representative.1)
        length).symm.trans representative.2.returns)
  · intro steps positive bounded returned
    exact representative.2.no_early_return steps positive
      (Eq.mpr (congrArg (fun size => steps < size) length) bounded)
      ((Bijection.Iteration.iterateForward_same prepared.vertexTurn_infinity steps representative.1).symm.trans
        returned)

/-- Count ramification defects from the retained finite branch vertices and closing cycles. -/
def ramificationDefect (prepared : curve.CellPreparation) : Nat :=
  curve.polynomial.natDegree * (sheets - 1) + (sheets - prepared.components.components.length)

/-- The actual closing cycle count gives the same defect as the polynomial profile. -/
theorem ramificationDefect_eq_profile (prepared : curve.CellPreparation) :
    prepared.ramificationDefect = curve.branchProfile.totalDefect := by
  unfold ramificationDefect
  rewrite [prepared.components.components_length, curve.branchProfile_totalDefect]
  rfl

/-- The Riemann–Hurwitz identity for the original lifted polygon cell lists.

Every finite vertex contributes one link cycle and the closing vertex
contributes its saved component count. The open edges and hemisphere
faces contribute one lift per sheet. The base sphere has Euler
characteristic two.
-/
theorem riemannHurwitz (prepared : curve.CellPreparation) :
    (prepared.complex.vertices.length : Int) - (prepared.complex.edges.length : Int) +
      (prepared.complex.faces.length : Int) = (2 : Int) * sheets - prepared.ramificationDefect := by
  have vertices := prepared.components.cellComplex_vertexCount prepared.positions prepared.lowers
  have edges := prepared.components.cellComplex_edgeCount prepared.positions prepared.lowers
  have faces := prepared.components.cellComplex_faceCount prepared.positions prepared.lowers
  have defect := prepared.ramificationDefect_eq_profile.trans curve.branchProfile_totalDefect
  have sheetsBound := curve.sheetsAtLeastTwo
  have infinityBound := curve.ramificationDivisor_le_sheets
  have restore : sheets - 1 + 1 = sheets := Nat.sub_add_cancel
    (Nat.le_trans (by decide : 1 ≤ 2) sheetsBound)
  have product : curve.polynomial.natDegree * (sheets - 1) + curve.polynomial.natDegree =
      curve.polynomial.natDegree * sheets :=
    (Nat.mul_succ _ _).symm.trans (congrArg (curve.polynomial.natDegree * ·) restore)
  rewrite [prepared.complex_eq, vertices, edges, faces, defect, Nat.succ_mul]
  clear vertices edges faces defect prepared
  omega0

end Purelib.Curves.Superelliptic.Curve.CellPreparation
