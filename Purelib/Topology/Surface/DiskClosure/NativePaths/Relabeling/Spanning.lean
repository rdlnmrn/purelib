module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling.Values
public import Purelib.Topology.Surface.Cut.ClosedCycles.Spanning
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Membership
import Purelib.Topology.Surface.Cut.CutPeriodCompleteness

/-! # The retained geometric walk span on the same compact face occurrences -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open SewingRetraction (FaceTerm faceValue wordValue)

section Active

variable {vertices faceCount : Nat} {mesh : Triangulation vertices faceCount}

/-- Locate one original label in the same bounded active enumeration. -/
private def activeIndex (active : mesh.ActiveVertices) (label : Fin vertices) :
    Option (Fin active.labels.length) :=
  let decision := Membership.decideEq label active.labels
  if accepted : @decide _ decision = true then
    some (active.index label (@of_decide_eq_true _ decision accepted))
  else none

/-- Locating the original label of a compact position restores that position. -/
private theorem activeIndex_original (active : mesh.ActiveVertices) (position : Fin active.labels.length) :
    activeIndex active (active.original position) = some position := by
  have present := @decide_eq_true _ (Membership.decideEq (active.original position) active.labels)
    (active.original_mem position)
  unfold activeIndex
  dsimp only
  rw [dite_eq_left present]
  exact congrArg some (active.index_original position)

/-- Extend a compact reading through the original active labels and give other edges value zero. -/
private def extendValue (active : mesh.ActiveVertices)
    (value : OrientedEdge active.labels.length → Canonical) (edge : OrientedEdge vertices) : Canonical :=
  match activeIndex active edge.start, activeIndex active edge.finish with
  | some first, some last => value ⟨first, last⟩
  | _, _ => 0

/-- Expansion followed by the active inverse restores the original compact reading. -/
private theorem extendValue_map (active : mesh.ActiveVertices)
    (value : OrientedEdge active.labels.length → Canonical) (edge : OrientedEdge active.labels.length) :
    extendValue active value (edge.map active.original) = value edge := by
  rcases edge with ⟨first, last⟩
  unfold extendValue
  change (match activeIndex active (active.original first), activeIndex active (active.original last) with
    | some first, some last => value ⟨first, last⟩
    | _, _ => 0) = value ⟨first, last⟩
  rw [activeIndex_original, activeIndex_original]

/-- Antisymmetry holds for all original edges, including those outside the active labels. -/
private theorem extendValue_reverse (active : mesh.ActiveVertices)
    (value : OrientedEdge active.labels.length → Canonical)
    (anti : ∀ edge, value edge.reverse = -value edge) (edge : OrientedEdge vertices) :
    extendValue active value edge.reverse = -extendValue active value edge := by
  rcases edge with ⟨first, last⟩
  unfold extendValue
  change (match activeIndex active last, activeIndex active first with
    | some finish, some start => value ⟨finish, start⟩
    | _, _ => 0) =
      -(match activeIndex active first, activeIndex active last with
        | some start, some finish => value ⟨start, finish⟩
        | _, _ => 0)
  cases activeIndex active first <;> cases activeIndex active last
  · exact neg_zero.symm
  · exact neg_zero.symm
  · exact neg_zero.symm
  · exact anti ⟨_, _⟩

/-- Pointwise restoration extends to the same ordered compact word. -/
private theorem compactWord_value (active : mesh.ActiveVertices)
    (value : OrientedEdge active.labels.length → Canonical) :
    ∀ word : List (OrientedEdge active.labels.length),
      wordValue (fun edge => extendValue active value (edge.map active.original)) word = wordValue value word
  | [] => rfl
  | head :: tail => congrArg₂ (· + ·) (extendValue_map active value head) (compactWord_value active value tail)

end Active

variable {original faceCount count : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure source words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
    polygon.patch.cut.anchor}

/-- The retained signed face terms read the same bounded positions on the compact triangles. -/
private theorem compactFaceTerms_value
    (active : closed.2.val.attachment.indexed.triangulation.ActiveVertices)
    (faces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle active.labels.length)
    (same : ∀ index, (faces index).map active.original = closed.2.val.attachment.indexed.triangulation.faces index)
    (value : OrientedEdge active.labels.length → Canonical) :
    ∀ terms : List (FaceTerm closed.2.val.attachment.triangles.length),
      faceValue closed.2.val.attachment.indexed.triangulation.faces (extendValue active value) terms =
        faceValue faces value terms
  | [] => rfl
  | term :: tail => by
    have face := (wordOnFaces_face_value active.original same (extendValue active value) term.2).symm.trans
      (compactWord_value active value (faces term.2).boundary)
    exact congrArg₂ (fun head rest : Canonical => (term.1 : Canonical) * head + rest)
      face (compactFaceTerms_value active faces same value tail)

/-- Read the original walk span directly on the compact based chords and face terms.

The coefficient vector comes from the retained walk span and the face
correction uses the same ordered original indices. The compact chord
words reuse the actual based paths, including both traversals of their
retained stems.
-/
public theorem walkSpan_valueOnCompact
    (active : closed.2.val.attachment.indexed.triangulation.ActiveVertices)
    (faces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle active.labels.length)
    (same : ∀ index, (faces index).map active.original = closed.2.val.attachment.indexed.triangulation.faces index)
    (word : List (OrientedEdge active.labels.length))
    (result : ClosedCutWord.CyclePreparation.WalkSpan polygon cycles (word.map (OrientedEdge.map active.original)))
    (value : OrientedEdge active.labels.length → Canonical)
    (anti : ∀ edge, value edge.reverse = -value edge) :
    wordValue value word =
      WordCoordinates.combine result.span.coefficients (fun index =>
        let bank := cycles.2.2.1
        let chord := prepareNativeBasedChord closed polygon bank.val bank.property index
        wordValue value (chord.2.2.val.1.wordOnFaces faces)) +
      faceValue faces value result.route.correction := by
  let ambient := extendValue active value
  let bank := cycles.2.2.1
  have reversal := extendValue_reverse active value anti
  have expanded := CutPeriodCompleteness.SewingRetraction.wordValue_map active.original ambient word
  have walk := expanded.trans (compactWord_value active value word)
  have span := result.value_eq ambient reversal
  have normalized := cycles.2.2.chain_value_eq_handles result.span.coefficients ambient reversal
  refine walk.symm.trans (span.trans ?_)
  apply congrArg₂ (· + ·) _ (compactFaceTerms_value active faces same value result.route.correction)
  refine normalized.symm.trans (sumFin_congr ?_)
  intro index
  let chord := prepareNativeBasedChord closed polygon bank.val bank.property index
  let path := chord.2.2.val.1.wordOnFaces faces
  have root := basedChord_wordOnFaces_value bank.val bank.property index active.original same ambient reversal
  exact congrArg ((result.span.coefficients index : Canonical) * ·)
    (root.symm.trans (compactWord_value active value path))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
