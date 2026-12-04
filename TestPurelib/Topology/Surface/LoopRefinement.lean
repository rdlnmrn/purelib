module

import Init.Data.Nat.Lemmas
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.BoundaryMidpointLink
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.CenterLink
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Edges
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.InteriorMidpointLink
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.OldVertexLink
import TestPurelib.Topology.Surface.Annulus
import TestPurelib.Topology.Surface.LoopTorus

/-!
# Loop-torus occurrence refinement regressions

Consolidated regressions covering occurrence refinement gluing, edges, paths,
center links, midpoint links, and old-vertex links on the loop torus.
-/

namespace TestPurelib.Topology.Surface.LoopRefinement

namespace LoopRefinement

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus

/-- The actual tagged vertex bank has one old vertex, three cell midpoints and two centers. -/
theorem vertices : vertexCount' owner = 6 := by decide

/-- Each of the two original faces has six ordered children. -/
theorem children : childCount owner = 12 := by decide

/-- The first face's three outgoing corners select the three original internal cell positions. -/
theorem originalCells :
    (incidence.slot ⟨0, 0⟩).cell = .interior ⟨0, by decide⟩ ∧
    (incidence.slot ⟨0, 1⟩).cell = .interior ⟨1, by decide⟩ ∧
    (incidence.slot ⟨0, 2⟩).cell = .interior ⟨2, by decide⟩ := by decide

/-- Those three positions produce three different midpoint vertices. -/
theorem distinctMidpoints :
    cornerMidpoint incidence ⟨0, 0⟩ ≠ cornerMidpoint incidence ⟨0, 1⟩ ∧
    cornerMidpoint incidence ⟨0, 1⟩ ≠ cornerMidpoint incidence ⟨0, 2⟩ ∧
    cornerMidpoint incidence ⟨0, 2⟩ ≠ cornerMidpoint incidence ⟨0, 0⟩ := by decide

/-- The bounded child indices retain the two original face parents in order. -/
theorem parentFaceBank : ∀ index : Fin 12,
    parentFace (owner := owner) index = if index.val < 6 then 0 else 1 := by
  refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ (fun _ => instDecidableEqFin _ _ _)) ?_
  decide +kernel

/-- The first two actual children use the first original cell midpoint and face center. -/
theorem firstChildren :
    (OccurrenceRefinement.faces incidence ⟨0, by decide⟩).first.val = 0 ∧
    (OccurrenceRefinement.faces incidence ⟨0, by decide⟩).second.val = 1 ∧
    (OccurrenceRefinement.faces incidence ⟨0, by decide⟩).third.val = 4 ∧
    (OccurrenceRefinement.faces incidence ⟨1, by decide⟩).first.val = 1 ∧
    (OccurrenceRefinement.faces incidence ⟨1, by decide⟩).second.val = 0 ∧
    (OccurrenceRefinement.faces incidence ⟨1, by decide⟩).third.val = 4 := by decide

/-- All twelve actual children retain the original face whose corner generated them. -/
theorem parentFaces : ∀ corner : Corner owner, ∀ side : Fin 2,
    parentFace (child corner side) = corner.face := parentFace_child

end LoopRefinement

namespace LoopRefinementCenterLink

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus

/-- The first original face has its actual exhaustive six-corner center link. -/
theorem firstLink : (targetIncidence incidence).VertexLink (center (owner := owner) 0)
    (centerOrder incidence 0) := centerLink incidence 0

/-- The second original face has its actual exhaustive six-corner center link. -/
theorem secondLink : (targetIncidence incidence).VertexLink (center (owner := owner) 1)
    (centerOrder incidence 1) := centerLink incidence 1

/-- Both original face centers retain their six entries in the actual target. -/
theorem lengths : (centerOrder incidence 0).corners.length = 6 ∧
    (centerOrder incidence 1).corners.length = 6 := ⟨rfl, rfl⟩

/-- The first face's actual target table crosses both directions around a center corner. -/
theorem firstSteps :
    (targetIncidence incidence).successor (centerCorner incidence ⟨0, 0⟩ 0) =
      some (centerCorner incidence ⟨0, 2⟩ 1) ∧
    (targetIncidence incidence).predecessor (centerCorner incidence ⟨0, 0⟩ 0) =
      some (centerCorner incidence ⟨0, 0⟩ 1) := by decide

/-- The second face's actual target table crosses both directions around a center corner. -/
theorem secondSteps :
    (targetIncidence incidence).successor (centerCorner incidence ⟨1, 0⟩ 0) =
      some (centerCorner incidence ⟨1, 2⟩ 1) ∧
    (targetIncidence incidence).predecessor (centerCorner incidence ⟨1, 0⟩ 0) =
      some (centerCorner incidence ⟨1, 0⟩ 1) := by decide

end LoopRefinementCenterLink

namespace LoopRefinementEdges

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus

/-- The actual bank contains six halves and twelve face spokes. -/
theorem count : refinedEdgeCount owner = 18 := by decide

/-- Both halves of all three original loop cells have distinct bank positions. -/
theorem six_distinct :
    [half (.interior ⟨0, by decide⟩ : EdgeCell owner) 0, half (.interior ⟨0, by decide⟩ : EdgeCell owner) 1,
     half (.interior ⟨1, by decide⟩ : EdgeCell owner) 0, half (.interior ⟨1, by decide⟩ : EdgeCell owner) 1,
     half (.interior ⟨2, by decide⟩ : EdgeCell owner) 0,
     half (.interior ⟨2, by decide⟩ : EdgeCell owner) 1].Nodup := by decide

/-- Each original loop is split through its own retained midpoint. -/
theorem endpoints : ∀ index : Fin 3,
    (edgeAt incidence (half (.interior index : EdgeCell owner) 0)).start = vertex owner 0 ∧
    (edgeAt incidence (half (.interior index : EdgeCell owner) 0)).finish =
      midpoint (.interior index : EdgeCell owner) ∧
    (edgeAt incidence (half (.interior index : EdgeCell owner) 1)).start =
      midpoint (.interior index : EdgeCell owner) ∧
    (edgeAt incidence (half (.interior index : EdgeCell owner) 1)).finish = vertex owner 0 := by decide

/-- Both children read the actual oriented halves of their original checked slot. -/
theorem actual_children (corner : Corner owner) :
    (OccurrenceRefinement.faces incidence (child corner 0)).first =
      (firstSlotEdge incidence (incidence.slot corner)).start ∧
    (OccurrenceRefinement.faces incidence (child corner 1)).second =
      (secondSlotEdge incidence (incidence.slot corner)).finish :=
  ⟨(first_child_half incidence corner).1, (second_child_half incidence corner).2⟩

end LoopRefinementEdges

namespace LoopRefinementGluing

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus

/-- The actual refined owner has six vertices, twelve faces and eighteen internal cells. -/
theorem counts : vertexCount' owner = 6 ∧ childCount owner = 12 ∧
    (triangulation incidence).boundary.length = 0 ∧
    (triangulation incidence).internalEdges.length = 18 ∧
    slotCount (triangulation incidence) = 36 := by decide

/-- The actual gluing of the refined owner has the checked occurrence incidence. -/
theorem checked : OccurrenceIncidence (targetGluing incidence) := targetIncidence incidence

/-- Read one actual retained target gluing table entry. -/
def slotValue (index : Fin (childCount owner * 3)) : Nat := ((targetGluing incidence).slots index).val

/-- The six original loop halves occupy six distinct actual gluing slots. -/
theorem loopHalfSlots : slotValue ⟨0, by decide⟩ = 0 ∧ slotValue ⟨3, by decide⟩ = 2 ∧
    slotValue ⟨6, by decide⟩ = 4 ∧ slotValue ⟨9, by decide⟩ = 6 ∧
    slotValue ⟨12, by decide⟩ = 8 ∧ slotValue ⟨15, by decide⟩ = 10 := by decide

/-- The same original corner's vertex and midpoint spokes retain both target orientations. -/
theorem spokeSlots : slotValue ⟨16, by decide⟩ = 12 ∧ slotValue ⟨2, by decide⟩ = 13 ∧
    slotValue ⟨1, by decide⟩ = 14 ∧ slotValue ⟨5, by decide⟩ = 15 := by decide

/-- The cached reverse table returns the actual child occurrences for half and spoke slots. -/
theorem reverseSlots : ((targetGluing incidence).corners ⟨0, by decide⟩).val = 0 ∧
    ((targetGluing incidence).corners ⟨1, by decide⟩).val = 27 ∧
    ((targetGluing incidence).corners ⟨12, by decide⟩).val = 16 ∧
    ((targetGluing incidence).corners ⟨13, by decide⟩).val = 2 := by decide

/-- Different corner spokes remain distinct while their projected endpoint pairs coincide. -/
theorem coincidentSpokes :
    (RawSlot.spoke (⟨0, 0⟩ : Corner owner) false false).code ≠
      (RawSlot.spoke (⟨0, 1⟩ : Corner owner) false false).code ∧
    (spokeEdge incidence (⟨0, 0⟩ : Corner owner) 0).start =
      (spokeEdge incidence (⟨0, 1⟩ : Corner owner) 0).start ∧
    (spokeEdge incidence (⟨0, 0⟩ : Corner owner) 0).finish =
      (spokeEdge incidence (⟨0, 1⟩ : Corner owner) 0).finish := by decide

end LoopRefinementGluing

namespace LoopRefinementInteriorMidpointLink

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus

/-- The first original loop's midpoint has the displayed actual four-corner cycle. -/
theorem firstAccepted : ((targetIncidence incidence).prepareLink
    (midpoint (.interior ⟨0, by decide⟩))
    (interiorMidpointOrder incidence ⟨0, by decide⟩)).Accepted := by
  change True
  exact True.intro

/-- The second original loop's midpoint has its own actual four-corner cycle. -/
theorem secondAccepted : ((targetIncidence incidence).prepareLink
    (midpoint (.interior ⟨1, by decide⟩))
    (interiorMidpointOrder incidence ⟨1, by decide⟩)).Accepted := by
  change True
  exact True.intro

/-- The third original loop's midpoint has its own actual four-corner cycle. -/
theorem thirdAccepted : ((targetIncidence incidence).prepareLink
    (midpoint (.interior ⟨2, by decide⟩))
    (interiorMidpointOrder incidence ⟨2, by decide⟩)).Accepted := by
  change True
  exact True.intro

/-- The first original cell's midpoint retains its checked actual cycle. -/
theorem firstLink : (targetIncidence incidence).VertexLink
    (midpoint (.interior ⟨0, by decide⟩)) (interiorMidpointOrder incidence ⟨0, by decide⟩) :=
  ((targetIncidence incidence).prepareLink _ _).value firstAccepted

/-- The second original cell's midpoint retains its checked actual cycle. -/
theorem secondLink : (targetIncidence incidence).VertexLink
    (midpoint (.interior ⟨1, by decide⟩)) (interiorMidpointOrder incidence ⟨1, by decide⟩) :=
  ((targetIncidence incidence).prepareLink _ _).value secondAccepted

/-- The third original cell's midpoint retains its checked actual cycle. -/
theorem thirdLink : (targetIncidence incidence).VertexLink
    (midpoint (.interior ⟨2, by decide⟩)) (interiorMidpointOrder incidence ⟨2, by decide⟩) :=
  ((targetIncidence incidence).prepareLink _ _).value thirdAccepted

/-- The general construction applies to every original loop cell. -/
theorem allLinks (index : Fin owner.internalEdges.length) :
    (targetIncidence incidence).VertexLink (midpoint (.interior index))
      (interiorMidpointOrder incidence index) := interiorMidpointLink incidence index

/-- Distinct original loop cells retain distinct midpoint vertices. -/
theorem distinctMidpoints :
    midpoint (.interior (⟨0, by decide⟩ : Fin owner.internalEdges.length)) ≠
      midpoint (.interior ⟨1, by decide⟩) ∧
    midpoint (.interior (⟨1, by decide⟩ : Fin owner.internalEdges.length)) ≠
      midpoint (.interior ⟨2, by decide⟩) := by decide

end LoopRefinementInteriorMidpointLink

namespace LoopRefinementOldVertexLink

namespace TestPurelib.Topology.Surface.LoopRefinementOldVertexLink

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus
open TestPurelib.Topology.Surface

/-- The original link is expanded using its actual retained occurrences. -/
def refinedOrder : LinkOrder (triangulation incidence) := oldVertexOrder incidence order

/-- The expanded original order passes the actual target gluing's finite link check. -/
theorem accepted : ((targetIncidence incidence).prepareLink (vertex owner 0) refinedOrder).Accepted := by
  change True
  exact True.intro

/-- The actual refined link at the original vertex, extracted from the finite check. -/
theorem link : (targetIncidence incidence).VertexLink (vertex owner 0) refinedOrder :=
  oldVertexLink incidence order 0 LoopTorus.link

/-- The same target incidence also supplies each original interior midpoint link. -/
example (index : Fin owner.internalEdges.length) := interiorMidpointLink incidence index

end TestPurelib.Topology.Surface.LoopRefinementOldVertexLink

namespace TestPurelib.Topology.Surface.BoundaryRefinementOldVertexLink

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.Annulus

/-- The retained original annulus supplies its actual occurrence incidence. -/
theorem incidence : OccurrenceIncidence gluing := OccurrenceIncidence.ofIncidence surface.incidence

/-- The first original boundary vertex's submitted path passes the occurrence link check. -/
theorem originalAccepted : (incidence.prepareLink 0 (orders 0)).Accepted := by
  change True
  exact True.intro

/-- The original boundary path is checked on the retained original gluing. -/
theorem originalLink : incidence.VertexLink 0 (orders 0) :=
  (incidence.prepareLink 0 (orders 0)).value originalAccepted

/-- The actual refinement preserves the original boundary vertex's exhaustive path. -/
theorem link : (targetIncidence incidence).VertexLink (vertex owner 0) (oldVertexOrder incidence (orders 0)) :=
  oldVertexLink incidence (orders 0) 0 originalLink

/-- The resulting link retains the original path flag. -/
theorem path : (oldVertexOrder incidence (orders 0)).closed = false := by
  rfl

/-- The same target incidence also supplies each original boundary midpoint link. -/
example (index : Fin owner.boundary.length) := boundaryMidpointLink incidence index

end TestPurelib.Topology.Surface.BoundaryRefinementOldVertexLink

end LoopRefinementOldVertexLink

namespace LoopRefinementPath

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.LoopTorus

/-- The original six oriented crossings are expanded from the actual loop-torus path. -/
theorem original_crossings : (link.closedPath rfl).crossings.map (fun entry => (entry.1.val, entry.2)) =
    [(0, false), (1, true), (2, false), (0, true), (1, false), (2, true)] := by
  have entries := (link.closedPath rfl).crossings_eq_of_source_slots
    ([ (⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true) ] :
      List (Fin owner.internalEdges.length × Bool)) (by
        rewrite (config := {transparency := .default}) [link.closedPath_sources]
        rfl)
  exact congrArg (List.map (fun entry => (entry.1.val, entry.2))) entries

/-- Every original source contributes its incoming and outgoing target occurrences in order. -/
theorem refined_sources : (refinePath incidence (link.closedPath rfl)).sources =
    order.corners.flatMap (fun corner => [incoming incidence corner, outgoing incidence corner]) := by
  rewrite (config := {transparency := .default}) [refinePath_sources, link.closedPath_sources]
  rfl

/-- The expanded original path has the same target crossings as the actual refined link. -/
theorem refined_crossings : (refinePath incidence (link.closedPath rfl)).crossings =
    ((oldVertexLink incidence order 0 link).closedPath rfl).crossings :=
  refinePath_closed_crossings incidence order 0 link rfl

/-- The target word alternates the actual original-corner spokes and oriented half-cells. -/
theorem refined_crossing_values :
    (refinePath incidence (link.closedPath rfl)).crossings.map (fun entry => (entry.1.val, entry.2)) =
      [(6, false), (0, false), (16, false), (3, true), (10, false), (4, false),
       (14, false), (1, true), (8, false), (2, false), (12, false), (5, true)] := by
  have entries := (refinePath incidence (link.closedPath rfl)).crossings_eq_of_source_slots
    ([ (⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true) ] :
      List (Fin (triangulation incidence).internalEdges.length × Bool)) (by
        rw [refined_sources]
        rfl)
  exact congrArg (List.map (fun entry => (entry.1.val, entry.2))) entries

end LoopRefinementPath

end TestPurelib.Topology.Surface.LoopRefinement
