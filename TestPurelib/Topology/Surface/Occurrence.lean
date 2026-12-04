module

import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Topology.Surface.Triangulation.Curvature
import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Surface.Triangulation.Link.Occurrence.OrderComparison
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Euler
import TestPurelib.Topology.Surface.Annulus
import TestPurelib.Topology.Surface.LoopTorus
import TestPurelib.Topology.Surface.ReflexDisk

/-!
# Occurrence incidence topology regressions

Consolidated regressions for occurrence counting, boundary bijections,
corner permutations, link order comparison, Euler counts, and incidence curvature.
-/

namespace TestPurelib.Topology.Surface.Occurrence

namespace LoopTorusOccurrencePath

open TestPurelib.Topology.Surface
open LoopTorus
open Purelib.Topology.Surface.Triangulation

/-- The closed path retains all the original checked source occurrences. -/
theorem sources : (link.closedPath rfl).sources = order.corners := link.closedPath_sources rfl

/-- The original slot cache supplies every crossing, including the closing step. -/
theorem crossings : (link.closedPath rfl).crossings.map (fun entry => (entry.1.val, entry.2)) =
    [(0, false), (1, true), (2, false), (0, true), (1, false), (2, true)] := by
  have entries := (link.closedPath rfl).crossings_eq_of_source_slots
    ([ (⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true) ] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        rewrite [sources]
        rfl)
  exact congrArg (List.map (fun entry => (entry.1.val, entry.2))) entries

end LoopTorusOccurrencePath

namespace OccurrenceBoundaryCount

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- Both inverse laws hold for arbitrary original occurrence incidence and links. -/
theorem arbitrary {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin (checked.boundaryVertices links).length) :
    (checked.boundaryBijection links).backward ((checked.boundaryBijection links).forward index) = index :=
  (checked.boundaryBijection links).backward_forward index

/-- The inverse map also recovers each original boundary cell index. -/
theorem arbitraryCell {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    (checked.boundaryBijection links).forward ((checked.boundaryBijection links).backward index) = index :=
  (checked.boundaryBijection links).forward_backward index

/-- The original cell count and boundary count are independently available. -/
theorem arbitraryCounts {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    (checked.boundaryVertices links).length = owner.boundary.length ∧
      3 * faces = owner.boundary.length + 2 * owner.internalEdges.length :=
  ⟨checked.boundary_count links, checked.cell_count⟩

open TestPurelib.Topology.Surface.ReflexDisk

/-- The reflex-disk original gluing passes the occurrence check itself. -/
theorem incidence : OccurrenceIncidence gluing := (prepareOccurrence gluing).value (by
  change True
  exact True.intro)

/-- Every retained reflex-disk order passes the original occurrence-link check. -/
theorem links : ∀ vertex, incidence.VertexLink vertex (orders vertex) := by
  intro vertex
  apply (incidence.prepareLink vertex (orders vertex)).value
  refine Fin.cases ?_ (fun i => ?_) vertex
  · change True; exact True.intro
  · refine Fin.cases ?_ (fun i => ?_) i
    · change True; exact True.intro
    · refine Fin.cases ?_ (fun i => ?_) i
      · change True; exact True.intro
      · refine Fin.cases ?_ (fun i => ?_) i
        · change True; exact True.intro
        · refine Fin.cases ?_ (fun i => ?_) i
          · change True; exact True.intro
          · refine Fin.cases ?_ (fun i => ?_) i
            · change True; exact True.intro
            · exact Fin.elim0 i

/-- The original reflex-disk open links independently count its boundary cells. -/
theorem reflexDisk : (incidence.boundaryVertices links).length = owner.boundary.length :=
  incidence.boundary_count links

/-- An empty vertex bank has no original boundary cells. -/
theorem empty {faces : Nat} {parent : Stokes.Triangulation 0 faces}
    {gluing : Gluing parent} (checked : OccurrenceIncidence gluing)
    (orders : Fin 0 → LinkOrder parent) : parent.boundary.length = 0 := by
  let links : ∀ vertex, checked.VertexLink vertex (orders vertex) := fun vertex => Fin.elim0 vertex
  have count := checked.boundary_count links
  change 0 = parent.boundary.length at count
  exact count.symm

/-- The one-vertex torus uses its original closed occurrence link. -/
theorem closedTorus :
    (LoopTorus.incidence.boundaryVertices (orders := fun _ => LoopTorus.order)
      (fun vertex => by
        have same : vertex = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ vertex.isLt))
        cases same
        exact LoopTorus.link)).length = LoopTorus.owner.boundary.length :=
  LoopTorus.incidence.boundary_count (fun vertex => by
    have same : vertex = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ vertex.isLt))
    cases same
    exact LoopTorus.link)

end OccurrenceBoundaryCount

namespace OccurrenceCounting

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- An arbitrary occurrence certificate counts the original face and cell banks. -/
theorem arbitrary {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    3 * faces = owner.boundary.length + 2 * owner.internalEdges.length :=
  checked.cell_count

/-- The repeated-vertex torus uses its actual occurrence certificate and original edge bank. -/
theorem loopTorus :
    3 * 2 = LoopTorus.owner.boundary.length + 2 * LoopTorus.owner.internalEdges.length :=
  LoopTorus.incidence.cell_count

/-- The original corner is recovered through the finite indexed bijection. -/
theorem originalCorner {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) (index : Fin (faces * 3)) :
    checked.bijection.backward (checked.bijection.forward index) = index :=
  checked.bijection.backward_forward index

end OccurrenceCounting

namespace OccurrenceCurvature

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)

/-- Every checked original link has the appropriate scalar weight, and the original vertex fold is Euler's count. -/
theorem arbitrary {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertices) :
    ((orders vertex).closed = true →
      checked.incidenceCurvature links vertex = 1 - (checked.degree links vertex : Rational) / 6) ∧
    ((orders vertex).closed = false →
      checked.incidenceCurvature links vertex = 1 / 2 - ((orders vertex).corners.length : Rational) / 6) ∧
    checked.totalIncidenceCurvature links = (owner.eulerCharacteristic : Rational) :=
  ⟨checked.incidenceCurvature_closed links vertex, checked.incidenceCurvature_boundary links vertex,
    checked.incidenceCurvature_euler links⟩

/-- The unique original torus vertex keeps its checked cyclic occurrence link. -/
private theorem torusLinks : ∀ vertex, LoopTorus.incidence.VertexLink vertex LoopTorus.order := by
  intro vertex
  have same : vertex = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ vertex.isLt))
  cases same
  exact LoopTorus.link

/-- Both orientations of each of the three distinct original loop cells occur at the original vertex. -/
theorem loopEnds (cell : Fin LoopTorus.owner.internalEdges.length) :
    (Slot.interior cell false : Slot LoopTorus.owner) ∈ LoopTorus.incidence.vertexEdges torusLinks 0 ∧
    (Slot.interior cell true : Slot LoopTorus.owner) ∈ LoopTorus.incidence.vertexEdges torusLinks 0 := by
  have atVertex (orientation : Bool) :
      (LoopTorus.incidence.corner (.interior cell orientation)).vertex = 0 :=
    Fin.ext (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (LoopTorus.incidence.corner (.interior cell orientation)).vertex.isLt))
  constructor
  · have member := LoopTorus.incidence.vertexEdges_outgoing torusLinks 0
      (LoopTorus.incidence.corner (.interior cell false)) (atVertex false)
    rewrite [LoopTorus.incidence.slot_corner] at member
    exact member
  · have member := LoopTorus.incidence.vertexEdges_outgoing torusLinks 0
      (LoopTorus.incidence.corner (.interior cell true)) (atVertex true)
    rewrite [LoopTorus.incidence.slot_corner] at member
    exact member

/-- The original torus has three distinct indexed internal cells and six oriented incidences. -/
theorem loopCounts : LoopTorus.owner.internalEdges.length = 3 ∧
    LoopTorus.incidence.degree torusLinks 0 = 6 := by
  constructor
  · rfl
  · rewrite [LoopTorus.incidence.degree_closed torusLinks 0 rfl]
    rfl

/-- The torus scalar weight is zero and its original fold equals the independently counted Euler value. -/
theorem loopCurvature : LoopTorus.incidence.incidenceCurvature torusLinks 0 = 0 ∧
    LoopTorus.incidence.totalIncidenceCurvature torusLinks = 0 := by
  constructor
  · rewrite [LoopTorus.incidence.incidenceCurvature_closed torusLinks 0 rfl, loopCounts.2]
    decide
  · have total := LoopTorus.incidence.incidenceCurvature_euler torusLinks
    have count : LoopTorus.owner.eulerCharacteristic = 0 := by decide
    rewrite [count] at total
    exact total

/-- The reflex disk's actual original orders are all open paths. -/
private theorem diskOpen : ∀ vertex : Fin 6, (ReflexDisk.orders vertex).closed = false := by decide

/-- At every disk vertex the occurrence link retains its incoming boundary cell and scalar path formula. -/
theorem diskPaths (vertex : Fin 6) :
    let checked := OccurrenceIncidence.ofIncidence ReflexDisk.surface.incidence
    let links := OccurrenceIncidence.manifoldLinks ReflexDisk.surface
    checked.slot (links vertex).first.previous = .boundary (checked.incomingBoundary links ⟨vertex, diskOpen vertex⟩) ∧
    checked.degree links vertex = (ReflexDisk.orders vertex).corners.length + 1 ∧
    checked.incidenceCurvature links vertex = 1 / 2 - ((ReflexDisk.orders vertex).corners.length : Rational) / 6 :=
  ⟨OccurrenceIncidence.incomingBoundary_slot _ _ ⟨vertex, diskOpen vertex⟩,
    OccurrenceIncidence.degree_boundary _ _ vertex (diskOpen vertex),
    OccurrenceIncidence.incidenceCurvature_boundary _ _ vertex (diskOpen vertex)⟩

/-- The original disk's occurrence and stronger-manifold weights agree at each original vertex. -/
theorem diskManifold (vertex : Fin 6) :
    (OccurrenceIncidence.ofIncidence ReflexDisk.surface.incidence).incidenceCurvature
      (OccurrenceIncidence.manifoldLinks ReflexDisk.surface) vertex = ReflexDisk.surface.incidenceCurvature vertex :=
  OccurrenceIncidence.incidenceCurvature_manifold ReflexDisk.surface vertex

/-- Both original disk folds equal the independently counted Euler characteristic. -/
theorem diskTotals :
    (OccurrenceIncidence.ofIncidence ReflexDisk.surface.incidence).totalIncidenceCurvature
      (OccurrenceIncidence.manifoldLinks ReflexDisk.surface) = 1 ∧
    ReflexDisk.surface.totalIncidenceCurvature = 1 := by
  have count : ReflexDisk.owner.eulerCharacteristic = 1 := by decide
  constructor
  · have total := (OccurrenceIncidence.ofIncidence ReflexDisk.surface.incidence).incidenceCurvature_euler
      (OccurrenceIncidence.manifoldLinks ReflexDisk.surface)
    rewrite [count] at total
    exact total
  · have total := ReflexDisk.surface.incidenceCurvature_euler
    rewrite [count] at total
    exact total

/-- The empty original face and edge banks. -/
private def emptyOwner : Stokes.Triangulation 0 0 := EdgeCancellation.triangulateFaces Fin.elim0

/-- The original empty gluing and its checked incidence. -/
private def emptyGluing : Gluing emptyOwner := Gluing.ofMaps Fin.elim0 Fin.elim0

/-- The empty original incidence passes the actual finite check. -/
private theorem emptyIncidence : OccurrenceIncidence emptyGluing :=
  (prepareOccurrence emptyGluing).value (by change True; exact True.intro)

/-- The empty original vertex bank has no link orders. -/
private def emptyOrders : Fin 0 → LinkOrder emptyOwner := Fin.elim0

/-- The actual empty occurrence fold and independently counted Euler characteristic are both zero. -/
theorem empty : emptyIncidence.totalIncidenceCurvature (orders := emptyOrders) (fun v => Fin.elim0 v) = 0 ∧
    emptyOwner.eulerCharacteristic = 0 := by
  constructor
  · have total := emptyIncidence.incidenceCurvature_euler (orders := emptyOrders) (fun v => Fin.elim0 v)
    have count : emptyOwner.eulerCharacteristic = 0 := by decide
    rewrite [count] at total
    exact total
  · decide

end OccurrenceCurvature

namespace OccurrenceCurvatureEuler

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)

/-- The actual original vertex weights total the independently counted Euler characteristic. -/
theorem total {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    checked.totalIncidenceCurvature links = (owner.eulerCharacteristic : Rational) :=
  checked.incidenceCurvature_euler links

end OccurrenceCurvatureEuler

namespace OccurrenceCurvatureSlots

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)

/-- The arbitrary open-link incidence retains its actual incoming boundary orientation and degree. -/
theorem openLink {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.slot (links vertex.val).first.previous = .boundary (checked.incomingBoundary links vertex) ∧
    checked.degree links vertex.val = (orders vertex.val).corners.length + 1 ∧
    checked.incidenceCurvature links vertex.val =
      (1 : Rational) / 2 - ((orders vertex.val).corners.length : Rational) / 6 :=
  ⟨checked.incomingBoundary_slot links vertex, checked.degree_boundary links vertex.val vertex.property,
    checked.incidenceCurvature_boundary links vertex.val vertex.property⟩

/-- Every vertex of the one-vertex torus has its original checked occurrence link. -/
private theorem torusLinks : ∀ vertex, LoopTorus.incidence.VertexLink vertex LoopTorus.order := by
  intro vertex
  have same : vertex = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ vertex.isLt))
  cases same
  exact LoopTorus.link

/-- The original loop torus counts all six oriented incidences. -/
theorem loopDegree : LoopTorus.incidence.degree torusLinks 0 = 6 := by
  rewrite [LoopTorus.incidence.degree_closed torusLinks 0 rfl]
  rfl

/-- The first retained original loop cell. -/
private def loopCell : Fin LoopTorus.owner.internalEdges.length := ⟨0, by change 0 < 3; decide⟩

/-- Both oriented ends of an original internal loop cell are retained at the same vertex. -/
theorem loopEnds :
    (Slot.interior loopCell false : Slot LoopTorus.owner) ∈ LoopTorus.incidence.vertexEdges torusLinks 0 ∧
    (Slot.interior loopCell true : Slot LoopTorus.owner) ∈ LoopTorus.incidence.vertexEdges torusLinks 0 := by
  constructor
  · have member := LoopTorus.incidence.vertexEdges_outgoing torusLinks 0
      (LoopTorus.incidence.corner (.interior loopCell false)) rfl
    rewrite [LoopTorus.incidence.slot_corner] at member
    exact member
  · have member := LoopTorus.incidence.vertexEdges_outgoing torusLinks 0
      (LoopTorus.incidence.corner (.interior loopCell true)) rfl
    rewrite [LoopTorus.incidence.slot_corner] at member
    exact member

end OccurrenceCurvatureSlots

namespace OccurrenceEuler

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation

/-- Arbitrary original links expose the inverse correspondence and weighted count. -/
theorem arbitrary {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
    {gluing : Gluing owner} {orders : Fin vertices → LinkOrder owner}
    (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin (checked.boundaryVertices links).length)
    (cell : Fin owner.boundary.length) :
    (checked.boundaryBijection links).backward ((checked.boundaryBijection links).forward index) = index ∧
    (checked.boundaryBijection links).forward ((checked.boundaryBijection links).backward cell) = cell ∧
    2 * ((checked.interiorVertices links).length : Int) +
      ((checked.boundaryVertices links).length : Int) - (faces : Int) = 2 * owner.eulerCharacteristic :=
  ⟨(checked.boundaryBijection links).backward_forward index,
    (checked.boundaryBijection links).forward_backward cell, checked.weighted_vertex_face_count links⟩

open TestPurelib.Topology.Surface.ReflexDisk

/-- The reflex disk's original gluing passes the occurrence check. -/
private theorem incidence : OccurrenceIncidence gluing := (prepareOccurrence gluing).value (by
  change True
  exact True.intro)

/-- Every original reflex disk order passes its occurrence-link check. -/
private theorem links : ∀ vertex, incidence.VertexLink vertex (orders vertex) := by
  intro vertex
  apply (incidence.prepareLink vertex (orders vertex)).value
  refine Fin.cases ?_ (fun i => ?_) vertex
  · change True; exact True.intro
  · refine Fin.cases ?_ (fun i => ?_) i
    · change True; exact True.intro
    · refine Fin.cases ?_ (fun i => ?_) i
      · change True; exact True.intro
      · refine Fin.cases ?_ (fun i => ?_) i
        · change True; exact True.intro
        · refine Fin.cases ?_ (fun i => ?_) i
          · change True; exact True.intro
          · refine Fin.cases ?_ (fun i => ?_) i
            · change True; exact True.intro
            · exact Fin.elim0 i

/-- The actual reflex disk's open links have its original Euler coefficient. -/
theorem reflexDisk :
    2 * ((incidence.interiorVertices links).length : Int) +
      ((incidence.boundaryVertices links).length : Int) - 4 = 2 * owner.eulerCharacteristic :=
  incidence.weighted_vertex_face_count links

/-- The empty original face bank and its empty edge banks. -/
private def emptyOwner : Stokes.Triangulation 0 0 := EdgeCancellation.triangulateFaces Fin.elim0

/-- The original empty occurrence gluing. -/
private def emptyGluing : Gluing emptyOwner := Gluing.ofMaps Fin.elim0 Fin.elim0

/-- The original empty occurrence incidence is checked by the finite procedure. -/
private theorem emptyIncidence : OccurrenceIncidence emptyGluing :=
  (prepareOccurrence emptyGluing).value (by change True; exact True.intro)

/-- The empty original vertex bank has its vacuous complete link family. -/
private def emptyOrders : Fin 0 → LinkOrder emptyOwner := Fin.elim0

/-- The empty surface satisfies the same original Euler coefficient. -/
theorem empty :
    2 * ((emptyIncidence.interiorVertices (orders := emptyOrders) (fun v => Fin.elim0 v)).length : Int) +
      ((emptyIncidence.boundaryVertices (orders := emptyOrders) (fun v => Fin.elim0 v)).length : Int) - 0 =
        2 * emptyOwner.eulerCharacteristic :=
  emptyIncidence.weighted_vertex_face_count (fun v => Fin.elim0 v)

/-- The repeated-vertex torus has its checked original closed link at every vertex. -/
private theorem torusLinks : ∀ vertex, LoopTorus.incidence.VertexLink vertex (LoopTorus.order) := by
  intro vertex
  have same : vertex = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ vertex.isLt))
  cases same
  exact LoopTorus.link

/-- The original repeated-vertex torus retains its indexed-cell Euler coefficient. -/
theorem loopTorus :
    2 * ((LoopTorus.incidence.interiorVertices torusLinks).length : Int) +
      ((LoopTorus.incidence.boundaryVertices torusLinks).length : Int) - 2 =
        2 * LoopTorus.owner.eulerCharacteristic :=
  LoopTorus.incidence.weighted_vertex_face_count torusLinks

end OccurrenceEuler

namespace OccurrenceLinkCorners

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- Arbitrary checked occurrence links enumerate the original corner occurrences. -/
theorem arbitrary {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    List.Perm (OccurrenceIncidence.vertexCorners orders) (Corner.enumeration owner) :=
  checked.corner_permutation orders links

open TestPurelib.Topology.Surface.LoopTorus

/-- The repeated-vertex torus retains its actual submitted occurrence order. -/
theorem loopTorus : List.Perm (OccurrenceIncidence.vertexCorners (fun _ => order))
    (Corner.enumeration owner) :=
  incidence.corner_permutation (fun _ => order) (fun vertex => by
    have same : vertex = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ vertex.isLt))
    cases same
    exact link)

end OccurrenceLinkCorners

namespace OccurrenceLinkOrderComparison

open TestPurelib.Topology.Surface.LoopTorus
open Purelib.Topology.Surface.Triangulation

/-- The same original occurrences submitted with a different initial corner. -/
def rotated : LinkOrder owner := LinkOrder.cycle [
  ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 2⟩]

/-- The original occurrence checker accepts the independently submitted rotated order. -/
theorem rotatedAccepted : (incidence.prepareLink 0 rotated).Accepted := by
  change True
  exact True.intro

/-- The second link is extracted from the actual original finite check. -/
theorem rotatedLink : incidence.VertexLink 0 rotated :=
  (incidence.prepareLink 0 rotated).value rotatedAccepted

/-- The two original occurrence words have the certified cyclic rebase. -/
theorem originalOrders : ∃ before after,
    order.corners = before ++ after ∧ rotated.corners = after ++ before :=
  link.cyclic_sources rotatedLink rfl rfl

/-- Their actual original cell-and-orientation readings agree after rebasing. -/
theorem originalCrossings :
    (link.rebase rotatedLink rfl).crossings = (rotatedLink.closedPath rfl).crossings :=
  link.rebase_crossings rotatedLink rfl rfl

end OccurrenceLinkOrderComparison

namespace OccurrenceRefinementEuler

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

/-- The repeated-endpoint torus retains its original Euler count under refinement. -/
theorem loopTorus : (triangulation LoopTorus.incidence).eulerCharacteristic =
    LoopTorus.owner.eulerCharacteristic := euler_preserved LoopTorus.incidence

/-- The original annulus boundary and internal cells retain their Euler count. -/
theorem annulus : (triangulation (.ofIncidence Annulus.surface.incidence)).eulerCharacteristic =
    Annulus.owner.eulerCharacteristic := euler_preserved (.ofIncidence Annulus.surface.incidence)

/-- The empty original face bank and its empty edge banks. -/
private def emptyOwner : Stokes.Triangulation 0 0 := EdgeCancellation.triangulateFaces Fin.elim0

/-- The original empty occurrence gluing. -/
private def emptyGluing : Gluing emptyOwner := Gluing.ofMaps Fin.elim0 Fin.elim0

/-- The original empty occurrence gluing passes its finite incidence check. -/
private theorem emptyIncidence : OccurrenceIncidence emptyGluing :=
  (prepareOccurrence emptyGluing).value (by change True; exact True.intro)

/-- Refinement also preserves the count of the empty original owner. -/
theorem empty : (triangulation emptyIncidence).eulerCharacteristic = emptyOwner.eulerCharacteristic :=
  euler_preserved emptyIncidence

end OccurrenceRefinementEuler

end TestPurelib.Topology.Surface.Occurrence
