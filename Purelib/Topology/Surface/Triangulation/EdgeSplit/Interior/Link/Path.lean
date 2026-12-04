module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Link
public import Purelib.Topology.Surface.Triangulation.Link.Path

/-!
# Retained corner paths through interior edge subdivision

Each original corner expands to its same ordered one- or two-corner fiber.
The original outgoing cell crosses to the next fiber's first occurrence;
the actual radial crossing then reaches that fiber's outgoing occurrence.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Traverse the actual retained radial step inside one original corner fiber, or its unchanged empty path. -/
@[expose] def fiberPath (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    Incidence.Path (incidence checked selected) (firstCorner checked selected original)
      (edgeCorner checked selected original) := by
  if first : original = (checked.corner (.interior selected false)).previous then
    cases first
    exact .cons (.ofSuccessor _ (successor_firstCorner_of_split checked selected false)) (.nil _)
  else if second : original = (checked.corner (.interior selected true)).previous then
    cases second
    exact .cons (.ofSuccessor _ (successor_firstCorner_of_split checked selected true)) (.nil _)
  else
    have same : firstCorner checked selected original = edgeCorner checked selected original := by
      dsimp only [firstCorner]
      rewrite [ite_eq_right first, ite_eq_right second]
      rfl
    exact (Incidence.Path.nil (edgeCorner checked selected original)).cast same.symm rfl

/-- Each actual fiber path retains the original ordered fiber after its same first occurrence. -/
theorem fiberPath_targets (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (fiberPath checked selected original).targets = (cornerFiber checked selected original).tail := by
  dsimp only [fiberPath]
  split
  · rename_i same
    cases same
    dsimp only [cornerFiber]
    rewrite [ite_eq_left (Or.inl rfl)]
    rfl
  · rename_i first
    split
    · rename_i same
      cases same
      dsimp only [cornerFiber]
      rewrite [ite_eq_left (Or.inr rfl)]
      rfl
    · rename_i second
      rewrite [Incidence.Path.cast_targets]
      dsimp only [cornerFiber]
      rewrite [ite_eq_right (show ¬ (_ ∨ _) from fun same => same.elim first second)]
      rfl

/-- Each split fiber crosses its same parent's reversed radial cell; every other fiber retains no cell. -/
theorem fiberPath_crossings (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (fiberPath checked selected original).crossings =
      if original = (checked.corner (.interior selected false)).previous then
        [(radialIndex checked selected false, true)]
      else if original = (checked.corner (.interior selected true)).previous then
        [(radialIndex checked selected true, true)] else [] := by
  have radial (parent : Bool) :
      (Incidence.Crossing.ofSuccessor (incidence checked selected)
        (successor_firstCorner_of_split checked selected parent)).cell =
        radialIndex checked selected parent ∧
        (Incidence.Crossing.ofSuccessor (incidence checked selected)
          (successor_firstCorner_of_split checked selected parent)).reversed = true := by
    let step := Incidence.Crossing.ofSuccessor (incidence checked selected)
      (successor_firstCorner_of_split checked selected parent)
    have slot_eq : (incidence checked selected).slot
        (firstCorner checked selected (checked.corner (.interior selected parent)).previous) =
          .interior (radialIndex checked selected parent) true := by
      rewrite [firstCorner_previous_source, incidence_slot, slotOfCorner_radialCorner]
      rfl
    exact Slot.interior.inj (step.slot_eq.symm.trans slot_eq)
  dsimp only [fiberPath]
  split
  · rename_i same
    cases same
    exact congrArg List.singleton (congrArg₂ Prod.mk (radial false).1 (radial false).2)
  · split
    · rename_i same
      cases same
      exact congrArg List.singleton (congrArg₂ Prod.mk (radial true).1 (radial true).2)
    · rewrite [Incidence.Path.cast_crossings]
      rfl

/-- Each original fiber is the actual source list of its radial path followed by its same outgoing corner. -/
theorem fiberPath_sources (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (fiberPath checked selected original).sources ++ [edgeCorner checked selected original] =
      cornerFiber checked selected original := by
  have joined := (fiberPath checked selected original).sources_targets
  rewrite [fiberPath_targets] at joined
  have head := cornerFiber_head checked selected original
  cases same : cornerFiber checked selected original with
  | nil => rewrite [same] at head; cases head
  | cons first rest =>
      rewrite [same] at head joined
      have aligned := Option.some.inj head
      cases aligned
      exact joined

/-- Follow the same original successor through its actual retained old cell or selected original half occurrence. -/
@[expose] def liftCrossing (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    {first last : Corner owner} (original : Incidence.Crossing checked first last) :
    Incidence.Crossing (incidence checked selected) (edgeCorner checked selected first)
      (firstCorner checked selected last) :=
  let stepped : checked.successor first = some last := by
    have source : checked.corner (.interior original.cell original.reversed) = first := original.source_eq
    have target : (checked.corner (.interior original.cell (!original.reversed))).next = last := original.target_eq
    change Option.map Corner.next (checked.mate first) = some last
    rewrite [← source, checked.mate_internal_corner]
    exact congrArg some target
  Incidence.Crossing.ofSuccessor (incidence checked selected) (by
    change (incidence checked selected).successor (edgeCorner checked selected first) = _
    rewrite [successor_edgeCorner, stepped]
    rfl)

/-- The actual refined successor reads its same original slot through the exact original-cell or half-cell injection. -/
theorem liftCrossing_slot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    {first last : Corner owner} (original : Incidence.Crossing checked first last) :
    Slot.interior (liftCrossing checked selected original).cell (liftCrossing checked selected original).reversed =
      oldSlot checked selected (.interior original.cell original.reversed) := by
  have actual := (liftCrossing checked selected original).slot_eq.symm
  change Slot.interior _ _ = (incidence checked selected).slot (edgeCorner checked selected first) at actual
  have originalSlot : checked.slot first = .interior original.cell original.reversed := original.slot_eq
  rewrite [incidence_slot, slotOfCorner_edgeCorner, originalSlot] at actual
  exact actual

/-- Expand an actual original path by its retained old cells and each arriving corner's same radial fiber. -/
@[expose] def liftPath (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    {first last : Corner owner} → Incidence.Path checked first last →
      Incidence.Path (incidence checked selected) (edgeCorner checked selected first)
        (edgeCorner checked selected last)
  | _, _, .nil corner => .nil (edgeCorner checked selected corner)
  | _, _, .cons (next := next) crossing tail =>
      .cons (liftCrossing checked selected crossing)
        ((fiberPath checked selected next).append (liftPath checked selected tail))

/-- Every refined path reads the complete original target fibers in their same ordered occurrence sequence. -/
theorem liftPath_targets (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    {first last : Corner owner} (original : Incidence.Path checked first last) :
    (liftPath checked selected original).targets = original.targets.flatMap (cornerFiber checked selected) := by
  induction original with
  | nil corner => rfl
  | @cons first next last crossing tail retained =>
      change firstCorner checked selected next ::
        ((fiberPath checked selected next).append (liftPath checked selected tail)).targets = _
      rewrite [Incidence.Path.targets_append, fiberPath_targets, retained]
      change firstCorner checked selected next ::
        ((cornerFiber checked selected next).tail ++ tail.targets.flatMap (cornerFiber checked selected)) =
          cornerFiber checked selected next ++ tail.targets.flatMap (cornerFiber checked selected)
      have head := cornerFiber_head checked selected next
      cases same : cornerFiber checked selected next with
      | nil => rewrite [same] at head; cases head
      | cons first rest =>
          rewrite [same] at head
          have aligned := Option.some.inj head
          cases aligned
          rfl

/-- Expand an original path from each original fiber's first corner through its same retained radial and old cells. -/
@[expose] def liftFirstPath (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    {first last : Corner owner} → Incidence.Path checked first last →
      Incidence.Path (incidence checked selected) (firstCorner checked selected first)
        (firstCorner checked selected last)
  | _, _, .nil corner => .nil (firstCorner checked selected corner)
  | _, _, .cons crossing tail =>
      (fiberPath checked selected _).append (.cons (liftCrossing checked selected crossing)
        (liftFirstPath checked selected tail))

/-- The actual refined source word consists of every original source fiber in its exact original order. -/
theorem liftFirstPath_sources (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    {first last : Corner owner} (original : Incidence.Path checked first last) :
    (liftFirstPath checked selected original).sources = original.sources.flatMap (cornerFiber checked selected) := by
  induction original with
  | nil corner => rfl
  | @cons first next last crossing tail retained =>
      change ((fiberPath checked selected first).append
        (.cons (liftCrossing checked selected crossing) (liftFirstPath checked selected tail))).sources = _
      rewrite [Incidence.Path.sources_append]
      change (fiberPath checked selected first).sources ++
        (edgeCorner checked selected first :: (liftFirstPath checked selected tail).sources) =
        cornerFiber checked selected first ++ tail.sources.flatMap (cornerFiber checked selected)
      rewrite [retained]
      exact (List.append_assoc _ _ _).symm.trans
        (congrArg (fun head => head ++ tail.sources.flatMap (cornerFiber checked selected))
          (fiberPath_sources checked selected first))

/-- Moving the original initial fiber to the final endpoint preserves the exact ordered refined path cells. -/
theorem fiber_liftPath_crossings (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    {first last : Corner owner} (original : Incidence.Path checked first last) :
    (fiberPath checked selected first).crossings ++ (liftPath checked selected original).crossings =
      (liftFirstPath checked selected original).crossings ++ (fiberPath checked selected last).crossings := by
  induction original with
  | nil corner => exact List.append_nil _
  | @cons first next last crossing tail retained =>
      change (fiberPath checked selected first).crossings ++
        ((liftCrossing checked selected crossing).cell, (liftCrossing checked selected crossing).reversed) ::
          ((fiberPath checked selected next).append (liftPath checked selected tail)).crossings =
        ((fiberPath checked selected first).append (.cons (liftCrossing checked selected crossing)
          (liftFirstPath checked selected tail))).crossings ++ (fiberPath checked selected last).crossings
      rewrite [Incidence.Path.crossings_append, Incidence.Path.crossings_append]
      exact (congrArg (fun rest => (fiberPath checked selected first).crossings ++
        ((liftCrossing checked selected crossing).cell, (liftCrossing checked selected crossing).reversed) :: rest)
          retained).trans
            (List.append_assoc (fiberPath checked selected first).crossings
              (((liftCrossing checked selected crossing).cell, (liftCrossing checked selected crossing).reversed) ::
                (liftFirstPath checked selected tail).crossings) (fiberPath checked selected last).crossings).symm

/-- The expanded old link begins at the same original first corner's actual first refined occurrence. -/
theorem oldLink_first (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order) :
    (oldLink checked selected vertex order link).first = firstCorner checked selected link.first := by
  let refined := oldLink checked selected vertex order link
  have targetHead := congrArg List.head? refined.corners_eq_first_cons_tail
  change (order.corners.flatMap (cornerFiber checked selected)).head? = some refined.first at targetHead
  have originalHead := cornerFiber_flatMap_head checked selected link.first order.corners.tail
  rewrite [← link.corners_eq_first_cons_tail] at originalHead
  exact Option.some.inj (targetHead.symm.trans originalHead)

/-- The expanded original closed star retains every target old or radial cell of the actual refined closed link. -/
theorem liftFirstPath_closed_crossings (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order)
    (closed : order.closed = true) :
    (liftFirstPath checked selected (link.closedPath closed)).crossings =
      ((oldLink checked selected vertex order link).closedPath closed).crossings := by
  let refined := oldLink checked selected vertex order link
  let path := (refined.closedPath closed).cast (oldLink_first checked selected vertex order link)
    (oldLink_first checked selected vertex order link)
  have source_eq : (liftFirstPath checked selected (link.closedPath closed)).sources = path.sources := by
    rewrite [liftFirstPath_sources, link.closedPath_sources closed, Incidence.Path.cast_sources,
      refined.closedPath_sources closed]
    rfl
  exact ((liftFirstPath checked selected (link.closedPath closed)).crossings_eq_of_targets path
    ((liftFirstPath checked selected (link.closedPath closed)).targets_eq_of_sources path source_eq)).trans
      (Incidence.Path.cast_crossings _ _ _)

/-- An original closed vertex remains closed in the actual enlarged manifold's retained order bank. -/
theorem orders_oldVertex_closed (checked : Incidence sourceGluing)
    (original : Data.Vector (LinkOrder owner) vertexCount) (selected : Fin owner.internalEdges.length)
    (vertex : Fin vertexCount) (closed : (original vertex).closed = true) :
    (orders checked original selected (oldVertex vertex)).closed = true := by
  rewrite [orders_oldVertex]
  exact closed

/-- The actual enlarged manifold's same old vertex reads the first fiber of its original first occurrence. -/
theorem manifold_oldLink_first {original : Data.Vector (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin owner.internalEdges.length) (vertex : Fin vertexCount) :
    ((manifold surface selected).links (oldVertex vertex)).first =
      firstCorner surface.incidence selected (surface.links vertex).first := by
  let target := (manifold surface selected).links (oldVertex vertex)
  have targetHead := congrArg List.head? target.corners_eq_first_cons_tail
  change ((orders surface.incidence original selected (oldVertex vertex)).corners).head? =
    some target.first at targetHead
  have readback := congrArg (fun order => order.corners.head?)
    (orders_oldVertex surface.incidence original selected vertex)
  have targetHead_eq := readback.symm.trans targetHead
  have sourceHead := cornerFiber_flatMap_head surface.incidence selected (surface.links vertex).first
    (original vertex).corners.tail
  rewrite [← (surface.links vertex).corners_eq_first_cons_tail] at sourceHead
  exact Option.some.inj (targetHead_eq.symm.trans sourceHead)

/-- The actual old-vertex path in the enlarged manifold reads the same retained expanded original closed star cells. -/
theorem liftFirstPath_manifold_closed_crossings {original : Data.Vector (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin owner.internalEdges.length) (vertex : Fin vertexCount)
    (closed : (original vertex).closed = true) :
    (liftFirstPath surface.incidence selected ((surface.links vertex).closedPath closed)).crossings =
      (((manifold surface selected).links (oldVertex vertex)).closedPath
        (orders_oldVertex_closed surface.incidence original selected vertex closed)).crossings := by
  let target := (manifold surface selected).links (oldVertex vertex)
  let path := (target.closedPath (orders_oldVertex_closed surface.incidence original selected vertex closed)).cast
    (manifold_oldLink_first surface selected vertex) (manifold_oldLink_first surface selected vertex)
  have source_eq :
      (liftFirstPath surface.incidence selected ((surface.links vertex).closedPath closed)).sources = path.sources := by
    rewrite [liftFirstPath_sources, (surface.links vertex).closedPath_sources closed,
      Incidence.Path.cast_sources, target.closedPath_sources]
    rewrite [orders_oldVertex]
    rfl
  exact ((liftFirstPath surface.incidence selected ((surface.links vertex).closedPath closed)).crossings_eq_of_targets
    path ((liftFirstPath surface.incidence selected ((surface.links vertex).closedPath closed)).targets_eq_of_sources
      path source_eq)).trans (Incidence.Path.cast_crossings _ _ _)

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
