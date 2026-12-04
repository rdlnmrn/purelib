module

public import Purelib.Topology.Surface.Triangulation.Insertion.Link
public import Purelib.Topology.Surface.Triangulation.Link.Path

/-!
# Retained corner paths through original-face insertion

Each original corner expands to its same ordered one- or two-corner fiber.
The original outgoing cell crosses to the next fiber's first occurrence;
the actual radial crossing then reaches that fiber's outgoing occurrence.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Traverse the actual retained radial step inside one original corner fiber, or its unchanged empty path. -/
@[expose] def fiberPath (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    Incidence.Path (incidence checked selected) (firstCorner selected original)
      (edgeCorner selected original) := by
  if replaced : original.face = selected then
    exact .cons (.ofSuccessor _ (successor_firstCorner_of_selected checked selected original replaced)) (.nil _)
  else
    exact (Incidence.Path.nil (edgeCorner selected original)).cast
      (firstCorner_eq_of_unchanged selected original replaced).symm rfl

/-- Each actual fiber path retains its original first occurrence and same ordered remaining corner. -/
theorem fiberPath_targets (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (fiberPath checked selected original).targets = (cornerFiber selected original).tail := by
  dsimp only [fiberPath]
  split
  · rename_i same
    dsimp only [cornerFiber]
    rewrite [ite_eq_left same]
    rfl
  · rename_i different
    rewrite [Incidence.Path.cast_targets]
    dsimp only [cornerFiber]
    rewrite [ite_eq_right different]
    rfl

/-- A selected original corner fiber crosses its actual forward radial cell; unchanged fibers retain no cell. -/
theorem fiberPath_crossings (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (fiberPath checked selected original).crossings =
      if original.face = selected then
        [(radialIndex owner selected (Corner.previousPosition original.position), false)] else [] := by
  dsimp only [fiberPath]
  split
  · rename_i same
    have first : firstCorner selected original =
        radialCorner owner selected (Corner.previousPosition original.position) false := by
      unfold firstCorner edgeCorner
      rewrite [dite_eq_left (show original.previous.face = selected from same)]
      rfl
    have slot_eq : (incidence checked selected).slot (firstCorner selected original) =
        .interior (radialIndex owner selected (Corner.previousPosition original.position)) false := by
      rewrite [first, incidence_slot, slotOfCorner_radialCorner]
      rfl
    let step := Incidence.Crossing.ofSuccessor (incidence checked selected)
      (successor_firstCorner_of_selected checked selected original same)
    have aligned := Slot.interior.inj (step.slot_eq.symm.trans slot_eq)
    change [(step.cell, step.reversed)] = _
    exact congrArg List.singleton (congrArg₂ Prod.mk aligned.1 aligned.2)
  · rewrite [Incidence.Path.cast_crossings]
    rfl

/-- Each original fiber is the actual source list of its radial path followed by its same outgoing corner. -/
theorem fiberPath_sources (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (fiberPath checked selected original).sources ++ [edgeCorner selected original] =
      cornerFiber selected original := by
  have joined := (fiberPath checked selected original).sources_targets
  rewrite [fiberPath_targets] at joined
  have head := cornerFiber_head selected original
  cases same : cornerFiber selected original with
  | nil => rewrite [same] at head; cases head
  | cons first rest =>
      rewrite [same] at head joined
      have aligned := Option.some.inj head
      cases aligned
      exact joined

/-- An original successor retains its exact injected original cell and both actual refined endpoint parents. -/
@[expose] def liftCrossing (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    {first last : Corner owner} (original : Incidence.Crossing checked first last) :
    Incidence.Crossing (incidence checked selected) (edgeCorner selected first)
      (firstCorner selected last) where
  cell := oldInternalIndex owner selected original.cell
  reversed := original.reversed
  source_eq := (incidence_oldInternal checked selected original.cell original.reversed).trans
    (congrArg (edgeCorner selected) original.source_eq)
  target_eq := (congrArg Corner.next
    (incidence_oldInternal checked selected original.cell (!original.reversed))).trans
      ((edgeCorner_next selected _).trans (congrArg (firstCorner selected) original.target_eq))

/-- Expand an actual original path by its retained old cells and each arriving corner's same radial fiber. -/
@[expose] def liftPath (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    {first last : Corner owner} → Incidence.Path checked first last →
      Incidence.Path (incidence checked selected) (edgeCorner selected first)
        (edgeCorner selected last)
  | _, _, .nil corner => .nil (edgeCorner selected corner)
  | _, _, .cons (next := next) crossing tail =>
      .cons (liftCrossing checked selected crossing)
        ((fiberPath checked selected next).append (liftPath checked selected tail))

/-- Every refined path reads the complete original target fibers in their same ordered occurrence sequence. -/
theorem liftPath_targets (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    {first last : Corner owner} (original : Incidence.Path checked first last) :
    (liftPath checked selected original).targets = original.targets.flatMap (cornerFiber selected) := by
  induction original with
  | nil corner => rfl
  | @cons first next last crossing tail retained =>
      change firstCorner selected next ::
        ((fiberPath checked selected next).append (liftPath checked selected tail)).targets = _
      rewrite [Incidence.Path.targets_append, fiberPath_targets, retained]
      change firstCorner selected next ::
        ((cornerFiber selected next).tail ++ tail.targets.flatMap (cornerFiber selected)) =
          cornerFiber selected next ++ tail.targets.flatMap (cornerFiber selected)
      have head := cornerFiber_head selected next
      cases same : cornerFiber selected next with
      | nil => rewrite [same] at head; cases head
      | cons first rest =>
          rewrite [same] at head
          have aligned := Option.some.inj head
          cases aligned
          rfl

/-- Expand an original path from each original fiber's first corner through its same retained radial and old cells. -/
@[expose] def liftFirstPath (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    {first last : Corner owner} → Incidence.Path checked first last →
      Incidence.Path (incidence checked selected) (firstCorner selected first)
        (firstCorner selected last)
  | _, _, .nil corner => .nil (firstCorner selected corner)
  | _, _, .cons crossing tail =>
      (fiberPath checked selected _).append (.cons (liftCrossing checked selected crossing)
        (liftFirstPath checked selected tail))

/-- The actual refined source word consists of every original source fiber in its exact original order. -/
theorem liftFirstPath_sources (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    {first last : Corner owner} (original : Incidence.Path checked first last) :
    (liftFirstPath checked selected original).sources = original.sources.flatMap (cornerFiber selected) := by
  induction original with
  | nil corner => rfl
  | @cons first next last crossing tail retained =>
      change ((fiberPath checked selected first).append
        (.cons (liftCrossing checked selected crossing) (liftFirstPath checked selected tail))).sources = _
      rewrite [Incidence.Path.sources_append]
      change (fiberPath checked selected first).sources ++
        (edgeCorner selected first :: (liftFirstPath checked selected tail).sources) =
        cornerFiber selected first ++ tail.sources.flatMap (cornerFiber selected)
      rewrite [retained]
      exact (List.append_assoc _ _ _).symm.trans
        (congrArg (fun head => head ++ tail.sources.flatMap (cornerFiber selected))
          (fiberPath_sources checked selected first))

/-- Moving the original initial fiber to the final endpoint preserves the exact ordered refined path cells. -/
theorem fiber_liftPath_crossings (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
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
theorem oldLink_first (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order) :
    (oldLink checked selected vertex order link).first = firstCorner selected link.first := by
  let refined := oldLink checked selected vertex order link
  have targetHead := congrArg List.head? refined.corners_eq_first_cons_tail
  change (order.corners.flatMap (cornerFiber selected)).head? = some refined.first at targetHead
  have originalHead := cornerFiber_flatMap_head selected link.first order.corners.tail
  rewrite [← link.corners_eq_first_cons_tail] at originalHead
  exact Option.some.inj (targetHead.symm.trans originalHead)

/-- The expanded original closed star retains every target old or radial cell of the actual refined closed link. -/
theorem liftFirstPath_closed_crossings (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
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
theorem orders_oldVertex_closed
    (original : Data.Vector (LinkOrder owner) vertexCount) (selected : Fin (faceCount + 1))
    (vertex : Fin vertexCount) (closed : (original vertex).closed = true) :
    (orders original selected (oldVertex vertex)).closed = true := by
  rewrite [orders_oldVertex]
  exact closed

/-- The actual enlarged manifold's same old vertex reads the first fiber of its original first occurrence. -/
theorem manifold_oldLink_first {original : Data.Vector (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin (faceCount + 1)) (vertex : Fin vertexCount) :
    ((manifold surface selected).links (oldVertex vertex)).first =
      firstCorner selected (surface.links vertex).first := by
  let target := (manifold surface selected).links (oldVertex vertex)
  have targetHead := congrArg List.head? target.corners_eq_first_cons_tail
  change ((orders original selected (oldVertex vertex)).corners).head? =
    some target.first at targetHead
  have readback := congrArg (fun order => order.corners.head?)
    (orders_oldVertex original selected vertex)
  have targetHead_eq := readback.symm.trans targetHead
  have sourceHead := cornerFiber_flatMap_head selected (surface.links vertex).first
    (original vertex).corners.tail
  rewrite [← (surface.links vertex).corners_eq_first_cons_tail] at sourceHead
  exact Option.some.inj (targetHead_eq.symm.trans sourceHead)

/-- The actual old-vertex path in the enlarged manifold reads the same retained expanded original closed star cells. -/
theorem liftFirstPath_manifold_closed_crossings {original : Data.Vector (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin (faceCount + 1)) (vertex : Fin vertexCount)
    (closed : (original vertex).closed = true) :
    (liftFirstPath surface.incidence selected ((surface.links vertex).closedPath closed)).crossings =
      (((manifold surface selected).links (oldVertex vertex)).closedPath
        (orders_oldVertex_closed original selected vertex closed)).crossings := by
  let target := (manifold surface selected).links (oldVertex vertex)
  let path := (target.closedPath (orders_oldVertex_closed original selected vertex closed)).cast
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

end Purelib.Topology.Surface.Triangulation.Insertion
