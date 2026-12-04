module

import Purelib.Topology.Surface.Triangulation.Insertion
import Purelib.Topology.Surface.Triangulation.Insertion.Incidence
import Purelib.Topology.Surface.Triangulation.Insertion.Gluing
import Purelib.Topology.Surface.Triangulation.Insertion.Link
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Surface.Triangulation.Euler
import TestPurelib.Topology.Surface.Annulus

/-!
# Original annulus face-insertion regressions

The new nominal triangulation retains the original annulus's edge-cell bank
and derives its enlarged incidence from the original proof. Its first face is
actually replaced, and the independent cell count preserves Euler zero.
-/

namespace TestPurelib.Topology.Surface.Insertion

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The actual new nominal owner is constructed from the retained original annulus. -/
private def inserted := Insertion.ofFace Annulus.owner 0

/-- The old boundary bank retains all six original cells. -/
example : inserted.boundary.length = 6 := Insertion.boundary_count Annulus.owner 0

/-- The actual new radial-cell bank appends three cells to the six original internal cells. -/
example : inserted.internalEdges.length = 9 := Insertion.internal_count Annulus.owner 0

/-- The first new child retains the first original oriented edge and the new appended vertex. -/
example : inserted.faces 0 = ⟨0, 1, 6⟩ := rfl

/-- The second new child retains the second original oriented edge and the same appended vertex. -/
example : inserted.faces 1 = ⟨1, 4, 6⟩ := rfl

/-- The third new child retains the third original oriented edge and the same appended vertex. -/
example : inserted.faces 2 = ⟨4, 0, 6⟩ := rfl

/-- Every untouched face keeps its original vertex occurrences along the exact old-vertex injection. -/
example (index : Fin 5) : inserted.faces index.succ.succ.succ =
    (Annulus.owner.faces index.succ).map Insertion.oldVertex := Insertion.faces_retained Annulus.owner 0 index

/-- The independently derived Euler count remains that of the original annulus. -/
example : inserted.eulerCharacteristic = Annulus.owner.eulerCharacteristic := Insertion.euler_preserved Annulus.owner 0

/-- The actual inserted annulus has Euler characteristic zero. -/
example : inserted.eulerCharacteristic = 0 := Insertion.euler_preserved Annulus.owner 0

/-- Every original oriented cell slot reads the exact injected original edge. -/
example (slot : Slot Annulus.owner) :
    (Insertion.oldSlot 0 slot).edge = slot.edge.map Insertion.oldVertex := Insertion.oldSlot_edge 0 slot

/-- The original slot injection retains occurrence identity independently of projected endpoints. -/
example (first second : Slot Annulus.owner) (same : Insertion.oldSlot 0 first = Insertion.oldSlot 0 second) :
    first = second := Insertion.oldSlot_injective 0 first second same

/-- Every untouched original corner retains its original vertex through the same explicit injection. -/
example (corner : Corner Annulus.owner) (different : corner.face ≠ 0) :
    (Insertion.oldCorner 0 corner different).vertex = Insertion.oldVertex corner.vertex :=
  Insertion.oldCorner_vertex 0 corner different

/-- Inserting at another original face retains that same requested original parent and index. -/
private def another := Insertion.ofFace Annulus.owner 2

/-- The selected original face two supplies the first actual child edge. -/
example : another.faces 0 = ⟨1, 2, 6⟩ := rfl

/-- The selected original face two supplies the second actual child edge. -/
example : another.faces 1 = ⟨2, 5, 6⟩ := rfl

/-- The selected original face two supplies the third actual child edge. -/
example : another.faces 2 = ⟨5, 1, 6⟩ := rfl

/-- Every unchanged original face reads its own original coordinates through the certified index view. -/
example (index : Fin 6) (different : index ≠ 2) :
    another.faces (Insertion.oldFace 2 index) = (Annulus.owner.faces index).map Insertion.oldVertex :=
  Insertion.oldFace_readback Annulus.owner 2 index different

/-- Actual nominal face insertion preserves Euler at every requested original index. -/
example (selected : Fin 6) : (Insertion.ofFace Annulus.owner selected).eulerCharacteristic =
    Annulus.owner.eulerCharacteristic := Insertion.euler_preserved Annulus.owner selected

/-- The retained enlarged gluing uses the unchanged original incidence and the requested original face. -/
private def anotherGluing := Insertion.gluing Annulus.surface.incidence 2

/-- The actual enlarged tables have their derived complete incidence certificate. -/
private theorem anotherIncidence : Incidence anotherGluing := Insertion.incidence Annulus.surface.incidence 2

/-- The original executable checker admits those same retained enlarged tables. -/
example : prepare anotherGluing = .incidence anotherIncidence :=
  Insertion.prepare_gluing Annulus.surface.incidence 2

/-- Every original outgoing edge retains its actual original cell through the enlarged cached tables. -/
example (corner : Corner Annulus.owner) :
    anotherIncidence.slot (Insertion.edgeCorner 2 corner) =
      Insertion.oldSlot 2 (Annulus.surface.incidence.slot corner) := by
  change (Insertion.incidence Annulus.surface.incidence 2).slot (Insertion.edgeCorner 2 corner) = _
  rewrite [Insertion.incidence_slot, Insertion.slotOfCorner_edgeCorner]
  rfl

/-- Each new oriented radial cell retains its actual appended bank position in the enlarged cached tables. -/
example (position : Fin 3) (reversed : Bool) :
    anotherIncidence.slot (Insertion.radialCorner Annulus.owner 2 position reversed) =
      Insertion.radialSlot Annulus.owner 2 position reversed := by
  change (Insertion.incidence Annulus.surface.incidence 2).slot
    (Insertion.radialCorner Annulus.owner 2 position reversed) = _
  rewrite [Insertion.incidence_slot, Insertion.slotOfCorner_radialCorner]
  rfl

/-- The actual enlarged vertex cache refines the unchanged original annulus order cache. -/
private def anotherOrders := Insertion.orders Annulus.orders 2

/-- The constructed enlarged annulus has all actual exhaustive vertex links. -/
private theorem anotherSurface : Manifold anotherGluing anotherOrders := Insertion.manifold Annulus.surface 2

/-- The same all-input construction admits insertion at every original annulus face index. -/
example (selected : Fin 6) :
    Manifold (Insertion.gluing Annulus.surface.incidence selected) (Insertion.orders Annulus.orders selected) :=
  Insertion.manifold Annulus.surface selected

/-- Every old vertex retains its original boundary or closed status in the actual enlarged order cache. -/
example (vertex : Fin 6) : (anotherOrders (Insertion.oldVertex vertex)).closed = (Annulus.orders vertex).closed := by
  change (Insertion.orders Annulus.orders 2 (Insertion.oldVertex vertex)).closed = _
  rewrite [Insertion.orders_oldVertex]
  rfl

/-- The appended vertex's actual exhaustive cycle follows child positions zero, two, then one. -/
example : (anotherOrders (Insertion.newVertex 6)).corners =
    [Insertion.newCorner Annulus.owner 2 0, Insertion.newCorner Annulus.owner 2 2,
      Insertion.newCorner Annulus.owner 2 1] := by
  change (Insertion.orders Annulus.orders 2 (Insertion.newVertex 6)).corners = _
  rewrite [Insertion.orders_newVertex]
  rfl

/-- The new vertex's complete retained link closes by its actual enlarged gluing successor. -/
example : anotherSurface.incidence.successor (Insertion.newCorner Annulus.owner 2 1) =
    some (Insertion.newCorner Annulus.owner 2 0) :=
  Insertion.successor_newCorner Annulus.surface.incidence 2 1

/-- The original executable surface procedure admits the same enlarged gluing and vertex-cache construction. -/
example : Manifold.prepare anotherGluing anotherOrders = .surface anotherSurface :=
  Insertion.prepare_manifold Annulus.surface 2

end TestPurelib.Topology.Surface.Insertion
