module

import Purelib.Topology.Surface.Triangulation.EdgeSplit.Link
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Link
import Purelib.Topology.Polygon.Stokes.Relabeling
import TestPurelib.Topology.Surface.Annulus

/-!
# Original annulus edge splitting

The requested original cell is at corner position one of original face one.
The boundary children and halves retain the requested original cyclic corner.
Every original internal-cell request also constructs its four-child interior
move with actual gluing and complete original/new vertex links.
-/

namespace TestPurelib.Topology.Surface.EdgeSplit

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.EdgeSplit
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex)

/-- The selected bounded boundary-cell index retains its original bank bound. -/
private def boundaryIndex : Fin Annulus.owner.boundary.length := ⟨1, by decide⟩

/-- The actual enlarged nominal owner splits the requested original boundary cell. -/
private def split := EdgeSplit.ofBoundary Annulus.surface.incidence boundaryIndex

/-- The actual original selected edge occurrence retains original face one. -/
example : (Annulus.surface.incidence.corner (.boundary boundaryIndex)).face = 1 := rfl

/-- The same original selected edge occurrence retains its second cyclic position. -/
example : (Annulus.surface.incidence.corner (.boundary boundaryIndex)).position = 1 := rfl

/-- The first actual child retains its first endpoint, appended vertex and original opposite vertex. -/
example : split.faces 0 = ⟨4, 6, 0⟩ := rfl

/-- The second actual child retains the same appended vertex, second endpoint and original opposite vertex. -/
example : split.faces 1 = ⟨6, 3, 0⟩ := rfl

/-- The two actual boundary halves appear before the unchanged original boundary occurrences. -/
example : split.boundary = [⟨4, 6⟩, ⟨6, 3⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨5, 4⟩, ⟨2, 0⟩, ⟨3, 5⟩] := rfl

/-- The actual boundary move replaces one original cell by two halves. -/
example : split.boundary.length = 7 := EdgeSplit.boundary_count Annulus.surface.incidence boundaryIndex

/-- The actual boundary move appends one radial cell to the six unchanged original internal cells. -/
example : split.internalEdges.length = 7 := EdgeSplit.internal_count Annulus.surface.incidence boundaryIndex

/-- Every unchanged original face retains its actual original bounded parent and ordered vertices. -/
example (index : Fin 6) (different : index ≠ 1) :
    split.faces (EdgeSplit.oldFace 1 index) = (Annulus.owner.faces index).map oldVertex :=
  EdgeSplit.oldFace_readback (Annulus.surface.incidence.corner (.boundary boundaryIndex)) index different

/-- Independent cell counting preserves Euler for every requested original boundary index. -/
example (index : Fin Annulus.owner.boundary.length) :
    (EdgeSplit.ofBoundary Annulus.surface.incidence index).eulerCharacteristic = Annulus.owner.eulerCharacteristic :=
  EdgeSplit.euler_preserved Annulus.surface.incidence index

/-- Both selected half-cell indices read the same actual retained half-edge bank. -/
example (half : Fin 2) : split.boundary[(EdgeSplit.halfIndex Annulus.surface.incidence boundaryIndex half).val]'
    (EdgeSplit.halfIndex Annulus.surface.incidence boundaryIndex half).isLt =
    (EdgeSplit.boundaryHalves (Annulus.surface.incidence.corner (.boundary boundaryIndex)))[half.val]'half.isLt :=
  EdgeSplit.half_readback Annulus.surface.incidence boundaryIndex half

/-- Every other original boundary occurrence reads its same original bank entry. -/
example (index : Fin Annulus.owner.boundary.length) (different : index ≠ boundaryIndex) :
    split.boundary[(EdgeSplit.oldBoundaryIndex Annulus.surface.incidence boundaryIndex index different).val]'
      (EdgeSplit.oldBoundaryIndex Annulus.surface.incidence boundaryIndex index different).isLt =
      (Annulus.owner.boundary[index.val]'index.isLt).map oldVertex :=
  EdgeSplit.oldBoundary_readback Annulus.surface.incidence boundaryIndex index different

/-- Every retained original internal occurrence reads its same exact original bank entry. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    split.internalEdges[(EdgeSplit.oldInternalIndex Annulus.surface.incidence boundaryIndex index).val]'
      (EdgeSplit.oldInternalIndex Annulus.surface.incidence boundaryIndex index).isLt =
      (Annulus.owner.internalEdges[index.val]'index.isLt).map oldVertex :=
  EdgeSplit.oldInternal_readback Annulus.surface.incidence boundaryIndex index

/-- The complete target slot route reads back its same original bounded cell and orientation. -/
example (original : Slot Annulus.owner) :
    EdgeSplit.originalSlot Annulus.surface.incidence boundaryIndex
      (EdgeSplit.oldSlot Annulus.surface.incidence boundaryIndex original) = some original :=
  EdgeSplit.originalSlot_oldSlot Annulus.surface.incidence boundaryIndex original

/-- The original slot injection retains all cell occurrences independently of equal endpoint projections. -/
example (first second : Slot Annulus.owner)
    (same : EdgeSplit.oldSlot Annulus.surface.incidence boundaryIndex first =
      EdgeSplit.oldSlot Annulus.surface.incidence boundaryIndex second) : first = second :=
  EdgeSplit.oldSlot_injective Annulus.surface.incidence boundaryIndex first second same

/-- The selected original outgoing occurrence maps to the first actual boundary-half corner. -/
example : EdgeSplit.edgeCorner Annulus.surface.incidence boundaryIndex
    (Annulus.surface.incidence.corner (.boundary boundaryIndex)) = ⟨EdgeSplit.childFace 0, 0⟩ :=
  EdgeSplit.edgeCorner_source Annulus.surface.incidence boundaryIndex

/-- Both actual enlarged occurrence tables are derived from the same original cached annulus incidence. -/
private def splitGluing := EdgeSplit.gluing Annulus.surface.incidence boundaryIndex

/-- The same actual enlarged tables have complete inverse, endpoint and distinct-face certificates. -/
private theorem splitIncidence : Incidence splitGluing := EdgeSplit.incidence Annulus.surface.incidence boundaryIndex

/-- The original executable checker admits those same retained enlarged occurrence tables. -/
example : prepare splitGluing = .incidence splitIncidence :=
  EdgeSplit.prepare_gluing Annulus.surface.incidence boundaryIndex

/-- Every original outgoing occurrence executes its same injected original cell route in the new cached tables. -/
example (original : Corner Annulus.owner) :
    splitIncidence.slot (EdgeSplit.edgeCorner Annulus.surface.incidence boundaryIndex original) =
      EdgeSplit.oldSlot Annulus.surface.incidence boundaryIndex (Annulus.surface.incidence.slot original) :=
  (EdgeSplit.incidence_slot Annulus.surface.incidence boundaryIndex _).trans
    (EdgeSplit.slotOfCorner_edgeCorner Annulus.surface.incidence boundaryIndex original)

/-- Every original cell slot executes its same actual original cached corner lookup in the new tables. -/
example (original : Slot Annulus.owner) :
    splitIncidence.corner (EdgeSplit.oldSlot Annulus.surface.incidence boundaryIndex original) =
      EdgeSplit.edgeCorner Annulus.surface.incidence boundaryIndex (Annulus.surface.incidence.corner original) :=
  (EdgeSplit.incidence_corner Annulus.surface.incidence boundaryIndex _).trans
    (EdgeSplit.cornerOfSlot_oldSlot Annulus.surface.incidence boundaryIndex original)

/-- Every actual vertex link is derived from the same original annulus and the two boundary-half occurrences. -/
private theorem splitSurface : Manifold splitGluing
    (EdgeSplit.orders Annulus.surface.incidence Annulus.orders boundaryIndex) :=
  EdgeSplit.manifold Annulus.surface boundaryIndex

/-- The original surface procedure admits the same retained enlarged gluing and order cache. -/
example : Manifold.prepare splitGluing (EdgeSplit.orders Annulus.surface.incidence Annulus.orders boundaryIndex) =
    .surface splitSurface := EdgeSplit.prepare_manifold Annulus.surface boundaryIndex

/-- Every old vertex keeps its same original boundary-path convention through the actual order refinement. -/
example (vertex : Fin 6) :
    (EdgeSplit.orders Annulus.surface.incidence Annulus.orders boundaryIndex (oldVertex vertex)).closed =
      (Annulus.orders vertex).closed :=
  congrArg LinkOrder.closed (EdgeSplit.orders_oldVertex Annulus.surface.incidence Annulus.orders boundaryIndex vertex)

/-- Every actual original internal cell retains two different original incident face parents. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Annulus.surface.incidence.corner (.interior index true)).face ≠
      (Annulus.surface.incidence.corner (.interior index false)).face :=
  Interior.original_faces_ne Annulus.surface.incidence index

/-- The interior view's first route reads the same original cached forward face occurrence. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Interior.faceOrder Annulus.surface.incidence index).forward 0 =
      (Annulus.surface.incidence.corner (.interior index false)).face :=
  Interior.faceOrder_first Annulus.surface.incidence index

/-- The interior view's second route reads the same original cached opposite face occurrence. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Interior.faceOrder Annulus.surface.incidence index).forward
        (Interior.secondIndex Annulus.surface.incidence index) =
      (Annulus.surface.incidence.corner (.interior index true)).face :=
  Interior.faceOrder_second Annulus.surface.incidence index

/-- Every actual interior child keeps its selected original cell orientation and bounded face occurrence. -/
example (index : Fin Annulus.owner.internalEdges.length) (child : Fin 4) :
    Interior.faces Annulus.surface.incidence index (Interior.childFace Annulus.surface.incidence index child) =
      Interior.children Annulus.surface.incidence index child :=
  Interior.faces_child Annulus.surface.incidence index child

/-- Every untouched original face is read back at its same original bounded parent index in the interior view. -/
example (index : Fin Annulus.owner.internalEdges.length) (face : Fin 6)
    (notFirst : face ≠ (Annulus.surface.incidence.corner (.interior index false)).face)
    (notSecond : face ≠ (Annulus.surface.incidence.corner (.interior index true)).face) :
    Interior.faces Annulus.surface.incidence index (Interior.oldFace Annulus.surface.incidence index face) =
      (Annulus.owner.faces face).map oldVertex :=
  Interior.oldFace_readback Annulus.surface.incidence index face notFirst notSecond

/-- Every original internal-cell request constructs its enlarged owner with the same actual boundary bank size. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Interior.ofEdge Annulus.surface.incidence index).boundary.length = Annulus.owner.boundary.length :=
  Interior.boundary_count Annulus.surface.incidence index

/-- Every actual interior owner has the independently counted three additional edge cells. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Interior.ofEdge Annulus.surface.incidence index).internalEdges.length = Annulus.owner.internalEdges.length + 3 :=
  Interior.internal_count Annulus.surface.incidence index

/-- Independent actual cell counting preserves Euler for every original internal-cell request. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Interior.ofEdge Annulus.surface.incidence index).eulerCharacteristic = Annulus.owner.eulerCharacteristic :=
  Interior.euler_preserved Annulus.surface.incidence index

/-- Every actual original boundary occurrence retains its exact target position and original ordered endpoints. -/
example (index : Fin Annulus.owner.internalEdges.length) (boundary : Fin Annulus.owner.boundary.length) :
    (Interior.ofEdge Annulus.surface.incidence index).boundary[
      (Interior.oldBoundaryIndex Annulus.surface.incidence index boundary).val]'
        (Interior.oldBoundaryIndex Annulus.surface.incidence index boundary).isLt =
      (Annulus.owner.boundary[boundary.val]'boundary.isLt).map oldVertex :=
  Interior.oldBoundary_readback Annulus.surface.incidence index boundary

/-- Every untouched original internal cell retains its same actual original bank entry. -/
example (selected index : Fin Annulus.owner.internalEdges.length) (different : index ≠ selected) :
    (Interior.ofEdge Annulus.surface.incidence selected).internalEdges[
      (Interior.oldInternalIndex Annulus.surface.incidence selected index different).val]'
        (Interior.oldInternalIndex Annulus.surface.incidence selected index different).isLt =
      (Annulus.owner.internalEdges[index.val]'index.isLt).map oldVertex :=
  Interior.oldInternal_readback Annulus.surface.incidence selected index different

/-- Both selected half positions read the same actual original cell endpoints and appended vertex. -/
example (index : Fin Annulus.owner.internalEdges.length) (half : Fin 2) :
    (Interior.ofEdge Annulus.surface.incidence index).internalEdges[
      (Interior.halfIndex Annulus.surface.incidence index half).val]'
        (Interior.halfIndex Annulus.surface.incidence index half).isLt =
      (boundaryHalves (Annulus.surface.incidence.corner (.interior index false)))[half.val]'half.isLt :=
  Interior.half_readback Annulus.surface.incidence index half

/-- Each actual radial position retains its own original face parent rather than an endpoint-based cell lookup. -/
example (index : Fin Annulus.owner.internalEdges.length) (parent : Bool) :
    (Interior.ofEdge Annulus.surface.incidence index).internalEdges[
      (Interior.radialIndex Annulus.surface.incidence index parent).val]'
        (Interior.radialIndex Annulus.surface.incidence index parent).isLt =
      radialEdge (Annulus.surface.incidence.corner (.interior index parent)) :=
  Interior.radial_readback Annulus.surface.incidence index parent

/-- Every actual child retains its own original cell orientation and two-child half position. -/
example (index : Fin Annulus.owner.internalEdges.length) (parent : Bool) (half : Fin 2) :
    (Interior.ofEdge Annulus.surface.incidence index).faces
        (Interior.childFace Annulus.surface.incidence index (Interior.childPosition parent half)) =
      children (Annulus.surface.incidence.corner (.interior index parent)) half :=
  Interior.faces_parent Annulus.surface.incidence index parent half

/-- Every original outgoing slot is recovered with its same cell and orientation through the actual target slot map. -/
example (index : Fin Annulus.owner.internalEdges.length) (slot : Slot Annulus.owner) :
    Interior.originalSlot Annulus.surface.incidence index (Interior.oldSlot Annulus.surface.incidence index slot) =
      some slot := Interior.originalSlot_oldSlot Annulus.surface.incidence index slot

/-- Original outgoing slot injection retains distinct cell occurrences even when projected endpoints coincide. -/
example (index : Fin Annulus.owner.internalEdges.length) (first second : Slot Annulus.owner)
    (same : Interior.oldSlot Annulus.surface.incidence index first =
      Interior.oldSlot Annulus.surface.incidence index second) : first = second :=
  Interior.oldSlot_injective Annulus.surface.incidence index first second same

/-- Every actual original selected corner keeps its original parent orientation and first child occurrence. -/
example (index : Fin Annulus.owner.internalEdges.length) (parent : Bool) :
    Interior.edgeCorner Annulus.surface.incidence index (Annulus.surface.incidence.corner (.interior index parent)) =
      ⟨Interior.childFace Annulus.surface.incidence index (Interior.childPosition parent 0), 0⟩ :=
  Interior.edgeCorner_source Annulus.surface.incidence index parent

/-- The original incidence checker admits every actual interior split derived from the original annulus caches. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    prepare (Interior.gluing Annulus.surface.incidence index) =
      .incidence (Interior.incidence Annulus.surface.incidence index) :=
  Interior.prepare_gluing Annulus.surface.incidence index

/-- Every original outgoing occurrence executes its same injected cached slot in the actual new tables. -/
example (index : Fin Annulus.owner.internalEdges.length) (original : Corner Annulus.owner) :
    (Interior.incidence Annulus.surface.incidence index).slot
        (Interior.edgeCorner Annulus.surface.incidence index original) =
      Interior.oldSlot Annulus.surface.incidence index (Annulus.surface.incidence.slot original) :=
  (Interior.incidence_slot Annulus.surface.incidence index _).trans
    (Interior.slotOfCorner_edgeCorner Annulus.surface.incidence index original)

/-- Every original cell-slot lookup consumes its same original cached corner through the actual target route. -/
example (index : Fin Annulus.owner.internalEdges.length) (original : Slot Annulus.owner) :
    (Interior.incidence Annulus.surface.incidence index).corner
        (Interior.oldSlot Annulus.surface.incidence index original) =
      Interior.edgeCorner Annulus.surface.incidence index (Annulus.surface.incidence.corner original) :=
  (Interior.incidence_corner Annulus.surface.incidence index _).trans
    (Interior.cornerOfSlot_oldSlot Annulus.surface.incidence index original)

/-- Every original internal-cell request constructs a complete actual enlarged annulus manifold. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    Manifold (Interior.gluing Annulus.surface.incidence index)
      (Interior.orders Annulus.surface.incidence Annulus.orders index) :=
  Interior.manifold Annulus.surface index

/-- The original surface checker admits every actual enlarged interior gluing and retained order bank. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    Manifold.prepare (Interior.gluing Annulus.surface.incidence index)
        (Interior.orders Annulus.surface.incidence Annulus.orders index) =
      .surface (Interior.manifold Annulus.surface index) :=
  Interior.prepare_manifold Annulus.surface index

/-- Every original vertex retains its same boundary-path convention through the actual interior refinement. -/
example (index : Fin Annulus.owner.internalEdges.length) (vertex : Fin 6) :
    (Interior.orders Annulus.surface.incidence Annulus.orders index (oldVertex vertex)).closed =
      (Annulus.orders vertex).closed :=
  congrArg LinkOrder.closed (Interior.orders_oldVertex Annulus.surface.incidence Annulus.orders index vertex)

/-- The appended interior point executes its actual closed four-corner cycle. -/
example (index : Fin Annulus.owner.internalEdges.length) :
    (Interior.orders Annulus.surface.incidence Annulus.orders index (Insertion.newVertex 6)).closed = true :=
  congrArg LinkOrder.closed (Interior.orders_newVertex Annulus.surface.incidence Annulus.orders index)

/-- Both original opposite-corner fibers retain their exact same original parent readback. -/
example (index : Fin Annulus.owner.internalEdges.length) (parent : Bool) :
    Interior.originalCorner Annulus.surface.incidence index
        (Interior.radialCorner Annulus.surface.incidence index parent true) =
      some (Annulus.surface.incidence.corner (.interior index parent)).previous :=
  Interior.originalCorner_radialCorner Annulus.surface.incidence index parent

/-- Every actual new half-cell cache recovers its same explicitly indexed child occurrence and orientation. -/
example (selected : Fin Annulus.owner.internalEdges.length) (half : Fin 2) (reversed : Bool) :
    (Interior.incidence Annulus.surface.incidence selected).corner
        (.interior (Interior.halfIndex Annulus.surface.incidence selected half) reversed) =
      Interior.halfCorner Annulus.surface.incidence selected half reversed :=
  Interior.incidence_half Annulus.surface.incidence selected half reversed

end TestPurelib.Topology.Surface.EdgeSplit
