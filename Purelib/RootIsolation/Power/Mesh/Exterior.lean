module

import Purelib.Data.List.Search

public import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Fin.Bijection.Sum
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Subdivision
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Membership
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Geometry

/-! Ordered ordinary-cell exteriors lift through their same retained move
entries. All original sheet paths share one selected occurrence spine and
read its cached forward or inverse bijections. Their exact endpoint law
uses the actual exterior return theorem, without a supplied closing witness. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh
open Purelib.Topology.Chain.PathBoundary
open Purelib.Algebra.FiniteSum.Fin

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

namespace Entry

variable {vertices : Vertices budget}

/-- Lift one original retained move in its selected orientation using its same cached owner maps. -/
@[expose] public def indexedEdge (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value) :
    OrientedEdge vertices.count :=
  if reversed then
    ⟨vertices.index entry.last entry.lastMember sheet,
      vertices.index entry.first entry.firstMember (entry.matching.backward sheet)⟩
  else
    ⟨vertices.index entry.first entry.firstMember sheet,
      vertices.index entry.last entry.lastMember (entry.matching.forward sheet)⟩

/-- The positive cached indexed edge is the original retained move's indexed lift. -/
public theorem indexedEdge_forward (entry : Entry vertices) (sheet : Fin degree.value) :
    entry.indexedEdge false sheet = vertices.indexedMove
      (firstInside := (vertices.cachedAt entry.first entry.firstMember).1)
      (lastInside := (vertices.cachedAt entry.last entry.lastMember).1)
      (firstMember := entry.firstMember) (lastMember := entry.lastMember) entry.move sheet := by
  unfold indexedEdge Vertices.indexedMove
  rewrite [entry.matching_forward sheet]
  rfl

/-- The reverse cached edge is literally the original positive indexed edge reversed at its retained preimage. -/
public theorem indexedEdge_reverse (entry : Entry vertices) (sheet : Fin degree.value) :
    entry.indexedEdge true sheet = (entry.indexedEdge false (entry.matching.backward sheet)).reverse := by
  unfold indexedEdge OrientedEdge.reverse
  rewrite [entry.matching.forward_backward]
  rfl

/-- Erasing the sheet indices recovers the same original signed endpoint pair. -/
public theorem indexedEdge_coordinates (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value) :
    (vertices.coordinate (entry.indexedEdge reversed sheet).start,
      vertices.coordinate (entry.indexedEdge reversed sheet).finish) = signedKey entry reversed := by
  cases reversed with
  | false =>
      change (vertices.coordinate (vertices.index entry.first entry.firstMember sheet),
        vertices.coordinate (vertices.index entry.last entry.lastMember (entry.matching.forward sheet))) = _
      rewrite [vertices.coordinate_index, vertices.coordinate_index]
      rfl
  | true =>
      change (vertices.coordinate (vertices.index entry.last entry.lastMember sheet),
        vertices.coordinate (vertices.index entry.first entry.firstMember (entry.matching.backward sheet))) = _
      rewrite [vertices.coordinate_index, vertices.coordinate_index]
      rfl

/-- The actual indexed endpoints are the original signed coordinate fibres at the retained source and target labels. -/
public theorem indexedEdge_endpoints (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value) :
    (entry.indexedEdge reversed sheet).start = vertices.index (signedKey entry reversed).1
        (entry.signedFirstMember reversed) sheet ∧
      (entry.indexedEdge reversed sheet).finish = vertices.index (signedKey entry reversed).2
        (entry.signedLastMember reversed) ((signedMatching entry reversed).forward sheet) := by
  cases reversed <;> exact ⟨rfl, rfl⟩

/-- Distinct original geometric endpoints give distinct vertices of every actual indexed sheet edge. -/
public theorem indexedEdge_distinct (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value)
    (distinct : (signedKey entry reversed).1 ≠ (signedKey entry reversed).2) :
    (entry.indexedEdge reversed sheet).start ≠ (entry.indexedEdge reversed sheet).finish := by
  intro same
  have coordinates := entry.indexedEdge_coordinates reversed sheet
  exact distinct ((congrArg Prod.fst coordinates).symm.trans
    ((congrArg vertices.coordinate same).trans (congrArg Prod.snd coordinates)))

/-- Every oriented indexed edge starts at its supplied original sheet and finishes at its retained transported label. -/
public theorem indexedEdge_sheets (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value) :
    vertices.sheet (entry.indexedEdge reversed sheet).start = sheet ∧
      vertices.sheet (entry.indexedEdge reversed sheet).finish = (signedMatching entry reversed).forward sheet := by
  cases reversed with
  | false => exact ⟨vertices.sheet_index _ _ _, vertices.sheet_index _ _ _⟩
  | true => exact ⟨vertices.sheet_index _ _ _, vertices.sheet_index _ _ _⟩

/-- Both indexed endpoints retain their same original prepared root programs in the selected traversal orientation. -/
public theorem indexedEdge_values (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value) :
    (vertices.value (entry.indexedEdge reversed sheet).start,
      vertices.value (entry.indexedEdge reversed sheet).finish) =
      (vertices.valueAt (signedKey entry reversed).1 (entry.signedFirstMember reversed) sheet,
        vertices.valueAt (signedKey entry reversed).2 (entry.signedLastMember reversed)
          ((signedMatching entry reversed).forward sheet)) := by
  cases reversed with
  | false => exact Prod.ext (vertices.value_index _ _ _) (vertices.value_index _ _ _)
  | true => exact Prod.ext (vertices.value_index _ _ _) (vertices.value_index _ _ _)

/-- Summing all original sheets of an oriented cached edge gives its same signed complete primitive reading. -/
public theorem indexedEdge_sum (entry : Entry vertices) (primitive : Fin vertices.count → PrimitivePoint)
    (reversed : Bool) :
    sumFin (fun sheet : Fin degree.value =>
      let edge := entry.indexedEdge reversed sheet
      edgeArea (primitive edge.start) (primitive edge.finish)) =
      if reversed then -entry.area primitive else entry.area primitive := by
  have forward : sumFin (fun sheet : Fin degree.value =>
      let edge := entry.indexedEdge false sheet
      edgeArea (primitive edge.start) (primitive edge.finish)) = entry.area primitive := by
    apply sumFin_congr
    intro sheet
    rewrite [entry.indexedEdge_forward sheet]
    rfl
  cases reversed with
  | false => exact forward
  | true =>
      have reindexed : sumFin (fun sheet : Fin degree.value =>
          let edge := entry.indexedEdge false (entry.matching.backward sheet)
          edgeArea (primitive edge.start) (primitive edge.finish)) =
          sumFin (fun sheet : Fin degree.value =>
            let edge := entry.indexedEdge false sheet
            edgeArea (primitive edge.start) (primitive edge.finish)) :=
        entry.matching.reverse.sum_forward (fun sheet =>
          let edge := entry.indexedEdge false sheet
          edgeArea (primitive edge.start) (primitive edge.finish))
      calc
        _ = sumFin (fun sheet : Fin degree.value =>
            -(let edge := entry.indexedEdge false (entry.matching.backward sheet)
              edgeArea (primitive edge.start) (primitive edge.finish))) := by
          apply sumFin_congr
          intro sheet
          rewrite [entry.indexedEdge_reverse sheet]
          exact edgeArea_reverse _ _
        _ = -sumFin (fun sheet : Fin degree.value =>
            let edge := entry.indexedEdge false (entry.matching.backward sheet)
            edgeArea (primitive edge.start) (primitive edge.finish)) := sumFin_neg _
        _ = -entry.area primitive := congrArg (fun value => -value) (reindexed.trans forward)

end Entry

/-- Lift an ordered original signed move spine, passing each cached target label into the same retained tail. -/
public def liftEntries : List (Entry mesh.vertices × Bool) → Fin degree.value → List (OrientedEdge mesh.vertices.count)
  | [], _ => []
  | head :: tail, sheet =>
      head.1.indexedEdge head.2 sheet :: liftEntries tail ((signedMatching head.1 head.2).forward sheet)

/-- Lifting one original signed head retains that indexed edge and its same transported tail.

The pointwise recurrence reads the original cached target label without
exposing the executable lifting function or identifying whole functions.
-/
public theorem liftEntries_cons (head : Entry mesh.vertices × Bool)
    (tail : List (Entry mesh.vertices × Bool)) (sheet : Fin degree.value) :
    liftEntries (head :: tail) sheet = head.1.indexedEdge head.2 sheet ::
      liftEntries tail ((signedMatching head.1 head.2).forward sheet) := by
  rfl

/-- Every original move occurrence contributes exactly one ordered indexed edge. -/
public theorem liftEntries_length (entries : List (Entry mesh.vertices × Bool)) (sheet : Fin degree.value) :
    (liftEntries entries sheet).length = entries.length := by
  induction entries generalizing sheet with
  | nil => rfl
  | cons head tail ih => exact congrArg Nat.succ (ih ((signedMatching head.1 head.2).forward sheet))

/-- Erasing the lifted vertex indices preserves the complete original signed coordinate word in its traversal order. -/
public theorem liftEntries_coordinates (entries : List (Entry mesh.vertices × Bool)) (sheet : Fin degree.value) :
    (liftEntries entries sheet).map (fun edge => (mesh.vertices.coordinate edge.start,
      mesh.vertices.coordinate edge.finish)) = entries.map (fun selected => signedKey selected.1 selected.2) := by
  induction entries generalizing sheet with
  | nil => rfl
  | cons head tail ih =>
      change (mesh.vertices.coordinate (head.1.indexedEdge head.2 sheet).start,
          mesh.vertices.coordinate (head.1.indexedEdge head.2 sheet).finish) ::
          (liftEntries tail ((signedMatching head.1 head.2).forward sheet)).map _ = _
      rewrite [head.1.indexedEdge_coordinates, ih]
      rfl

/-- Every original signed entry lifts at every supplied source sheet in the same complete starting-sheet paths.

The head uses that supplied sheet directly. For a retained tail occurrence,
the preceding cached bijection's backward map constructs its original
starting label; no entry selection or new transport is needed.
-/
public theorem liftEntries_contains (entries : List (Entry mesh.vertices × Bool))
    (selected : Entry mesh.vertices × Bool) (member : selected ∈ entries) (sheet : Fin degree.value) :
    ∃ start, selected.1.indexedEdge selected.2 sheet ∈ liftEntries entries start := by
  induction entries with
  | nil => cases member
  | cons head tail ih =>
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact ⟨sheet, List.mem_cons_self⟩
      · obtain ⟨start, retained⟩ := ih member
        refine ⟨(signedMatching head.1 head.2).backward start, List.mem_cons_of_mem _ ?_⟩
        rewrite [(signedMatching head.1 head.2).forward_backward]
        exact retained

/-- Every actual lifted edge retains an original signed entry and its exact source-sheet label.

Structural recursion follows the same cached transport word and its
retained forward labels. The witness belongs to the original entry spine
and reproduces the full indexed edge, including both endpoints.
-/
public theorem liftEntries_origin (entries : List (Entry mesh.vertices × Bool)) (sheet : Fin degree.value)
    (edge : OrientedEdge mesh.vertices.count) (member : edge ∈ liftEntries entries sheet) :
    ∃ selected ∈ entries, ∃ source, selected.1.indexedEdge selected.2 source = edge := by
  induction entries generalizing sheet with
  | nil => cases member
  | cons head tail ih =>
      rcases Membership.mem_cons.mp member with same | member
      · exact ⟨head, List.mem_cons_self, sheet, same.symm⟩
      · obtain ⟨selected, selectedMember, source, same⟩ := ih _ member
        exact ⟨selected, List.mem_cons_of_mem _ selectedMember, source, same⟩

/-- Distinct starting sheets have disjoint lifted edge occurrences when the signed coordinate spine is distinct.

An equal coordinate occurrence must lie at the same original entry. Its
source-sheet readback distinguishes the lifted heads, and the retained
bijection preserves distinctness for the same original tail.
-/
public theorem liftEntries_disjoint (entries : List (Entry mesh.vertices × Bool))
    (unique : (entries.map (fun selected => signedKey selected.1 selected.2)).Nodup)
    (first last : Fin degree.value) (different : first ≠ last) (edge : OrientedEdge mesh.vertices.count)
    (firstMember : edge ∈ liftEntries entries first) (lastMember : edge ∈ liftEntries entries last) : False := by
  induction entries generalizing first last with
  | nil => cases firstMember
  | cons head tail ih =>
      rcases List.pairwise_cons.mp unique with ⟨fresh, tailUnique⟩
      let coordinates := fun lifted : OrientedEdge mesh.vertices.count =>
        (mesh.vertices.coordinate lifted.start, mesh.vertices.coordinate lifted.finish)
      have noHead (tailSheet headSheet : Fin degree.value) (member : edge ∈ liftEntries tail tailSheet)
          (equal : edge = head.1.indexedEdge head.2 headSheet) : False := by
        have mapped : coordinates edge ∈ (liftEntries tail tailSheet).map coordinates := Map.mem_map_of_mem member
        have retained : coordinates edge ∈ tail.map (fun selected => signedKey selected.1 selected.2) :=
          liftEntries_coordinates tail tailSheet ▸ mapped
        have sameKey : coordinates edge = signedKey head.1 head.2 :=
          (congrArg coordinates equal).trans (head.1.indexedEdge_coordinates head.2 headSheet)
        exact fresh (signedKey head.1 head.2) (sameKey ▸ retained) rfl
      rcases Membership.mem_cons.mp firstMember with firstHead | firstTail
      · rcases Membership.mem_cons.mp lastMember with lastHead | lastTail
        · have same := congrArg (fun lifted : OrientedEdge mesh.vertices.count => mesh.vertices.sheet lifted.start)
            (firstHead.symm.trans lastHead)
          exact different ((head.1.indexedEdge_sheets head.2 first).1.symm.trans
            (same.trans (head.1.indexedEdge_sheets head.2 last).1))
        · exact noHead _ _ lastTail firstHead
      · rcases Membership.mem_cons.mp lastMember with lastHead | lastTail
        · exact noHead _ _ firstTail lastHead
        · exact ih tailUnique _ _ (fun same => different
            ((signedMatching head.1 head.2).forward_injective same)) firstTail lastTail

/-- Complete sheet sums of an ordered lifted path are the same original signed entry readings.

Each retained target bijection reindexes the complete original-sheet tail.
The proof retains every occurrence and its orientation, so it applies to
arbitrary sheet-dependent primitive values on the original vertex bank.
-/
theorem liftEntries_area_sum (entries : List (Entry mesh.vertices × Bool))
    (primitive : Fin mesh.vertices.count → PrimitivePoint) :
    sumFin (fun sheet : Fin degree.value => edgeListArea primitive (liftEntries entries sheet)) =
      Grid.CellBoundary.sumValues (fun selected =>
        if selected.2 then -selected.1.area primitive else selected.1.area primitive) entries := by
  induction entries with
  | nil => exact sumFin_zero
  | cons head tail ih =>
      change sumFin (fun sheet : Fin degree.value =>
        edgeArea (primitive (head.1.indexedEdge head.2 sheet).start)
          (primitive (head.1.indexedEdge head.2 sheet).finish) +
          edgeListArea primitive (liftEntries tail ((signedMatching head.1 head.2).forward sheet))) = _
      rewrite [sumFin_add]
      have reindexed := (signedMatching head.1 head.2).sum_forward
        (fun sheet => edgeListArea primitive (liftEntries tail sheet))
      rewrite [reindexed, ih, head.1.indexedEdge_sum primitive head.2]
      rfl

/-- A coordinate path lifts to exact original indexed endpoints with the complete retained owner transport. -/
public theorem liftEntries_endpoints (entries : List (Entry mesh.vertices × Bool))
    (first last : Gaussian.Basic.Canonical) (firstMember : first ∈ mesh.vertices.coordinates)
    (lastMember : last ∈ mesh.vertices.coordinates)
    (path : PathEndpoints Prod.fst Prod.snd (entries.map (fun selected => signedKey selected.1 selected.2)) first last)
    (sheet : Fin degree.value) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (liftEntries entries sheet)
      (mesh.vertices.index first firstMember sheet)
      (mesh.vertices.index last lastMember
        ((Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2) entries).forward sheet)) := by
  induction entries generalizing first sheet with
  | nil =>
      cases path
      exact .nil _
  | cons head tail ih =>
      cases path with
      | cons tailPath =>
          rcases head with ⟨entry, reversed⟩
          cases reversed with
          | false => exact .cons (ih entry.last entry.lastMember tailPath (entry.matching.forward sheet))
          | true => exact .cons (ih entry.first entry.firstMember tailPath (entry.matching.backward sheet))

/-- A nonempty original signed coordinate path starts at a coordinate retained by its same vertex bank. -/
theorem path_start_member (entries : List (Entry mesh.vertices × Bool))
    {first last : Gaussian.Basic.Canonical}
    (path : PathEndpoints Prod.fst Prod.snd (entries.map (fun selected => signedKey selected.1 selected.2)) first last)
    (nonempty : entries ≠ []) : first ∈ mesh.vertices.coordinates := by
  cases entries with
  | nil => exact (nonempty rfl).elim
  | cons head tail =>
      cases path
      rcases head with ⟨entry, reversed⟩
      cases reversed with
      | false => exact entry.firstMember
      | true => exact entry.lastMember

set_option genInjectivity false in
/-- Entry-selection, transport, anchor and lifted-path laws for `Exterior`. -/
public structure ExteriorLaws (bank : EdgeBank mesh)
    (entries : List (Entry mesh.vertices × Bool))
    (matching : Fin.Bijection degree.value degree.value)
    (paths : Data.Vector (List (OrientedEdge mesh.vertices.count)) degree.value)
    (edges : List (OrientedEdge mesh.vertices.count)) : Prop where
  /-- The occurrence spine is the same bank's exact computed exterior selection. -/
  entries_eq : entries = bank.exteriorEntries
  /-- The cached transport is the complete fold of the same actual signed move entries. -/
  matching_eq : matching = Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2) entries
  /-- The original exterior anchor is retained by the same lifted vertex bank. -/
  anchorMember : Box.Gaussian.Corners.lowerLeft cell.box ∈ mesh.vertices.coordinates
  /-- Every stored path follows exactly the same retained occurrence spine and its actual cached label transports. -/
  paths_eq : ∀ sheet, paths sheet = liftEntries entries sheet
  /-- The stored edge list is exactly the same retained indexed path family's flattening. -/
  edges_eq : edges = (List.ofFn (fun sheet => paths sheet)).flatten

set_option genInjectivity false in
/-- The complete ordered lifted exterior of one original ordinary-cell move bank.

All sheet paths share the same materialized signed original entries and
owner bijection. Their structural vector retains one ordered indexed path
per original sheet; the anchor remains a coordinate of the original vertex
bank. Closure is proved from those data rather than stored as a caller input.
-/
public structure Exterior (bank : EdgeBank mesh) : Type 1 where
  /-- The original selected exterior move occurrences and their orientations. -/
  entries : List (Entry mesh.vertices × Bool)
  /-- The complete materialized owner transport along that same occurrence spine. -/
  matching : Fin.Bijection degree.value degree.value
  /-- The materialized ordered indexed path for every original starting sheet label. -/
  paths : Data.Vector (List (OrientedEdge mesh.vertices.count)) degree.value
  /-- The complete cached exterior edge occurrences in original starting-sheet and path order. -/
  edges : List (OrientedEdge mesh.vertices.count)
  /-- Entry-selection, transport, anchor and lifted-path laws. -/
  laws : ExteriorLaws bank entries matching paths edges

constructive_injectivity Exterior

namespace Exterior

variable {bank : EdgeBank mesh}

/-- The occurrence spine is the same bank's exact computed exterior selection. -/
public theorem entries_eq (exterior : Exterior bank) : exterior.entries = bank.exteriorEntries :=
  exterior.laws.entries_eq

/-- The cached transport is the complete fold of the same actual signed move entries. -/
public theorem matching_eq (exterior : Exterior bank) :
    exterior.matching = Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2) exterior.entries :=
  exterior.laws.matching_eq

/-- The original exterior anchor is retained by the same lifted vertex bank. -/
public theorem anchorMember (exterior : Exterior bank) :
    Box.Gaussian.Corners.lowerLeft cell.box ∈ mesh.vertices.coordinates :=
  exterior.laws.anchorMember

/-- Every stored path follows exactly the same retained occurrence spine and its actual cached label transports. -/
public theorem paths_eq (exterior : Exterior bank) :
    ∀ sheet, exterior.paths sheet = liftEntries exterior.entries sheet :=
  exterior.laws.paths_eq

/-- The stored edge list is exactly the same retained indexed path family's flattening. -/
public theorem edges_eq (exterior : Exterior bank) :
    exterior.edges = (List.ofFn (fun sheet => exterior.paths sheet)).flatten :=
  exterior.laws.edges_eq

/-- Construct all original sheet exterior paths using one selected move spine and its same cached owner maps. -/
public def ofBank (bank : EdgeBank mesh) : Exterior bank :=
  let entries := bank.exteriorEntries
  let matching := Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2) entries
  let paths := Vector.Basic.vectorOfFn (fun sheet => liftEntries entries sheet)
  let edges := (List.ofFn (fun sheet => paths sheet)).flatten
  have nonempty : entries ≠ [] := by
    intro empty
    have length := bank.exteriorEntries_length
    change entries.length = 4 * 2 ^ budget.depth at length
    rewrite [empty] at length
    have positive : 0 < 4 * 2 ^ budget.depth := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    exact Nat.ne_of_gt positive length.symm
  ⟨entries, matching, paths, edges,
    ⟨rfl, rfl, path_start_member entries bank.exteriorEntries_closed nonempty,
      (fun sheet => Vector.Basic.vectorOfFn_apply _ sheet), rfl⟩⟩

/-- Every retained exterior entry remains in its same original complete move bank. -/
public theorem entries_mem (exterior : Exterior bank) (selected : Entry mesh.vertices × Bool)
    (member : selected ∈ exterior.entries) : selected.1 ∈ bank.entries :=
  bank.exteriorEntries_mem selected (exterior.entries_eq ▸ member)

/-- Erasing retained exterior payloads recovers the complete original ordered geometric boundary. -/
public theorem entries_keys (exterior : Exterior bank) :
    exterior.entries.map (fun selected => signedKey selected.1 selected.2) =
      PreparedBoxBoundary.boundaryEdges budget.depth cell.box :=
  (congrArg (List.map (fun selected => signedKey selected.1 selected.2)) exterior.entries_eq).trans
    bank.exteriorEntries_keys

/-- Read the same retained signed move at an original bounded exterior occurrence. -/
@[expose] public def entryAt (exterior : Exterior bank) (position : Fin exterior.entries.length) :
    Entry mesh.vertices × Bool := exterior.entries[position.val]'position.isLt

/-- Every sheet lift of an original bounded exterior entry occurs in the same complete retained exterior. -/
public theorem entryAt_indexed_mem (exterior : Exterior bank) (position : Fin exterior.entries.length)
    (sheet : Fin degree.value) :
    (exterior.entryAt position).1.indexedEdge (exterior.entryAt position).2 sheet ∈ exterior.edges := by
  obtain ⟨start, retained⟩ := liftEntries_contains exterior.entries (exterior.entryAt position)
    (List.getElem_mem position.isLt) sheet
  have member : (exterior.entryAt position).1.indexedEdge (exterior.entryAt position).2 sheet ∈
      exterior.paths start := (exterior.paths_eq start).symm ▸ retained
  exact exterior.edges_eq.symm ▸ mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨start, rfl⟩) member

/-- A bounded exterior lookup returns an entry in the same original complete move bank. -/
public theorem entryAt_mem (exterior : Exterior bank) (position : Fin exterior.entries.length) :
    (exterior.entryAt position).1 ∈ bank.entries :=
  exterior.entries_mem _ (List.getElem_mem position.isLt)

/-- A bounded exterior lookup retains a geometric edge of the same original dyadic boundary. -/
public theorem entryAt_boundary (exterior : Exterior bank) (position : Fin exterior.entries.length) :
    signedKey (exterior.entryAt position).1 (exterior.entryAt position).2 ∈
      PreparedBoxBoundary.boundaryEdges budget.depth cell.box :=
  exterior.entries_keys ▸ Map.mem_map.mpr
    ⟨exterior.entryAt position, List.getElem_mem position.isLt, rfl⟩

/-- Locate the actual original signed exterior occurrence of a displayed boundary subedge.

The complete retained key spine supplies existence. A structural search
reads only the same cached entries and returns their original bounded
position; it neither selects another move nor prepares a transport.
-/
public def locateKey (exterior : Exterior bank) (edge : PreparedBoxBoundary.Edge)
    (member : edge ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box) :
    {position : Fin exterior.entries.length //
      signedKey (exterior.entryAt position).1 (exterior.entryAt position).2 = edge} :=
  let covered : edge ∈ exterior.entries.map (fun selected => signedKey selected.1 selected.2) :=
    exterior.entries_keys.symm ▸ member
  Data.List.Search.selectIndex (fun selected => signedKey selected.1 selected.2 = edge)
    exterior.entries (Map.mem_map.mp covered)

/-- The retained exterior bijection returns every original starting sheet label. -/
public theorem matching_closed (exterior : Exterior bank) (sheet : Fin degree.value) :
    exterior.matching.forward sheet = sheet := by
  rewrite [exterior.matching_eq, exterior.entries_eq]
  exact bank.exteriorEntries_return sheet

/-- Every stored indexed exterior path closes at its same original anchor and starting sheet label. -/
public theorem paths_closed (exterior : Exterior bank) (sheet : Fin degree.value) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (exterior.paths sheet)
      (mesh.vertices.index (Box.Gaussian.Corners.lowerLeft cell.box) exterior.anchorMember sheet)
      (mesh.vertices.index (Box.Gaussian.Corners.lowerLeft cell.box) exterior.anchorMember sheet) := by
  have coordinatePath := exterior.entries_eq.symm ▸ bank.exteriorEntries_closed
  have lifted := liftEntries_endpoints exterior.entries _ _ exterior.anchorMember exterior.anchorMember
    coordinatePath sheet
  have returned :
      (Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2) exterior.entries).forward sheet =
        sheet := exterior.matching_eq ▸ exterior.matching_closed sheet
  rewrite [returned] at lifted
  exact (exterior.paths_eq sheet).symm ▸ lifted

/-- Every original sheet path retains every geometric exterior subedge in its exact original order. -/
public theorem paths_coordinates (exterior : Exterior bank) (sheet : Fin degree.value) :
    (exterior.paths sheet).map (fun edge => (mesh.vertices.coordinate edge.start,
      mesh.vertices.coordinate edge.finish)) = PreparedBoxBoundary.boundaryEdges budget.depth cell.box := by
  rewrite [exterior.paths_eq sheet]
  exact (liftEntries_coordinates exterior.entries sheet).trans
    ((congrArg (List.map (fun selected => signedKey selected.1 selected.2)) exterior.entries_eq).trans
      bank.exteriorEntries_keys)

/-- Every original cached sheet path has distinct actual indexed edge occurrences. -/
public theorem paths_nodup (exterior : Exterior bank) (sheet : Fin degree.value) :
    (exterior.paths sheet).Nodup := by
  let coordinates := fun edge : OrientedEdge mesh.vertices.count =>
    (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)
  have unique : ((exterior.paths sheet).map coordinates).Nodup :=
    (exterior.paths_coordinates sheet).symm ▸
      PreparedBoxBoundary.boundaryEdges_nodup budget.depth cell.box cell.box_proper
  apply List.Pairwise.imp ?_ (Pairwise.pairwise_map.mp unique)
  intro first last different same
  exact different (congrArg coordinates same)

/-- Two distinct original starting sheets have no common occurrence in their same retained exterior paths. -/
public theorem paths_disjoint (exterior : Exterior bank) (first last : Fin degree.value) (different : first ≠ last)
    (edge : OrientedEdge mesh.vertices.count) (firstMember : edge ∈ exterior.paths first)
    (lastMember : edge ∈ exterior.paths last) : False := by
  have unique := exterior.entries_keys.symm ▸
    PreparedBoxBoundary.boundaryEdges_nodup budget.depth cell.box cell.box_proper
  rewrite [exterior.paths_eq first] at firstMember
  rewrite [exterior.paths_eq last] at lastMember
  exact liftEntries_disjoint exterior.entries unique first last different edge firstMember lastMember

/-- The complete retained exterior has no repeated indexed edge, including across all original sheet paths. -/
public theorem edges_nodup (exterior : Exterior bank) : exterior.edges.Nodup := by
  rewrite [exterior.edges_eq]
  apply OfFn.Nodup.nodup_flatten_ofFn exterior.paths exterior.paths_nodup
  intro first last different edge firstMember other lastMember same
  exact exterior.paths_disjoint first last different edge firstMember (same.symm ▸ lastMember)

/-- Each stored original-sheet exterior path contains the complete computed dyadic exterior edge count. -/
public theorem paths_length (exterior : Exterior bank) (sheet : Fin degree.value) :
    (exterior.paths sheet).length = 4 * 2 ^ budget.depth := by
  rewrite [exterior.paths_eq sheet]
  exact (liftEntries_length exterior.entries sheet).trans
    ((congrArg List.length exterior.entries_eq).trans bank.exteriorEntries_length)

/-- The actual complete indexed exterior paths have the same primitive readings as the retained triangulation boundary.

The original-entry reading bank is constructed internally. Its signed
coordinate table agrees with the same retained exterior occurrences;
complete-sheet reindexing and dyadic subdivision compare the actual path
readings with the original mesh's already certified remaining boundary.
This is a reading equality, separate from an incidence reordering.
-/
public theorem paths_area_eq_boundary (exterior : Exterior bank)
    (primitive : Fin mesh.vertices.count → PrimitivePoint) :
    sumFin (fun sheet : Fin degree.value => edgeListArea primitive (exterior.paths sheet)) =
      edgeListArea primitive mesh.triangulation.boundary := by
  let readings := Readings.ofBank bank primitive
  let value := fun edge : PreparedBoxBoundary.Edge => readings.value edge.1 edge.2
  have sameReading : ∀ selected ∈ exterior.entries,
      (if selected.2 then -selected.1.area primitive else selected.1.area primitive) =
        value (signedKey selected.1 selected.2) := by
    intro selected member
    have included := bank.exteriorEntries_mem selected (exterior.entries_eq ▸ member)
    rcases selected with ⟨entry, reversed⟩
    cases reversed with
    | false => exact (readings.value_eq entry included).symm
    | true => exact (readings.value_reverse entry included).symm
  have coordinates : exterior.entries.map (fun selected => signedKey selected.1 selected.2) =
      PreparedBoxBoundary.boundaryEdges budget.depth cell.box :=
    (congrArg (List.map (fun selected => signedKey selected.1 selected.2)) exterior.entries_eq).trans
      bank.exteriorEntries_keys
  calc
    _ = sumFin (fun sheet : Fin degree.value => edgeListArea primitive (liftEntries exterior.entries sheet)) :=
      sumFin_congr (fun sheet => congrArg (edgeListArea primitive) (exterior.paths_eq sheet))
    _ = Grid.CellBoundary.sumValues (fun selected =>
        if selected.2 then -selected.1.area primitive else selected.1.area primitive) exterior.entries :=
      liftEntries_area_sum exterior.entries primitive
    _ = Grid.CellBoundary.sumValues value
        (exterior.entries.map (fun selected => signedKey selected.1 selected.2)) :=
      (Grid.CellBoundary.sumValues_congr _ _ _ sameReading).trans
        (Grid.CellBoundary.sumValues_map value _ _).symm
    _ = Grid.CellBoundary.sumValues value (PreparedBoxBoundary.boundaryEdges budget.depth cell.box) :=
      congrArg (Grid.CellBoundary.sumValues value) coordinates
    _ = (readings.edgeValues.refine budget.depth).rectangle cell.box :=
      Grid.CellBoundary.EdgeValues.sum_boundary value budget.depth cell.box
        (fun edge => readings.value_opposite edge.1 edge.2)
    _ = _ := readings.boundary_eq_exterior.symm

/-- Every cached exterior edge occurrence belongs to one original stored sheet path. -/
public theorem edges_member (exterior : Exterior bank) (edge : OrientedEdge mesh.vertices.count)
    (included : edge ∈ exterior.edges) : ∃ sheet : Fin degree.value, edge ∈ exterior.paths sheet := by
  have flattened := exterior.edges_eq.trans (Flatten.flatten_eq_flatMap _)
  have original : edge ∈ (List.ofFn (fun sheet => exterior.paths sheet)).flatMap (fun path => path) :=
    flattened ▸ included
  rcases Flatten.mem_flatMap.mp original with ⟨path, pathMember, edgeMember⟩
  rcases OfFn.Basic.mem_ofFn.mp pathMember with ⟨sheet, same⟩
  subst path
  exact ⟨sheet, edgeMember⟩

/-- Every cached original exterior occurrence projects to an actual ordered geometric exterior subedge. -/
public theorem edges_coordinates_mem (exterior : Exterior bank) (edge : OrientedEdge mesh.vertices.count)
    (included : edge ∈ exterior.edges) :
    (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish) ∈
      PreparedBoxBoundary.boundaryEdges budget.depth cell.box := by
  rcases exterior.edges_member edge included with ⟨sheet, member⟩
  exact exterior.paths_coordinates sheet ▸ Map.mem_map.mpr ⟨edge, member, rfl⟩

/-- Recover an actual exterior edge's original bounded signed entry and source-sheet label.

Key lookup reads the same retained entry spine, whose coordinate keys are
distinct. The source vertex supplies its original sheet directly. Exact
lifted-path provenance identifies the complete original indexed edge;
neither another sheet family nor a new transport is prepared.
-/
public def origin (exterior : Exterior bank) (edge : OrientedEdge mesh.vertices.count)
    (member : edge ∈ exterior.edges) :
    (position : Fin exterior.entries.length) ×
      {sheet : Fin degree.value //
        (exterior.entryAt position).1.indexedEdge (exterior.entryAt position).2 sheet = edge} :=
  let coordinates := fun current : OrientedEdge mesh.vertices.count =>
    (mesh.vertices.coordinate current.start, mesh.vertices.coordinate current.finish)
  let position := exterior.locateKey (coordinates edge) (exterior.edges_coordinates_mem edge member)
  let sheet := mesh.vertices.sheet edge.start
  have correct : (exterior.entryAt position.val).1.indexedEdge (exterior.entryAt position.val).2 sheet = edge := by
    obtain ⟨start, pathMember⟩ := exterior.edges_member edge member
    have lifted := exterior.paths_eq start ▸ pathMember
    obtain ⟨selected, selectedMember, source, same⟩ := liftEntries_origin exterior.entries start edge lifted
    have unique := exterior.entries_keys.symm ▸
      PreparedBoxBoundary.boundaryEdges_nodup budget.depth cell.box cell.box_proper
    have sameKey : signedKey selected.1 selected.2 =
        signedKey (exterior.entryAt position.val).1 (exterior.entryAt position.val).2 :=
      (selected.1.indexedEdge_coordinates selected.2 source).symm.trans
        ((congrArg coordinates same).trans position.property.symm)
    have sameEntry := Nodup.eq_of_map_eq_of_mem (fun retained => signedKey retained.1 retained.2) unique
      selectedMember (List.getElem_mem position.val.isLt) sameKey
    have sourceEq : source = sheet := (selected.1.indexedEdge_sheets selected.2 source).1.symm.trans
      (congrArg (fun current : OrientedEdge mesh.vertices.count => mesh.vertices.sheet current.start) same)
    have actual : (exterior.entryAt position.val).1.indexedEdge (exterior.entryAt position.val).2 source = edge :=
      Eq.ndrec (motive := fun retained : Entry mesh.vertices × Bool =>
        retained.1.indexedEdge retained.2 source = edge) same sameEntry
    exact Eq.ndrec (motive := fun label =>
      (exterior.entryAt position.val).1.indexedEdge (exterior.entryAt position.val).2 label = edge) actual sourceEq
  ⟨position.val, sheet, correct⟩

/-- Every retained complete exterior occurrence has distinct original indexed endpoints. -/
public theorem edges_nonloop (exterior : Exterior bank) (edge : OrientedEdge mesh.vertices.count)
    (included : edge ∈ exterior.edges) : edge.start ≠ edge.finish := by
  have different := PreparedBoxBoundary.boundaryEdges_nonloop budget.depth cell.box cell.box_proper
    (exterior.edges_coordinates_mem edge included)
  intro same
  exact different (congrArg mesh.vertices.coordinate same)

/-- No two cached original-sheet exterior occurrences are opposite indexed edges. -/
public theorem edges_noOpposite (exterior : Exterior bank) (first last : OrientedEdge mesh.vertices.count)
    (firstMember : first ∈ exterior.edges) (lastMember : last ∈ exterior.edges) : first ≠ last.reverse := by
  have different := PreparedBoxBoundary.boundaryEdges_noOpposite budget.depth cell.box cell.box_proper
    (exterior.edges_coordinates_mem first firstMember) (exterior.edges_coordinates_mem last lastMember)
  intro same
  exact different (congrArg (fun edge : OrientedEdge mesh.vertices.count =>
    (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)) same)

/-- The complete cached exterior occurrence list has no opposite pair at distinct positions. -/
public theorem edges_noReversePair (exterior : Exterior bank) :
    exterior.edges.Pairwise (fun first last => first ≠ last.reverse) := by
  have certify (edges : List (OrientedEdge mesh.vertices.count))
      (opposite : ∀ first ∈ edges, ∀ last ∈ edges, first ≠ last.reverse) :
      edges.Pairwise (fun first last => first ≠ last.reverse) := by
    induction edges with
    | nil => exact .nil
    | cons head tail ih =>
        exact .cons (fun last member => opposite head List.mem_cons_self last (List.mem_cons_of_mem _ member))
          (ih (fun first firstMember last lastMember =>
            opposite first (List.mem_cons_of_mem _ firstMember) last (List.mem_cons_of_mem _ lastMember)))
  exact certify exterior.edges (fun first firstMember last lastMember =>
    exterior.edges_noOpposite first last firstMember lastMember)

/-- The cached complete occurrence list reads the same actual primitive boundary as the original triangulation. -/
public theorem edges_area_eq_boundary (exterior : Exterior bank)
    (primitive : Fin mesh.vertices.count → PrimitivePoint) :
    edgeListArea primitive exterior.edges = edgeListArea primitive mesh.triangulation.boundary := by
  rewrite [exterior.edges_eq]
  exact (edgeListArea_flatten_ofFn primitive (fun sheet => exterior.paths sheet)).trans
    (exterior.paths_area_eq_boundary primitive)

/-- The complete stored sheet exteriors reorder exactly to the original triangulation's remaining boundary occurrences.

The same retained path readings detect every directed occurrence. Proper
exterior geometry and positive original triangles exclude loops and
opposite pairs on both sides, so the occurrence correspondence is
constructed internally and retains repeated same-direction occurrences.
-/
public theorem edges_reordering (exterior : Exterior bank) :
    EdgeReordering exterior.edges mesh.triangulation.boundary :=
  EdgeReordering.of_readings exterior.edges mesh.triangulation.boundary exterior.edges_nonloop
    mesh.boundary_nonloop exterior.edges_noReversePair mesh.boundary_noReversePair exterior.edges_area_eq_boundary

/-- The original stored triangle edges reorder into the cached exterior paths and the same retained internal pairs. -/
public theorem incidence (exterior : Exterior bank) :
    EdgeReordering (triangleEdgeOccurrences mesh.triangulation.faces)
      (exterior.edges ++ pairedEdgeOccurrences mesh.triangulation.internalEdges) :=
  mesh.triangulation.incidence.trans (EdgeCancellation.EdgeReordering.append_right
    exterior.edges_reordering.symm (pairedEdgeOccurrences mesh.triangulation.internalEdges))

/-- The complete cached exterior has one full dyadic exterior edge word for every original sheet label. -/
public theorem edges_length (exterior : Exterior bank) :
    exterior.edges.length = degree.value * (4 * 2 ^ budget.depth) := by
  rewrite [exterior.edges_eq, Flatten.flatten_eq_flatMap]
  have lengths : ∀ path ∈ List.ofFn (fun sheet => exterior.paths sheet), path.length = 4 * 2 ^ budget.depth := by
    intro path member
    rcases OfFn.Basic.mem_ofFn.mp member with ⟨sheet, same⟩
    subst path
    exact exterior.paths_length sheet
  have total := Flatten.flatMap_length_of_constant (List.ofFn (fun sheet => exterior.paths sheet))
    (fun path : List (OrientedEdge mesh.vertices.count) => path) (4 * 2 ^ budget.depth) lengths
  exact total.trans (congrArg (fun count => count * (4 * 2 ^ budget.depth)) OfFn.Basic.length_ofFn)

/-- The original triangulation's remaining boundary contains exactly the computed complete-sheet exterior edge count. -/
public theorem boundary_length (exterior : Exterior bank) :
    mesh.triangulation.boundary.length = degree.value * (4 * 2 ^ budget.depth) :=
  exterior.edges_reordering.length_eq.symm.trans exterior.edges_length

end Exterior

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
