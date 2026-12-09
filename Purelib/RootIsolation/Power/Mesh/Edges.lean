module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
public import Purelib.RootIsolation.Power.Mesh.Boundary
public import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Comparison
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Geometry

/-!
# Retained local edge transports on a lifted cell mesh

Each entry reads the same cached endpoint fibres and retains an actual
stored leaf-side move. Complete primitive sheet readings can therefore
be materialized once and reused by signed endpoint lookup.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace Mesh.EdgeBank

set_option genInjectivity false in
/-- One actual directed move between two original coordinates of the same cached lifted vertex bank.

Both endpoints retain their original coordinate memberships. The actual
move uses those same stored prepared fibres, so its complete finite
source and target labels remain attached to the original bank.
-/
structure Entry (vertices : Vertices budget) : Type 1 where
  /-- The original directed source coordinate. -/
  first : Gaussian.Basic.Canonical
  /-- The original directed target coordinate. -/
  last : Gaussian.Basic.Canonical
  /-- The source occurs in the same retained coordinate bank. -/
  firstMember : first ∈ vertices.coordinates
  /-- The target occurs in that same retained coordinate bank. -/
  lastMember : last ∈ vertices.coordinates
  /-- The actual retained transport between the same original cached endpoint fibres. -/
  move : Move (vertices.cachedAt first firstMember).2.frame (vertices.cachedAt last lastMember).2.frame
  /-- The same actual move's materialized forward and backward owner maps. -/
  matching : Fin.Bijection degree.value degree.value
  /-- Every cached forward label is the original move's actual target classification. -/
  matching_forward : ∀ sheet, matching.forward sheet = move.targetIndex sheet

constructive_injectivity Entry

namespace Entry

variable {vertices : Vertices budget}

/-- Retain one original move and materialize its checked finite inverse once.

Both endpoint coordinates and membership witnesses remain attached to the
same original vertex bank. Later transport lookups read the stored
bijection instead of repeating bounded preimage search.
-/
@[expose] def ofMove (first last : Gaussian.Basic.Canonical)
    (firstMember : first ∈ vertices.coordinates) (lastMember : last ∈ vertices.coordinates)
    (move : Move (vertices.cachedAt first firstMember).2.frame (vertices.cachedAt last lastMember).2.frame) :
    Entry vertices :=
  let matching := move.matching
  ⟨first, last, firstMember, lastMember, move, matching, move.matching_forward⟩

/-- The ordered original endpoint pair of a retained directed move. -/
@[expose] def key (entry : Entry vertices) : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical :=
  ⟨entry.first, entry.last⟩

/-- Read the complete primitive sheet sum of the same stored original local transport. -/
@[expose] def area (entry : Entry vertices) (primitive : Fin vertices.count → PrimitivePoint) :
    Gaussian.Basic.Canonical :=
  vertices.edgeSum primitive
    (firstInside := (vertices.cachedAt entry.first entry.firstMember).1)
    (lastInside := (vertices.cachedAt entry.last entry.lastMember).1)
    (firstMember := entry.firstMember) (lastMember := entry.lastMember) entry.move

/-- Equal ordered endpoints give equal complete readings for actual retained moves on the same cached fibres. -/
theorem area_eq (first last : Entry vertices) (atLeastTwo : 2 ≤ degree.value)
    (primitive : Fin vertices.count → PrimitivePoint) (source_eq : first.first = last.first)
    (target_eq : first.last = last.last) : first.area primitive = last.area primitive := by
  cases first with
  | mk firstSource firstTarget firstMember lastMember firstMove firstMatching firstMatchingForward =>
    cases last with
    | mk lastSource lastTarget lastFirstMember lastLastMember lastMove lastMatching lastMatchingForward =>
      dsimp only at source_eq target_eq
      subst lastSource
      subst lastTarget
      exact vertices.edgeSum_eq atLeastTwo primitive firstMove lastMove

/-- Reversed ordered endpoints give opposite complete readings without changing the original primitive values. -/
theorem area_opposite (first last : Entry vertices) (atLeastTwo : 2 ≤ degree.value)
    (primitive : Fin vertices.count → PrimitivePoint) (source_eq : last.first = first.last)
    (target_eq : last.last = first.first) : last.area primitive = -first.area primitive :=
  vertices.edgeSum_opposite_of_points atLeastTwo primitive first.move last.move source_eq target_eq

/-- Equal original endpoint coordinates give equal cached forward labels on the same retained fibres. -/
theorem matching_eq (first last : Entry vertices) (atLeastTwo : 2 ≤ degree.value)
    (source_eq : first.first = last.first) (target_eq : first.last = last.last) (sheet : Fin degree.value) :
    first.matching.forward sheet = last.matching.forward sheet := by
  cases first with
  | mk firstSource firstTarget firstMember lastMember firstMove firstMatching firstForward =>
    cases last with
    | mk lastSource lastTarget lastFirstMember lastLastMember lastMove lastMatching lastForward =>
      dsimp only at source_eq target_eq
      subst lastSource
      subst lastTarget
      exact (firstForward sheet).trans
        ((vertices.move_targetIndex_eq atLeastTwo
          (firstInside := (vertices.cachedAt firstSource firstMember).1)
          (lastInside := (vertices.cachedAt firstTarget lastMember).1)
          firstMove lastMove sheet).trans (lastForward sheet).symm)

/-- Same-direction entries from independently prepared cells commute with their original endpoint frame comparisons.

Both actual endpoint fibres retain containment in their respective original
cells. Their cached cell budgets therefore supply the required radicand
ceilings internally. The actual stored move rows identify the same continued
root under the supplied original frame classifications, regardless of the
two cells' preparation radii or subdivision depths.
-/
theorem matching_comparison
    {otherAmbient : Box} {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherVertices : Vertices otherBudget}
    (first : Entry vertices) (last : Entry otherVertices)
    (source_eq : first.first = last.first) (target_eq : first.last = last.last)
    (source : Comparison (vertices.cachedAt first.first first.firstMember).2.frame
      (otherVertices.cachedAt first.first (source_eq.symm ▸ last.firstMember)).2.frame)
    (target : Comparison (vertices.cachedAt first.last first.lastMember).2.frame
      (otherVertices.cachedAt first.last (target_eq.symm ▸ last.lastMember)).2.frame) (sheet : Fin degree.value) :
    target.target (first.matching.forward sheet) = last.matching.forward (source.target sheet) := by
  cases first with
  | mk firstSource firstTarget firstMember lastMember firstMove firstMatching firstForward =>
    cases last with
    | mk lastSource lastTarget lastFirstMember lastLastMember lastMove lastMatching lastForward =>
      dsimp only at source_eq target_eq
      subst lastSource
      subst lastTarget
      change target.target (firstMatching.forward sheet) = lastMatching.forward (source.target sheet)
      rewrite [firstForward sheet, lastForward]
      let firstFibre := (vertices.cachedAt firstSource firstMember).2
      let lastFibre := (vertices.cachedAt firstTarget lastMember).2
      let otherFirst := (otherVertices.cachedAt firstSource lastFirstMember).2
      let otherLast := (otherVertices.cachedAt firstTarget lastLastMember).2
      have sourceUpper := budget.parameterUpper firstSource (vertices.cachedAt firstSource firstMember).1
      have otherSourceUpper := otherBudget.parameterUpper firstSource
        (otherVertices.cachedAt firstSource lastFirstMember).1
      exact Preparation.Budget.FibreAt.move_targetIndex_comparison
        firstFibre lastFibre otherFirst otherLast firstMove lastMove source target sourceUpper otherSourceUpper sheet

/-- Opposite stored entries from independent cells undo their label maps through the original endpoint comparisons.

Both original target coordinates are contained in their retained cells, so
the same cached cell ceilings pay the reversed move comparison internally.
The conclusion compares the actual stored bijections at their original sheet
labels, rather than replacing either edge by a newly constructed transport.
-/
theorem matching_reverse_comparison
    {otherAmbient : Box} {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherVertices : Vertices otherBudget}
    (first : Entry vertices) (last : Entry otherVertices) (atLeastTwo : 2 ≤ degree.value)
    (source_eq : first.first = last.last) (target_eq : first.last = last.first)
    (source : Comparison (vertices.cachedAt first.first first.firstMember).2.frame
      (otherVertices.cachedAt first.first (source_eq.symm ▸ last.lastMember)).2.frame)
    (target : Comparison (vertices.cachedAt first.last first.lastMember).2.frame
      (otherVertices.cachedAt first.last (target_eq.symm ▸ last.firstMember)).2.frame) (sheet : Fin degree.value) :
    last.matching.forward (target.target (first.matching.forward sheet)) = source.target sheet := by
  cases first with
  | mk firstSource firstTarget firstMember lastMember firstMove firstMatching firstForward =>
    cases last with
    | mk lastSource lastTarget lastFirstMember lastLastMember lastMove lastMatching lastForward =>
      dsimp only at source_eq target_eq
      subst lastSource
      subst lastTarget
      change lastMatching.forward (target.target (firstMatching.forward sheet)) = source.target sheet
      rewrite [firstForward sheet, lastForward]
      let firstFibre := (vertices.cachedAt firstSource firstMember).2
      let lastFibre := (vertices.cachedAt firstTarget lastMember).2
      let otherFirst := (otherVertices.cachedAt firstTarget lastFirstMember).2
      let otherLast := (otherVertices.cachedAt firstSource lastLastMember).2
      have sourceUpper := budget.parameterUpper firstTarget (vertices.cachedAt firstTarget lastMember).1
      have otherSourceUpper := otherBudget.parameterUpper firstTarget
        (otherVertices.cachedAt firstTarget lastFirstMember).1
      exact Preparation.Budget.FibreAt.move_targetIndex_reverse_comparison
        firstFibre lastFibre otherFirst otherLast atLeastTwo firstMove lastMove source target
        sourceUpper otherSourceUpper sheet

/-- Actual opposite retained moves undo their cached forward label maps at every original source label. -/
theorem matching_opposite (first last : Entry vertices) (atLeastTwo : 2 ≤ degree.value)
    (source_eq : last.first = first.last) (target_eq : last.last = first.first) (sheet : Fin degree.value) :
    last.matching.forward (first.matching.forward sheet) = sheet := by
  cases first with
  | mk firstSource firstTarget firstMember lastMember firstMove firstMatching firstForward =>
    cases last with
    | mk lastSource lastTarget lastFirstMember lastLastMember lastMove lastMatching lastForward =>
      dsimp only at source_eq target_eq
      subst lastSource
      subst lastTarget
      rewrite [firstForward sheet, lastForward]
      exact Preparation.Budget.FibreAt.two_move_return
        (vertices.cachedAt firstSource firstMember).2 (vertices.cachedAt firstTarget lastMember).2
        atLeastTwo firstMove lastMove sheet

/-- Reversing a retained entry reads its same cached inverse, even when the bank retains another opposite occurrence. -/
theorem matching_backward (first last : Entry vertices) (atLeastTwo : 2 ≤ degree.value)
    (source_eq : last.first = first.last) (target_eq : last.last = first.first) (sheet : Fin degree.value) :
    last.matching.forward sheet = first.matching.backward sheet := by
  have returned := matching_opposite first last atLeastTwo source_eq target_eq (first.matching.backward sheet)
  rewrite [first.matching.forward_backward] at returned
  exact returned

set_option genInjectivity false in
/-- A materialized complete primitive reading of one same original directed edge entry.

The entry and supplied lifted primitive family remain indices. Its stored
Gaussian value retains the exact complete sheet-sum equation, so later
lookups read that value without rerunning the actual move or primitive sum.
-/
structure Reading (entry : Entry vertices) (primitive : Fin vertices.count → PrimitivePoint) where
  /-- The same actual entry's cached complete primitive sheet sum. -/
  value : Gaussian.Basic.Canonical
  /-- The stored value is the original actual move's complete reading. -/
  correct : value = entry.area primitive

constructive_injectivity Reading

namespace Reading

/-- Materialize one original entry's complete primitive reading once. -/
def ofEntry (entry : Entry vertices) (primitive : Fin vertices.count → PrimitivePoint) : Reading entry primitive :=
  ⟨entry.area primitive, rfl⟩

end Reading

end Entry

end Mesh.EdgeBank

namespace Faces

variable {vertices : Vertices budget} {leaf : Box}
  {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}

/-- Retain the original stored bottom move with its same exact cached endpoint coordinates and fibres. -/
@[expose] def bottomEntry (faces : Faces vertices leaf member) : Mesh.EdgeBank.Entry vertices :=
  let included := budget.corners_mem member
  let move : Move (vertices.cachedAt (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1)).2.frame
      (vertices.cachedAt (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1)).2.frame :=
    Eq.mp (congrArg (fun corners : Corners budget leaf member =>
      Move corners.lowerLeft.frame corners.lowerRight.frame) faces.corners_eq) faces.corners.bottom
  Mesh.EdgeBank.Entry.ofMove (Box.Gaussian.Corners.lowerLeft leaf) (Box.Gaussian.Corners.lowerRight leaf)
    (vertices.member included.1) (vertices.member included.2.1) move

/-- Retain the actual stored right move on the same original shared endpoint fibres. -/
@[expose] def rightEntry (faces : Faces vertices leaf member) : Mesh.EdgeBank.Entry vertices :=
  let included := budget.corners_mem member
  let move : Move (vertices.cachedAt (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1)).2.frame
      (vertices.cachedAt (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1)).2.frame :=
    Eq.mp (congrArg (fun corners : Corners budget leaf member =>
      Move corners.lowerRight.frame corners.upperRight.frame) faces.corners_eq) faces.corners.right
  Mesh.EdgeBank.Entry.ofMove (Box.Gaussian.Corners.lowerRight leaf) (Box.Gaussian.Corners.upperRight leaf)
    (vertices.member included.2.1) (vertices.member included.2.2.1) move

/-- Retain the counterclockwise stored top move with both original shared coordinates. -/
@[expose] def topEntry (faces : Faces vertices leaf member) : Mesh.EdgeBank.Entry vertices :=
  let included := budget.corners_mem member
  let move : Move (vertices.cachedAt (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1)).2.frame
      (vertices.cachedAt (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2)).2.frame :=
    Eq.mp (congrArg (fun corners : Corners budget leaf member =>
      Move corners.upperRight.frame corners.upperLeft.frame) faces.corners_eq) faces.corners.top
  Mesh.EdgeBank.Entry.ofMove (Box.Gaussian.Corners.upperRight leaf) (Box.Gaussian.Corners.upperLeft leaf)
    (vertices.member included.2.2.1) (vertices.member included.2.2.2) move

/-- Retain the actual stored left move back to the same original lower-left fibres. -/
@[expose] def leftEntry (faces : Faces vertices leaf member) : Mesh.EdgeBank.Entry vertices :=
  let included := budget.corners_mem member
  let move : Move (vertices.cachedAt (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2)).2.frame
      (vertices.cachedAt (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1)).2.frame :=
    Eq.mp (congrArg (fun corners : Corners budget leaf member =>
      Move corners.upperLeft.frame corners.lowerLeft.frame) faces.corners_eq) faces.corners.left
  Mesh.EdgeBank.Entry.ofMove (Box.Gaussian.Corners.upperLeft leaf) (Box.Gaussian.Corners.lowerLeft leaf)
    (vertices.member included.2.2.2) (vertices.member included.1) move

/-- The four same stored directed moves of a retained leaf in their original counterclockwise order. -/
@[expose] def edgeEntries (faces : Faces vertices leaf member) : List (Mesh.EdgeBank.Entry vertices) :=
  [faces.bottomEntry, faces.rightEntry, faces.topEntry, faces.leftEntry]

/-- The retained bottom entry reads the same complete stored bottom-side primitive sum. -/
theorem bottomEntry_area (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    faces.bottomEntry.area primitive = faces.bottomSum primitive := by
  have castMove (first last : Corners budget leaf member) (same : first = last) :
      Eq.mp (congrArg (fun corners : Corners budget leaf member =>
        Move corners.lowerLeft.frame corners.lowerRight.frame) same) first.bottom = last.bottom := by
    cases same
    rfl
  have retained := castMove faces.corners (vertices.corners faces.atLeastTwo member) faces.corners_eq
  apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
  intro sheet
  have label := congrArg (fun move => move.targetIndex sheet) retained
  have original := congrArg (fun corners : Corners budget leaf member => corners.bottom.targetIndex sheet)
    faces.corners_eq
  exact congrArg (fun target =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.lowerLeft leaf)
      (vertices.member (budget.corners_mem member).1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.lowerRight leaf)
        (vertices.member (budget.corners_mem member).2.1) target))) (label.trans original.symm)

/-- The retained right entry reads the same complete original right-side primitive sum. -/
theorem rightEntry_area (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    faces.rightEntry.area primitive = faces.rightSum primitive := by
  have castMove (first last : Corners budget leaf member) (same : first = last) :
      Eq.mp (congrArg (fun corners : Corners budget leaf member =>
        Move corners.lowerRight.frame corners.upperRight.frame) same) first.right = last.right := by
    cases same
    rfl
  have retained := castMove faces.corners (vertices.corners faces.atLeastTwo member) faces.corners_eq
  apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
  intro sheet
  have label := congrArg (fun move => move.targetIndex sheet) retained
  have original := congrArg (fun corners : Corners budget leaf member => corners.right.targetIndex sheet)
    faces.corners_eq
  exact congrArg (fun target =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.lowerRight leaf)
      (vertices.member (budget.corners_mem member).2.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.upperRight leaf)
        (vertices.member (budget.corners_mem member).2.2.1) target))) (label.trans original.symm)

/-- The retained top entry preserves the same original counterclockwise primitive sum. -/
theorem topEntry_area (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    faces.topEntry.area primitive = faces.topSum primitive := by
  have castMove (first last : Corners budget leaf member) (same : first = last) :
      Eq.mp (congrArg (fun corners : Corners budget leaf member =>
        Move corners.upperRight.frame corners.upperLeft.frame) same) first.top = last.top := by
    cases same
    rfl
  have retained := castMove faces.corners (vertices.corners faces.atLeastTwo member) faces.corners_eq
  apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
  intro sheet
  have label := congrArg (fun move => move.targetIndex sheet) retained
  have original := congrArg (fun corners : Corners budget leaf member => corners.top.targetIndex sheet)
    faces.corners_eq
  exact congrArg (fun target =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.upperRight leaf)
      (vertices.member (budget.corners_mem member).2.2.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.upperLeft leaf)
        (vertices.member (budget.corners_mem member).2.2.2) target))) (label.trans original.symm)

/-- The retained left entry preserves the same original returning side's complete primitive sum. -/
theorem leftEntry_area (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    faces.leftEntry.area primitive = faces.leftSum primitive := by
  have castMove (first last : Corners budget leaf member) (same : first = last) :
      Eq.mp (congrArg (fun corners : Corners budget leaf member =>
        Move corners.upperLeft.frame corners.lowerLeft.frame) same) first.left = last.left := by
    cases same
    rfl
  have retained := castMove faces.corners (vertices.corners faces.atLeastTwo member) faces.corners_eq
  apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
  intro sheet
  have label := congrArg (fun move => move.targetIndex sheet) retained
  have original := congrArg (fun corners : Corners budget leaf member => corners.left.targetIndex sheet)
    faces.corners_eq
  exact congrArg (fun target =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.upperLeft leaf)
      (vertices.member (budget.corners_mem member).2.2.2) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.lowerLeft leaf)
        (vertices.member (budget.corners_mem member).1) target))) (label.trans original.symm)

/-- The four same cached leaf-side bijections return every original sheet label.

Their forward laws read the original stored moves. Equality transport of
those moves preserves their complete shared-corner inputs, so the actual
retained circuit's closing theorem applies to these same caches.
-/
theorem matching_closed (faces : Faces vertices leaf member) (sheet : Fin degree.value) :
    faces.leftEntry.matching.forward (faces.topEntry.matching.forward
      (faces.rightEntry.matching.forward (faces.bottomEntry.matching.forward sheet))) = sheet := by
  cases faces with
  | mk corners atLeastTwo same quadrilaterals quadrilateralsEq =>
      subst corners
      rewrite [Mesh.EdgeBank.Entry.matching_forward, Mesh.EdgeBank.Entry.matching_forward,
        Mesh.EdgeBank.Entry.matching_forward, Mesh.EdgeBank.Entry.matching_forward]
      exact (vertices.corners atLeastTwo member).closed sheet

end Faces

namespace Mesh

set_option genInjectivity false in
/-- The complete original directed leaf-side move bank of one retained lifted cell mesh.

The mesh remains the original nominal parent. Its exact leaf order and
four same stored moves determine the bank, including repeated shared
edge occurrences in their original traversal orientations.
-/
structure EdgeBank (mesh : Mesh budget) : Type 1 where
  /-- The complete retained original directed leaf-side transports. -/
  entries : List (EdgeBank.Entry mesh.vertices)
  /-- The bank is the exact four-side traversal of the same original stored leaf family. -/
  entries_eq : entries = mesh.leaves.flatMap (fun leaf => leaf.2.edgeEntries)

constructive_injectivity EdgeBank

namespace EdgeBank

variable {mesh : Mesh budget}

/-- Materialize the original stored moves once by traversing the same retained mesh leaves. -/
def ofMesh (mesh : Mesh budget) : EdgeBank mesh :=
  ⟨mesh.leaves.flatMap (fun leaf => leaf.2.edgeEntries), rfl⟩

/-- Every original side occurrence of a retained mesh leaf belongs to the same complete move bank. -/
theorem entry_mem (bank : EdgeBank mesh) (leaf : Faces.Leaf mesh.vertices) (included : leaf ∈ mesh.leaves)
    (entry : Entry mesh.vertices) (side : entry ∈ leaf.2.edgeEntries) : entry ∈ bank.entries :=
  bank.entries_eq.symm ▸ Flatten.mem_flatMap.mpr ⟨leaf, included, side⟩

set_option genInjectivity false in
/-- The complete cached primitive readings of one same original directed mesh edge bank.

Every reading retains its original entry and the supplied lifted primitive
family. Erasing only the reading payloads recovers the exact original
entry spine, preserving its owners, order and repeated occurrences.
-/
structure Readings (bank : EdgeBank mesh) (primitive : Fin mesh.vertices.count → PrimitivePoint) : Type 1 where
  /-- The actual original entries paired with their materialized complete readings. -/
  entries : List ((entry : Entry mesh.vertices) × Entry.Reading entry primitive)
  /-- The reading cache retains exactly the same original entry spine. -/
  entries_eq : entries.map Sigma.fst = bank.entries

constructive_injectivity Readings

namespace Readings

variable {bank : EdgeBank mesh} {primitive : Fin mesh.vertices.count → PrimitivePoint}

/-- Materialize all original entry readings once in the same retained bank order. -/
def ofBank (bank : EdgeBank mesh) (primitive : Fin mesh.vertices.count → PrimitivePoint) : Readings bank primitive :=
  ⟨bank.entries.map (fun entry => ⟨entry, Entry.Reading.ofEntry entry primitive⟩), by
    rewrite [Map.map_map]
    exact Map.map_id _⟩

/-- Read the first matching signed endpoint pair, using zero as the finite table's extension outside its keys. -/
private def lookup (first last : Gaussian.Basic.Canonical) :
    List ((entry : Entry mesh.vertices) × Entry.Reading entry primitive) → Gaussian.Basic.Canonical
  | [] => 0
  | head :: tail =>
      if _same : first = head.1.first ∧ last = head.1.last then head.2.value
      else if _reversed : first = head.1.last ∧ last = head.1.first then -head.2.value
      else lookup first last tail

/-- Signed lookup agrees with any retained original entry, including duplicate and opposite occurrences. -/
private theorem lookup_agrees (entry : Entry mesh.vertices) :
    ∀ entries : List ((entry : Entry mesh.vertices) × Entry.Reading entry primitive),
      entry ∈ entries.map Sigma.fst → lookup entry.first entry.last entries = entry.area primitive
  | [], included => (List.not_mem_nil included).elim
  | head :: tail, included => by
      unfold lookup
      by_cases same : entry.first = head.1.first ∧ entry.last = head.1.last
      · rewrite [dite_eq_left same]
        exact head.2.correct.trans (head.1.area_eq entry mesh.atLeastTwo primitive same.1.symm same.2.symm)
      · rewrite [dite_eq_right same]
        by_cases reversed : entry.first = head.1.last ∧ entry.last = head.1.first
        · rewrite [dite_eq_left reversed]
          have value := head.2.correct.trans
            (entry.area_opposite head.1 mesh.atLeastTwo primitive reversed.2.symm reversed.1.symm)
          rewrite [value]
          ring0
        · rewrite [dite_eq_right reversed]
          apply lookup_agrees entry tail
          rcases Membership.mem_cons.mp included with equal | inTail
          · exact (same ⟨congrArg Entry.first equal, congrArg Entry.last equal⟩).elim
          · exact inTail

/-- Reversed signed lookup reads the negative of any retained original entry's same complete value. -/
private theorem lookup_reverse (entry : Entry mesh.vertices) :
    ∀ entries : List ((entry : Entry mesh.vertices) × Entry.Reading entry primitive),
      entry ∈ entries.map Sigma.fst → lookup entry.last entry.first entries = -entry.area primitive
  | [], included => (List.not_mem_nil included).elim
  | head :: tail, included => by
      unfold lookup
      by_cases same : entry.last = head.1.first ∧ entry.first = head.1.last
      · rewrite [dite_eq_left same]
        exact head.2.correct.trans
          (entry.area_opposite head.1 mesh.atLeastTwo primitive same.1.symm same.2.symm)
      · rewrite [dite_eq_right same]
        by_cases reversed : entry.last = head.1.last ∧ entry.first = head.1.first
        · rewrite [dite_eq_left reversed]
          exact congrArg (fun value => -value)
            (head.2.correct.trans (head.1.area_eq entry mesh.atLeastTwo primitive reversed.2.symm reversed.1.symm))
        · rewrite [dite_eq_right reversed]
          apply lookup_reverse entry tail
          rcases Membership.mem_cons.mp included with equal | inTail
          · exact (reversed ⟨congrArg Entry.last equal, congrArg Entry.first equal⟩).elim
          · exact inTail

/-- Reversing any coordinate query negates the same retained table value, including stationary keys and misses. -/
private theorem lookup_opposite (first last : Gaussian.Basic.Canonical)
    (entries : List ((entry : Entry mesh.vertices) × Entry.Reading entry primitive)) :
    lookup last first entries = -lookup first last entries := by
  induction entries with
  | nil => change (0 : Gaussian.Basic.Canonical) = -0; ring0
  | cons head tail ih =>
      unfold lookup
      by_cases same : first = head.1.first ∧ last = head.1.last
      · have oppositeSame : last = head.1.last ∧ first = head.1.first := ⟨same.2, same.1⟩
        by_cases reversed : first = head.1.last ∧ last = head.1.first
        · have oppositeReversed : last = head.1.first ∧ first = head.1.last := ⟨reversed.2, reversed.1⟩
          rewrite [dite_eq_left same, dite_eq_left oppositeReversed]
          have stationary : head.1.first = head.1.last := same.1.symm.trans reversed.1
          exact head.2.correct.trans ((head.1.area_opposite head.1 mesh.atLeastTwo primitive stationary
            stationary.symm).trans (congrArg (fun value => -value) head.2.correct.symm))
        · have oppositeReversed : ¬ (last = head.1.first ∧ first = head.1.last) :=
            fun yes => reversed ⟨yes.2, yes.1⟩
          rewrite [dite_eq_left same, dite_eq_right oppositeReversed, dite_eq_left oppositeSame]
          rfl
      · have oppositeSame : ¬ (last = head.1.last ∧ first = head.1.first) :=
          fun yes => same ⟨yes.2, yes.1⟩
        by_cases reversed : first = head.1.last ∧ last = head.1.first
        · have oppositeReversed : last = head.1.first ∧ first = head.1.last := ⟨reversed.2, reversed.1⟩
          rewrite [dite_eq_right same, dite_eq_left reversed, dite_eq_left oppositeReversed]
          ring0
        · have oppositeReversed : ¬ (last = head.1.first ∧ first = head.1.last) :=
            fun yes => reversed ⟨yes.2, yes.1⟩
          rewrite [dite_eq_right same, dite_eq_right reversed, dite_eq_right oppositeReversed,
              dite_eq_right oppositeSame]
          exact ih

/-- Read the stored signed edge value from the same complete materialized primitive cache. -/
def value (readings : Readings bank primitive) (first last : Gaussian.Basic.Canonical) :
    Gaussian.Basic.Canonical := lookup first last readings.entries

/-- Every reversed coordinate query reads the negative of the same original cached value. -/
theorem value_opposite (readings : Readings bank primitive) (first last : Gaussian.Basic.Canonical) :
    readings.value last first = -readings.value first last := lookup_opposite first last readings.entries

/-- Any original retained entry reads its same complete actual primitive sheet sum from the cache. -/
theorem value_eq (readings : Readings bank primitive) (entry : Entry mesh.vertices)
    (included : entry ∈ bank.entries) : readings.value entry.first entry.last = entry.area primitive :=
  lookup_agrees entry readings.entries (readings.entries_eq.symm ▸ included)

/-- Reading an original bank entry in reverse orientation reuses its same cached complete primitive value. -/
theorem value_reverse (readings : Readings bank primitive) (entry : Entry mesh.vertices)
    (included : entry ∈ bank.entries) : readings.value entry.last entry.first = -entry.area primitive :=
  lookup_reverse entry readings.entries (readings.entries_eq.symm ▸ included)

/-- Positive horizontal and vertical edge values read the same stored signed endpoint table.

The finite table extends by zero on absent coordinate pairs. Actual mesh
side queries are present and retain their original complete reading by
the cache's entry-spine equation and signed lookup law.
-/
@[expose] def edgeValues (readings : Readings bank primitive) : Grid.CellBoundary.EdgeValues :=
  ⟨fun lower upper height => readings.value (Gaussian.Components.Basic.point lower height)
      (Gaussian.Components.Basic.point upper height),
    fun horizontal lower upper => readings.value (Gaussian.Components.Basic.point horizontal lower)
      (Gaussian.Components.Basic.point horizontal upper)⟩

/-- Each retained original leaf perimeter reads exactly its complete stored lifted boundary sum from the cache. -/
theorem rectangle_eq_leaf (readings : Readings bank primitive) (leaf : Faces.Leaf mesh.vertices)
    (included : leaf ∈ mesh.leaves) :
    readings.edgeValues.rectangle leaf.1.val = leaf.2.boundarySum primitive := by
  let faces := leaf.2
  have bottom := (readings.value_eq faces.bottomEntry
    (bank.entry_mem leaf included faces.bottomEntry List.mem_cons_self)).trans (faces.bottomEntry_area primitive)
  have right := (readings.value_eq faces.rightEntry
    (bank.entry_mem leaf included faces.rightEntry (List.mem_cons_of_mem _ List.mem_cons_self))).trans
      (faces.rightEntry_area primitive)
  have top := (readings.value_reverse faces.topEntry
    (bank.entry_mem leaf included faces.topEntry
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).trans
        (congrArg (fun value => -value) (faces.topEntry_area primitive))
  have left := (readings.value_reverse faces.leftEntry
    (bank.entry_mem leaf included faces.leftEntry
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).trans
        (congrArg (fun value => -value) (faces.leftEntry_area primitive))
  change readings.value (Box.Gaussian.Corners.lowerLeft leaf.1.val) (Box.Gaussian.Corners.lowerRight leaf.1.val) +
      readings.value (Box.Gaussian.Corners.lowerRight leaf.1.val) (Box.Gaussian.Corners.upperRight leaf.1.val) -
      readings.value (Box.Gaussian.Corners.upperLeft leaf.1.val) (Box.Gaussian.Corners.upperRight leaf.1.val) -
      readings.value (Box.Gaussian.Corners.lowerLeft leaf.1.val) (Box.Gaussian.Corners.upperLeft leaf.1.val) =
    faces.boundarySum primitive
  change readings.value (Box.Gaussian.Corners.lowerLeft leaf.1.val) (Box.Gaussian.Corners.lowerRight leaf.1.val) =
    faces.bottomSum primitive at bottom
  change readings.value (Box.Gaussian.Corners.lowerRight leaf.1.val) (Box.Gaussian.Corners.upperRight leaf.1.val) =
    faces.rightSum primitive at right
  change readings.value (Box.Gaussian.Corners.upperLeft leaf.1.val) (Box.Gaussian.Corners.upperRight leaf.1.val) =
    -faces.topSum primitive at top
  change readings.value (Box.Gaussian.Corners.lowerLeft leaf.1.val) (Box.Gaussian.Corners.upperLeft leaf.1.val) =
    -faces.leftSum primitive at left
  rewrite [bottom, right, top, left, faces.boundarySum_eq_sides]
  ring0

/-- The retained lifted mesh boundary is exactly the original cell's dyadically subdivided exterior readings.

Every side reading uses the same original move entry and cached primitive
family. The complete leaf spine is the original computed subdivision;
shared-side cancellation therefore applies to actual sheet-dependent
values, with no exterior identification supplied by the caller.
-/
theorem boundary_eq_exterior (readings : Readings bank primitive) :
    edgeListArea primitive mesh.triangulation.boundary =
      (readings.edgeValues.refine budget.depth).rectangle cell.box := by
  have boxes : mesh.leaves.map (fun leaf => leaf.1.val) = PreparedBoxPartitions.cells budget.depth cell.box :=
    (congrArg (List.map (fun leaf => leaf.1.val)) mesh.leaves_eq).trans
      (mesh.vertices.faces_boxes mesh.atLeastTwo)
  calc
    _ = Grid.CellBoundary.sumValues (fun leaf => leaf.2.boundarySum primitive) mesh.leaves :=
      mesh.boundary_eq_leaf_sums primitive
    _ = Grid.CellBoundary.sumValues (fun leaf => readings.edgeValues.rectangle leaf.1.val) mesh.leaves :=
      Grid.CellBoundary.sumValues_congr _ _ _ (fun leaf included =>
        (readings.rectangle_eq_leaf leaf included).symm)
    _ = Grid.CellBoundary.sumValues readings.edgeValues.rectangle
        (PreparedBoxPartitions.cells budget.depth cell.box) :=
      (Grid.CellBoundary.sumValues_map _ _ _).symm.trans
        (congrArg (Grid.CellBoundary.sumValues readings.edgeValues.rectangle) boxes)
    _ = _ := readings.edgeValues.sum_rectangles_cells budget.depth cell.box

end Readings

end EdgeBank

end Mesh

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
