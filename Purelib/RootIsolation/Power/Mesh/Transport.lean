module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Mesh.Edges
public import Purelib.Geometry.Rectangle.Partition.Transport
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Comparison
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.Data.List.Attach
import Purelib.Data.List.Search
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Polynomial.Geometry.ClearPath.ClearSegment
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Refinement

/-! The complete retained edge bank transports each original sheet along the
ordinary cell's actual subdivided exterior. Lookup reuses cached finite
bijections, and the original leaf circuits prove its monodromy is identity. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- Extend the stored directed endpoint table by the identity away from its actual keys. -/
public def lookup (first last : Gaussian.Basic.Canonical) :
    List (Entry mesh.vertices) → Fin.Bijection degree.value degree.value
  | [] => Fin.Bijection.identity degree.value
  | head :: tail =>
      if _same : first = head.first ∧ last = head.last then head.matching
      else if _reversed : first = head.last ∧ last = head.first then head.matching.reverse
      else lookup first last tail

/-- Forward lookup agrees with every actual retained entry, including duplicate and opposite occurrences. -/
public theorem lookup_agrees (entry : Entry mesh.vertices) (sheet : Fin degree.value) :
    ∀ entries : List (Entry mesh.vertices), entry ∈ entries →
      (lookup entry.first entry.last entries).forward sheet = entry.matching.forward sheet
  | [], included => (List.not_mem_nil included).elim
  | head :: tail, included => by
      unfold lookup
      by_cases same : entry.first = head.first ∧ entry.last = head.last
      · rewrite [dite_eq_left same]
        exact head.matching_eq entry mesh.atLeastTwo same.1.symm same.2.symm sheet
      · rewrite [dite_eq_right same]
        by_cases reversed : entry.first = head.last ∧ entry.last = head.first
        · rewrite [dite_eq_left reversed]
          exact (head.matching_backward entry mesh.atLeastTwo reversed.1 reversed.2 sheet).symm
        · rewrite [dite_eq_right reversed]
          apply lookup_agrees entry sheet tail
          rcases Membership.mem_cons.mp included with equal | inTail
          · exact (same ⟨congrArg Entry.first equal, congrArg Entry.last equal⟩).elim
          · exact inTail

/-- Reverse lookup reads every actual retained entry's same cached inverse. -/
public theorem lookup_reverse (entry : Entry mesh.vertices) (sheet : Fin degree.value) :
    ∀ entries : List (Entry mesh.vertices), entry ∈ entries →
      (lookup entry.last entry.first entries).forward sheet = entry.matching.backward sheet
  | [], included => (List.not_mem_nil included).elim
  | head :: tail, included => by
      unfold lookup
      by_cases same : entry.last = head.first ∧ entry.first = head.last
      · rewrite [dite_eq_left same]
        exact entry.matching_backward head mesh.atLeastTwo same.1.symm same.2.symm sheet
      · rewrite [dite_eq_right same]
        by_cases reversed : entry.last = head.last ∧ entry.first = head.first
        · rewrite [dite_eq_left reversed]
          exact Fin.Bijection.Basic.reverse_same
            (head.matching_eq entry mesh.atLeastTwo reversed.2.symm reversed.1.symm) sheet
        · rewrite [dite_eq_right reversed]
          apply lookup_reverse entry sheet tail
          rcases Membership.mem_cons.mp included with equal | inTail
          · exact (reversed ⟨congrArg Entry.last equal, congrArg Entry.first equal⟩).elim
          · exact inTail

/-- Reversing any coordinate query reads the same table's retained inverse, including stationary keys and misses. -/
public theorem lookup_opposite (first last : Gaussian.Basic.Canonical) (entries : List (Entry mesh.vertices))
    (sheet : Fin degree.value) :
    (lookup last first entries).forward sheet = (lookup first last entries).backward sheet := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      unfold lookup
      by_cases same : first = head.first ∧ last = head.last
      · have oppositeSame : last = head.last ∧ first = head.first := ⟨same.2, same.1⟩
        by_cases reversed : first = head.last ∧ last = head.first
        · have oppositeReversed : last = head.first ∧ first = head.last := ⟨reversed.2, reversed.1⟩
          rewrite [dite_eq_left same, dite_eq_left oppositeReversed]
          have stationary : head.first = head.last := same.1.symm.trans reversed.1
          exact head.matching_backward head mesh.atLeastTwo stationary stationary.symm sheet
        · have oppositeReversed : ¬ (last = head.first ∧ first = head.last) :=
            fun yes => reversed ⟨yes.2, yes.1⟩
          rewrite [dite_eq_left same, dite_eq_right oppositeReversed, dite_eq_left oppositeSame]
          rfl
      · have oppositeSame : ¬ (last = head.last ∧ first = head.first) :=
          fun yes => same ⟨yes.2, yes.1⟩
        by_cases reversed : first = head.last ∧ last = head.first
        · have oppositeReversed : last = head.first ∧ first = head.last := ⟨reversed.2, reversed.1⟩
          rewrite [dite_eq_right same, dite_eq_left reversed, dite_eq_left oppositeReversed]
          rfl
        · have oppositeReversed : ¬ (last = head.first ∧ first = head.last) :=
            fun yes => reversed ⟨yes.2, yes.1⟩
          rewrite [dite_eq_right same, dite_eq_right reversed, dite_eq_right oppositeReversed,
            dite_eq_right oppositeSame]
          exact ih

/-- Read the same retained transport at a certified original entry of the complete mesh bank. -/
public def matchingAt (bank : EdgeBank mesh) (entry : Entry mesh.vertices) (_included : entry ∈ bank.entries) :
    Fin.Bijection degree.value degree.value := lookup entry.first entry.last bank.entries

/-- Certified entry lookup retains its original move's actual target classification at every sheet label. -/
public theorem matchingAt_forward (bank : EdgeBank mesh) (entry : Entry mesh.vertices)
    (included : entry ∈ bank.entries) (sheet : Fin degree.value) :
    (bank.matchingAt entry included).forward sheet = entry.move.targetIndex sheet :=
  (lookup_agrees entry sheet bank.entries included).trans (entry.matching_forward sheet)

/-- Read the retained positive horizontal transport between the supplied actual coordinates. -/
public def horizontal (bank : EdgeBank mesh) (lower upper height : Rat.Fraction.Rational) :
    Fin.Bijection degree.value degree.value :=
  lookup (Gaussian.Components.Basic.point lower height) (Gaussian.Components.Basic.point upper height) bank.entries

/-- Read the retained positive vertical transport between the supplied actual coordinates. -/
public def vertical (bank : EdgeBank mesh) (horizontal lower upper : Rat.Fraction.Rational) :
    Fin.Bijection degree.value degree.value :=
  lookup (Gaussian.Components.Basic.point horizontal lower) (Gaussian.Components.Basic.point horizontal upper)
    bank.entries

/-- The complete positive horizontal coordinate word reads the same retained subdivided bank transport. -/
public theorem along_horizontal (bank : EdgeBank mesh) (depth : Nat)
    (lower upper height : Rat.Fraction.Rational) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
      (PreparedBoxBoundary.horizontalEdges depth lower upper height)).forward sheet =
        (Transport.horizontalSubdivision bank.horizontal depth lower upper height).forward sheet :=
  Transport.along_horizontal _ depth lower upper height sheet

/-- The complete positive vertical coordinate word reads the same retained subdivided bank transport. -/
public theorem along_vertical (bank : EdgeBank mesh) (depth : Nat)
    (horizontal lower upper : Rat.Fraction.Rational) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
      (PreparedBoxBoundary.verticalEdges depth horizontal lower upper)).forward sheet =
        (Transport.verticalSubdivision bank.vertical depth horizontal lower upper).forward sheet :=
  Transport.along_vertical _ depth horizontal lower upper sheet

/-- The actual original stored leaf circuit makes its two positive routes agree in the complete cached bank. -/
theorem leaf_commutative (bank : EdgeBank mesh) (leaf : Faces.Leaf mesh.vertices) (included : leaf ∈ mesh.leaves) :
    Transport.Commutative bank.horizontal bank.vertical leaf.1.val := by
  let faces := leaf.2
  have bottom := fun sheet => lookup_agrees faces.bottomEntry sheet bank.entries
    (bank.entry_mem leaf included faces.bottomEntry List.mem_cons_self)
  have right := fun sheet => lookup_agrees faces.rightEntry sheet bank.entries
    (bank.entry_mem leaf included faces.rightEntry (List.mem_cons_of_mem _ List.mem_cons_self))
  have top := fun sheet => lookup_reverse faces.topEntry sheet bank.entries
    (bank.entry_mem leaf included faces.topEntry
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have left := fun sheet => lookup_reverse faces.leftEntry sheet bank.entries
    (bank.entry_mem leaf included faces.leftEntry
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  intro sheet
  -- The actual circuit uses the opposite top and left entries. Their cached
  -- backwards maps are the positive exterior transports selected by lookup.
  have returned := faces.matching_closed sheet
  have positiveRoutes : faces.rightEntry.matching.forward (faces.bottomEntry.matching.forward sheet) =
      faces.topEntry.matching.backward (faces.leftEntry.matching.backward sheet) := by
    have moved := congrArg faces.leftEntry.matching.backward returned
    rewrite [faces.leftEntry.matching.backward_forward] at moved
    have movedAgain := congrArg faces.topEntry.matching.backward moved
    rewrite [faces.topEntry.matching.backward_forward] at movedAgain
    exact movedAgain
  change (lookup faces.rightEntry.first faces.rightEntry.last bank.entries).forward
      ((lookup faces.bottomEntry.first faces.bottomEntry.last bank.entries).forward sheet) =
    (lookup faces.topEntry.last faces.topEntry.first bank.entries).forward
      ((lookup faces.leftEntry.last faces.leftEntry.first bank.entries).forward sheet)
  rewrite [bottom, right, left, top]
  exact positiveRoutes

/-- Compose the same retained bank transports around the complete dyadically subdivided original cell exterior. -/
public def boundary (bank : EdgeBank mesh) : Fin.Bijection degree.value degree.value :=
  Transport.boundary (Transport.horizontalSubdivision bank.horizontal budget.depth)
    (Transport.verticalSubdivision bank.vertical budget.depth) cell.box

/-- The actual cached boundary applies bottom, right, inverse top and inverse left in their retained order. -/
public theorem boundary_forward (bank : EdgeBank mesh) (sheet : Fin degree.value) :
    bank.boundary.forward sheet =
      (Transport.verticalSubdivision bank.vertical budget.depth cell.box.xLower cell.box.yLower
        cell.box.yUpper).backward
        ((Transport.horizontalSubdivision bank.horizontal budget.depth cell.box.xLower cell.box.xUpper
          cell.box.yUpper).backward
          ((Transport.verticalSubdivision bank.vertical budget.depth cell.box.xUpper cell.box.yLower
            cell.box.yUpper).forward
            ((Transport.horizontalSubdivision bank.horizontal budget.depth cell.box.xLower cell.box.xUpper
              cell.box.yLower).forward sheet))) := by rfl

/-- Every original sheet returns after the actual retained ordinary-cell exterior transport.

The complete stored leaf spine supplies each local closing law. Four-child
composition retains every actual exterior subedge and cancels shared
transports through their same cached inverses; no boundary-closing
certificate is supplied by the constructor's caller.
-/
public theorem boundary_closed (bank : EdgeBank mesh) (sheet : Fin degree.value) :
    bank.boundary.forward sheet = sheet := by
  apply Transport.subdivided_boundary_closed bank.horizontal bank.vertical budget.depth cell.box
  intro leaf member
  have boxes : mesh.leaves.map (fun leaf => leaf.1.val) = PreparedBoxPartitions.cells budget.depth cell.box :=
    (congrArg (List.map (fun leaf => leaf.1.val)) mesh.leaves_eq).trans
      (mesh.vertices.faces_boxes mesh.atLeastTwo)
  have inBank := boxes.symm ▸ member
  rcases Map.mem_map.mp inBank with ⟨retained, included, same⟩
  exact same ▸ leaf_commutative bank retained included

/-- Every counterclockwise side of a retained leaf has its same original entry in that leaf's cached move spine. -/
theorem side_entry {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (edge : PreparedBoxBoundary.Edge)
    (side : PreparedBoxBoundary.Side leaf edge) :
    ∃ entry ∈ faces.edgeEntries, entry.key = edge := by
  rcases side with bottom | right | top | left
  · exact ⟨faces.bottomEntry, List.mem_cons_self, bottom.symm⟩
  · exact ⟨faces.rightEntry, List.mem_cons_of_mem _ List.mem_cons_self, right.symm⟩
  · exact ⟨faces.topEntry, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), top.symm⟩
  · exact ⟨faces.leftEntry,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), left.symm⟩

/-- Every counterclockwise side of an actual computed leaf has its same retained move entry in the complete bank.

The original stored leaf spine covers the computed rectangle word. Its
retained four-side entry spine supplies the same actual move occurrence.
-/
public theorem side_supported (bank : EdgeBank mesh) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) (edge : PreparedBoxBoundary.Edge)
    (side : PreparedBoxBoundary.Side leaf edge) : ∃ entry ∈ bank.entries, entry.key = edge := by
  have boxes : mesh.leaves.map (fun leaf => leaf.1.val) = PreparedBoxPartitions.cells budget.depth cell.box :=
    (congrArg (List.map (fun leaf => leaf.1.val)) mesh.leaves_eq).trans
      (mesh.vertices.faces_boxes mesh.atLeastTwo)
  have inBank := boxes.symm ▸ member
  rcases Map.mem_map.mp inBank with ⟨retained, present, same⟩
  rcases side_entry retained.2 edge (same.symm ▸ side) with ⟨entry, entryMember, key⟩
  exact ⟨entry, bank.entry_mem retained present entry entryMember, key⟩

/-- Every ordered exterior coordinate subedge is a same original bank entry in one of its two orientations. -/
public theorem exterior_supported (bank : EdgeBank mesh) (edge : PreparedBoxBoundary.Edge)
    (included : edge ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box) :
    ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge := by
  rcases PreparedBoxBoundary.boundaryEdges_supported budget.depth cell.box included with ⟨leaf, member, side⟩
  rcases side with forward | backward
  · rcases bank.side_supported member edge forward with ⟨entry, included, key⟩
    exact ⟨entry, included, .inl key⟩
  · rcases bank.side_supported member edge.swap backward with ⟨entry, included, key⟩
    have swapTwice : edge.swap.swap = edge := by cases edge; rfl
    exact ⟨entry, included,
      .inr ((congrArg Prod.swap key).trans swapTwice)⟩

/-- The actual coordinate key of a retained entry in its selected orientation. -/
@[expose] public def signedKey {vertices : Vertices budget} (entry : Entry vertices) (reversed : Bool) :
    PreparedBoxBoundary.Edge :=
  if reversed then entry.key.swap else entry.key

/-- Read an original entry's cached owner bijection in its selected traversal orientation. -/
@[expose] public def signedMatching {vertices : Vertices budget} (entry : Entry vertices) (reversed : Bool) :
    Fin.Bijection degree.value degree.value :=
  if reversed then entry.matching.reverse else entry.matching

namespace Entry

variable {vertices : Vertices budget}
  {otherAmbient : Box} {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherVertices : Vertices otherBudget}

/-- The source of either traversal orientation belongs to the same original coordinate bank. -/
public theorem signedFirstMember (entry : Entry vertices) (reversed : Bool) :
    (signedKey entry reversed).1 ∈ vertices.coordinates := by
  cases reversed with
  | false => exact entry.firstMember
  | true => exact entry.lastMember

/-- The target of either traversal orientation belongs to the same original coordinate bank. -/
public theorem signedLastMember (entry : Entry vertices) (reversed : Bool) :
    (signedKey entry reversed).2 ∈ vertices.coordinates := by
  cases reversed with
  | false => exact entry.lastMember
  | true => exact entry.firstMember

/-- Two original endpoint classifications and the opposite transport law for signed retained entries.

The entries may come from independently prepared cells and may use either
stored orientation. Both comparisons classify the actual cached fibres at
the same geometric endpoints. The retained law reads the original forward
or inverse bijections, preserving both input banks and their sheet labels.
-/
@[expose] public def OppositeComparison (first : Entry vertices) (firstReversed : Bool)
    (last : Entry otherVertices) (lastReversed : Bool)
    (opposite : signedKey last lastReversed = (signedKey first firstReversed).swap) : Type 1 :=
  Sigma.{1, 1} fun (source : Comparison
    (vertices.cachedAt (signedKey first firstReversed).1 (first.signedFirstMember firstReversed)).2.frame
    (otherVertices.cachedAt (signedKey first firstReversed).1
      (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
        (last.signedLastMember lastReversed) (congrArg Prod.snd opposite))).2.frame) =>
  Subtype.{2} fun (target : Comparison
    (vertices.cachedAt (signedKey first firstReversed).2 (first.signedLastMember firstReversed)).2.frame
    (otherVertices.cachedAt (signedKey first firstReversed).2
      (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
        (last.signedFirstMember lastReversed) (congrArg Prod.fst opposite))).2.frame) =>
    ∀ sheet, (signedMatching last lastReversed).forward
      (target.target ((signedMatching first firstReversed).forward sheet)) = source.target sheet

/-- Opposite signed entries undo their actual stored maps through the same retained endpoint classifications.

The four possible storage orientations reduce to the original same-direction
or reverse move comparisons. Reversed traversal consumes the cached inverse;
it constructs no replacement move and makes no new continuation request.
-/
public theorem matching_signed_reverse_comparison (first : Entry vertices) (firstReversed : Bool)
    (last : Entry otherVertices) (lastReversed : Bool) (atLeastTwo : 2 ≤ degree.value)
    (opposite : signedKey last lastReversed = (signedKey first firstReversed).swap)
    (source : Comparison
      (vertices.cachedAt (signedKey first firstReversed).1 (first.signedFirstMember firstReversed)).2.frame
      (otherVertices.cachedAt (signedKey first firstReversed).1
        (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
        (last.signedLastMember lastReversed) (congrArg Prod.snd opposite))).2.frame)
    (target : Comparison
      (vertices.cachedAt (signedKey first firstReversed).2 (first.signedLastMember firstReversed)).2.frame
      (otherVertices.cachedAt (signedKey first firstReversed).2
        (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
        (last.signedFirstMember lastReversed) (congrArg Prod.fst opposite))).2.frame)
    (sheet : Fin degree.value) :
    (signedMatching last lastReversed).forward
      (target.target ((signedMatching first firstReversed).forward sheet)) = source.target sheet := by
  cases firstReversed with
  | false =>
      cases lastReversed with
      | false =>
          exact first.matching_reverse_comparison last atLeastTwo
            (congrArg Prod.snd opposite).symm (congrArg Prod.fst opposite).symm source target sheet
      | true =>
          have agreed := first.matching_comparison last
            (congrArg Prod.snd opposite).symm (congrArg Prod.fst opposite).symm source target sheet
          exact (congrArg last.matching.backward agreed).trans (last.matching.backward_forward _)
  | true =>
      cases lastReversed with
      | false =>
          have agreed := first.matching_comparison last
            (congrArg Prod.fst opposite).symm (congrArg Prod.snd opposite).symm target source
            (first.matching.backward sheet)
          rewrite [first.matching.forward_backward] at agreed
          exact agreed.symm
      | true =>
          have agreed := first.matching_reverse_comparison last atLeastTwo
            (congrArg Prod.fst opposite).symm (congrArg Prod.snd opposite).symm target source
            (first.matching.backward sheet)
          rewrite [first.matching.forward_backward] at agreed
          exact (congrArg last.matching.backward agreed.symm).trans (last.matching.backward_forward _)

/-- Construct the endpoint classifications and opposite law for two original signed cache entries.

Only their geometric opposite-edge identity is supplied. Both complete
endpoint frame comparisons are materialized once from the retained fibres;
the original cell budgets and cached move maps prove their agreement.
-/
public def compareOpposite (first : Entry vertices) (firstReversed : Bool)
    (last : Entry otherVertices) (lastReversed : Bool) (atLeastTwo : 2 ≤ degree.value)
    (opposite : signedKey last lastReversed = (signedKey first firstReversed).swap) :
    first.OppositeComparison firstReversed last lastReversed opposite :=
  let source := Comparison.ofFrames
    (vertices.cachedAt (signedKey first firstReversed).1 (first.signedFirstMember firstReversed)).2.frame
    (otherVertices.cachedAt (signedKey first firstReversed).1
      (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
        (last.signedLastMember lastReversed) (congrArg Prod.snd opposite))).2.frame
  let target := Comparison.ofFrames
    (vertices.cachedAt (signedKey first firstReversed).2 (first.signedLastMember firstReversed)).2.frame
    (otherVertices.cachedAt (signedKey first firstReversed).2
      (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
        (last.signedFirstMember lastReversed) (congrArg Prod.fst opposite))).2.frame
  ⟨source, target,
    first.matching_signed_reverse_comparison firstReversed last lastReversed atLeastTwo opposite source target⟩

namespace OppositeComparison

variable {first : Entry vertices} {last : Entry otherVertices} {firstReversed lastReversed : Bool}
  {opposite : signedKey last lastReversed = (signedKey first firstReversed).swap}

/-- The original source endpoint classification compares both retained root programs at their actual opposite keys. -/
public def source_equivalent (comparison : first.OppositeComparison firstReversed last lastReversed opposite)
    (sheet : Fin degree.value) :
    NamedEquivalent (vertices.valueAt (signedKey first firstReversed).1
      (first.signedFirstMember firstReversed) sheet).name
      (otherVertices.valueAt (signedKey last lastReversed).2
        (last.signedLastMember lastReversed) (comparison.1.target sheet)).name := by
  have unchanged := otherVertices.valueAt_congr (congrArg Prod.snd opposite)
    (last.signedLastMember lastReversed)
    (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
      (last.signedLastMember lastReversed) (congrArg Prod.snd opposite)) (comparison.1.target sheet)
  exact Eq.ndrec (motive := fun target => NamedEquivalent
      (vertices.valueAt (signedKey first firstReversed).1 (first.signedFirstMember firstReversed) sheet).name target)
    (comparison.1.equivalent sheet) (congrArg CoherentNamed.name unchanged).symm

/-- The original target endpoint classification compares both retained root programs at their actual opposite keys. -/
public def target_equivalent (comparison : first.OppositeComparison firstReversed last lastReversed opposite)
    (sheet : Fin degree.value) :
    NamedEquivalent (vertices.valueAt (signedKey first firstReversed).2
      (first.signedLastMember firstReversed) sheet).name
      (otherVertices.valueAt (signedKey last lastReversed).1
        (last.signedFirstMember lastReversed) (comparison.2.val.target sheet)).name := by
  have unchanged := otherVertices.valueAt_congr (congrArg Prod.fst opposite)
    (last.signedFirstMember lastReversed)
    (Eq.ndrec (motive := fun point => point ∈ otherVertices.coordinates)
      (last.signedFirstMember lastReversed) (congrArg Prod.fst opposite)) (comparison.2.val.target sheet)
  exact Eq.ndrec (motive := fun target => NamedEquivalent
      (vertices.valueAt (signedKey first firstReversed).2 (first.signedLastMember firstReversed) sheet).name target)
    (comparison.2.val.equivalent sheet) (congrArg CoherentNamed.name unchanged).symm

end OppositeComparison

end Entry

/-- An original retained entry and its certified orientation at one supplied coordinate edge. -/
@[expose] public def SelectedEdge (entries : List (Entry mesh.vertices)) (edge : PreparedBoxBoundary.Edge) : Type 1 :=
  (entry : Entry mesh.vertices) × {reversed : Bool // entry ∈ entries ∧ signedKey entry reversed = edge}

/-- Select an original signed cache entry by exact endpoint comparison, preserving the same retained tail on misses. -/
public def selectEdge (edge : PreparedBoxBoundary.Edge) : (entries : List (Entry mesh.vertices)) →
    (∃ entry ∈ entries, entry.key = edge ∨ entry.key.swap = edge) → SelectedEdge entries edge
  | [], impossible => False.elim (by
      rcases impossible with ⟨entry, included, _⟩
      exact List.not_mem_nil included)
  | head :: tail, present =>
      if forward : head.key = edge then ⟨head, false, List.mem_cons_self, forward⟩
      else if backward : head.key.swap = edge then ⟨head, true, List.mem_cons_self, backward⟩
      else
        let selected := selectEdge edge tail (by
          rcases present with ⟨entry, included, key⟩
          rcases Membership.mem_cons.mp included with same | inTail
          · subst entry
            exact False.elim (key.elim forward backward)
          · exact ⟨entry, inTail, key⟩)
        ⟨selected.1, selected.2.val, List.mem_cons_of_mem _ selected.2.property.1, selected.2.property.2⟩

/-- The first accepted key position reads the exact original value returned by signed entry selection. -/
private theorem selectIndex_entry_eq (edge : PreparedBoxBoundary.Edge) :
    (entries : List (Entry mesh.vertices)) →
    (present : ∃ entry ∈ entries, entry.key = edge ∨ entry.key.swap = edge) →
    entries[(Search.selectIndex
      (fun entry : Entry mesh.vertices => entry.key = edge ∨ entry.key.swap = edge)
      entries present).val.val]'(Search.selectIndex
        (fun entry : Entry mesh.vertices => entry.key = edge ∨ entry.key.swap = edge)
        entries present).val.isLt = (selectEdge edge entries present).1
  | [], impossible => False.elim (by
      rcases impossible with ⟨entry, member, _⟩
      exact List.not_mem_nil member)
  | head :: tail, present => by
      unfold selectEdge SelectedEdge
      by_cases forward : head.key = edge
      · have accepted : head.key = edge ∨ head.key.swap = edge := .inl forward
        rewrite [Search.selectIndex, dite_eq_left accepted, dite_eq_left forward]
        rfl
      · by_cases backward : head.key.swap = edge
        · have accepted : head.key = edge ∨ head.key.swap = edge := .inr backward
          rewrite [Search.selectIndex, dite_eq_left accepted,
            dite_eq_right forward, dite_eq_left backward]
          rfl
        · have declined : ¬ (head.key = edge ∨ head.key.swap = edge) :=
            fun accepted => accepted.elim forward backward
          rewrite [Search.selectIndex, dite_eq_right declined,
            dite_eq_right forward, dite_eq_right backward]
          exact selectIndex_entry_eq edge tail _

/-- Locate the exact original value selected by signed key search in its same retained entry spine.

Only the original forward-or-backward key predicate is searched. The
readback identifies the complete selected Entry, including its original
Move and matching payload; it does not infer record identity from key
identity or select another root owner.
-/
public def selectedPosition (edge : PreparedBoxBoundary.Edge) (entries : List (Entry mesh.vertices))
    (present : ∃ entry ∈ entries, entry.key = edge ∨ entry.key.swap = edge) :
    {position : Fin entries.length // entries[position.val]'position.isLt =
      (selectEdge edge entries present).1} :=
  let selected := Search.selectIndex
    (fun entry : Entry mesh.vertices => entry.key = edge ∨ entry.key.swap = edge) entries present
  ⟨selected.val, selectIndex_entry_eq edge entries present⟩

/-- Materialize the original retained signed move entries in the complete geometric exterior's traversal order. -/
public def exteriorEntries (bank : EdgeBank mesh) : List (Entry mesh.vertices × Bool) :=
  (PreparedBoxBoundary.boundaryEdges budget.depth cell.box).attach.map fun edge =>
    let selected := selectEdge edge.val bank.entries (bank.exterior_supported edge.val edge.property)
    ⟨selected.1, selected.2.val⟩

/-- Erasing the move payloads recovers every original exterior subedge in its same order and orientation. -/
public theorem exteriorEntries_keys (bank : EdgeBank mesh) :
    bank.exteriorEntries.map (fun selected => signedKey selected.1 selected.2) =
      PreparedBoxBoundary.boundaryEdges budget.depth cell.box := by
  unfold exteriorEntries
  rewrite [Map.map_map]
  have readback :
      ((PreparedBoxBoundary.boundaryEdges budget.depth cell.box).attach.map fun edge =>
        signedKey (selectEdge edge.val bank.entries (bank.exterior_supported edge.val edge.property)).1
          (selectEdge edge.val bank.entries (bank.exterior_supported edge.val edge.property)).2.val) =
      (PreparedBoxBoundary.boundaryEdges budget.depth cell.box).attach.map Subtype.val :=
    Map.map_congr_left (fun edge _ =>
      (selectEdge edge.val bank.entries (bank.exterior_supported edge.val edge.property)).2.property.2)
  exact readback.trans (Data.List.attach_map_subtype_val _)

/-- Every selected exterior move remains a member of the same original complete edge bank. -/
public theorem exteriorEntries_mem (bank : EdgeBank mesh) (selected : Entry mesh.vertices × Bool)
    (included : selected ∈ bank.exteriorEntries) : selected.1 ∈ bank.entries := by
  rcases Map.mem_map.mp included with ⟨edge, _, same⟩
  subst selected
  exact (selectEdge edge.val bank.entries (bank.exterior_supported edge.val edge.property)).2.property.1

/-- Equal geometric requests preserve the complete original selected Entry under the same retained search. -/
private theorem selectEdge_entry_congr (entries : List (Entry mesh.vertices))
    {first last : PreparedBoxBoundary.Edge} (same : first = last)
    (firstPresent : ∃ entry ∈ entries, entry.key = first ∨ entry.key.swap = first)
    (lastPresent : ∃ entry ∈ entries, entry.key = last ∨ entry.key.swap = last) :
    (selectEdge first entries firstPresent).1 = (selectEdge last entries lastPresent).1 := by
  subst last
  rfl

/-- An actual retained exterior entry is the complete original first key selection at its own signed coordinate key.

The readback follows its original exterior map occurrence. Forward-first
selection and the whole Entry payload are retained, even when the complete
move bank contains several entries with the same geometric key.
-/
public theorem exteriorEntries_selected (bank : EdgeBank mesh)
    (selected : Entry mesh.vertices × Bool) (included : selected ∈ bank.exteriorEntries)
    (member : signedKey selected.1 selected.2 ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box) :
    (selectEdge (signedKey selected.1 selected.2) bank.entries
      (bank.exterior_supported _ member)).1 = selected.1 := by
  unfold exteriorEntries at included
  rcases Map.mem_map.mp included with ⟨edge, _edgeMember, same⟩
  subst selected
  exact selectEdge_entry_congr bank.entries
    (selectEdge edge.val bank.entries (bank.exterior_supported edge.val edge.property)).2.property.2
    (bank.exterior_supported _ member) (bank.exterior_supported edge.val edge.property)

/-- The selected original signed entry list is an exact closed coordinate path on the original exterior. -/
public theorem exteriorEntries_closed (bank : EdgeBank mesh) :
    Topology.Chain.PathBoundary.PathEndpoints Prod.fst Prod.snd
      (bank.exteriorEntries.map (fun selected => signedKey selected.1 selected.2))
      (Box.Gaussian.Corners.lowerLeft cell.box) (Box.Gaussian.Corners.lowerLeft cell.box) :=
  bank.exteriorEntries_keys.symm ▸ PreparedBoxBoundary.boundaryEdges_closed budget.depth cell.box

/-- The selected original signed entry list accounts for every one of the complete exterior's dyadic subedges. -/
public theorem exteriorEntries_length (bank : EdgeBank mesh) : bank.exteriorEntries.length = 4 * 2 ^ budget.depth := by
  have count := congrArg List.length bank.exteriorEntries_keys
  rewrite [Map.length_map] at count
  exact count.trans (PreparedBoxBoundary.boundaryEdges_length budget.depth cell.box)

/-- Folding the actual selected exterior occurrences returns every original sheet label.

The selected original moves read the same cached bank transports. Their
ordered coordinate word is the geometric exterior, whose subdivided
boundary action closes by the original stored leaf circuits.
-/
public theorem exteriorEntries_return (bank : EdgeBank mesh) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun selected : Entry mesh.vertices × Bool => signedMatching selected.1 selected.2)
      bank.exteriorEntries).forward sheet = sheet := by
  let step := fun edge : PreparedBoxBoundary.Edge => lookup edge.1 edge.2 bank.entries
  have retained : ∀ selected ∈ bank.exteriorEntries, ∀ label,
      (signedMatching selected.1 selected.2).forward label =
        (step (signedKey selected.1 selected.2)).forward label := by
    intro selected member label
    have included := bank.exteriorEntries_mem selected member
    rcases selected with ⟨entry, reversed⟩
    cases reversed with
    | false => exact (lookup_agrees entry label bank.entries included).symm
    | true => exact (lookup_reverse entry label bank.entries included).symm
  calc
    _ = (Fin.Bijection.along (fun selected => step (signedKey selected.1 selected.2))
        bank.exteriorEntries).forward sheet := Fin.Bijection.along_congr _ _ _ retained sheet
    _ = (Fin.Bijection.along step
        (bank.exteriorEntries.map (fun selected => signedKey selected.1 selected.2))).forward sheet :=
      (Fin.Bijection.along_map step _ _ sheet).symm
    _ = (Fin.Bijection.along step (PreparedBoxBoundary.boundaryEdges budget.depth cell.box)).forward sheet :=
      congrArg (fun edges => (Fin.Bijection.along step edges).forward sheet) bank.exteriorEntries_keys
    _ = bank.boundary.forward sheet :=
      Transport.along_boundary step budget.depth cell.box
        (fun edge label => lookup_opposite edge.1 edge.2 bank.entries label) sheet
    _ = sheet := bank.boundary_closed sheet

/-- Both coordinates of a supported oriented key occur in the same retained vertex bank. -/
private theorem supported_members (bank : EdgeBank mesh) (edge : PreparedBoxBoundary.Edge)
    (supported : ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge) :
    edge.1 ∈ mesh.vertices.coordinates ∧ edge.2 ∈ mesh.vertices.coordinates := by
  rcases supported with ⟨entry, _, same | same⟩
  · rewrite [← same]
    exact ⟨entry.firstMember, entry.lastMember⟩
  · rewrite [← same]
    exact ⟨entry.lastMember, entry.firstMember⟩

/-- Actual supported lookup agrees with any actual move on the same cached endpoint fibres. -/
private theorem lookup_eq_entry (bank : EdgeBank mesh) (entry : Entry mesh.vertices)
    (supported : ∃ original ∈ bank.entries, original.key = entry.key ∨ original.key.swap = entry.key)
    (sheet : Fin degree.value) :
    (lookup entry.first entry.last bank.entries).forward sheet = entry.matching.forward sheet := by
  rcases supported with ⟨original, included, same | same⟩
  · have first := congrArg Prod.fst same
    have last := congrArg Prod.snd same
    change original.first = entry.first at first
    change original.last = entry.last at last
    rewrite [← first, ← last]
    exact (lookup_agrees original sheet bank.entries included).trans
      (original.matching_eq entry mesh.atLeastTwo first last sheet)
  · have first := congrArg Prod.fst same
    have last := congrArg Prod.snd same
    change original.last = entry.first at first
    change original.first = entry.last at last
    rewrite [← first, ← last]
    exact (lookup_reverse original sheet bank.entries included).trans
      (original.matching_backward entry mesh.atLeastTwo first.symm last.symm sheet).symm

/-- Every supported signed edge inherits its actual stored move's original displacement payment. -/
private theorem supported_small (bank : EdgeBank mesh) (edge : PreparedBoxBoundary.Edge)
    (supported : ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge) (sheet : Fin degree.value) :
    Gaussian.Norm.Basic.normSq (polynomial.eval edge.1 - polynomial.eval edge.2) < budget.data.bound := by
  rcases supported with ⟨entry, _, forward | backward⟩
  · rewrite [← forward]
    have paid := entry.move.small sheet
    rewrite [(mesh.vertices.cachedAt entry.first entry.firstMember).2.bound sheet] at paid
    exact paid
  · rewrite [← backward]
    have paid := entry.move.small sheet
    rewrite [(mesh.vertices.cachedAt entry.first entry.firstMember).2.bound sheet] at paid
    exact (Gaussian.Norm.Bounds.normSq_sub_symm (polynomial.eval entry.last)
      (polynomial.eval entry.first)).trans_lt paid

/-- An actual supported word agrees with its anchored direct move under the anchor's whole-word image control.

Every intermediate cell fibre and table lookup is retained. The fixed
anchor belongs to its independent preparation budget; mixed-budget
triangles identify the original selected indices without requiring
pairwise image control in that anchor budget.
-/
public theorem along_comp_anchor
    {anchorAmbient : Box} {anchorStart anchorFinish parameter : Gaussian.Basic.Canonical}
    {anchorSegment : Geometry.ClearPath.ClearSegment polynomial anchorAmbient anchorStart anchorFinish}
    {anchorBudget : Segment.Budget anchorSegment degree}
    {parameterLower : anchorSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (bank : EdgeBank mesh) (anchor : Preparation.Budget.FibreAt anchorBudget parameter parameterLower)
    (admissible : Gaussian.Basic.Canonical → Prop)
    (lower : ∀ point, admissible point →
      anchorSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq (polynomial.eval point))
    (upper : ∀ point, admissible point → Gaussian.Norm.Basic.normSq (polynomial.eval point) ≤ anchorBudget.upper)
    (small : ∀ point, admissible point →
      Gaussian.Norm.Basic.normSq (parameter - polynomial.eval point) < anchorBudget.bound)
    (sourceUpper : Gaussian.Norm.Basic.normSq parameter ≤ budget.data.upper) :
    ∀ {edges : List PreparedBoxBoundary.Edge} {first last : Gaussian.Basic.Canonical},
      Topology.Chain.PathBoundary.PathEndpoints Prod.fst Prod.snd edges first last →
      (∀ edge ∈ edges, ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge) →
      (∀ edge ∈ edges, admissible edge.1 ∧ admissible edge.2) →
      (firstMember : first ∈ mesh.vertices.coordinates) → (lastMember : last ∈ mesh.vertices.coordinates) →
      admissible first → admissible last →
      (initial : Move anchor.frame (mesh.vertices.cachedAt first firstMember).2.frame) →
      (direct : Move anchor.frame (mesh.vertices.cachedAt last lastMember).2.frame) →
      ∀ sheet, (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries) edges).forward
        (initial.targetIndex sheet) = direct.targetIndex sheet
  | _, _, _, .nil _, _, _, _, _, _, _, initial, direct, sheet =>
      initial.targetIndex_eq mesh.atLeastTwo direct sheet
  | _, _, _, .cons tail, supported, contained, firstMember, lastMember, firstInside, lastInside,
      initial, direct, sheet => by
      have middleMember := (supported_members bank _ (supported _ List.mem_cons_self)).2
      have middleInside := (contained _ List.mem_cons_self).2
      let firstFibre := (mesh.vertices.cachedAt _ firstMember).2
      let middleFibre := (mesh.vertices.cachedAt _ middleMember).2
      let headMove := Move.ofFrames mesh.atLeastTwo firstFibre.frame middleFibre.frame firstFibre.separated
        (fun label => by
          rewrite [firstFibre.bound label]
          exact supported_small bank _ (supported _ List.mem_cons_self) label)
      let headEntry := Entry.ofMove _ _ firstMember middleMember headMove
      let toMiddle := Move.ofFrames mesh.atLeastTwo anchor.frame middleFibre.frame anchor.separated
        (fun label => by
          rewrite [anchor.bound label]
          exact small _ middleInside)
      have headSame := (lookup_eq_entry bank headEntry (supported _ List.mem_cons_self)
        (initial.targetIndex sheet)).trans (headEntry.matching_forward (initial.targetIndex sheet))
      have composed := Preparation.Budget.FibreAt.move_targetIndex_comp_independent anchor firstFibre middleFibre
        initial headMove toMiddle (lower _ middleInside) sourceUpper (upper _ firstInside) sheet
      have tailSame := along_comp_anchor bank anchor admissible lower upper small sourceUpper tail
        (fun edge member => supported edge (List.mem_cons_of_mem _ member))
        (fun edge member => contained edge (List.mem_cons_of_mem _ member))
        middleMember lastMember middleInside lastInside toMiddle direct sheet
      change (Fin.Bijection.along _ _).forward
        ((lookup _ _ bank.entries).forward (initial.targetIndex sheet)) = direct.targetIndex sheet
      exact (congrArg (Fin.Bijection.along _ _).forward (headSame.trans composed)).trans tailSame

/-- A controlled original segment subedge agrees with an actual supported cell-bank word under its endpoint comparisons.

The supplied word has the same geometric endpoints and stays in the
original subedge's parameter interval. Its actual stored moves retain the
cell's preparation, while the segment's original whole-subedge image
control anchors every mixed-budget comparison. All numerical ceilings and
floors follow from the original segment and cached cell containment.
-/
public theorem along_imageSmall_comparison
    {segmentAmbient : Box} {segmentStart segmentFinish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial segmentAmbient segmentStart segmentFinish}
    {segmentBudget : Segment.Budget segment degree}
    {left right : ClearSheetContinuation.Subdivision.Endpoint}
    (bank : EdgeBank mesh) (within : segment.WithinAmbient)
    (first : Segment.Budget.Fibre segmentBudget left) (last : Segment.Budget.Fibre segmentBudget right)
    (ordered : left.parameter ≤ right.parameter) (imageSmall : Segment.Budget.ImageSmall segmentBudget left right)
    (move : Move first.frame last.frame)
    {edges : List PreparedBoxBoundary.Edge}
    (path : Topology.Chain.PathBoundary.PathEndpoints Prod.fst Prod.snd edges
      (segment.pointAt left.parameter) (segment.pointAt right.parameter))
    (supported : ∀ edge ∈ edges, ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge)
    (contained : ∀ edge ∈ edges,
      (∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ edge.1 = segment.pointAt parameter) ∧
      (∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ edge.2 = segment.pointAt parameter))
    (firstMember : segment.pointAt left.parameter ∈ mesh.vertices.coordinates)
    (lastMember : segment.pointAt right.parameter ∈ mesh.vertices.coordinates)
    (source : Comparison first.frame (mesh.vertices.cachedAt _ firstMember).2.frame)
    (target : Comparison last.frame (mesh.vertices.cachedAt _ lastMember).2.frame) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries) edges).forward (source.target sheet) =
      target.target (move.targetIndex sheet) := by
  let admissible := fun point =>
    ∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ point = segment.pointAt parameter
  have lower : ∀ point, admissible point →
      segment.clearanceBound ≤ Gaussian.Norm.Basic.normSq (polynomial.eval point) := by
    intro point included
    rcases included with ⟨parameter, lower, upper, same⟩
    subst point
    exact segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter
      ⟨left.inside.1.trans lower, upper.trans right.inside.2⟩)
  have upper : ∀ point, admissible point →
      Gaussian.Norm.Basic.normSq (polynomial.eval point) ≤ segmentBudget.upper := by
    intro point included
    rcases included with ⟨parameter, lower, upper, same⟩
    subst point
    exact segmentBudget.parameter_upper within parameter ⟨left.inside.1.trans lower, upper.trans right.inside.2⟩
  have small : ∀ point, admissible point →
      Gaussian.Norm.Basic.normSq (polynomial.eval (segment.pointAt left.parameter) - polynomial.eval point) <
        segmentBudget.bound := by
    intro point included
    rcases included with ⟨parameter, lower, upper, same⟩
    subst point
    exact imageSmall parameter lower upper
  have firstInside : admissible (segment.pointAt left.parameter) := ⟨left.parameter, le_refl _, ordered, rfl⟩
  have lastInside : admissible (segment.pointAt right.parameter) := ⟨right.parameter, ordered, le_refl _, rfl⟩
  let initial := Move.ofFrames mesh.atLeastTwo first.frame (mesh.vertices.cachedAt _ firstMember).2.frame
    first.separated (fun label => by
      rewrite [first.bound label]
      exact small _ firstInside)
  let direct := Move.ofFrames mesh.atLeastTwo first.frame (mesh.vertices.cachedAt _ lastMember).2.frame
    first.separated (fun label => by
      rewrite [first.bound label]
      exact small _ lastInside)
  have sourceUpper := budget.parameterUpper (segment.pointAt left.parameter)
    (mesh.vertices.cachedAt _ firstMember).1
  have wordSame := along_comp_anchor bank first admissible lower upper small sourceUpper path supported contained
    firstMember lastMember firstInside lastInside initial direct sheet
  have initialSame := initial.stationary_targetIndex_comparison mesh.atLeastTwo source sheet
  have terminalSame := move.targetIndex_comparison mesh.atLeastTwo direct target sheet
  exact (congrArg (Fin.Bijection.along _ _).forward initialSame).symm.trans
    (wordSame.trans terminalSame.symm)

/-- The last coordinate of a supported nonempty actual path belongs to the same retained vertex bank. -/
private theorem supported_path_last (bank : EdgeBank mesh) :
    ∀ {edges : List PreparedBoxBoundary.Edge} {first last : Gaussian.Basic.Canonical},
      Topology.Chain.PathBoundary.PathEndpoints Prod.fst Prod.snd edges first last →
      (∀ edge ∈ edges, ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge) →
      edges ≠ [] → last ∈ mesh.vertices.coordinates := by
  intro edges first last path
  induction path with
  | nil => exact fun _ nonempty => (nonempty rfl).elim
  | @cons edge remaining last tail ih =>
      intro supported _
      cases remaining with
      | nil =>
          cases tail
          exact (supported_members bank _ (supported _ List.mem_cons_self)).2
      | cons next remaining =>
          exact ih (fun edge member => supported edge (List.mem_cons_of_mem _ member)) (by intro equal; cases equal)

/-- A retained complete trace agrees with the actual cell-bank action on its supported geometrically refined word.

Each original node keeps its same prepared endpoint fibres and actual move.
The same bank supplies every descendant word, and the intermediate frame
comparison is constructed at its actual shared endpoint. The original
whole-subedge image bounds pay every local comparison, so composing them
retains the complete stored trace's selected endpoint labels.
-/
public theorem along_trace_comparison
    {segmentAmbient : Box} {segmentStart segmentFinish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial segmentAmbient segmentStart segmentFinish}
    {segmentBudget : Segment.Budget segment degree}
    (bank : EdgeBank mesh) (within : segment.WithinAmbient) (extra : Nat) :
    ∀ {left : ClearSheetContinuation.Subdivision.Endpoint} {first : Segment.Budget.Fibre segmentBudget left}
      (trace : Segment.Budget.Trace segmentBudget left first),
      (∀ edge ∈ trace.refinedEdges extra,
        ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge) →
      (firstMember : segment.pointAt left.parameter ∈ mesh.vertices.coordinates) →
      (lastMember : segment.pointAt trace.endpoint.parameter ∈ mesh.vertices.coordinates) →
      (source : Comparison first.frame
        (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame) →
      (target : Comparison trace.lastFibre.frame
        (mesh.vertices.cachedAt (segment.pointAt trace.endpoint.parameter) lastMember).2.frame) →
      ∀ sheet, (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
        (trace.refinedEdges extra)).forward (source.target sheet) = target.target (trace.matching.forward sheet) := by
  intro left first trace
  induction trace with
  | nil left first =>
      intro _ firstMember _ source target sheet
      change source.target sheet = target.target ((Preparation.Budget.Trace.nil left first).matching.forward sheet)
      rewrite [Preparation.Budget.Trace.matching_nil]
      exact (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame.distinguish _ _
        ((source.equivalent sheet).symm.trans (target.equivalent sheet))
  | @cons left first next nextFibre ordered imageSmall move remaining ih =>
      intro supported firstMember lastMember source target sheet
      let word := segment.dyadicEdges extra left next
      have headSupported : ∀ edge ∈ word,
          ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge := by
        intro edge member
        exact supported edge (Membership.mem_append.mpr (.inl member))
      have tailSupported : ∀ edge ∈ (Segment.Budget.Trace.refinedEdges
      (segment := segment)
      remaining) extra,
          ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge := by
        intro edge member
        exact supported edge (Membership.mem_append.mpr (.inr member))
      have middleMember : segment.pointAt next.parameter ∈ mesh.vertices.coordinates :=
        supported_path_last bank (segment.dyadicEdges_endpoints extra left next)
        headSupported (segment.dyadicEdges_ne_nil extra left next)
      let middle : Comparison nextFibre.frame
          (mesh.vertices.cachedAt (segment.pointAt next.parameter) middleMember).2.frame :=
        Comparison.ofFrames nextFibre.frame
          (mesh.vertices.cachedAt (segment.pointAt next.parameter) middleMember).2.frame
      have headSame := bank.along_imageSmall_comparison (segment := segment) (segmentBudget := segmentBudget)
        within first nextFibre ordered imageSmall move
        (segment.dyadicEdges_endpoints extra left next) headSupported
        (fun _ member => segment.dyadicEdges_between extra left next ordered member)
        firstMember middleMember source middle sheet
      have tailSame := ih tailSupported middleMember lastMember middle target (move.targetIndex sheet)
      have expanded := Fin.Bijection.along_append (fun edge => lookup edge.1 edge.2 bank.entries)
        word ((Segment.Budget.Trace.refinedEdges
      (segment := segment)
      remaining) extra) (source.target sheet)
      change (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
        (word ++ (Segment.Budget.Trace.refinedEdges
      (segment := segment)
      remaining) extra)).forward (source.target sheet) = _
      rewrite [Preparation.Budget.Trace.matching_cons]
      exact expanded.trans ((congrArg
        (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries) ((Segment.Budget.Trace.refinedEdges
      (segment := segment)
      remaining) extra)).forward
        headSame).trans tailSame)

/-- The original endpoint-labelled transport agrees with its actual supported refined cell-bank word.

The source preparation's cached program agreements retain the original
sheet indices. The terminal comparison is the one already stored by the
transport; composing the same trace therefore compares the actual original
endpoint maps through the supplied endpoint-frame classifications.
-/
public theorem along_transport_comparison
    {segmentAmbient : Box} {segmentStart segmentFinish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial segmentAmbient segmentStart segmentFinish}
    {segmentBudget : Segment.Budget segment degree}
    {left right : ClearSheetContinuation.Subdivision.Endpoint}
    {first : Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree}
    {last : Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree}
    (bank : EdgeBank mesh) (within : segment.WithinAmbient) (extra : Nat)
    (transport : Segment.Budget.Transport segmentBudget left right first last)
    (supported : ∀ edge ∈ (Segment.Budget.Trace.refinedEdges
      (segment := segment)
      transport.trace) extra,
      ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge)
    (firstMember : segment.pointAt left.parameter ∈ mesh.vertices.coordinates)
    (lastMember : segment.pointAt right.parameter ∈ mesh.vertices.coordinates)
    (source : Comparison first.2.val
      (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame)
    (target : Comparison last.2.val
      (mesh.vertices.cachedAt (segment.pointAt right.parameter) lastMember).2.frame) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
      ((Segment.Budget.Trace.refinedEdges
      (segment := segment)
      transport.trace) extra)).forward (source.target sheet) =
        target.target (transport.matching.forward sheet) := by
  let preparedSource : Comparison transport.source.frame
      (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame :=
    Comparison.ofFrames transport.source.frame
      (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame
  let preparedTarget : Comparison transport.terminal.frame
      (mesh.vertices.cachedAt (segment.pointAt right.parameter) lastMember).2.frame :=
    Comparison.ofFrames transport.terminal.frame
      (mesh.vertices.cachedAt (segment.pointAt right.parameter) lastMember).2.frame
  have sourceSame : source.target sheet = preparedSource.target sheet :=
    (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame.distinguish _ _
      ((source.equivalent sheet).symm.trans
        ((transport.source_equivalent sheet).trans (preparedSource.equivalent sheet)))
  have targetSame : preparedTarget.target (transport.trace.matching.forward sheet) =
      target.target (transport.matching.forward sheet) :=
    (mesh.vertices.cachedAt (segment.pointAt right.parameter) lastMember).2.frame.distinguish _ _
      ((preparedTarget.equivalent (transport.trace.matching.forward sheet)).symm.trans
        ((transport.terminal_equivalent sheet).trans (target.equivalent (transport.matching.forward sheet))))
  have endpointSame : ∀ (endpoint : ClearSheetContinuation.Subdivision.Endpoint)
      (same : transport.trace.endpoint = endpoint)
      (member : segment.pointAt endpoint.parameter ∈ mesh.vertices.coordinates)
      (classification : Comparison (transport.trace.fibreAt endpoint same).frame
        (mesh.vertices.cachedAt (segment.pointAt endpoint.parameter) member).2.frame),
      (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
        ((Segment.Budget.Trace.refinedEdges
      (segment := segment)
      transport.trace) extra)).forward (preparedSource.target sheet) =
          classification.target (transport.trace.matching.forward sheet) := by
    intro endpoint same member classification
    cases same
    exact bank.along_trace_comparison within extra transport.trace supported
      firstMember member preparedSource classification sheet
  exact (congrArg (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries)
    ((Segment.Budget.Trace.refinedEdges
      (segment := segment)
      transport.trace) extra)).forward sourceSame).trans
    ((endpointSame right transport.endpoint lastMember preparedTarget).trans targetSame)

/-- A uniformly small box supplies a comparison move between its same retained cached endpoint fibres. -/
private def entryInBox (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) (box : Box)
    (paid : ∀ left right, box.Contains left → box.Contains right →
      Gaussian.Norm.Basic.normSq (polynomial.eval left - polynomial.eval right) < budget.data.bound)
    (first last : Gaussian.Basic.Canonical) (firstMember : first ∈ vertices.coordinates)
    (lastMember : last ∈ vertices.coordinates) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Entry vertices :=
  let firstFibre := (vertices.cachedAt first firstMember).2
  let lastFibre := (vertices.cachedAt last lastMember).2
  let move := Move.ofFrames atLeastTwo firstFibre.frame lastFibre.frame firstFibre.separated (fun sheet => by
    rewrite [firstFibre.bound sheet]
    exact paid first last firstInside lastInside)
  Entry.ofMove first last firstMember lastMember move

/-- An actual retained finite path inside one uniformly small box agrees with its direct cached-fibre move.

Every coordinate occurrence is supported by the original move table. A
comparison triangle identifies each head-plus-tail route with the direct
route, retaining the original endpoint frames and actual word action.
-/
private theorem along_eq_move_in_box (bank : EdgeBank mesh) (box : Box)
    (paid : ∀ left right, box.Contains left → box.Contains right →
      Gaussian.Norm.Basic.normSq (polynomial.eval left - polynomial.eval right) < budget.data.bound) :
    ∀ {edges : List PreparedBoxBoundary.Edge} {first last : Gaussian.Basic.Canonical},
      Topology.Chain.PathBoundary.PathEndpoints Prod.fst Prod.snd edges first last →
      (∀ edge ∈ edges, ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge) →
      (∀ edge ∈ edges, box.Contains edge.1 ∧ box.Contains edge.2) →
      (firstMember : first ∈ mesh.vertices.coordinates) → (lastMember : last ∈ mesh.vertices.coordinates) →
      box.Contains first → box.Contains last →
      (direct : Move (mesh.vertices.cachedAt first firstMember).2.frame
        (mesh.vertices.cachedAt last lastMember).2.frame) →
      ∀ sheet, (Fin.Bijection.along (fun edge => lookup edge.1 edge.2 bank.entries) edges).forward sheet =
        direct.targetIndex sheet
  | _, _, _, .nil _, _, _, _, _, _, _, direct, sheet =>
      (direct.stationary_targetIndex mesh.atLeastTwo sheet).symm
  | _, _, _, .cons tail, supported, inside, firstMember, lastMember, firstInside, lastInside, direct, sheet => by
      have middleMember := (supported_members bank _ (supported _ List.mem_cons_self)).2
      have middleInside := (inside _ List.mem_cons_self).2
      let firstEntry := entryInBox mesh.vertices mesh.atLeastTwo box paid _ _ firstMember middleMember
        firstInside middleInside
      let lastEntry := entryInBox mesh.vertices mesh.atLeastTwo box paid _ _ middleMember lastMember
        middleInside lastInside
      let reverse := entryInBox mesh.vertices mesh.atLeastTwo box paid _ _ lastMember firstMember lastInside firstInside
      change (Fin.Bijection.along _ _).forward ((lookup _ _ bank.entries).forward sheet) = direct.targetIndex sheet
      have headSame := (lookup_eq_entry bank firstEntry (supported _ List.mem_cons_self) sheet).trans
        (firstEntry.matching_forward sheet)
      have tailSame := along_eq_move_in_box bank box paid tail
        (fun edge member => supported edge (List.mem_cons_of_mem _ member))
        (fun edge member => inside edge (List.mem_cons_of_mem _ member))
        middleMember lastMember middleInside lastInside lastEntry.move (firstEntry.move.targetIndex sheet)
      have composed := Preparation.Budget.FibreAt.targetIndex_comp
        (mesh.vertices.cachedAt _ firstMember).2 (mesh.vertices.cachedAt _ middleMember).2
        (mesh.vertices.cachedAt _ lastMember).2 mesh.atLeastTwo firstEntry.move lastEntry.move direct reverse.move sheet
      exact (congrArg (Fin.Bijection.along _ _).forward headSame).trans (tailSame.trans composed)

/-- Transport an actual retained move along exact equalities of its same source and target frames. -/
private def castMove {firstValue lastValue : Gaussian.Basic.Canonical}
    {firstNonzero : firstValue ≠ 0} {lastNonzero : lastValue ≠ 0}
    {first newFirst : Frame firstNonzero degree} {last newLast : Frame lastNonzero degree}
    (firstEq : newFirst = first) (lastEq : newLast = last) (move : Move first last) : Move newFirst newLast := by
  cases firstEq
  cases lastEq
  exact move

/-- Exact endpoint-frame transport retains every original move row's selected target index. -/
private theorem castMove_targetIndex {firstValue lastValue : Gaussian.Basic.Canonical}
    {firstNonzero : firstValue ≠ 0} {lastNonzero : lastValue ≠ 0}
    {first newFirst : Frame firstNonzero degree} {last newLast : Frame lastNonzero degree}
    (firstEq : newFirst = first) (lastEq : newLast = last) (move : Move first last) (sheet : Fin degree.value) :
    (castMove firstEq lastEq move).targetIndex sheet = move.targetIndex sheet := by
  cases firstEq
  cases lastEq
  rfl

namespace Entry

/-- Retain an original coarse move on the same preserved endpoint fibres of its actual refined mesh.

Both coordinates and the complete cached bijection are retained. Exact
lookup laws transport the original move to the refined bank's same endpoint
frames; this operation performs no continuation, classification or inverse
search and supplies its original selected-index certificate.
-/
public def withDepthFloor (entry : Entry mesh.vertices) (floor : Nat) : Entry (mesh.withDepthFloor floor).vertices := by
  let firstMember := mesh.withDepthFloor_member floor entry.firstMember
  let lastMember := mesh.withDepthFloor_member floor entry.lastMember
  have firstEq := congrArg (fun fibre : PointFibre budget entry.first =>
    (show Frame (mesh.vertices.cachedAt entry.first entry.firstMember).2.original.1 degree from fibre.2.frame))
    (mesh.withDepthFloor_cachedAt floor entry.first entry.firstMember)
  have lastEq := congrArg (fun fibre : PointFibre budget entry.last =>
    (show Frame (mesh.vertices.cachedAt entry.last entry.lastMember).2.original.1 degree from fibre.2.frame))
    (mesh.withDepthFloor_cachedAt floor entry.last entry.lastMember)
  let move := castMove firstEq lastEq entry.move
  exact ⟨entry.first, entry.last, firstMember, lastMember, move, entry.matching, fun sheet =>
    (entry.matching_forward sheet).trans (castMove_targetIndex firstEq lastEq entry.move sheet).symm⟩

/-- Transporting an original coarse entry retains its exact original source coordinate. -/
public theorem withDepthFloor_first (entry : Entry mesh.vertices) (floor : Nat) :
    (entry.withDepthFloor floor).first = entry.first := by rfl

/-- Transporting an original coarse entry retains its exact original target coordinate. -/
public theorem withDepthFloor_last (entry : Entry mesh.vertices) (floor : Nat) :
    (entry.withDepthFloor floor).last = entry.last := by rfl

/-- Transporting an original coarse entry retains its same complete cached bijection without another inverse search. -/
public theorem withDepthFloor_matching (entry : Entry mesh.vertices) (floor : Nat) :
    (entry.withDepthFloor floor).matching = entry.matching := by rfl

end Entry

/-- Either orientation of an actual computed leaf side reads an original entry of the same retained complete bank. -/
private theorem side_supported_either (bank : EdgeBank mesh) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) (edge : PreparedBoxBoundary.Edge)
    (side : PreparedBoxBoundary.Side leaf edge ∨ PreparedBoxBoundary.Side leaf edge.swap) :
    ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge := by
  rcases side with forward | backward
  · rcases bank.side_supported member edge forward with ⟨entry, included, same⟩
    exact ⟨entry, included, .inl same⟩
  · rcases bank.side_supported member edge.swap backward with ⟨entry, included, same⟩
    exact ⟨entry, included, .inr ((congrArg Prod.swap same).trans (by cases edge; rfl))⟩

/-- Every original horizontal descendant side is supported by the actual complete bank at the summed depth. -/
public theorem horizontal_supported_of_leaf (bank : EdgeBank mesh) (depth extra : Nat)
    (depthEq : budget.depth = depth + extra) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (top : Bool) {edge : PreparedBoxBoundary.Edge}
    (included : edge ∈ PreparedBoxBoundary.horizontalEdges extra leaf.xLower leaf.xUpper
      (if top then leaf.yUpper else leaf.yLower)) :
    ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge := by
  rcases PreparedBoxBoundary.horizontalEdges_supported extra leaf top included with ⟨part, partMember, side⟩
  have retained : part ∈ PreparedBoxPartitions.cells budget.depth cell.box :=
    depthEq.symm ▸ PreparedBoxPartitions.mem_cells_add member partMember
  apply side_supported_either bank retained edge
  rcases side with same | same
  · exact .inl (.inl same)
  · rewrite [same]
    exact .inr (.inr (.inr (.inl rfl)))

/-- Every original vertical descendant side is supported by the actual complete bank at the summed depth. -/
public theorem vertical_supported_of_leaf (bank : EdgeBank mesh) (depth extra : Nat)
    (depthEq : budget.depth = depth + extra) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (right : Bool) {edge : PreparedBoxBoundary.Edge}
    (included : edge ∈ PreparedBoxBoundary.verticalEdges extra (if right then leaf.xUpper else leaf.xLower)
      leaf.yLower leaf.yUpper) :
    ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge := by
  rcases PreparedBoxBoundary.verticalEdges_supported extra leaf right included with ⟨part, partMember, side⟩
  have retained : part ∈ PreparedBoxPartitions.cells budget.depth cell.box :=
    depthEq.symm ▸ PreparedBoxPartitions.mem_cells_add member partMember
  apply side_supported_either bank retained edge
  rcases side with same | same
  · exact .inl (.inr (.inl same))
  · rewrite [same]
    exact .inr (.inr (.inr (.inr rfl)))

/-- The actual horizontal subedge transports of an original leaf's refinement retain its same coarse endpoint labels.

The fine bank belongs to the actual cache-preserving mesh refinement.
Its complete ordered descendant side uses the same retained endpoint
fibres as the original coarse side. Original leaf payment supplies every
comparison move, so no transport agreement or numerical bound is supplied.
-/
public theorem horizontal_refinement (bank : EdgeBank mesh) (extra : Nat)
    (fine : EdgeBank (mesh.withDepthFloor (budget.depth + extra))) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision fine.horizontal extra leaf.xLower leaf.xUpper
      (if top then leaf.yUpper else leaf.yLower)).forward sheet =
        (bank.horizontal leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet := by
  let height := if top then leaf.yUpper else leaf.yLower
  let first : Gaussian.Basic.Canonical := ⟨leaf.xLower, height⟩
  let last : Gaussian.Basic.Canonical := ⟨leaf.xUpper, height⟩
  have coarseSupport := horizontal_supported_of_leaf bank budget.depth 0 rfl member top
    (show (first, last) ∈ PreparedBoxBoundary.horizontalEdges 0 leaf.xLower leaf.xUpper height from
      List.mem_cons_self)
  have coarseMembers := supported_members bank (first, last) coarseSupport
  have coarseInside := PreparedBoxBoundary.horizontalEdges_contains 0 leaf top
    (show (first, last) ∈ PreparedBoxBoundary.horizontalEdges 0 leaf.xLower leaf.xUpper height from
      List.mem_cons_self)
  let paid := fun left right leftInside rightInside => budget.leaf_movement_small member
    (left := left) (right := right) leftInside rightInside
  let coarseEntry := entryInBox mesh.vertices mesh.atLeastTwo leaf paid first last coarseMembers.1 coarseMembers.2
    coarseInside.1 coarseInside.2
  let fineEntry := coarseEntry.withDepthFloor (budget.depth + extra)
  have depthEq := budget.withDepthFloor_depth_of_le (budget.depth + extra) (Nat.le_add_right _ _)
  have pathSame := along_eq_move_in_box fine leaf paid
    (PreparedBoxBoundary.horizontalEdges_endpoints extra leaf.xLower leaf.xUpper height)
    (fun edge included => horizontal_supported_of_leaf fine budget.depth extra depthEq member top included)
    (fun edge included => PreparedBoxBoundary.horizontalEdges_contains extra leaf top included)
    fineEntry.firstMember fineEntry.lastMember coarseInside.1 coarseInside.2 fineEntry.move sheet
  have fineAlong := Transport.along_horizontal
    (fun edge => lookup edge.1 edge.2 fine.entries) extra leaf.xLower leaf.xUpper height sheet
  have retained := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
    (coarseEntry.withDepthFloor_matching (budget.depth + extra))
  have coarseSame := lookup_eq_entry bank coarseEntry coarseSupport sheet
  exact fineAlong.symm.trans (pathSame.trans ((fineEntry.matching_forward sheet).symm.trans
    (retained.trans coarseSame.symm)))

/-- The actual vertical subedge transports of an original leaf's refinement retain its same coarse endpoint labels.

The ordered bottom-to-top descendant word is supported by the actual
refined mesh's original retained moves. Its endpoint fibres and coarse
classification remain the same original caches; the original leaf's
movement payment constructs the whole finite-path comparison internally.
-/
public theorem vertical_refinement (bank : EdgeBank mesh) (extra : Nat)
    (fine : EdgeBank (mesh.withDepthFloor (budget.depth + extra))) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision fine.vertical extra (if right then leaf.xUpper else leaf.xLower)
      leaf.yLower leaf.yUpper).forward sheet =
        (bank.vertical (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet := by
  let horizontal := if right then leaf.xUpper else leaf.xLower
  let first : Gaussian.Basic.Canonical := ⟨horizontal, leaf.yLower⟩
  let last : Gaussian.Basic.Canonical := ⟨horizontal, leaf.yUpper⟩
  have coarseSupport := vertical_supported_of_leaf bank budget.depth 0 rfl member right
    (show (first, last) ∈ PreparedBoxBoundary.verticalEdges 0 horizontal leaf.yLower leaf.yUpper from
      List.mem_cons_self)
  have coarseMembers := supported_members bank (first, last) coarseSupport
  have coarseInside := PreparedBoxBoundary.verticalEdges_contains 0 leaf right
    (show (first, last) ∈ PreparedBoxBoundary.verticalEdges 0 horizontal leaf.yLower leaf.yUpper from
      List.mem_cons_self)
  let paid := fun left right leftInside rightInside => budget.leaf_movement_small member
    (left := left) (right := right) leftInside rightInside
  let coarseEntry := entryInBox mesh.vertices mesh.atLeastTwo leaf paid first last coarseMembers.1 coarseMembers.2
    coarseInside.1 coarseInside.2
  let fineEntry := coarseEntry.withDepthFloor (budget.depth + extra)
  have depthEq := budget.withDepthFloor_depth_of_le (budget.depth + extra) (Nat.le_add_right _ _)
  have pathSame := along_eq_move_in_box fine leaf paid
    (PreparedBoxBoundary.verticalEdges_endpoints extra horizontal leaf.yLower leaf.yUpper)
    (fun edge included => vertical_supported_of_leaf fine budget.depth extra depthEq member right included)
    (fun edge included => PreparedBoxBoundary.verticalEdges_contains extra leaf right included)
    fineEntry.firstMember fineEntry.lastMember coarseInside.1 coarseInside.2 fineEntry.move sheet
  have fineAlong := Transport.along_vertical
    (fun edge => lookup edge.1 edge.2 fine.entries) extra horizontal leaf.yLower leaf.yUpper sheet
  have retained := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
    (coarseEntry.withDepthFloor_matching (budget.depth + extra))
  have coarseSame := lookup_eq_entry bank coarseEntry coarseSupport sheet
  exact fineAlong.symm.trans (pathSame.trans ((fineEntry.matching_forward sheet).symm.trans
    (retained.trans coarseSame.symm)))

/-- The complete horizontal exterior sides preserve every original sheet label through the actual retained refinement.

Grouping the finer side at the original coarse depth keeps every actual
subedge in order. Each retained coarse leaf supplies its constructed side
comparison at the same original endpoint labels.
-/
public theorem horizontal_exterior_refinement (bank : EdgeBank mesh) (extra : Nat)
    (fine : EdgeBank (mesh.withDepthFloor (budget.depth + extra))) (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision fine.horizontal (budget.depth + extra) cell.box.xLower cell.box.xUpper
      (if top then cell.box.yUpper else cell.box.yLower)).forward sheet =
        (Transport.horizontalSubdivision bank.horizontal budget.depth cell.box.xLower cell.box.xUpper
          (if top then cell.box.yUpper else cell.box.yLower)).forward sheet :=
  (Transport.horizontalSubdivision_add fine.horizontal budget.depth extra _ _ _ sheet).trans
    (Transport.horizontalSubdivision_eq_of_cells _ bank.horizontal budget.depth cell.box
      (fun _ member side label => bank.horizontal_refinement extra fine member side label) top sheet)

/-- The complete vertical exterior sides preserve every original sheet label through the actual retained refinement.

The original bottom-to-top occurrence order is retained while its finer
subedges are grouped by coarse leaf. Every intermediate classification is
compared through the same actual cached endpoint frames and move banks.
-/
public theorem vertical_exterior_refinement (bank : EdgeBank mesh) (extra : Nat)
    (fine : EdgeBank (mesh.withDepthFloor (budget.depth + extra))) (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision fine.vertical (budget.depth + extra)
      (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet =
        (Transport.verticalSubdivision bank.vertical budget.depth (if right then cell.box.xUpper else cell.box.xLower)
          cell.box.yLower cell.box.yUpper).forward sheet :=
  (Transport.verticalSubdivision_add fine.vertical budget.depth extra _ _ _ sheet).trans
    (Transport.verticalSubdivision_eq_of_cells _ bank.vertical budget.depth cell.box
      (fun _ member side label => bank.vertical_refinement extra fine member side label) right sheet)

/-- The actual complete refined exterior has the same ordered transport action as its original coarse exterior.

All four complete side transports are compared through their actual cached
fibres. The reversed top and left use those same stored inverse bijections,
so the original counterclockwise composition is preserved independently of
the separately established closing laws.
-/
public theorem boundary_refinement (bank : EdgeBank mesh) (extra : Nat)
    (fine : EdgeBank (mesh.withDepthFloor (budget.depth + extra))) (sheet : Fin degree.value) :
    fine.boundary.forward sheet = bank.boundary.forward sheet := by
  have depthEq := budget.withDepthFloor_depth_of_le (budget.depth + extra) (Nat.le_add_right _ _)
  have selectedDepth := congrArg (fun depth =>
    (Transport.boundary (Transport.horizontalSubdivision fine.horizontal depth)
      (Transport.verticalSubdivision fine.vertical depth) cell.box).forward sheet) depthEq
  exact selectedDepth.trans (Transport.boundary_congr _ _ _ _ cell.box
    (bank.horizontal_exterior_refinement extra fine) (bank.vertical_exterior_refinement extra fine) sheet)

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
