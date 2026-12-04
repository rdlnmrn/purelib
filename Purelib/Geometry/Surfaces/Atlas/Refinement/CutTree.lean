module

public import Purelib.Geometry.Rational.Box.Polynomial.Integral.Subdivision.Boundary
public import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Integration.Partition.Unit.Chain
public import Purelib.Integration.Partition.Affine
import Purelib.Geometry.Rational.Box.Subdivision.Sewing
public import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Fin
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

/-! # Locate a retained physical preimage in the actual integral cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.Gaussian.Corners
  (sideStart sideFinish sideParameter sideParameter_start sideParameter_finish sideParameter_strict_of_proper
    SameSideSupport)
open Purelib.Integration.Partition
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Partition.Unit (Normalized)
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

variable {source : Canonical → Rational} {box : Box} {parent : CachedProgram}

/-- Count every actual terminal occurrence in the original first-child, last-child order. -/
@[expose] public def leafCount : {box : Box} → {parent : CachedProgram} → CutTree source box parent → Nat
  | _, _, .leaf _ => 1
  | _, _, .split _ _ _ _ first last => first.leafCount + last.leafCount

/-- Read the exact box and integration program at a bounded original terminal position. -/
@[expose] public def leafAt :
    {box : Box} → {parent : CachedProgram} → (tree : CutTree source box parent) →
      Fin tree.leafCount → Box × CachedProgram
  | box, _, .leaf program, _ => (box, program)
  | _, _, .split _ _ _ _ first last, position => addCases first.leafAt last.leafAt position

/-- Read a directed original side as bounded terminal occurrences in the actual cut tree.

The order is the retained side traversal. The first and last child rows
lift indices into their disjoint original terminal banks, even when the
two native boxes have equal coordinates.
-/
@[expose] public def exteriorLeafSlots :
    {box : Box} → {parent : CachedProgram} → (tree : CutTree source box parent) →
      (side : Fin 4) → List (Fin tree.leafCount × Fin 4)
  | _, _, .leaf _, side => [((0 : Fin 1), side)]
  | _, _, .split cut _ _ _ first last, side =>
    (cut.exterior side).flatMap fun piece =>
      Fin.cases
        ((first.exteriorLeafSlots piece.2).map fun leaf => (Fin.castAdd last.leafCount leaf.1, leaf.2))
        (Fin.cases ((last.exteriorLeafSlots piece.2).map fun leaf =>
          (Fin.natAdd first.leafCount leaf.1, leaf.2)) Fin.elim0) piece.1

/-- A terminal piece keeps the original directed side code and the exact native supporting line. -/
public theorem exteriorLeafSlots_support (tree : CutTree source box parent) (side : Fin 4)
    (leaf : Fin tree.leafCount × Fin 4) (member : leaf ∈ tree.exteriorLeafSlots side) :
    leaf.2 = side ∧ SameSideSupport box (tree.leafAt leaf.1).1 side := by
  induction tree generalizing side with
  | leaf program =>
    exact ⟨congrArg Prod.snd (Membership.mem_singleton.mp member), SameSideSupport.refl _ _⟩
  | split cut rootMeaning firstMeaning lastMeaning first last firstRead lastRead =>
    let before := fun slot : Fin first.leafCount × Fin 4 => (Fin.castAdd last.leafCount slot.1, slot.2)
    let after := fun slot : Fin last.leafCount × Fin 4 => (Fin.natAdd first.leafCount slot.1, slot.2)
    let rows : Fin 2 × Fin 4 → List (Fin (first.leafCount + last.leafCount) × Fin 4) := fun piece =>
      Fin.cases ((first.exteriorLeafSlots piece.2).map before)
        (Fin.cases ((last.exteriorLeafSlots piece.2).map after) Fin.elim0) piece.1
    let native : Fin (first.leafCount + last.leafCount) → Box :=
      fun slot => ((CutTree.split cut rootMeaning firstMeaning lastMeaning first last).leafAt slot).1
    have held : leaf ∈ (cut.exterior side).flatMap rows := member
    obtain ⟨piece, root, inside⟩ := Flatten.mem_flatMap.mp held
    have inherited := cut.exterior_sameSideSupport side piece root
    have child : leaf.2 = piece.2 ∧ SameSideSupport (cut.child piece.1) (native leaf.1) piece.2 := by
      let goal := fun index => leaf ∈ rows (index, piece.2) →
        leaf.2 = piece.2 ∧ SameSideSupport (cut.child index) (native leaf.1) piece.2
      have left : goal 0 := by
        intro found
        obtain ⟨slot, selected, exactLeaf⟩ := Map.mem_map.mp found
        obtain ⟨code, support⟩ := firstRead _ _ selected
        refine ⟨(congrArg Prod.snd exactLeaf).symm.trans code, ?_⟩
        have readback : native (before slot).1 = (first.leafAt slot.1).1 :=
          congrArg Prod.fst (addCases_left first.leafAt last.leafAt slot.1)
        exact (readback.symm.trans (congrArg (fun p => native p.1) exactLeaf)) ▸ support
      have right : goal 1 := by
        intro found
        obtain ⟨slot, selected, exactLeaf⟩ := Map.mem_map.mp found
        obtain ⟨code, support⟩ := lastRead _ _ selected
        refine ⟨(congrArg Prod.snd exactLeaf).symm.trans code, ?_⟩
        have readback : native (after slot).1 = (last.leafAt slot.1).1 :=
          congrArg Prod.fst (addCases_right first.leafAt last.leafAt slot.1)
        exact (readback.symm.trans (congrArg (fun p => native p.1) exactLeaf)) ▸ support
      exact (Fin.cases (motive := goal) left
        (Fin.cases (motive := fun index => goal index.succ) right
          (fun impossible => nomatch impossible)) piece.1) inside
    exact ⟨child.1.trans inherited.1, inherited.2.trans (inherited.1 ▸ child.2)⟩

/-- The original leaf occurrence has the same directed side code as its ancestor. -/
public theorem exteriorLeafSlots_code (tree : CutTree source box parent) (side : Fin 4)
    (leaf : Fin tree.leafCount × Fin 4) (member : leaf ∈ tree.exteriorLeafSlots side) : leaf.2 = side :=
  (tree.exteriorLeafSlots_support side leaf member).1

/-- Read the exact native box and the original side of a selected terminal occurrence. -/
@[expose] public def exteriorLeafPiece (tree : CutTree source box parent) (leaf : Fin tree.leafCount × Fin 4) :
    Box × Fin 4 :=
  ((tree.leafAt leaf.1).1, leaf.2)

/-- Mapping entries after traversing the actual child rows preserves their concatenation. -/
private theorem map_rows {Item Piece Reading : Type} (read : Piece → Reading) (rows : Item → List Piece)
    (items : List Item) : (items.flatMap rows).map read = items.flatMap (fun item => (rows item).map read) := by
  induction items with
  | nil => rfl
  | cons item rest continued =>
    rw [Flatten.flatMap_cons, Flatten.flatMap_cons, Map.map_append, continued]

/-- Reading actual bounded exterior leaf slots returns the original ordered native side pieces. -/
public theorem exteriorLeafSlots_pieces (tree : CutTree source box parent) (side : Fin 4) :
    (tree.exteriorLeafSlots side).map tree.exteriorLeafPiece = tree.exteriorPieces side := by
  induction tree generalizing side with
  | leaf program => rfl
  | split cut rootMeaning firstMeaning lastMeaning first last firstRead lastRead =>
    let read : Fin (first.leafCount + last.leafCount) × Fin 4 → Box × Fin 4 :=
      (CutTree.split cut rootMeaning firstMeaning lastMeaning first last).exteriorLeafPiece
    let before := fun slot : Fin first.leafCount × Fin 4 => (Fin.castAdd last.leafCount slot.1, slot.2)
    let after := fun slot : Fin last.leafCount × Fin 4 => (Fin.natAdd first.leafCount slot.1, slot.2)
    let rows : Fin 2 × Fin 4 → List (Fin (first.leafCount + last.leafCount) × Fin 4) := fun piece =>
      Fin.cases ((first.exteriorLeafSlots piece.2).map before)
        (Fin.cases ((last.exteriorLeafSlots piece.2).map after) Fin.elim0) piece.1
    let target : Fin 2 × Fin 4 → List (Box × Fin 4) := fun piece =>
      Fin.cases (first.exteriorPieces piece.2) (Fin.cases (last.exteriorPieces piece.2) Fin.elim0) piece.1
    have row (piece : Fin 2 × Fin 4) : (rows piece).map read = target piece := by
      let goal := fun index => (rows (index, piece.2)).map read = target (index, piece.2)
      have left : goal 0 := by
        change ((first.exteriorLeafSlots piece.2).map before).map read = first.exteriorPieces piece.2
        rw [Map.map_map, ← firstRead piece.2]
        apply Map.map_congr_left
        intro slot _
        obtain ⟨index, edge⟩ := slot
        apply congrArg (fun leaf : Box × CachedProgram => (leaf.1, edge))
        exact addCases_left _ _ index
      have right : goal 1 := by
        change ((last.exteriorLeafSlots piece.2).map after).map read = last.exteriorPieces piece.2
        rw [Map.map_map, ← lastRead piece.2]
        apply Map.map_congr_left
        intro slot _
        obtain ⟨index, edge⟩ := slot
        apply congrArg (fun leaf : Box × CachedProgram => (leaf.1, edge))
        exact addCases_right _ _ index
      exact Fin.cases (motive := goal) left
        (Fin.cases (motive := fun index => goal index.succ) right (fun impossible => nomatch impossible)) piece.1
    calc
      _ = ((cut.exterior side).flatMap rows).map read := rfl
      _ = (cut.exterior side).flatMap (fun piece => (rows piece).map read) := map_rows read rows _
      _ = _ := Flatten.flatMap_congr_direct _ _ _ (fun piece _ => row piece)

/-- The literal terminal slots preserve both full original endpoints and every native join. -/
public theorem exteriorLeafSlots_path (tree : CutTree source box parent) (side : Fin 4) :
    PathEndpoints (fun leaf => sideStart (tree.exteriorLeafPiece leaf).1 leaf.2)
      (fun leaf => sideFinish (tree.exteriorLeafPiece leaf).1 leaf.2)
      (tree.exteriorLeafSlots side) (sideStart box side) (sideFinish box side) := by
  have transfer (slots : List (Fin tree.leafCount × Fin 4)) {start finish : Canonical}
      (path : PathEndpoints (fun piece : Box × Fin 4 => sideStart piece.1 piece.2)
        (fun piece => sideFinish piece.1 piece.2) (slots.map tree.exteriorLeafPiece) start finish) :
      PathEndpoints (fun leaf => sideStart (tree.exteriorLeafPiece leaf).1 leaf.2)
        (fun leaf => sideFinish (tree.exteriorLeafPiece leaf).1 leaf.2) slots start finish := by
    induction slots generalizing start with
    | nil => exact (PathEndpoints.nil start).castFinish path.nil_eq
    | cons head rest next =>
      exact (PathEndpoints.cons (next path.cons_tail)).castStart path.cons_start.symm
  apply transfer
  rw [tree.exteriorLeafSlots_pieces side]
  exact tree.exteriorPieces_path side

/-- Read the retained side program from its original bounded terminal cell and side. -/
public theorem sidePrograms_exteriorLeafSlots {horizontal vertical : Sparse Rational 2}
    (tree : CutTree source box parent)
    (boundaries : (nativeBox : Box) → PolynomialBoundary nativeBox horizontal vertical) (side : Fin 4) :
    (tree.sidePrograms boundaries side).1 =
      (tree.exteriorLeafSlots side).map (fun leaf => (boundaries (tree.leafAt leaf.1).1).sideProgram leaf.2) := by
  let read := fun piece : Box × Fin 4 => (boundaries piece.1).sideProgram piece.2
  calc
    _ = (tree.exteriorPieces side).map read := tree.sidePrograms_exteriorPieces boundaries side
    _ = ((tree.exteriorLeafSlots side).map tree.exteriorLeafPiece).map read :=
      congrArg (fun pieces => pieces.map read) (tree.exteriorLeafSlots_pieces side).symm
    _ = _ := Map.map_map read tree.exteriorLeafPiece _

/-- Read the exact clock interval of one terminal side from its endpoints on the original parent side.

The parent uses its directed unit clock, so top and left are read in
their original descending coordinates. No cut placement or normalization
is recomputed.
-/
@[expose] public def exteriorLeafInterval (tree : CutTree source box parent) (side : Fin 4)
    (leaf : Fin tree.leafCount × Fin 4) : Interval :=
  let piece := tree.exteriorLeafPiece leaf
  ⟨sideParameter box side (sideStart piece.1 piece.2), sideParameter box side (sideFinish piece.1 piece.2)⟩

/-- The original directed leaf point is the same native parent point under its retained affine clock.

The exact bounded leaf slot determines its native side. The result
keeps that side and maps the supplied local time through the interval
read from the same original endpoints.
-/
public theorem exteriorLeafPoint (tree : CutTree source box parent) (proper : box.Proper)
    (side : Fin 4) (leaf : Fin tree.leafCount × Fin 4) (member : leaf ∈ tree.exteriorLeafSlots side)
    (time : Rational) :
    (tree.leafAt leaf.1).1.sidePoint leaf.2 time =
      box.sidePoint side (Affine.sourceParameter (tree.exteriorLeafInterval side leaf) time) := by
  obtain ⟨code, support⟩ := tree.exteriorLeafSlots_support side leaf member
  let point := (tree.leafAt leaf.1).1
  let clock := tree.exteriorLeafInterval side leaf
  have readStart : clock.start = sideParameter box side (sideStart point side) :=
    congrArg (fun edge => sideParameter box side (sideStart point edge)) code
  have readFinish : clock.finish = sideParameter box side (sideFinish point side) :=
    congrArg (fun edge => sideParameter box side (sideFinish point edge)) code
  change point.sidePoint leaf.2 time = box.sidePoint side (clock.start + (clock.finish - clock.start) * time)
  rw [code, readStart, readFinish, _root_.mul_comm _ time]
  exact support.sidePoint proper time

/-- The exact clocks of the original terminal sides chain from zero to one on a proper parent. -/
public theorem exteriorLeafIntervals_chain (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4) :
    Interval.Chain 0 1 ((tree.exteriorLeafSlots side).map (tree.exteriorLeafInterval side)) := by
  have clocks {slots : List (Fin tree.leafCount × Fin 4)} {start finish : Canonical}
      (path : PathEndpoints (fun leaf => sideStart (tree.exteriorLeafPiece leaf).1 leaf.2)
        (fun leaf => sideFinish (tree.exteriorLeafPiece leaf).1 leaf.2) slots start finish) :
      Interval.Chain (sideParameter box side start) (sideParameter box side finish)
        (slots.map (tree.exteriorLeafInterval side)) := by
    induction path with
    | nil point => exact .nil _
    | cons tail next => exact .cons next
  have full := clocks (tree.exteriorLeafSlots_path side)
  rw [sideParameter_start, sideParameter_finish _ proper] at full
  exact full

/-- The actual terminal sides of a proper cut tree provide its exact normalized parent-side clock partition.

The retained exact intervals come from the same original bounded leaf and
side occurrences. Each selected terminal box is proper, so all interval
lengths are strictly positive and the directed clock can be reused directly
by a common-refinement constructor.
-/
public def exteriorLeafPartition (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4)
    (leafProper : ∀ leaf ∈ tree.exteriorLeafSlots side, (tree.leafAt leaf.1).1.Proper) :
    { value : Normalized // value.intervals = (tree.exteriorLeafSlots side).map (tree.exteriorLeafInterval side) } :=
  Normalized.ofChain _ (tree.exteriorLeafIntervals_chain proper side) (by
    intro interval member
    obtain ⟨leaf, retained, original⟩ := Map.mem_map.mp member
    rw [← original]
    have code := tree.exteriorLeafSlots_code side leaf retained
    change sideParameter box side (sideStart (tree.leafAt leaf.1).1 leaf.2) <
      sideParameter box side (sideFinish (tree.leafAt leaf.1).1 leaf.2)
    rw [code]
    exact sideParameter_strict_of_proper box (tree.leafAt leaf.1).1 proper (leafProper leaf retained) side)

/-- The exact terminal box is contained in its original ancestor box in the same coordinates. -/
public theorem leaf_refines (tree : CutTree source box parent) (slot : Fin tree.leafCount) :
    (tree.leafAt slot).1.Refines box := by
  induction tree with
  | leaf program => exact refines_refl _
  | split cut _ _ _ first last firstHeld lastHeld =>
    rcases addCases_split slot with ⟨index, rfl⟩ | ⟨index, rfl⟩
    · change (addCases first.leafAt last.leafAt (Fin.castAdd last.leafCount index)).1.Refines _
      rw [addCases_left]
      exact (firstHeld index).trans (cut.child_refines 0)
    · change (addCases first.leafAt last.leafAt (Fin.natAdd first.leafCount index)).1.Refines _
      rw [addCases_right]
      exact (lastHeld index).trans (cut.child_refines 1)

/-- A point strictly inside a terminal box remains strictly inside its original ancestor. -/
public theorem leaf_strict_parent (tree : CutTree source box parent) (slot : Fin tree.leafCount)
    {point : Canonical} (inside : (tree.leafAt slot).1.StrictContains point) : box.StrictContains point :=
  let original := tree.leaf_refines slot
  ⟨original.1.trans_lt inside.1, inside.2.1.trans_le original.2.1,
    original.2.2.1.trans_lt inside.2.2.1, inside.2.2.2.trans_le original.2.2.2⟩

/-- Distinct original terminal occurrences have disjoint strict native interiors. -/
public theorem strict_leaf_unique (tree : CutTree source box parent) (first last : Fin tree.leafCount)
    (point : Canonical) (firstInside : (tree.leafAt first).1.StrictContains point)
    (lastInside : (tree.leafAt last).1.StrictContains point) : first = last := by
  induction tree with
  | leaf program =>
    exact (by decide +kernel : ∀ first last : Fin 1, first = last) first last
  | split cut _ _ _ left right leftUnique rightUnique =>
    rcases addCases_split first with ⟨firstInLeft, rfl⟩ | ⟨firstInRight, rfl⟩
    · change (addCases left.leafAt right.leafAt (Fin.castAdd right.leafCount firstInLeft)).1.StrictContains
        point at firstInside
      rw [addCases_left] at firstInside
      rcases addCases_split last with ⟨lastInLeft, rfl⟩ | ⟨lastInRight, rfl⟩
      · change (addCases left.leafAt right.leafAt (Fin.castAdd right.leafCount lastInLeft)).1.StrictContains
          point at lastInside
        rw [addCases_left] at lastInside
        exact congrArg (Fin.castAdd right.leafCount) (leftUnique _ _ firstInside lastInside)
      · change (addCases left.leafAt right.leafAt (Fin.natAdd left.leafCount lastInRight)).1.StrictContains
          point at lastInside
        rw [addCases_right] at lastInside
        have same := cut.strict_index_unique point 0 1
          (left.leaf_strict_parent firstInLeft firstInside) (right.leaf_strict_parent lastInRight lastInside)
        exact ((show (0 : Fin 2) ≠ 1 by decide +kernel) same).elim
    · change (addCases left.leafAt right.leafAt (Fin.natAdd left.leafCount firstInRight)).1.StrictContains
        point at firstInside
      rw [addCases_right] at firstInside
      rcases addCases_split last with ⟨lastInLeft, rfl⟩ | ⟨lastInRight, rfl⟩
      · change (addCases left.leafAt right.leafAt (Fin.castAdd right.leafCount lastInLeft)).1.StrictContains
          point at lastInside
        rw [addCases_left] at lastInside
        have same := cut.strict_index_unique point 0 1
          (left.leaf_strict_parent lastInLeft lastInside) (right.leaf_strict_parent firstInRight firstInside)
        exact ((show (0 : Fin 2) ≠ 1 by decide +kernel) same).elim
      · change (addCases left.leafAt right.leafAt (Fin.natAdd left.leafCount lastInRight)).1.StrictContains
          point at lastInside
        rw [addCases_right] at lastInside
        exact congrArg (Fin.natAdd left.leafCount) (rightUnique _ _ firstInside lastInside)

/-- Locate an original parameter by following the actual cut decisions down to an original leaf.

At each cut the existing closed-child locator chooses the first interval
on the cut. The returned finite position reads the same original terminal
box and program, and the original parameter remains literally unchanged.
-/
public def locate :
    {box : Box} → {parent : CachedProgram} → (tree : CutTree source box parent) →
      (point : Canonical) → box.Contains point →
      {slot : Fin tree.leafCount // (tree.leafAt slot).1.Contains point}
  | _, _, .leaf _, _, inside => ⟨(0 : Fin 1), inside⟩
  | _, _, .split cut _ _ _ first last, point, inside => by
    let child := cut.locate point inside
    if zero : child.val = 0 then
      let selected := first.locate point (zero ▸ child.property)
      refine ⟨Fin.castAdd last.leafCount selected.val, ?_⟩
      change (addCases first.leafAt last.leafAt (Fin.castAdd last.leafCount selected.val)).1.Contains point
      rw [addCases_left]
      exact selected.property
    else
      have one : child.val = 1 :=
        ((by decide +kernel : ∀ index : Fin 2, index = 0 ∨ index = 1) child.val).resolve_left zero
      let selected := last.locate point (one ▸ child.property)
      refine ⟨Fin.natAdd first.leafCount selected.val, ?_⟩
      change (addCases first.leafAt last.leafAt (Fin.natAdd first.leafCount selected.val)).1.Contains point
      rw [addCases_right]
      exact selected.property

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

namespace Purelib.Geometry.Surfaces.Atlas

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates (CutTree)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

universe u v

variable {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
  {position : Fin faceCount → Point Rational → Ambient} {regions : Fin faceCount → Ambient → Prop}
  {cellFace : Cell → Fin faceCount} {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}
  {source : Cell → Canonical → Rational} {programs : Cell → CachedProgram}

/-- One retained original atlas cell together with a bounded occurrence in its actual cut tree. -/
public abbrev CutTreeCell (trees : ∀ cell, CutTree (source cell) (boxes cell) (programs cell)) :=
  Σ cell : Cell, Fin (trees cell).leafCount

/-- Enumerate the same original atlas word followed by the cut-tree leaf order within each original cell. -/
public def cutTreeWord (word : List Cell) (trees : ∀ cell, CutTree (source cell) (boxes cell) (programs cell)) :
    List (CutTreeCell trees) :=
  word.flatMap fun cell => List.ofFn (fun place : Fin (trees cell).leafCount => ⟨cell, place⟩)

variable (trees : ∀ cell, CutTree (source cell) (boxes cell) (programs cell))

/-- Locate the exact saved physical preimage in the same actual tree used to compare the area programs.

The refined point retains its original preimage parameter, physical map,
assigned face and root occurrence. The new index is the bounded leaf
returned by following the original cuts from that cell.
-/
public def CellPreimage.cutTree {face : Fin faceCount} {ambient : Ambient}
    (saved : CellPreimage position cellFace boxes maps word face ambient) :
    CellPreimage position (fun child : CutTreeCell trees => cellFace child.1)
      (fun child => ((trees child.1).leafAt child.2).1) (fun child => maps child.1)
      (cutTreeWord word trees) face ambient :=
  let selected := (trees saved.1).locate ⟨saved.2.val.x, saved.2.val.y⟩ saved.2.property.2.2.1
  let member := Flatten.mem_flatMap.mpr ⟨saved.1, saved.2.property.1,
    OfFn.Basic.mem_ofFn.mpr ⟨selected.val, rfl⟩⟩
  ⟨⟨saved.1, selected.val⟩, saved.2.val, member, saved.2.property.2.1, selected.property,
    saved.2.property.2.2.2.1, saved.2.property.2.2.2.2⟩

/-- Repeated cuts preserve the exact original cell and parameter of the retained preimage. -/
public theorem CellPreimage.cutTree_original {face : Fin faceCount} {ambient : Ambient}
    (saved : CellPreimage position cellFace boxes maps word face ambient) :
    (saved.cutTree trees).1.1 = saved.1 ∧ (saved.cutTree trees).2.val = saved.2.val := ⟨rfl, rfl⟩

/-- Transport physical coverage through any finite cut tree at each original cell. -/
public def CellCoverage.cutTree (original : CellCoverage position regions cellFace boxes maps word) :
    CellCoverage position regions (fun child : CutTreeCell trees => cellFace child.1)
      (fun child => ((trees child.1).leafAt child.2).1) (fun child => maps child.1)
      (cutTreeWord word trees) :=
  fun face ambient inside => (original face ambient inside).cutTree trees

/-- The refined coverage reads the original physical query once and follows that exact preimage's tree. -/
public theorem CellCoverage.cutTree_at (original : CellCoverage position regions cellFace boxes maps word)
    (face : Fin faceCount) (ambient : Ambient) (inside : regions face ambient) :
    original.cutTree trees face ambient inside = (original face ambient inside).cutTree trees := (rfl)

/-- A retained leaf occurrence certifies the membership of its original atlas cell. -/
private theorem cutTreeRoot_mem {child : CutTreeCell trees} (member : child ∈ cutTreeWord word trees) :
    child.1 ∈ word := by
  obtain ⟨ancestor, inWord, inLeaves⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨_, exactLeaf⟩ := OfFn.Basic.mem_ofFn.mp inLeaves
  exact congrArg Sigma.fst exactLeaf ▸ inWord

/-- Each original bounded terminal box remains in the same original physical region. -/
public theorem CellImages.cutTree (original : CellImages position regions cellFace boxes maps word) :
    CellImages position regions (fun child : CutTreeCell trees => cellFace child.1)
      (fun child => ((trees child.1).leafAt child.2).1) (fun child => maps child.1)
      (cutTreeWord word trees) := by
  intro child member point inside
  exact original child.1 (cutTreeRoot_mem trees member) point (((trees child.1).leaf_refines child.2).contains inside)

/-- Actual descendant images remain disjoint in each face when the original chart family was disjoint and injective. -/
public theorem CellDisjoint.cutTree [DecidableEq Cell] (original : CellDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word) :
    CellDisjoint position (fun child : CutTreeCell trees => cellFace child.1)
      (fun child => ((trees child.1).leafAt child.2).1) (fun child => maps child.1) (cutTreeWord word trees) := by
  rintro ⟨first, left⟩ firstMember ⟨last, right⟩ lastMember different sameFace
    firstPoint firstInside firstDefined lastPoint lastInside lastDefined same
  have firstRoot := (trees first).leaf_strict_parent left firstInside
  have lastRoot := (trees last).leaf_strict_parent right lastInside
  by_cases equal : first = last
  · subst last
    have sameParameter := injective first (cutTreeRoot_mem trees firstMember) firstPoint lastPoint
      firstRoot firstDefined lastRoot lastDefined same
    subst lastPoint
    have sameIndex := (trees first).strict_leaf_unique left right _ firstInside lastInside
    exact different (congrArg (Sigma.mk first) sameIndex)
  · exact original first (cutTreeRoot_mem trees firstMember) last (cutTreeRoot_mem trees lastMember) equal sameFace
      firstPoint firstRoot firstDefined lastPoint lastRoot lastDefined same

end Purelib.Geometry.Surfaces.Atlas
