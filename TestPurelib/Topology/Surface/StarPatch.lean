module
-- Kernel decisions reduce the original private worker of the retained take values.
import all Init.Data.List.Impl

public import TestPurelib.Topology.Surface.Cube
public import Purelib.Topology.Surface.Triangulation.StarPatch
import Purelib.Topology.Surface.Word.Selection

/-!
# Three- and four-star original cube regions

The actual shared original cells are zero, four and twelve. The complete
bounded cell and face predicates are kernel-checked against the original
cube incidence, before the library computes each new ordered frontier.
Further regions attach two-cell proper contiguous arcs, with each actual
old/new cut cached before their outer boundaries and schedules are derived.
-/

public section

namespace TestPurelib.Topology.Surface.StarPatch

open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation.StarPatch
open scoped Purelib.Topology.Surface.Triangulation.StarPatch

/-- Every original cube vertex retains its same exhaustive closed link. -/
theorem closed : ∀ vertex : Fin 8, (Cube.orders vertex).closed = true := by decide

/-- The first retained original shared cell joins cube vertices zero and two. -/
@[expose] def firstCell : Fin Cube.owner.internalEdges.length := ⟨0, by decide⟩

/-- The next retained original shared cell joins cube vertices zero and one. -/
@[expose] def secondCell : Fin Cube.owner.internalEdges.length := ⟨4, by decide⟩

/-- The third retained original shared cell joins cube vertices zero and four. -/
@[expose] def thirdCell : Fin Cube.owner.internalEdges.length := ⟨12, by decide⟩

/-- The original zero-star is the initial geometric patch, with no prescribed outer-boundary equality. -/
@[expose] def first := Triangulation.StarPatch.single (surface := Cube.surface) 0 (closed 0)

/-- The original two-star attachment has no additional original cell or face contact. -/
theorem firstAttachment : Attachment Cube.surface [0] firstCell false := by decide

/-- Compute the actual two-star frontier by sewing its retained original shared occurrence. -/
@[expose] def two := attach first firstCell false firstAttachment

/-- Adding original vertex one to the original zero/two region meets only shared cell four and its two faces. -/
theorem secondAttachment : Attachment Cube.surface [2, 0] secondCell true := by decide

/-- Compute a genuine three-star original cube patch and its ordered outer frontier. -/
@[expose] def three := attach two.2 secondCell true secondAttachment

/-- Adding original vertex four to the original zero/two/one region meets only cell twelve and its two faces. -/
theorem thirdAttachment : Attachment Cube.surface [1, 2, 0] thirdCell true := by decide

/-- Compute a genuine four-star original cube patch from the same original incidence and proper attachments. -/
@[expose] def four := attach three.2 thirdCell true thirdAttachment

/-- The three-star shelling derives exactly its original positive vertex occurrences in contraction order. -/
theorem three_occurrences : three.2.schedule.occurrences = [(1, false), (2, false), (0, false)] :=
  three.2.schedule_occurrences

/-- The four-star shelling derives exactly its four original positive vertex occurrences. -/
theorem four_occurrences : four.2.schedule.occurrences = [(4, false), (1, false), (2, false), (0, false)] :=
  four.2.schedule_occurrences

/-- The three-star region swallows precisely its two selected original internal cells. -/
theorem three_internal : three.2.internalCells = [secondCell, firstCell] := rfl

/-- The four-star region swallows precisely the same three retained original internal cells. -/
theorem four_internal : four.2.internalCells = [thirdCell, secondCell, firstCell] := rfl

/-- Every signed original cell is on the computed three-star frontier exactly when it separates that vertex region. -/
theorem three_frontier (letter : Word.SignedWord.SignedGenerator Cube.owner.internalEdges.length) :
    letter ∈ three.1 ↔ Frontier Cube.surface [1, 2, 0] letter := three.2.frontier letter

/-- Every signed original cell is on the computed four-star frontier exactly when it separates that vertex region. -/
theorem four_frontier (letter : Word.SignedWord.SignedGenerator Cube.owner.internalEdges.length) :
    letter ∈ four.1 ↔ Frontier Cube.surface [4, 1, 2, 0] letter := four.2.frontier letter

/-- The entire third-star intersection with the old region consists of the actual original faces one and four. -/
theorem second_faces (face : Fin 12) :
    (Touches (owner := Cube.owner) [1] face ∧ Touches (owner := Cube.owner) [2, 0] face) ↔
      face = 1 ∨ face = 4 :=
  (secondAttachment.face_intersection face).trans
    (Iff.intro (fun member => member.symm) (fun member => member.symm))

/-- The entire fourth-star intersection with the old region consists of original faces five and eight. -/
theorem third_faces (face : Fin 12) :
    (Touches (owner := Cube.owner) [4] face ∧ Touches (owner := Cube.owner) [1, 2, 0] face) ↔
      face = 5 ∨ face = 8 := by
  exact (thirdAttachment.face_intersection face).trans
    (Iff.intro (fun member => member.symm) (fun member => member.symm))

/-- The entire third-star original cell intersection is exactly its retained original shared cell four. -/
theorem second_cells (cell : Fin Cube.owner.internalEdges.length) :
    (∃ reversed : Bool, inner Cube.surface ⟨cell, reversed⟩ = 1 ∧ outer Cube.surface ⟨cell, reversed⟩ ∈ [2, 0]) ↔
      cell = secondCell := secondAttachment.cell_intersection cell

/-- The entire fourth-star original cell intersection is exactly its retained original shared cell twelve. -/
theorem third_cells (cell : Fin Cube.owner.internalEdges.length) :
    (∃ reversed : Bool, inner Cube.surface ⟨cell, reversed⟩ = 4 ∧ outer Cube.surface ⟨cell, reversed⟩ ∈ [1, 2, 0]) ↔
      cell = thirdCell := thirdAttachment.cell_intersection cell

/-- Adding original vertex three along edge zero/three also meets the old region at a different original cell. -/
theorem additional_cell_rejected :
    ¬ CellContact Cube.surface [2, 0] (⟨2, by decide⟩ : Fin Cube.owner.internalEdges.length) true := by decide

/-- That excluded attachment also meets an extra original face, so a single-cell shelling cannot silently admit it. -/
theorem additional_face_rejected :
    ¬ FaceContact Cube.surface [2, 0] (⟨2, by decide⟩ : Fin Cube.owner.internalEdges.length) true := by decide

namespace ArcRegions

open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Triangulation.Contraction

/-- Retain a literal original zero-star block cut so the later shared two-cell arcs do not cross its anchor. -/
@[expose] def firstCut := Selection.WordBlock.cut (starWord Cube.surface 0 (closed 0) false) 2 4

/-- Begin the same original zero-star at that actual rotated original face anchor. -/
@[expose] def first := Triangulation.StarPatch.rotated (surface := Cube.surface) 0 (closed 0) firstCut.2.rotation

/-- Add the same original vertex two under its already checked single-cell contact. -/
@[expose] def two := attach first firstCell false firstAttachment

/-- Compute and retain the old region's actual contiguous shared two-cell block exactly once. -/
@[expose] def oldCut := Selection.WordBlock.cut two.1 5 2

/-- Compute and retain the actual new three-star's complementary block exactly once. -/
@[expose] def newCut := Selection.WordBlock.cut (starWord Cube.surface 3 (closed 3) false) 1 2

/-- The original shared arc has the ordered cell-one and cell-two occurrences in their actual orientations. -/
theorem old_shared : oldCut.1 = [⟨⟨1, by decide⟩, true⟩, ⟨⟨2, by decide⟩, false⟩] := by decide

/-- Adding original vertex three has exactly the shared arc's original cell and face contacts. -/
theorem checked : ArcAttachment Cube.surface [2, 0] 3 oldCut.1 := by decide

/-- The retained new-star cut has the exact reverse old shared arc as its cyclic outside pieces. -/
theorem aligned : newCut.2.after ++ newCut.2.before = SignedWord.reverse oldCut.1 := by decide

/-- Sew the actual two-cell arc, computing the original three-star region's outer boundary. -/
@[expose] def three := attachArc two.2 3 checked oldCut.2 newCut.2 (by decide) (by decide) aligned

/-- The actual three-star contraction contains exactly its three selected positive original vertices. -/
theorem three_occurrences : three.2.schedule.occurrences = [(3, false), (2, false), (0, false)] :=
  three.2.schedule_occurrences

/-- The region swallows three original cells, including both retained shared-arc occurrences. -/
theorem three_internal : three.2.internalCells = [⟨1, by decide⟩, ⟨2, by decide⟩, firstCell] := by decide

/-- Every original oriented occurrence lies on the computed outer boundary exactly when it separates the region. -/
theorem three_frontier (letter : SignedWord.SignedGenerator Cube.owner.internalEdges.length) :
    letter ∈ three.1 ↔ Frontier Cube.surface [3, 2, 0] letter := three.2.frontier letter

/-- The computed three-star boundary has these exact eight ordered original signed occurrences. -/
theorem three_boundary : three.1 =
    [⟨⟨11, by decide⟩, false⟩, ⟨⟨12, by decide⟩, false⟩, ⟨⟨16, by decide⟩, false⟩,
      ⟨⟨13, by decide⟩, true⟩, ⟨⟨14, by decide⟩, false⟩, ⟨⟨15, by decide⟩, false⟩,
      ⟨⟨3, by decide⟩, true⟩, ⟨⟨4, by decide⟩, false⟩] := by decide

/-- The entire original face intersection is exactly the three parents along the actual proper shared arc. -/
theorem faces (face : Fin 12) :
    (Touches (owner := Cube.owner) [3] face ∧ Touches (owner := Cube.owner) [2, 0] face) ↔
      face = 0 ∨ face = 1 ∨ face = 7 := by
  revert face
  decide

/-- The entire original bounded-cell intersection consists precisely of original cells one and two. -/
theorem cells (cell : Fin Cube.owner.internalEdges.length) :
    (∃ reversed : Bool, inner Cube.surface ⟨cell, reversed⟩ = 3 ∧ outer Cube.surface ⟨cell, reversed⟩ ∈ [2, 0]) ↔
      cell = ⟨1, by decide⟩ ∨ cell = ⟨2, by decide⟩ := by
  revert cell
  decide

/-- Retain the next actual old two-cell block at its computed original frontier positions. -/
@[expose] def fourthOldCut := Selection.WordBlock.cut three.1 6 2

/-- Retain the same original one-star's proper complement from its actual original cyclic cut. -/
@[expose] def fourthNewCut := Selection.WordBlock.cut (starWord Cube.surface 1 (closed 1) false) 1 2

/-- The fresh original one-star meets the entire old region only along this new actual proper two-cell arc. -/
theorem fourthChecked : ArcAttachment Cube.surface [3, 2, 0] 1 fourthOldCut.1 := by decide

/-- The next retained new-star cut has the exact reversed old shared arc as its original outside pieces. -/
theorem fourthAligned : fourthNewCut.2.after ++ fourthNewCut.2.before = SignedWord.reverse fourthOldCut.1 := by decide

/-- Compute a four-star original region through two successive genuine two-cell proper-arc attachments. -/
@[expose] def four := attachArc three.2 1 fourthChecked fourthOldCut.2 fourthNewCut.2
  (by decide) (by decide) fourthAligned

/-- The four-star contraction derives its actual selected positive original occurrence chain. -/
theorem four_occurrences : four.2.schedule.occurrences = [(1, false), (3, false), (2, false), (0, false)] :=
  four.2.schedule_occurrences

/-- The four-star region swallows every retained shared cell, including the two new original cells three and four. -/
theorem four_internal : four.2.internalCells =
    [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, firstCell] := by decide

/-- The next actual computed boundary retains its eight original signed occurrences in their derived order. -/
theorem four_boundary : four.1 =
    [⟨⟨11, by decide⟩, false⟩, ⟨⟨12, by decide⟩, false⟩, ⟨⟨16, by decide⟩, false⟩,
      ⟨⟨13, by decide⟩, true⟩, ⟨⟨14, by decide⟩, false⟩, ⟨⟨15, by decide⟩, false⟩,
      ⟨⟨17, by decide⟩, false⟩, ⟨⟨10, by decide⟩, true⟩] := by decide

/-- The complete fourth-star face contact consists of the three actual original parents along its shared arc. -/
theorem fourth_faces (face : Fin 12) :
    (Touches (owner := Cube.owner) [1] face ∧ Touches (owner := Cube.owner) [3, 2, 0] face) ↔
      face = 1 ∨ face = 4 ∨ face = 10 := by
  revert face
  decide

/-- Both orientations of every swallowed original cell are absent from the actual four-star outer boundary. -/
theorem four_internal_absent (cell : Fin Cube.owner.internalEdges.length) (inside : cell ∈ four.2.internalCells)
    (reversed : Bool) : (⟨cell, reversed⟩ : SignedWord.SignedGenerator Cube.owner.internalEdges.length) ∉ four.1 :=
  four.2.internal_not_frontier cell inside reversed

end ArcRegions

end TestPurelib.Topology.Surface.StarPatch
