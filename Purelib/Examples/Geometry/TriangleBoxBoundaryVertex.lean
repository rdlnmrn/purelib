module

public import Purelib.Geometry.Triangles.BoxRefinement.LineReadback
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.List.Membership

/-! # A unit-box boundary vertex from four actual line cuts

The retained sequence cuts the original triangle by the four unit-box lines.
Its indexed vertex follows the cached crossing children through each stage.
-/

namespace Purelib.Examples.Geometry.TriangleBoxBoundaryVertex

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original rational triangle cut by the unit-box lines. -/
@[expose] public def triangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨5, -1⟩, ⟨-1, 5⟩⟩
/-- The ordered four-line refinement of the original triangle by the unit box. -/
@[expose] public def work := boxLineSequence Box.unit triangle

/-- The cut of the original triangle by the first unit-box side. -/
@[expose] public def firstCut := AffineCut.build (Corners.sideStart Box.unit 0)
  (Corners.sideFinish Box.unit 0) triangle

/-- The first cut selects the third apex with positive reading. -/
public theorem firstCut_branch : ∃ apex : AffineCut.Apex (Corners.sideStart Box.unit 0)
    (Corners.sideFinish Box.unit 0) firstCut.original,
    firstCut.classification = .inr (.inr apex) ∧ apex.1 = 2 ∧ apex.2.val = true := by
  have onLine : ¬ AffineCut.OnLine (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original := by
    rw [AffineCut.Cut.original_eq]
    change ¬ (_ = 0 ∧ _ = 0 ∧ _ = 0)
    rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have upper : ¬ (0 ≤ AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.first ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.second ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.third) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have lower : ¬ (AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.first ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.second ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.third ≤ 0) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have firstNegative : ¬ 0 ≤ AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.first := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq]
    decide +kernel
  have secondNegative : ¬ 0 ≤ AffineCut.level (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0) firstCut.original.second := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq]
    decide +kernel
  obtain ⟨apex, branch, turn, positive⟩ :=
    AffineCut.classify_crossing_third onLine upper lower firstNegative secondNegative
  exact ⟨apex, firstCut.classification_eq.trans branch, turn, positive⟩

/-- The first crossing retains the rotated original and its two exact points. -/
private theorem firstCut_points : ∃ (apex : AffineCut.Apex (Corners.sideStart Box.unit 0)
    (Corners.sideFinish Box.unit 0) firstCut.original)
    (branch : firstCut.classification = .inr (.inr apex)),
    (cutCrossingCache firstCut apex branch).original =
        ⟨triangle.third, triangle.first, triangle.second⟩ ∧
    (cutCrossingCache firstCut apex branch).points =
        ((⟨-1, 0⟩ : Canonical), (⟨4, 0⟩ : Canonical)) := by
  obtain ⟨apex, branch, turn, positive⟩ := firstCut_branch
  let cached := cutCrossingCache firstCut apex branch
  have original : cached.original = ⟨triangle.third, triangle.first, triangle.second⟩ := by
    rw [AffineCut.CrossingCache.original_eq, turn, AffineCut.rotate_two, AffineCut.Cut.original_eq]
  refine ⟨apex, branch, ?_, ?_⟩
  · exact original
  ·
    have fractions := cached.fractions_eq
    rw [positive, AffineCut.reading_true, AffineCut.reading_true, AffineCut.reading_true,
      original, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq,
      AffineCut.fraction_eq, AffineCut.fraction_eq] at fractions
    have points := cached.points_eq
    rw [original, fractions] at points
    exact points.trans (by decide +kernel)

/-- The ordered leaves after the first unit-box line. -/
public theorem firstStage : (LineCuts.build (Corners.sideStart Box.unit 0) (Corners.sideFinish Box.unit 0)
    [triangle]).leaves =
      [⟨⟨-1, 0⟩, ⟨5, -1⟩, ⟨4, 0⟩⟩,
       ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩,
       ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩] := by
  obtain ⟨apex, branch, original, points⟩ := firstCut_points
  rw [LineCuts.build_leaves_crossing [] apex branch, LineCuts.build_nil,
    LineCuts.leaves_nil, List.append_nil]
  change [(cutCrossingCache firstCut apex branch).children.2.2,
    (cutCrossingCache firstCut apex branch).children.1,
    (cutCrossingCache firstCut apex branch).children.2.1] = _
  rw [AffineCut.CrossingCache.children_eq, original, points,
    AffineCut.childFactory_first, AffineCut.childFactory_second, AffineCut.childFactory_third]
  rfl

/-- The first leaf of the first line cut. -/
@[expose] public def secondFace : CoordinateTriangle := ⟨⟨-1, 0⟩, ⟨5, -1⟩, ⟨4, 0⟩⟩
/-- The second line cut of the first leaf. -/
@[expose] public def secondCut := AffineCut.build (Corners.sideStart Box.unit 1)
  (Corners.sideFinish Box.unit 1) secondFace

attribute [local irreducible] AffineCut.reading AffineCut.rotate in
/-- Every crossing apex of the second cut has the stated shape. -/
private theorem secondCut_apex_shape : ∀ apex : AffineCut.Apex (Corners.sideStart Box.unit 1)
    (Corners.sideFinish Box.unit 1) secondCut.original, apex.1 = 0 ∧ apex.2.val = true := by
  intro ⟨turn, ⟨positive, signs⟩⟩
  have shape : ∀ (turn : Fin 3) (positive : Bool),
      (0 < AffineCut.reading positive (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
          (AffineCut.rotate secondFace turn).first ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
          (AffineCut.rotate secondFace turn).second ≤ 0 ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
          (AffineCut.rotate secondFace turn).third ≤ 0) → turn = 0 ∧ positive = true := by
    intro turn
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) turn <;>
      intro positive signs <;> cases positive
    all_goals first
      | rw [AffineCut.rotate_zero] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate secondFace (1 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondFace (1 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondFace (1 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_one] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate secondFace (2 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondFace (2 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondFace (2 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_two] at signs
    all_goals first
      | rw [AffineCut.reading_true, AffineCut.reading_true, AffineCut.reading_true] at signs
      | rw [AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false] at signs
    all_goals rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq] at signs
    all_goals first | exact ⟨rfl, rfl⟩ | exact False.elim ((by decide +kernel : ¬ _) signs)
  rw [AffineCut.Cut.original_eq] at signs
  exact shape turn positive signs

/-- The second cut selects the first apex with positive reading. -/
private theorem secondCut_branch : ∃ apex : AffineCut.Apex (Corners.sideStart Box.unit 1)
    (Corners.sideFinish Box.unit 1) secondCut.original,
    secondCut.classification = .inr (.inr apex) ∧ apex.1 = 0 ∧ apex.2.val = true := by
  have onLine : ¬ AffineCut.OnLine (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original := by
    rw [AffineCut.Cut.original_eq]
    change ¬ (_ = 0 ∧ _ = 0 ∧ _ = 0)
    rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have upper : ¬ (0 ≤ AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original.first ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original.second ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original.third) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have lower : ¬ (AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original.first ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original.second ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondCut.original.third ≤ 0) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  obtain ⟨apex, branch⟩ := AffineCut.classify_crossing onLine upper lower
  obtain ⟨turn, positive⟩ := secondCut_apex_shape apex
  exact ⟨apex, secondCut.classification_eq.trans branch, turn, positive⟩

/-- The second crossing retains its original face and exact points. -/
public theorem secondCut_points : ∃ (apex : AffineCut.Apex (Corners.sideStart Box.unit 1)
    (Corners.sideFinish Box.unit 1) secondCut.original)
    (branch : secondCut.classification = .inr (.inr apex)),
    (cutCrossingCache secondCut apex branch).original = secondFace ∧
    (cutCrossingCache secondCut apex branch).points =
      ((⟨1, -1 / 3⟩ : Canonical), (⟨1, 0⟩ : Canonical)) := by
  obtain ⟨apex, branch, turn, positive⟩ := secondCut_branch
  let cached := cutCrossingCache secondCut apex branch
  have original : cached.original = secondFace := by
    rw [AffineCut.CrossingCache.original_eq, turn, AffineCut.rotate_zero, AffineCut.Cut.original_eq]
  refine ⟨apex, branch, original, ?_⟩
  have fractions := cached.fractions_eq
  rw [positive, AffineCut.reading_true, AffineCut.reading_true, AffineCut.reading_true,
    original, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq,
    AffineCut.fraction_eq, AffineCut.fraction_eq] at fractions
  have points := cached.points_eq
  rw [original, fractions] at points
  exact points.trans (by decide +kernel)

/-- The ordered children of the second cut lead the second-stage leaves. -/
public theorem secondStage_head :
    (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
      [secondFace, ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves =
    [⟨⟨1, -1 / 3⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩,
     ⟨⟨-1, 0⟩, ⟨1, -1 / 3⟩, ⟨1, 0⟩⟩,
     ⟨⟨1, -1 / 3⟩, ⟨5, -1⟩, ⟨4, 0⟩⟩] ++
       (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
         [⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves := by
  obtain ⟨apex, branch, original, points⟩ := secondCut_points
  rw [LineCuts.build_leaves_crossing _ apex branch]
  change [(cutCrossingCache secondCut apex branch).children.2.2,
    (cutCrossingCache secondCut apex branch).children.1,
    (cutCrossingCache secondCut apex branch).children.2.1] ++ _ = _
  rw [AffineCut.CrossingCache.children_eq, original, points,
    AffineCut.childFactory_first, AffineCut.childFactory_second, AffineCut.childFactory_third]
  rfl

/-- The second leaf of the first line cut. -/
private def secondTailFace : CoordinateTriangle := ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩
/-- The second line cut of the second leaf. -/
private def secondTailCut := AffineCut.build (Corners.sideStart Box.unit 1)
  (Corners.sideFinish Box.unit 1) secondTailFace

attribute [local irreducible] AffineCut.reading AffineCut.rotate in
/-- Every crossing apex of the second tail cut has the stated shape. -/
private theorem secondTail_apex_shape : ∀ apex : AffineCut.Apex (Corners.sideStart Box.unit 1)
    (Corners.sideFinish Box.unit 1) secondTailCut.original, apex.1 = 2 ∧ apex.2.val = false := by
  intro ⟨turn, ⟨positive, signs⟩⟩
  have shape : ∀ (turn : Fin 3) (positive : Bool),
      (0 < AffineCut.reading positive (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
          (AffineCut.rotate secondTailFace turn).first ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
          (AffineCut.rotate secondTailFace turn).second ≤ 0 ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
          (AffineCut.rotate secondTailFace turn).third ≤ 0) → turn = 2 ∧ positive = false := by
    intro turn
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) turn <;>
      intro positive signs <;> cases positive
    all_goals first
      | rw [AffineCut.rotate_zero] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate secondTailFace (1 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondTailFace (1 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondTailFace (1 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_one] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate secondTailFace (2 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondTailFace (2 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate secondTailFace (2 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_two] at signs
    all_goals first
      | rw [AffineCut.reading_true, AffineCut.reading_true, AffineCut.reading_true] at signs
      | rw [AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false] at signs
    all_goals rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq] at signs
    all_goals first | exact ⟨rfl, rfl⟩ | exact False.elim ((by decide +kernel : ¬ _) signs)
  rw [AffineCut.Cut.original_eq] at signs
  exact shape turn positive signs

/-- The second tail cut selects the third apex with negative reading. -/
private theorem secondTail_branch : ∃ apex : AffineCut.Apex (Corners.sideStart Box.unit 1)
    (Corners.sideFinish Box.unit 1) secondTailCut.original,
    secondTailCut.classification = .inr (.inr apex) ∧ apex.1 = 2 ∧ apex.2.val = false := by
  have onLine : ¬ AffineCut.OnLine (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original := by
    rw [AffineCut.Cut.original_eq]
    change ¬ (_ = 0 ∧ _ = 0 ∧ _ = 0)
    rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have upper : ¬ (0 ≤ AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original.first ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original.second ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original.third) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have lower : ¬ (AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original.first ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original.second ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1) secondTailCut.original.third ≤ 0) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  obtain ⟨apex, branch⟩ := AffineCut.classify_crossing onLine upper lower
  obtain ⟨turn, positive⟩ := secondTail_apex_shape apex
  exact ⟨apex, secondTailCut.classification_eq.trans branch, turn, positive⟩

/-- The second tail crossing retains its rotated original and exact points. -/
private theorem secondTail_points : ∃ (apex : AffineCut.Apex (Corners.sideStart Box.unit 1)
    (Corners.sideFinish Box.unit 1) secondTailCut.original)
    (branch : secondTailCut.classification = .inr (.inr apex)),
    (cutCrossingCache secondTailCut apex branch).original =
      ⟨secondTailFace.third, secondTailFace.first, secondTailFace.second⟩ ∧
    (cutCrossingCache secondTailCut apex branch).points =
      ((⟨1, 3⟩ : Canonical), (⟨1, 0⟩ : Canonical)) := by
  obtain ⟨apex, branch, turn, positive⟩ := secondTail_branch
  let cached := cutCrossingCache secondTailCut apex branch
  have original : cached.original = ⟨secondTailFace.third, secondTailFace.first, secondTailFace.second⟩ := by
    rw [AffineCut.CrossingCache.original_eq, turn, AffineCut.rotate_two, AffineCut.Cut.original_eq]
  refine ⟨apex, branch, original, ?_⟩
  have fractions := cached.fractions_eq
  rw [positive, AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false,
    original, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq,
    AffineCut.fraction_eq, AffineCut.fraction_eq] at fractions
  have points := cached.points_eq
  rw [original, fractions] at points
  exact points.trans (by decide +kernel)

/-- The selected second-stage child for the third line. -/
private def thirdFace : CoordinateTriangle := ⟨⟨1, 3⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩

/-- The selected third-line face occurs in the actual second-stage leaves. -/
private theorem secondStage_member :
    thirdFace ∈ (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
      [secondFace, secondTailFace, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves := by
  rw [LineCuts.build_leaves_cons]
  apply Membership.mem_append.mpr
  right
  rw [LineCuts.build_leaves_cons]
  apply Membership.mem_append.mpr
  left
  obtain ⟨apex, branch, original, points⟩ := secondTail_points
  change thirdFace ∈ (cutFace secondTailCut).1
  rw [cutFace_crossing_leaves secondTailCut apex branch]
  rw [AffineCut.CrossingCache.children_eq, original, points, AffineCut.childFactory_third]
  exact List.Mem.head _

/-- The third line cut of the selected second-stage child. -/
private def thirdCut := AffineCut.build (Corners.sideStart Box.unit 2)
  (Corners.sideFinish Box.unit 2) thirdFace

attribute [local irreducible] AffineCut.reading AffineCut.rotate in
/-- Every crossing apex of the third cut has the stated shape. -/
private theorem third_apex_shape : ∀ apex : AffineCut.Apex (Corners.sideStart Box.unit 2)
    (Corners.sideFinish Box.unit 2) thirdCut.original, apex.1 = 0 ∧ apex.2.val = false := by
  intro ⟨turn, ⟨positive, signs⟩⟩
  have shape : ∀ (turn : Fin 3) (positive : Bool),
      (0 < AffineCut.reading positive (Corners.sideStart Box.unit 2) (Corners.sideFinish Box.unit 2)
          (AffineCut.rotate thirdFace turn).first ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 2) (Corners.sideFinish Box.unit 2)
          (AffineCut.rotate thirdFace turn).second ≤ 0 ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 2) (Corners.sideFinish Box.unit 2)
          (AffineCut.rotate thirdFace turn).third ≤ 0) → turn = 0 ∧ positive = false := by
    intro turn
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) turn <;>
      intro positive signs <;> cases positive
    all_goals first
      | rw [AffineCut.rotate_zero] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate thirdFace (1 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate thirdFace (1 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate thirdFace (1 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_one] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate thirdFace (2 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate thirdFace (2 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate thirdFace (2 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_two] at signs
    all_goals first
      | rw [AffineCut.reading_true, AffineCut.reading_true, AffineCut.reading_true] at signs
      | rw [AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false] at signs
    all_goals rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq] at signs
    all_goals first | exact ⟨rfl, rfl⟩ | exact False.elim ((by decide +kernel : ¬ _) signs)
  rw [AffineCut.Cut.original_eq] at signs
  exact shape turn positive signs

/-- The third cut selects the first apex with negative reading. -/
private theorem third_branch : ∃ apex : AffineCut.Apex (Corners.sideStart Box.unit 2)
    (Corners.sideFinish Box.unit 2) thirdCut.original,
    thirdCut.classification = .inr (.inr apex) ∧ apex.1 = 0 ∧ apex.2.val = false := by
  have onLine : ¬ AffineCut.OnLine (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original := by
    rw [AffineCut.Cut.original_eq]
    change ¬ (_ = 0 ∧ _ = 0 ∧ _ = 0)
    rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have upper : ¬ (0 ≤ AffineCut.level (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original.first ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original.second ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original.third) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have lower : ¬ (AffineCut.level (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original.first ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original.second ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2) thirdCut.original.third ≤ 0) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  obtain ⟨apex, branch⟩ := AffineCut.classify_crossing onLine upper lower
  obtain ⟨turn, positive⟩ := third_apex_shape apex
  exact ⟨apex, thirdCut.classification_eq.trans branch, turn, positive⟩

/-- The third crossing retains its original face and exact points. -/
private theorem third_points : ∃ (apex : AffineCut.Apex (Corners.sideStart Box.unit 2)
    (Corners.sideFinish Box.unit 2) thirdCut.original)
    (branch : thirdCut.classification = .inr (.inr apex)),
    (cutCrossingCache thirdCut apex branch).original =
      thirdFace ∧
    (cutCrossingCache thirdCut apex branch).points =
      ((⟨-1 / 3, 1⟩ : Canonical), (⟨1, 1⟩ : Canonical)) := by
  obtain ⟨apex, branch, turn, positive⟩ := third_branch
  let cached := cutCrossingCache thirdCut apex branch
  have original : cached.original = thirdFace := by
    rw [AffineCut.CrossingCache.original_eq, turn, AffineCut.rotate_zero, AffineCut.Cut.original_eq]
  refine ⟨apex, branch, original, ?_⟩
  have fractions := cached.fractions_eq
  rw [positive, AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false,
    original, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq,
    AffineCut.fraction_eq, AffineCut.fraction_eq] at fractions
  have points := cached.points_eq
  rw [original, fractions] at points
  exact points.trans (by decide +kernel)

/-- The selected third-stage child for the fourth line. -/
private def fourthFace : CoordinateTriangle := ⟨⟨-1 / 3, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩

/-- The selected fourth-line face is an actual child of the third cut. -/
private theorem thirdChild_member : fourthFace ∈ (cutFace thirdCut).1 := by
  obtain ⟨apex, branch, original, points⟩ := third_points
  rw [cutFace_crossing_leaves thirdCut apex branch]
  rw [AffineCut.CrossingCache.children_eq, original, points, AffineCut.childFactory_third]
  exact List.Mem.head _

/-- The selected fourth-line face occurs in the actual third-stage leaves. -/
private theorem thirdStage_member :
    fourthFace ∈ (LineCuts.build (Corners.sideStart Box.unit 2) (Corners.sideFinish Box.unit 2)
      (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
        [secondFace, secondTailFace, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves).leaves := by
  exact LineCuts.build_mem_of_local secondStage_member thirdChild_member

/-- The fourth line cut of the selected third-stage child. -/
private def fourthCut := AffineCut.build (Corners.sideStart Box.unit 3)
  (Corners.sideFinish Box.unit 3) fourthFace

attribute [local irreducible] AffineCut.reading AffineCut.rotate in
/-- Every crossing apex of the fourth cut has the stated shape. -/
private theorem fourth_apex_shape : ∀ apex : AffineCut.Apex (Corners.sideStart Box.unit 3)
    (Corners.sideFinish Box.unit 3) fourthCut.original, apex.1 = 0 ∧ apex.2.val = false := by
  intro ⟨turn, ⟨positive, signs⟩⟩
  have shape : ∀ (turn : Fin 3) (positive : Bool),
      (0 < AffineCut.reading positive (Corners.sideStart Box.unit 3) (Corners.sideFinish Box.unit 3)
          (AffineCut.rotate fourthFace turn).first ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 3) (Corners.sideFinish Box.unit 3)
          (AffineCut.rotate fourthFace turn).second ≤ 0 ∧
        AffineCut.reading positive (Corners.sideStart Box.unit 3) (Corners.sideFinish Box.unit 3)
          (AffineCut.rotate fourthFace turn).third ≤ 0) → turn = 0 ∧ positive = false := by
    intro turn
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) turn <;>
      intro positive signs <;> cases positive
    all_goals first
      | rw [AffineCut.rotate_zero] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate fourthFace (1 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate fourthFace (1 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate fourthFace (1 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_one] at signs
      | change (0 < AffineCut.reading _ _ _ (AffineCut.rotate fourthFace (2 : Fin 3)).first ∧
          AffineCut.reading _ _ _ (AffineCut.rotate fourthFace (2 : Fin 3)).second ≤ 0 ∧
          AffineCut.reading _ _ _ (AffineCut.rotate fourthFace (2 : Fin 3)).third ≤ 0) at signs
        rw [AffineCut.rotate_two] at signs
    all_goals first
      | rw [AffineCut.reading_true, AffineCut.reading_true, AffineCut.reading_true] at signs
      | rw [AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false] at signs
    all_goals rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq] at signs
    all_goals first | exact ⟨rfl, rfl⟩ | exact False.elim ((by decide +kernel : ¬ _) signs)
  rw [AffineCut.Cut.original_eq] at signs
  exact shape turn positive signs

/-- The fourth cut selects the first apex with negative reading. -/
private theorem fourth_branch : ∃ apex : AffineCut.Apex (Corners.sideStart Box.unit 3)
    (Corners.sideFinish Box.unit 3) fourthCut.original,
    fourthCut.classification = .inr (.inr apex) ∧ apex.1 = 0 ∧ apex.2.val = false := by
  have onLine : ¬ AffineCut.OnLine (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original := by
    rw [AffineCut.Cut.original_eq]
    change ¬ (_ = 0 ∧ _ = 0 ∧ _ = 0)
    rw [AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have upper : ¬ (0 ≤ AffineCut.level (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original.first ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original.second ∧
      0 ≤ AffineCut.level (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original.third) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  have lower : ¬ (AffineCut.level (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original.first ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original.second ≤ 0 ∧
      AffineCut.level (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3) fourthCut.original.third ≤ 0) := by
    rw [AffineCut.Cut.original_eq, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq]
    decide +kernel
  obtain ⟨apex, branch⟩ := AffineCut.classify_crossing onLine upper lower
  obtain ⟨turn, positive⟩ := fourth_apex_shape apex
  exact ⟨apex, fourthCut.classification_eq.trans branch, turn, positive⟩

/-- The fourth crossing retains its original face and exact points. -/
private theorem fourth_points : ∃ (apex : AffineCut.Apex (Corners.sideStart Box.unit 3)
    (Corners.sideFinish Box.unit 3) fourthCut.original)
    (branch : fourthCut.classification = .inr (.inr apex)),
    (cutCrossingCache fourthCut apex branch).original =
      fourthFace ∧
    (cutCrossingCache fourthCut apex branch).points =
      ((⟨0, 3 / 4⟩ : Canonical), (⟨0, 1⟩ : Canonical)) := by
  obtain ⟨apex, branch, turn, positive⟩ := fourth_branch
  let cached := cutCrossingCache fourthCut apex branch
  have original : cached.original = fourthFace := by
    rw [AffineCut.CrossingCache.original_eq, turn, AffineCut.rotate_zero, AffineCut.Cut.original_eq]
  refine ⟨apex, branch, original, ?_⟩
  have fractions := cached.fractions_eq
  rw [positive, AffineCut.reading_false, AffineCut.reading_false, AffineCut.reading_false,
    original, AffineCut.level_eq, AffineCut.level_eq, AffineCut.level_eq,
    AffineCut.fraction_eq, AffineCut.fraction_eq] at fractions
  have points := cached.points_eq
  rw [original, fractions] at points
  exact points.trans (by decide +kernel)

/-- An actual fourth-cut child has the stated first vertex. -/
private theorem fourthChild_vertex : ∃ child ∈ (cutFace fourthCut).1,
    child.first = (⟨0, 3 / 4⟩ : Canonical) := by
  obtain ⟨apex, branch, original, points⟩ := fourth_points
  rw [cutFace_crossing_leaves fourthCut apex branch]
  rw [AffineCut.CrossingCache.children_eq, original, points, AffineCut.childFactory_third]
  exact ⟨_, List.Mem.head _, rfl⟩

/-- An actual four-line leaf has the stated first vertex. -/
private theorem sideVertex : ∃ face ∈ work.leaves, face.first = (⟨0, 3 / 4⟩ : Canonical) := by
  obtain ⟨child, localMember, vertex⟩ := fourthChild_vertex
  rw [work, boxLineSequence_eq, boxLines_eq, LineSequence.build_leaves_cons,
    LineSequence.build_leaves_cons, LineSequence.build_leaves_cons,
    LineSequence.build_leaves_cons, LineSequence.build_nil, LineSequence.leaves_nil, firstStage]
  change ∃ face ∈ (LineCuts.build (Corners.sideStart Box.unit 3) (Corners.sideFinish Box.unit 3)
    (LineCuts.build (Corners.sideStart Box.unit 2) (Corners.sideFinish Box.unit 2)
      (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
        [secondFace, secondTailFace, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves).leaves).leaves,
      face.first = (⟨0, 3 / 4⟩ : Canonical)
  exact ⟨child, LineCuts.build_mem_of_local thirdStage_member localMember, vertex⟩

/-- A Fin-indexed actual four-line leaf has first vertex `(0, 3 / 4)`. -/
public theorem indexedVertex : ∃ index : Fin work.leaves.length,
    (work.leaves[index.val]'index.isLt).first = (⟨0, 3 / 4⟩ : Canonical) := by
  obtain ⟨face, member, vertex⟩ := sideVertex
  obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem member
  refine ⟨⟨index, bound⟩, ?_⟩
  rw [read]
  exact vertex

end Purelib.Examples.Geometry.TriangleBoxBoundaryVertex
