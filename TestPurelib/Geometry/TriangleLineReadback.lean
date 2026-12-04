module

import Purelib.Examples.Geometry.TriangleBoxBoundaryVertex
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.List.Membership

/-! Ordinary-import readback of original line-cut occurrences. -/

namespace TestPurelib.Geometry.TriangleLineReadback

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

open Purelib.Examples.Geometry.TriangleBoxBoundaryVertex

example : ∃ (apex : AffineCut.Apex (Corners.sideStart Box.unit 0)
    (Corners.sideFinish Box.unit 0) firstCut.original)
    (branch : firstCut.classification = .inr (.inr apex)),
    apex.1 = 2 ∧ apex.2.val = true ∧
      (cutFace firstCut).1 = [(cutCrossingCache firstCut apex branch).children.2.2,
        (cutCrossingCache firstCut apex branch).children.1,
        (cutCrossingCache firstCut apex branch).children.2.1] := by
  obtain ⟨apex, branch, turn, positive⟩ := firstCut_branch
  exact ⟨apex, branch, turn, positive, cutFace_crossing_leaves firstCut apex branch⟩

example (first last point : Canonical) :
    AffineCut.reading true first last point = AffineCut.level first last point :=
  AffineCut.reading_true first last point

example (first last : Purelib.Data.Rat.Fraction.Rational) :
    AffineCut.fraction first last = first / (first - last) :=
  AffineCut.fraction_eq first last

example : (LineSequence.build [(Corners.sideStart Box.unit 0, Corners.sideFinish Box.unit 0)]
    [triangle]).leaves =
      [⟨⟨-1, 0⟩, ⟨5, -1⟩, ⟨4, 0⟩⟩,
       ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩,
       ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩] := by
  rw [LineSequence.build_leaves_cons, LineSequence.build_nil, LineSequence.leaves_nil]
  exact firstStage

example : HasVertex work.leaves (⟨-1, 0⟩ : Canonical) := by
  rw [work, boxLineSequence_eq, boxLines_eq, LineSequence.build_leaves_cons]
  apply LineSequence.vertices
  rw [firstStage]
  exact ⟨_, List.Mem.head _, .inl rfl⟩

example (bound : 0 < (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
    [secondFace, ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves.length) :
    (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
      [secondFace, ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves[0]'bound =
      ⟨⟨1, -1 / 3⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ := by
  obtain ⟨apex, branch, original, points⟩ := secondCut_points
  have localBound : 0 < (cutFace secondCut).1.length := by
    rw [cutFace_crossing_leaves secondCut apex branch]
    exact Nat.zero_lt_succ _
  have read := LineCuts.build_getElem_head (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
    secondFace [⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩] 0 localBound bound
  apply read.trans
  change (cutFace secondCut).1[0]'localBound = _
  calc
    _ = ([(cutCrossingCache secondCut apex branch).children.2.2,
      (cutCrossingCache secondCut apex branch).children.1,
      (cutCrossingCache secondCut apex branch).children.2.1] : List CoordinateTriangle)[0]'(Nat.zero_lt_succ _) :=
        getElem_congr (cutFace_crossing_leaves secondCut apex branch) rfl localBound
    _ = _ := by
      change (cutCrossingCache secondCut apex branch).children.2.2 = _
      rw [AffineCut.CrossingCache.children_eq, original, points, AffineCut.childFactory_third]
      rfl

example : HasVertex work.leaves (⟨1, 0⟩ : Canonical) := by
  rw [work, boxLineSequence_eq, boxLines_eq, LineSequence.build_leaves_cons,
    LineSequence.build_leaves_cons]
  apply LineSequence.vertices
  rw [firstStage]
  change HasVertex (LineCuts.build (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
    [secondFace, ⟨⟨-1, 5⟩, ⟨-1, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨-1, -1⟩, ⟨5, -1⟩⟩]).leaves _
  rw [secondStage_head]
  exact ⟨_, List.Mem.head _, .inr (.inr rfl)⟩

example : ∃ index : Fin work.leaves.length,
    (work.leaves[index.val]'index.isLt).first = (⟨0, 3 / 4⟩ : Canonical) :=
  indexedVertex

end TestPurelib.Geometry.TriangleLineReadback
