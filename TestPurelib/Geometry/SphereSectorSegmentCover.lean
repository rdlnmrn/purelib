module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.SegmentCover

/-! Ordinary-import clients for sampled original segment neighborhoods. -/

namespace TestPurelib.Geometry.SphereSectorSegmentCover

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Approximation.Rational.Grid

/-- Arbitrary endpoints retain the stated linear occurrence count. -/
example {n : Nat} (positive : 0 < n) (first last : Point Rational) :
    (Sector.Grid.segmentCandidates positive first last).length = (n + 1) * 49 :=
  Sector.Grid.segmentCandidates_length positive first last

/-- Any original index near an actual node sample occurs in the candidate list. -/
example {n : Nat} (positive : 0 < n) (first last : Point Rational)
    (node : Fin (n + 1)) (target : Sector.Grid.Index n)
    (near : Sector.Grid.Near
      (Sector.Grid.squareContaining positive
        (Sector.Grid.segmentPoint first last (Unit.node n node))) target) :
    target ∈ Sector.Grid.segmentCandidates positive first last :=
  Sector.Grid.mem_segmentCandidates_of_near positive first last node target near

/-- Every square met by an arbitrary bounded original segment is enumerated. -/
example {n : Nat} (positive : 0 < n) (first last : Point Rational)
    (firstX : 0 ≤ first.x ∧ first.x ≤ 1) (firstY : 0 ≤ first.y ∧ first.y ≤ 1)
    (lastX : 0 ≤ last.x ∧ last.x ≤ 1) (lastY : 0 ≤ last.y ∧ last.y ≤ 1)
    (target : Sector.Grid.Index n)
    (meeting : ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Sector.Grid.Contains target (Sector.Grid.segmentPoint first last time)) :
    target ∈ Sector.Grid.segmentCandidates positive first last := by
  obtain ⟨time, nonnegative, upper, contains⟩ := meeting
  exact Sector.Grid.mem_segmentCandidates_of_contains positive first last firstX firstY lastX lastY
    time ⟨nonnegative, upper⟩ target contains

/-- A collapsed segment at a grid corner retains each of its four closed-square ties. -/
example :
    let point : Point Rational := ⟨1 / 2, 1 / 2⟩
    let candidates := Sector.Grid.segmentCandidates (n := 2) (by decide) point point
    ((0, 0) : Sector.Grid.Index 2) ∈ candidates ∧
    ((0, 1) : Sector.Grid.Index 2) ∈ candidates ∧
    ((1, 0) : Sector.Grid.Index 2) ∈ candidates ∧
    ((1, 1) : Sector.Grid.Index 2) ∈ candidates := by
  intro point candidates
  have cover (target : Sector.Grid.Index 2)
      (contains : Sector.Grid.Contains target (Sector.Grid.segmentPoint point point 0)) :
      target ∈ candidates :=
    Sector.Grid.mem_segmentCandidates_of_contains (by decide) point point
      (by decide) (by decide) (by decide) (by decide) 0 (by decide) target contains
  have hits :
      Sector.Grid.Contains ((0, 0) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint point point 0) ∧
      Sector.Grid.Contains ((0, 1) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint point point 0) ∧
      Sector.Grid.Contains ((1, 0) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint point point 0) ∧
      Sector.Grid.Contains ((1, 1) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint point point 0) := by decide
  exact ⟨cover _ hits.1, cover _ hits.2.1, cover _ hits.2.2.1, cover _ hits.2.2.2⟩

/-- A segment on a grid line retains squares on both sides of that line. -/
example :
    let first : Point Rational := ⟨0, 1 / 2⟩
    let last : Point Rational := ⟨1, 1 / 2⟩
    let candidates := Sector.Grid.segmentCandidates (n := 2) (by decide) first last
    ((0, 0) : Sector.Grid.Index 2) ∈ candidates ∧
    ((0, 1) : Sector.Grid.Index 2) ∈ candidates ∧
    ((1, 0) : Sector.Grid.Index 2) ∈ candidates ∧
    ((1, 1) : Sector.Grid.Index 2) ∈ candidates := by
  intro first last candidates
  have cover (target : Sector.Grid.Index 2)
      (contains : Sector.Grid.Contains target (Sector.Grid.segmentPoint first last (1 / 2))) :
      target ∈ candidates :=
    Sector.Grid.mem_segmentCandidates_of_contains (by decide) first last
      (by decide) (by decide) (by decide) (by decide) (1 / 2) (by decide) target contains
  have hits :
      Sector.Grid.Contains ((0, 0) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint first last (1 / 2)) ∧
      Sector.Grid.Contains ((0, 1) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint first last (1 / 2)) ∧
      Sector.Grid.Contains ((1, 0) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint first last (1 / 2)) ∧
      Sector.Grid.Contains ((1, 1) : Sector.Grid.Index 2) (Sector.Grid.segmentPoint first last (1 / 2)) := by decide
  exact ⟨cover _ hits.1, cover _ hits.2.1, cover _ hits.2.2.1, cover _ hits.2.2.2⟩

end TestPurelib.Geometry.SphereSectorSegmentCover
