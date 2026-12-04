module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Chord

/-! # Original sector chord-grid regression -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

example {n : Nat} (positive : 0 < n) (index : Index n) :
    ChordCrossing index ↔ lower index.1 + lower index.2 ≤ 1 ∧
      1 ≤ upper index.1 + upper index.2 :=
  chordCrossing_iff_endpoints positive index

example {n : Nat} (positive : 0 < n) (index : Index n) (point : Point Rational)
    (inside : Contains index point) (onChord : point.x + point.y = 1) :
    index ∈ chordSquares n :=
  (mem_chordSquares index).mpr (chordCrossing_of_point positive index point inside onChord)

example (n : Nat) : (chordSquares n).length ≤ 3 * n := chordSquares_length_le n

example (depth : Nat) : chordArea (2 ^ depth) ≤ (3 : Rational) / ((2 ^ depth : Nat) : Rational) :=
  chordArea_dyadic depth

example : ChordCrossing ((⟨0, by decide⟩, ⟨2, by decide⟩) : Fin 3 × Fin 3) := by decide

example : ChordCrossing ((⟨2, by decide⟩, ⟨0, by decide⟩) : Fin 3 × Fin 3) := by decide

example : ¬ ChordCrossing ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 3 × Fin 3) := by decide
