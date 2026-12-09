module

public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Iteration
meta import Purelib.Elab.ConstructiveInjectivity

/-! Retained points and resumable requests for an invariant contracting polynomial correction. -/

public section
namespace Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.MapCertificate

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {system : Vector3 (Sparse Rational 3)} {box : Box} {correction : Matrix3 Rational}

/-- A retained point after a known number of corrections from a seed in the original box. -/
structure Reading (map : MapCertificate system box correction) where
  /-- Number of original corrections already applied. -/
  depth : Nat
  /-- Actual corrected point and its original box membership. -/
  point : {p : Vector3 Rational // box.Contains (spatialCoordinate p)}
  /-- The point belongs to the image of the original box after this many corrections. -/
  reached : ∃ seed, map.iterate seed depth = point

constructive_injectivity Reading

variable (map : MapCertificate system box correction)

/-- Start a retained reading from any seed in the certified box. -/
@[expose] def start (seed : {p : Vector3 Rational // box.Contains (spatialCoordinate p)}) : map.Reading :=
  ⟨0, seed, ⟨seed, map.iterate_zero seed⟩⟩

namespace Reading

variable {map : MapCertificate system box correction}

/-- Continue the stored point by exactly the supplied number of further corrections. -/
@[expose] def advance (s : map.Reading) (count : Nat) : map.Reading where
  depth := s.depth + count
  point := map.iterate s.point count
  reached := by
    obtain ⟨seed, same⟩ := s.reached
    exact ⟨seed, (map.iterate_add seed s.depth count).trans (congrArg (map.iterate · count) same)⟩

/-- Reach the requested depth while reusing all the corrections already stored in this reading. -/
@[expose] def seek (s : map.Reading) (floor : Nat) : map.Reading := s.advance (floor - s.depth)

/-- A resumed reading retains all the corrections already performed. -/
theorem depth_le_seek (s : map.Reading) (floor : Nat) : s.depth ≤ (s.seek floor).depth :=
  Nat.le_add_right _ _

/-- Performing the missing corrections reaches the requested floor. -/
theorem floor_le_seek (s : map.Reading) (floor : Nat) : floor ≤ (s.seek floor).depth := by
  change floor ≤ s.depth + (floor - s.depth)
  rcases Nat.le_total floor s.depth with before | after
  · exact before.trans (Nat.le_add_right _ _)
  · exact Nat.le_of_eq (Nat.add_sub_of_le after).symm

/-- A depth request already met returns the retained rational point itself. -/
theorem seek_point_of_le (s : map.Reading) {floor : Nat} (paid : floor ≤ s.depth) : (s.seek floor).point = s.point := by
  change map.iterate s.point (floor - s.depth) = s.point
  rw [Nat.sub_eq_zero_of_le paid, map.iterate_zero]

/-- Every retained reading past the selected depth pays the original polynomial residual on all three axes. -/
theorem residual (s : map.Reading) {tolerance : Rational} (positive : 0 < tolerance)
    (paid : map.requestDepth tolerance ≤ s.depth) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system s.point.val) axis) ≤ tolerance := by
  obtain ⟨seed, same⟩ := s.reached
  rw [← same]
  exact map.residual_le_request seed positive paid axis

/-- Reach the first inward step past the residual request, retaining the exact point for later requests. -/
@[expose] def request (s : map.Reading) (tolerance : Rational) : map.Reading :=
  s.seek (map.requestDepth tolerance + 1)

/-- Each requested reading has genuinely paid the residual of its actual retained point. -/
theorem request_residual (s : map.Reading) {tolerance : Rational} (positive : 0 < tolerance) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system (s.request tolerance).point.val) axis) ≤ tolerance :=
  (s.request tolerance).residual positive ((Nat.le_succ _).trans (s.floor_le_seek _)) axis

end Reading
end Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.MapCertificate
