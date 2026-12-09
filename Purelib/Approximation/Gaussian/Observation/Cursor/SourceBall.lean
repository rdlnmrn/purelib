module

public import Purelib.Approximation.Gaussian.Observation.Cursor.Source
import Purelib.Approximation.Gaussian.Enclosure.Ball.Distance
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Projective.Chordal.Triangle
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Coordinate observations of an original source ball through a retained productive chart. -/

public section
namespace Purelib.Approximation.Gaussian.Observation.Cursor.Source.Recording

open Purelib.Data.CCL.Transducer
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Projective

variable {initial : Machine.Snapshot} {origin : State initial} {process : Process} {state : process.State}

/-- A retained chart and the original process share an affine reading at the exact input state. -/
theorem exists_common_reading (recording : Recording origin)
    (exactCursor : Machine.Semantics.Basic.ExactCursor process state initial.machine) :
    ∃ z, process.Possible state z ∧
      Chordal.Basic.chordalSq recording.current.chordalEnclosure.center (Line.Proj.affine z) ≤
        recording.current.chordalEnclosure.radiusSq := by
  let admitted := recording.admission exactCursor
  have candidate := recording.admit_current exactCursor ▸ admitted.currentCandidate
  exact ⟨admitted.point, recording.admit_originalPossible exactCursor,
    recording.current.chordalEnclosure.near ⟨candidate, Line.Gaussian.Proj.affine_hasNonzeroCoordinate _⟩⟩

/-- Enclose the original cached ball about the productive cursor's projective center.

The common reading belongs to the cursor disk and to the source ball. The squared triangle inequality
adds the source ball's diameter to the disk allowance. All executable data come from the two caches. -/
def sourceBallEnclosure (recording : Recording origin)
    (exactCursor : Machine.Semantics.Basic.ExactCursor process state initial.machine)
    (ball : Enclosure.Ball) (original : ball = process.ball state) :
    Chordal.Enclosure (fun p => ∃ z : Canonical, ball.Contains z ∧ p = Line.Proj.affine z) := by
  let disk := recording.current.chordalEnclosure
  refine ⟨disk.center, 2 * (disk.radiusSq + 4 * ball.radiusSq), disk.centerValid,
    Arithmetic.mul_nonneg_direct (by decide) (add_nonneg disk.nonnegative
      (Arithmetic.mul_nonneg_direct (by decide) ball.radiusSq_nonneg)), ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact Line.Gaussian.Proj.affine_hasNonzeroCoordinate z
  · rintro _ ⟨z, inside, rfl⟩
    obtain ⟨w, possible, near⟩ := recording.exists_common_reading exactCursor
    have within := Enclosure.Ball.Distance.normSq_sub_le_four_radiusSq
      (original.symm ▸ process.possible_inside possible : ball.Contains w) inside
    exact (Chordal.Triangle.chordalSq_triangle_two disk.centerValid
      (Line.Gaussian.Proj.affine_hasNonzeroCoordinate w) (Line.Gaussian.Proj.affine_hasNonzeroCoordinate z)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add near ((Chordal.Affine.chordalSq_affine_le_normSq w z).trans within)) (by decide))

end Purelib.Approximation.Gaussian.Observation.Cursor.Source.Recording
