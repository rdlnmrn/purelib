module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
public import Purelib.Approximation.Gaussian.Observation.Cursor.Source
import Purelib.Approximation.Gaussian.Observation.Cursor.SourceBall
public import Purelib.Geometry.Projective.Chordal.Separation
public import Purelib.Approximation.Gaussian.Division.Prepared.FromEvidence
import Purelib.Approximation.Gaussian.Enclosure.Ball.Distance
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! Division preparation from a retained cursor reading in the original denominator ball. -/

public section
namespace Purelib.Approximation.Gaussian.Division.Partial.CCL.Cursor

open Purelib.Data.CCL.Transducer
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Projective
open Purelib.Approximation.Gaussian.Observation.Cursor.Source
open Purelib.Approximation.Gaussian.Name.Coherent

variable {initial : Machine.Snapshot} {origin : State initial}

/-- A retained cursor supplies an affine squared-norm floor on one actual reading of the original source. -/
theorem exists_separated_reading (recording : Recording origin) {process : Process} {source : process.State}
    (exactCursor : Machine.Semantics.Basic.ExactCursor process source initial.machine) :
    ∃ z, process.Possible source z ∧ Chordal.zeroFloor recording.current.chordalEnclosure.center
      recording.current.chordalEnclosure.radiusSq ≤ Norm.Basic.normSq z := by
  obtain ⟨z, possible, near⟩ := recording.exists_common_reading exactCursor
  exact ⟨z, possible, Chordal.normSq_lower_of_chordalSq_zero recording.current.chordalEnclosure.centerValid
    near (Chordal.zeroFloor_budget _ _).le⟩

/-- Either prepare the original denominator, or retain the precise unpaid bound at its source or cursor. -/
inductive SeparationResult {channel : CoherentNamed} (source : Refinement.State channel)
    (margin : Fraction.Rational) where
  /-- The same denominator channel has a whole-ball-apart preparation. -/
  | prepared (value : Prepared channel) (original : ∃ apart, value =
      Prepared.ofBall source (channel.name.process.ball source.source) rfl apart)
  /-- The cached projective disk supplies no positive margin. -/
  | unresolvedCursor (unpaid : margin ≤ 0)
  /-- The original source ball's squared diameter exceeds the positive margin. -/
  | unresolvedSource (positive : 0 < margin) (unpaid : margin < 4 * (channel.name.process.ball source.source).radiusSq)

constructive_injectivity SeparationResult

/-- Inspect the cached projective disk and the original source ball for division.

One common rational reading pays for separation of the whole source ball. The projective disk need
only cover that reading. A successful inspection retains the original source state for division. -/
def prepareSeparated {channel : CoherentNamed} (source : Refinement.State channel) (recording : Recording origin)
    (exactCursor : Machine.Semantics.Basic.ExactCursor channel.name.process source.source initial.machine) :
    SeparationResult source (Chordal.zeroFloor recording.current.chordalEnclosure.center
      recording.current.chordalEnclosure.radiusSq / 4) := by
  let disk := recording.current.chordalEnclosure
  let floor := Chordal.zeroFloor disk.center disk.radiusSq
  let margin := floor / 4
  let ball := channel.name.process.ball source.source
  if positive : 0 < margin then
    if paid : 4 * ball.radiusSq ≤ margin then
      have apart : Enclosure.Ball.Apart ball := ⟨margin, positive, by
        intro z inside
        obtain ⟨witness, original, clearance⟩ := exists_separated_reading recording exactCursor
        apply Norm.Bounds.lower_of_close (a := witness)
        · exact (mul_comm _ _).trans_le ((Fraction.Field.div_mul_cancel_of_ne floor 4 (by decide)).trans_le clearance)
        · exact (Enclosure.Ball.Distance.normSq_sub_le_four_radiusSq
            (channel.name.process.possible_inside original) inside).trans paid⟩
      exact .prepared (Prepared.ofBall source ball rfl apart) ⟨apart, rfl⟩
    else exact .unresolvedSource positive (lt_of_not_ge paid)
  else exact .unresolvedCursor (le_of_not_gt positive)

/-- A paid cursor with an underresolved original source always reports the source bound. -/
theorem prepareSeparated_of_wide {channel : CoherentNamed} (source : Refinement.State channel)
    (recording : Recording origin)
    (exactCursor : Machine.Semantics.Basic.ExactCursor channel.name.process source.source initial.machine)
    (positive : 0 < Chordal.zeroFloor recording.current.chordalEnclosure.center
      recording.current.chordalEnclosure.radiusSq / 4)
    (wide : Chordal.zeroFloor recording.current.chordalEnclosure.center recording.current.chordalEnclosure.radiusSq / 4
      < 4 * (channel.name.process.ball source.source).radiusSq) :
    prepareSeparated source recording exactCursor = .unresolvedSource positive wide := by
  unfold prepareSeparated
  dsimp only
  rw [dite_eq_left positive, dite_eq_right (not_le_of_gt wide)]

end Purelib.Approximation.Gaussian.Division.Partial.CCL.Cursor
