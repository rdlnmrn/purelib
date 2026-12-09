module

public import Purelib.Data.CCL.Name.Boxed.Process
import Purelib.Data.CCL.Encoding.Parser.Terminal.Word
import Purelib.Data.CCL.Encoding.Parser.Semantics.State
import Purelib.Data.CCL.Encoding.Parser.Semantics.Prefix
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Geometry.Rational.Box.Bounds

/-! Diameter obstructions at finite canonical affine terminals. -/

public section
namespace Purelib.Data.CCL.Name.Boxed

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.CCL.Encoding.Parser (State)
open Purelib.Data.CCL.Encoding.Parser.Terminal (affine_prefix_of_noStep sectorTwo_noStep)
open Purelib.Data.CCL.Encoding.Parser.Semantics.Prefix (Represented CanStep represented_of_prefix)
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- Any two nonzero readings of a terminal word bound the squared diagonal of a certificate
representing its terminal input. The two readings may be chosen independently of that input. -/
theorem Basic.Certificate.terminal_floor (cert : Basic.Certificate) {input first second : Canonical} {last : List Bool}
    (atInput : Represented cert.word input) (atLast : Represented last input)
    (terminal : ∀ b, ¬ CanStep (State.parse last) input b)
    (firstNe : first ≠ 0) (firstRep : Represented last first)
    (secondNe : second ≠ 0) (secondRep : Represented last second) :
    normSq (first - second) ≤ cert.box.diagonalSq := by
  have initialWord := affine_prefix_of_noStep atLast terminal atInput
  exact cert.box.normSq_sub_le_diagonalSq (cert.encloses firstNe (represented_of_prefix initialWord firstRep))
    (cert.encloses secondNe (represented_of_prefix initialWord secondRep))

private def east : List Bool := [false, false, false, false]

private theorem east_represents (point : Canonical) (checked : (State.parse east).holdsBool point = true) :
    Encoding.Parser.Semantics.State.Represents (State.parse east) point point :=
  let start := Encoding.Parser.Semantics.State.initialState_represents point
  ⟨start.1, start.2.1, (State.holdsBool_eq_true _ _).mp checked⟩

/-- Every canonical affine word representing one also represents five quarters, so its box has squared diagonal
at least one sixteenth. The four-bit east precursor is terminal for one. -/
theorem Basic.Certificate.unit_floor (cert : Basic.Certificate) (unit : Represented cert.word 1) :
    1 / 16 ≤ cert.box.diagonalSq := by
  have one := east_represents 1 (by decide +kernel)
  have other := east_represents (realPoint (5 / 4)) (by decide +kernel)
  have terminal := sectorTwo_noStep (State.parse east) 1 1 .initialLow 0 false false false rfl one
    (State.parse_det_ne east) (by decide +kernel)
  have floor := cert.terminal_floor unit ⟨1, one⟩ terminal
    (first := 1) (by decide) ⟨1, one⟩ (second := realPoint (5 / 4)) (by decide) ⟨_, other⟩
  exact (by decide +kernel : 1 / 16 = normSq ((1 : Canonical) - realPoint (5 / 4))).trans_le floor

/-- From any state, a request whose squared tolerance is below one sixteenth excludes the unit
from the represented cylinder of the returned certificate. -/
theorem Process.ProgressiveName.request_not_represent_unit (name : Process.ProgressiveName) (state : name.State)
    {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) (small : epsilon ^ 2 < 1 / 16) :
    ¬ Represented (name.certificate (name.request state epsilon positive)).word 1 := by
  intro unit
  exact small.not_ge (((name.certificate _).unit_floor unit).trans (name.accurate state epsilon positive))

/-- No arbitrarily accurate whole-cylinder boxed name can represent the exact unit at every stage. -/
theorem Process.ProgressiveName.not_all_represent_unit (name : Process.ProgressiveName) :
    ¬ ∀ s, Represented (name.certificate s).word 1 := fun represents =>
  name.request_not_represent_unit name.initial (epsilon := 1 / 8) (by decide) (by decide) (represents _)

end Purelib.Data.CCL.Name.Boxed
end
