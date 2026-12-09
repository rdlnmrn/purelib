module

public import Purelib.Data.CCL.Encoding.Cylinder.Certificate
import Purelib.Data.CCL.Encoding.Block.Semantics
import Purelib.Geometry.Projective.Line.Matrix.Gaussian
import Purelib.Geometry.Projective.SectorBlock.Tail.Projective
import Purelib.Data.Gaussian.Power

/-! Construction and affine readback of a canonical regular leading block. -/

public section

namespace Purelib.Data.CCL.Encoding.Cylinder

open Purelib.Data.ComplexContinuedFraction.Encoding (Sector)
open Purelib.Data.Gaussian
open Purelib.Geometry.Projective
open Projective (ProjectiveRealizes)

/-- Realize a regular block from any value in its canonical annulus and sector, including the terminal representative.

The homogeneous witness reconstructs the gamma-scaled input with precisely the supplied block and no suffix. -/
def CompletedProjectivePrefixCertificate.ofRegular (exponent : Nat) (sector : Sector) (value : Basic.Canonical)
    (band : Sector.Band value) (holds : sector.Holds value) :
    {cert : CompletedProjectivePrefixCertificate // cert.blocks = [⟨.regular, exponent, sector⟩] ∧
      cert.witness.Equivalent (Line.Proj.affine (Power.natPow Basic.Canonical.gamma exponent * value))} := by
  let block : Block := ⟨.regular, exponent, sector⟩
  let model := SectorBlock.Tail.ofBand value band holds
  let tail := SectorBlock.Tail.ProjectiveTail.ofTail model.val
  let realizes := ProjectiveRealizes.step block tail (.done tail.point tail.valid)
  exact ⟨⟨[block], _, realizes⟩, rfl, Block.Semantics.Tail.regularBlock_act_equivalent
    exponent model.val value _ model.property rfl⟩

/-- Every realization beginning with a regular block is finite and reads as its gamma-scaled canonical sector value.

An arbitrary suffix and any valid rescaling of the projective tail give the same affine readback. -/
theorem Projective.ProjectiveRealizes.regular_head {exponent : Nat} {sector : Sector} {suffix : List Block}
    {point : Line.GaussianLine} (realizes : ProjectiveRealizes (⟨.regular, exponent, sector⟩ :: suffix) point) :
    ∃ value, Sector.Band value ∧ sector.Holds value ∧ point.q ≠ 0 ∧
      Line.Gaussian.Proj.affineReading point = Power.natPow Basic.Canonical.gamma exponent * value := by
  cases realizes with
  | step block tail rest =>
    let block : Block := ⟨.regular, exponent, sector⟩
    let image := Line.Matrix.act block.matrix tail.point
    have finish (v : Basic.Canonical) (models : tail.model.ModelsValue v) (band : Sector.Band v)
        (holds : sector.Holds v) :
        ∃ value, Sector.Band value ∧ sector.Holds value ∧ image.q ≠ 0 ∧
          Line.Gaussian.Proj.affineReading image = Power.natPow Basic.Canonical.gamma exponent * value := by
      let z := Power.natPow Basic.Canonical.gamma exponent * v
      have middle := Line.Matrix.Gaussian.Mat2.act_hasNonzeroCoordinate block.matrix_det_ne_zero tail.model_valid
      have eqv : image.Equivalent (Line.Proj.affine z) := Line.Gaussian.Proj.equivalent_trans
        (Line.Matrix.act_respects_equivalent block.matrix tail.equivalent)
        (Block.Semantics.Tail.regularBlock_act_equivalent exponent tail.model v z models rfl)
        middle (Line.Gaussian.Proj.affine_hasNonzeroCoordinate z)
      have finite := Line.Gaussian.Proj.denominator_ne_zero_of_equivalent_affine
        (block.act_projectiveTail_valid tail) eqv
      exact ⟨v, band, holds, finite, Line.Gaussian.Proj.affineReading_eq_of_equivalent finite eqv⟩
    cases modelEq : tail.model with
    | omega => exact finish sector.rep (by rw [modelEq]; rfl) sector.rep_band sector.rep_holds
    | affine _ value compatible => exact finish value (by rw [modelEq]; rfl) compatible.band compatible.holds

end Purelib.Data.CCL.Encoding.Cylinder
