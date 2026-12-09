module

public import Purelib.Approximation.Gaussian.Affine
public import Purelib.Approximation.Gaussian.Name.Coherent.Homography
public import Purelib.Approximation.Gaussian.Division.Prepared.Denominator
import Purelib.Approximation.Gaussian.Affine.Observation
import Purelib.Approximation.Gaussian.Name.Coherent.Request
public import Purelib.Approximation.Gaussian.Process.Homography
public import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Entering an affine chart from a prepared final denominator row -/

public section

namespace Purelib.Approximation.Gaussian.Process.Homography

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (lower_of_close)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2.Matrix
open Name.Coherent (CoherentNamed)
open Equivalence.Observation (Reading Request)
open Division.Prepared (DenominatorPreparation)

/-- The retained original input state and its certified affine denominator floor for a matrix. -/
structure PreparedChart (input : CoherentNamed) (matrix : GaussianMatrix) where
  /-- Every candidate at this input state belongs to the original named state. -/
  base : Based.BasedState input.name.process input.name.state
  /-- The matrix denominator stays apart on this very state. -/
  floor : DenominatorFloor input.name.process base.source matrix

constructive_injectivity PreparedChart

namespace PreparedChart

/-- Separate the denominator of the matrix by one refinement of its original input.

The retained chart uses a quarter of the given apartness floor. Agreement with
the prepared denominator pays the bound for every candidate at the selected
state. The executable refinement needs only the denominator slope and floor.
-/
def ofDenominator (input : CoherentNamed) (m : GaussianMatrix)
    (preparation : DenominatorPreparation (Affine.row m.d m.c input)) : PreparedChart input m := by
  let anchor := preparation.apart.certificate
  let margin := anchor.lowerSq / 4
  have hm : 0 < margin := Field.div_pos_direct anchor.positive (by decide)
  let tolerance := margin / 68
  have ht : 0 < tolerance := Field.div_pos_direct hm (by decide +kernel)
  let sourceTarget := Affine.readingTarget m.c input tolerance
  have hs : 0 < sourceTarget := Affine.readingTarget_pos m.c input ht
  let request := Name.Coherent.Request.channelTarget input sourceTarget
  have hr : 0 < request := Name.Coherent.Request.channelTarget_pos input hs
  let s := input.name.process.refine input.name.state request hr
  let base : Based.BasedState input.name.process input.name.state :=
    ⟨s, fun possible => input.name.process.refine_persists input.name.state request hr possible⟩
  refine ⟨base, margin, hm, ?_⟩
  intro z possible
  let x := Reading.retain input s z possible
  have paid : input.coherent.allowance s < sourceTarget :=
    input.coherent.refine_accurate input.name.state sourceTarget hs request hr
      (Name.Coherent.Request.channelTarget_lt_allowanceRequest input hs)
  let row := Affine.reading m.d m.c x
  let other := Request.build preparation.prepared tolerance ht
  have close := other.reading.distance_le row ht ht other.allowance_lt (Affine.reading_paid _ _ x ht paid)
    (preparation.equivalent.symm.compare 0 0 tolerance ht)
  have large := anchor.lower other.reading.state
    (preparation.prepared.name.process.possible_inside other.reading.possible)
  have recovered : margin * 4 = anchor.lowerSq := Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)
  have bound := lower_of_close (a := other.reading.value) (b := row.value)
    (((Fraction.Field.mul_comm 4 margin).trans recovered).trans_le large)
    (close.trans_eq ((by ring1 : 32 * (tolerance + tolerance) + 4 * tolerance = tolerance * 68).trans
      (Fraction.Field.div_mul_cancel_of_ne margin 68 (by decide +kernel))))
  change margin ≤ normSq (m.c * z + m.d)
  rw [Affine.reading_value, add_comm m.d] at bound
  exact bound

/-- Read the affine output using this same cached state and floor on every subsequent request. -/
@[expose] def output {input : CoherentNamed} {m : GaussianMatrix} (chart : PreparedChart input m) : CoherentNamed :=
  input.homographyAt chart.base.source chart.floor

open Purelib.Geometry.Projective

/-- Every affine output witness reads the projective image of the very same retained input witness. -/
theorem output_witness {input : CoherentNamed} {m : GaussianMatrix} (chart : PreparedChart input m)
    (nonsingular : BoundaryAdjugate.determinant m ≠ 0) (s : chart.output.name.process.State) :
    (chart.output.name.process.witness s).val =
      Line.Gaussian.Proj.affineReading ((input.name.process.homography m nonsingular s.source).witness) := by
  let x := (input.name.process.witness s.source).val
  change (m.a * x + m.b) * (m.c * x + m.d)⁻¹ = (m.a * x + m.b * 1) * (m.c * x + m.d * 1)⁻¹
  rw [mul_one, mul_one]

end PreparedChart
end Purelib.Approximation.Gaussian.Process.Homography
