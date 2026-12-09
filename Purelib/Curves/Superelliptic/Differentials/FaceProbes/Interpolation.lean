module

public import Purelib.Curves.Superelliptic.Differentials.FaceProbes
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Probes.Matrix
import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes.Bounds
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Gaussian.Norm.NormalForm
import Purelib.LinearAlgebra.Gaussian.Norm.Perturbation
import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
import Purelib.Polynomial.Dense.Gaussian.Interpolation
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Pairwise
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Stage-independent coefficient coercivity at the original ordinary probes -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.LinearAlgebra.Matrix (NormalForm Rectangular)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates (ProbeQueries)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}

/-- The interpolation comparison uses unit-disk tests at the same exact affine base probes. -/
private def unitProbeMatrix (mesh : Mesh budget) (coordinates : Coordinates mesh) :=
  curve.probeMatrix (Coordinates.probeOrigin mesh coordinates) (Coordinates.probeDirection mesh coordinates)
    (fun _ => NonzeroEvaluation.unitPoint (degree.value - 1))

/-- The fixed unit-disk test rectangle is injective on the original differential coefficients. -/
private theorem unitProbeMatrix_kernel (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (coefficients : GaussianVector curve.differentialDimension)
    (kernel : ∀ index, (unitProbeMatrix mesh coordinates).apply coefficients index = 0) :
    ∀ index, coefficients index = 0 :=
  (curve.prepareRowPolynomials coefficients).probeMatrix_kernel_trivial _ _
    (Coordinates.probeDirection_nonzero mesh coordinates) _
    (fun _ => NonzeroEvaluation.unitPoint_injective _) kernel

/-- The original box radius and separation control interpolation into the unit disk at every stage. -/
private def interpolationScale (bounds : Coordinates.Evaluations.Bounds mesh coordinates) : Rational :=
  Interpolation.amplification bounds.radius bounds.separation (degree.value - 1)

/-- The same box interpolation amplification is nonnegative. -/
private theorem interpolationScale_nonnegative (bounds : Coordinates.Evaluations.Bounds mesh coordinates) :
    0 ≤ interpolationScale bounds :=
  Interpolation.amplification_nonnegative bounds.radius_nonnegative bounds.separation_positive _

/-- Pad the finite amplification to keep the denominator positive in the empty coefficient case. -/
private def comparisonScale (bounds : Coordinates.Evaluations.Bounds mesh coordinates) : Rational :=
  1 + (Family.total curve.differentialDimension (fun _ => degree.value - 1) : Rational) * interpolationScale bounds

/-- The denominator computed from the original box bounds is strictly positive. -/
private theorem comparisonScale_pos (bounds : Coordinates.Evaluations.Bounds mesh coordinates) :
    0 < comparisonScale bounds :=
  add_pos_of_pos_of_nonneg_direct (by decide)
    (mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (interpolationScale_nonnegative bounds))

/-- Compute a rational lower coefficient from the original ordinary mesh and its saved sheet-box bounds.

A single finite elimination on the unit-disk test rectangle uses the
same fixed base probes as the original geometry. The original sheet
box radius and separation pay the interpolation from actual sheet
samples at any stage to those unit-disk tests.
-/
public def ordinaryProbeInterpolationLower (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) : Rational :=
  (NormalForm.compute (unitProbeMatrix mesh coordinates)).actionLower / comparisonScale bounds

/-- The fixed rational lower coefficient is positive for the complete original coefficient space. -/
public theorem ordinaryProbeInterpolationLower_pos (bounds : Coordinates.Evaluations.Bounds mesh coordinates) :
    0 < ordinaryProbeInterpolationLower mesh coordinates bounds :=
  Fraction.Order.Field.div_pos_direct (NormalForm.compute (unitProbeMatrix mesh coordinates)).actionLower_pos
    (comparisonScale_pos bounds)

/-- Every unit-disk test coordinate is controlled by all actual fixed probe readings at one stage. -/
private theorem unitProbeMatrix_entry_le
    (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (stage : Nat)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    (probe : Fin curve.differentialDimension) (test : Fin (degree.value - 1)) :
    normSq ((unitProbeMatrix mesh coordinates).apply coefficients
      (Family.encode curve.differentialDimension (fun _ => degree.value - 1) ⟨probe, test⟩)) ≤
      Norm.vector ((ordinaryProbeMatrix queries stage).apply coefficients) * interpolationScale bounds := by
  let sheetIndex (index : Fin (degree.value - 1)) : Fin degree.value := Fin.castLE (Nat.sub_le _ _) index
  let node := fun index : Fin (degree.value - 1) => (queries.get probe (sheetIndex index)).geometric.sample stage
  let nodes := List.ofFn node
  let point := NonzeroEvaluation.segmentPoint (Coordinates.probeOrigin mesh coordinates)
    (Coordinates.probeDirection mesh coordinates) curve.differentialDimension probe
  let cleared := curve.clearedPolynomial coefficients rows point
  let output := (ordinaryProbeMatrix queries stage).apply coefficients
  have length : nodes.length = degree.value - 1 := OfFn.Basic.length_ofFn
  have same := rows.probeMatrix_apply (Coordinates.probeOrigin mesh coordinates)
    (Coordinates.probeDirection mesh coordinates) (fun _ => NonzeroEvaluation.unitPoint (degree.value - 1))
    probe test
  change (unitProbeMatrix mesh coordinates).apply coefficients _ =
    cleared.eval (NonzeroEvaluation.unitPoint (degree.value - 1) test) at same
  have radiusBound : ∀ value ∈ nodes, normSq value ≤ bounds.radius := by
    intro value membership
    rcases OfFn.Basic.mem_ofFn.mp membership with ⟨index, rfl⟩
    exact queries.sample_radius bounds probe (sheetIndex index) stage
  have distinct : nodes.Pairwise (fun first last => bounds.separation ≤ normSq (first - last)) :=
    OfFn.Pairwise.pairwise_ofFn_direct node fun first last ordered =>
      queries.sample_separated bounds probe stage (sheetIndex first) (sheetIndex last) ordered
  have observed : ∀ value ∈ nodes, normSq (cleared.eval value) ≤ Norm.vector output := by
    intro value membership
    rcases OfFn.Basic.mem_ofFn.mp membership with ⟨sheet, rfl⟩
    have read := rows.ordinaryProbeMatrix_apply queries stage probe sheet
    dsimp only at read
    rw [queries.input_sample] at read
    have exactReading : output (Family.encode curve.differentialDimension
        (fun _ => degree.value - 1) ⟨probe, sheet⟩) = cleared.eval (node sheet) := read
    exact (congrArg normSq exactReading.symm).trans_le (Norm.coordinate_le_vector output _)
  have upper := (Interpolation.Expansion.prepare cleared nodes).normSq_eval_le
    bounds.radius_nonnegative bounds.separation_positive (Norm.vector_nonnegative output)
    ((curve.clearedPolynomial_length coefficients rows point).trans length.symm).le
    radiusBound distinct observed (NonzeroEvaluation.unitPoint_normSq_lt_one _ test).le
  rw [length] at upper
  exact (congrArg normSq same).trans_le upper

/-- The coefficient lower is valid for all stages of the original retained ordinary probes.

Only the actual original sheet samples enter the output quadrance.
The comparison uses the same physical base probes, and the
original sheet boxes supply one radius and separation before any sampling
stage or coefficient vector is specified.
-/
public theorem ordinaryProbeMatrix_uniform
    (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (stage : Nat)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients) :
    ordinaryProbeInterpolationLower mesh coordinates bounds * Norm.vector coefficients ≤
      Norm.vector ((ordinaryProbeMatrix queries stage).apply coefficients) := by
  let reference := unitProbeMatrix mesh coordinates
  let normal := NormalForm.compute reference
  let output := (ordinaryProbeMatrix queries stage).apply coefficients
  let width : Rational := (Family.total curve.differentialDimension (fun _ => degree.value - 1) : Rational)
  have perEntry (index : Fin (Family.total curve.differentialDimension (fun _ => degree.value - 1))) :
      normSq (reference.apply coefficients index) ≤ Norm.vector output * interpolationScale bounds := by
    let sample := Family.decode curve.differentialDimension (fun _ => degree.value - 1) index
    have read := Family.encode_decode curve.differentialDimension (fun _ => degree.value - 1) index
    exact read ▸ unitProbeMatrix_entry_le queries bounds stage rows sample.1 sample.2
  have lower := normal.actionLower_mul_le (unitProbeMatrix_kernel mesh coordinates) coefficients
  have comparison := Norm.vector_le_of_coordinate_le _ perEntry
  have padded : width * interpolationScale bounds ≤ comparisonScale bounds :=
    le_add_of_nonneg_left (by decide : (0 : Rational) ≤ 1)
  have upper : Norm.vector (reference.apply coefficients) ≤ comparisonScale bounds * Norm.vector output :=
    comparison.trans ((by ring1 :
      width * (Norm.vector output * interpolationScale bounds) =
        (width * interpolationScale bounds) * Norm.vector output).trans_le
      (mul_le_mul_of_nonneg_right_direct padded (Norm.vector_nonnegative output)))
  have divided := (Fraction.Order.Field.div_le_iff_pos (comparisonScale_pos bounds)).mpr
    ((lower.trans upper).trans_eq (mul_comm _ _))
  rw [Fraction.Field.div_eq_mul_inv_direct] at divided
  unfold ordinaryProbeInterpolationLower
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact (by ring1 :
    (normal.actionLower * (comparisonScale bounds)⁻¹) * Norm.vector coefficients =
      (normal.actionLower * Norm.vector coefficients) * (comparisonScale bounds)⁻¹).trans_le divided

end Purelib.Curves.Superelliptic.Curve
