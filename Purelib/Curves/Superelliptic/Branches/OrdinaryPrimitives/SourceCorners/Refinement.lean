module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.PathModel
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Restaging
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Coherent exact cells of the original ordinary directed source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow
  quarterRadius_le_scale quarterRadius_nonneg)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order (add_nonnegative)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_nonneg_direct
  mul_le_mul_of_nonneg_left_direct mul_le_mul_of_nonneg_right_direct)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

/-- Retain the original exact models and the magnitude bound from their first stored sample. -/
private def ofSourceModels (model : Nat → PathModel) (scale : Rational)
    (nonnegative : 0 ≤ scale) (exactModel : ∀ stage, (model stage).aggregateAllowance = 0)
    (close : ∀ {earlier later}, earlier ≤ later →
      normSq ((model later).integralSample - (model earlier).integralSample) ≤ quarterRadius scale earlier) :
    RefinementProgram := by
  let reference := (model 0).integralSample
  let center := 2 * (scale + normSq reference)
  have centerNonnegative : 0 ≤ center :=
    mul_nonneg_direct (by decide) (add_nonnegative nonnegative (normSq_nonneg _))
  refine ⟨model, scale, nonnegative, ?_, ?_, center, centerNonnegative, ?_⟩
  · intro stage
    exact (exactModel stage).trans_le (quarterRadius_nonneg nonnegative stage)
  · intro earlier later order
    exact (normSq_eq_canonical _).symm.trans_le (close order)
  · intro stage
    let reading := (model stage).integralSample
    have displacement := (close (Nat.zero_le stage)).trans (quarterRadius_le_scale nonnegative 0)
    have sum := normSq_sub_le_via reading reference 0
    have original := congrArg normSq (Gaussian.Basic.sub_zero reading)
    have anchor := congrArg (fun point => 2 * (normSq (reading - reference) + normSq point))
      (Gaussian.Basic.sub_zero reference)
    have bounded := (original.symm.trans_le (sum.trans_eq anchor)).trans
      (mul_le_mul_of_nonneg_left_direct (add_le_add_direct displacement
        (Rat.Fraction.Order.Basic.le_refl (normSq reference))) (by decide : (0 : Rational) ≤ 2))
    exact (normSq_eq_canonical _).symm.trans_le bounded

/-- The exact source-model program uses the original model function. -/
private theorem ofSourceModels_model (model : Nat → PathModel) (scale : Rational)
    (nonnegative : 0 ≤ scale) (exactModel : ∀ stage, (model stage).aggregateAllowance = 0)
    (close : ∀ {earlier later}, earlier ≤ later →
      normSq ((model later).integralSample - (model earlier).integralSample) ≤ quarterRadius scale earlier)
    (stage : Nat) :
    (ofSourceModels model scale nonnegative exactModel close).model stage = model stage := rfl

set_option cleanup.letToHave false in
/-- Prepare the exact directed source program from the original paid ordinary banks.

Each stage consumes its retained Model and primitive table. The original
fixed physical chord and full-row coefficient payment bound its movement,
using the whole-face query on the same sheet at both paid stages.
-/
public def prepareSourceRefinement
    (paid : (stage : Nat) → LeafRefinements models (quarterRadius 1 stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count) :
    let position := Coordinates.sourcePosition refined coordinates assembly source
    let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
    rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound → RefinementProgram := by
  intro position retained bounds
  let projected := source.project assembly.triangulation.faces
  let width := normSq (vertices.coordinate projected.finish - vertices.coordinate projected.start)
  let gain := bounds.2.2.val
  let scale := 8 * gain * width
  let model := fun stage => (primitives stage).sourcePathModel assembly source
  have widthNonnegative : 0 ≤ width := normSq_nonneg _
  have gainNonnegative : 0 ≤ gain := bounds.2.2.property.2
  have scaleNonnegative : 0 ≤ scale :=
    mul_nonneg_direct (mul_nonneg_direct (by decide) gainNonnegative) widthNonnegative
  have close {earlier later : Nat} (order : earlier ≤ later) :
      normSq ((model later).integralSample - (model earlier).integralSample) ≤ quarterRadius scale earlier := by
    have exactSamples := congrArg₂ (fun last first : Canonical => normSq (last - first))
      ((primitives later).sourcePathModel_integral assembly source)
      ((primitives earlier).sourcePathModel_integral assembly source)
    have paidGap := source_increment_restaged_le (earlierPaid := paid earlier) (laterPaid := paid later)
      (primitives earlier) (primitives later) assembly ordered source bounds
    have antitone := quarterRadius_antitone (show (0 : Rational) ≤ 1 from by decide) order
    have fixed := Rat.Fraction.Order.Basic.le_refl (quarterRadius 1 earlier)
    have affine : 4 * gain * (quarterRadius 1 earlier + quarterRadius 1 earlier) * width =
        quarterRadius scale earlier := by
      rw [quarterRadius_eq_mul_pow 1 earlier, quarterRadius_eq_mul_pow scale earlier]
      unfold scale
      ring1
    exact exactSamples.trans_le (paidGap.trans
      ((mul_le_mul_of_nonneg_right_direct
        (mul_le_mul_of_nonneg_left_direct (add_le_add_direct fixed antitone)
          (mul_nonneg_direct (by decide) gainNonnegative)) widthNonnegative).trans_eq affine))
  exact ofSourceModels model scale scaleNonnegative
    (fun stage => (primitives stage).sourcePathModel_allowance assembly source) close

set_option cleanup.letToHave false in
/-- Each exact stage retains the supplied original paid primitive's ordered source cell. -/
public theorem prepareSourceRefinement_model
    (paid : (stage : Nat) → LeafRefinements models (quarterRadius 1 stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count) :
    let position := Coordinates.sourcePosition refined coordinates assembly source
    let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
    ∀ (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound) (stage : Nat),
      (prepareSourceRefinement paid primitives assembly ordered source bounds).model stage =
        (primitives stage).sourcePathModel assembly source := by
  intros position retained bounds stage
  unfold prepareSourceRefinement
  exact ofSourceModels_model ..

set_option cleanup.letToHave false in
/-- Each stage of the coherent source program reads the original corner table increment. -/
public theorem prepareSourceRefinement_sample
    (paid : (stage : Nat) → LeafRefinements models (quarterRadius 1 stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count) :
    let position := Coordinates.sourcePosition refined coordinates assembly source
    let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
    ∀ (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound) (stage : Nat),
      ((prepareSourceRefinement paid primitives assembly ordered source bounds).model stage).integralSample =
        source.increment ((primitives stage).cornerValues assembly) := by
  intros position retained bounds stage
  exact (congrArg PathModel.integralSample
    (prepareSourceRefinement_model paid primitives assembly ordered source bounds stage)).trans
    ((primitives stage).sourcePathModel_integral assembly source)

set_option cleanup.letToHave false in
/-- Every model of the coherent ordinary source integrates its original displayed polynomial exactly. -/
public theorem prepareSourceRefinement_allowance
    (paid : (stage : Nat) → LeafRefinements models (quarterRadius 1 stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count) :
    let position := Coordinates.sourcePosition refined coordinates assembly source
    let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
    ∀ (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound) (stage : Nat),
      ((prepareSourceRefinement paid primitives assembly ordered source bounds).model stage).aggregateAllowance =
        0 := by
  intros position retained bounds stage
  exact (congrArg PathModel.aggregateAllowance
    (prepareSourceRefinement_model paid primitives assembly ordered source bounds stage)).trans
    ((primitives stage).sourcePathModel_allowance assembly source)

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
