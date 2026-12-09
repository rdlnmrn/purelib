module

public import Purelib.Curves.Superelliptic.Branches.Holes.Sampling
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Paired parameter and affine readings of original hole programs

The original nominal parents, retained caches and ordered occurrences stay
unchanged. Construction, quantitative laws and exact readbacks remain in
the same mathematical namespaces.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

/-- The retained positive power bound gives a positive separation denominator. -/
theorem separationMultiplier_positive {lipschitz : Fraction.Rational} (positive : 0 < lipschitz) :
    0 < 32 * lipschitz :=
  Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) positive

/-- The retained Taylor and inverse data bound a parameter remainder over a squared width and residual sum.

Both coefficients are read from the original branch and cap caches. The
source displacement is quadratic in the squared width. The target term
keeps the signed occurrence's actual movement scale and inverse margin.
-/
@[expose] def remainderBound (overlaps : BranchOverlaps cycle start capSquare) (index : Fin cycle.edges.length)
    (width residual : Fraction.Rational) : Fraction.Rational :=
  let occurrence := boundary.occurrence (cycle.source index).position
  let sourceCoefficient := overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index
  let targetCoefficient := overlaps.cap.coefficient
  4 * (sourceCoefficient * (Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1) * width) ^ 2 +
    targetCoefficient * (16 * (occurrence.movementScale * width + residual) / occurrence.derivativeMargin) ^ 2 +
      residual) / overlaps.parameters.derivativeMargin

/-- The specific retained remainder expression scales quadratically with a unit-bounded squared width.

Both derivative margins are positive, and the movement and target
coefficients are nonnegative. The source term scales exactly, while a
unit-bounded width controls the target term by the same squared factor.
-/
private theorem quadratic_remainder_scale
    (source target direction scale inverse margin width : Fraction.Rational)
    (targetNonnegative : 0 ≤ target) (scaleNonnegative : 0 ≤ scale)
    (inversePositive : 0 < inverse) (marginPositive : 0 < margin) (inside : 0 ≤ width ∧ width ≤ 1) :
    4 * (source * (direction * width) ^ 2 +
      target * (16 * (scale * width + width ^ 2) / inverse) ^ 2 + width ^ 2) / margin ≤
      (4 * (source * (direction * 1) ^ 2 +
        target * (16 * (scale * 1 + 1) / inverse) ^ 2 + 1) / margin) * width ^ 2 := by
  rewrite [Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct]
  have squareSmall : width ^ 2 ≤ width := by
    rewrite [pow_two]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2 inside.1).trans_eq (Fraction.Field.one_mul _)
  have movement : scale * width + width ^ 2 ≤ (scale + 1) * width :=
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (scale * width)) squareSmall).trans_eq (by ring1)
  have numerator := Arithmetic.mul_le_mul_of_nonneg_left_direct movement
    (show (0 : Fraction.Rational) ≤ 16 by decide)
  have bound : 16 * (scale * width + width ^ 2) / inverse ≤ (16 * (scale + 1) / inverse) * width :=
    (Fraction.Order.Field.divide_mono numerator inversePositive).trans_eq (by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1)
  have movementNonnegative : 0 ≤ scale * width + width ^ 2 :=
    Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct scaleNonnegative inside.1)
      (Arithmetic.pow_nonneg_direct inside.1 2)
  have nonnegative := Fraction.Order.Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 16) movementNonnegative)
      inversePositive.le
  have targetBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct nonnegative bound 2) targetNonnegative
  have total := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Fraction.Order.Basic.le_refl (source * (direction * width) ^ 2)) targetBound)
    (Fraction.Order.Basic.le_refl (width ^ 2))
  have scaled := Fraction.Order.Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct total (show (0 : Fraction.Rational) ≤ 4 by decide)) marginPositive
  exact scaled.trans_eq (by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Paying the square of a unit-bounded squared width gives a uniform quadratic remainder coefficient.

The coefficient is the same original retained bound evaluated at width
and residual one. Both Taylor coefficients, the signed movement scale
and both distinct derivative margins retain their original owners.
-/
theorem remainderBound_quadratic (overlaps : BranchOverlaps cycle start capSquare) (index : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1) :
    overlaps.remainderBound index width (width ^ 2) ≤ overlaps.remainderBound index 1 1 * width ^ 2 := by
  have coefficientPositive : 0 < overlaps.cap.coefficient := by
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  exact quadratic_remainder_scale _ _ _ _ _ _ _ coefficientPositive.le
    (boundary.occurrence (cycle.source index).position).movementScale_nonneg
    (boundary.occurrence (cycle.source index).position).derivativeMargin_positive
    overlaps.parameters.derivativeMargin_positive inside

/-- A positive residual allowance gives the same retained remainder bound strict positivity.

The original Taylor coefficients and boundary derivative margin are
positive. Both displacement terms are squares, so the positive residual
makes the complete scaled sum positive.
-/
theorem remainderBound_positive (overlaps : BranchOverlaps cycle start capSquare) (index : Fin cycle.edges.length)
    {width residual : Fraction.Rational} (positive : 0 < residual) :
    0 < overlaps.remainderBound index width residual := by
  have source := Arithmetic.mul_nonneg_direct
    (overlaps.cap.neighborhoods.sourceTaylor_positive higher (faces.holes[hole.val]'hole.isLt).index).le
    (Arithmetic.sq_nonneg_direct
      (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1) * width))
  have coefficientPositive : 0 < overlaps.cap.coefficient := by
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  have target := Arithmetic.mul_nonneg_direct coefficientPositive.le
    (Arithmetic.sq_nonneg_direct
      (16 * ((boundary.occurrence (cycle.source index).position).movementScale * width + residual) /
        (boundary.occurrence (cycle.source index).position).derivativeMargin))
  have nonnegative := (Fraction.Field.zero_add (0 : Fraction.Rational)).symm.trans_le
    (Arithmetic.add_le_add_direct source target)
  have sum := Arithmetic.add_le_add_right_direct nonnegative residual
  have positiveSum := positive.trans_le ((Fraction.Field.zero_add residual).symm.trans_le sum)
  exact Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 4) positiveSum)
    overlaps.parameters.derivativeMargin_positive

/-- The cached parameter and affine-base samples of the same original packet point program. -/
abbrev ParameterReading (overlaps : BranchOverlaps cycle start capSquare)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (stage : Nat) (index : Fin cycle.edges.length) : Type :=
  {parameter : Gaussian.Basic.Canonical // parameter = (readings.overlap index).input.sample stage} ×
    {base : Gaussian.Basic.Canonical // base = (readings.samples index).input.sample 0}

/-- One retained rational time, the actual complete packet programs there and their cached parameter samples.

Every scalar reading belongs to the same stored branch-overlap input at
the displayed common stage. Its complete point and branch inverse caches
are retained alongside the materialized finite vector of readings.
-/
abbrev ParameterPoint (overlaps : BranchOverlaps cycle start capSquare) (stage : Nat) : Type 2 :=
  (endpoint : Subdivision.Endpoint) ×
  (readings : overlaps.At endpoint.parameter endpoint.inside) ×
    DependentVector (ParameterReading overlaps readings stage)

namespace ParameterPoint

variable {overlaps : BranchOverlaps cycle start capSquare} {stage : Nat}

/-- Read the original rational parameter with its retained unit-interval bounds. -/
@[expose] def endpoint (point : ParameterPoint overlaps stage) : Subdivision.Endpoint := point.1

/-- Read the same original packet programs prepared at the retained parameter. -/
@[expose] def readings (point : ParameterPoint overlaps stage) :
    overlaps.At point.endpoint.parameter point.endpoint.inside := point.2.1

/-- Transport the same complete packet programs to an equal rational parameter without preparing a point again. -/
@[expose] def readingsAt (point : ParameterPoint overlaps stage) {time : Fraction.Rational}
    (same : point.endpoint.parameter = time) (inside : 0 ≤ time ∧ time ≤ 1) : overlaps.At time inside := by
  cases same
  exact point.readings

/-- Equal-time transport preserves the original complete packet-program vector. -/
theorem readingsAt_heq (point : ParameterPoint overlaps stage) {time : Fraction.Rational}
    (same : point.endpoint.parameter = time) (inside : 0 ≤ time ∧ time ≤ 1) :
    HEq (point.readingsAt same inside) point.readings := by
  cases same
  rfl

/-- Equal-time transport reads the same original signed point program from the complete packet bank. -/
theorem readingsAt_value (point : ParameterPoint overlaps stage) {time : Fraction.Rational}
    (same : point.endpoint.parameter = time) (inside : 0 ≤ time ∧ time ≤ 1)
    (index : Fin cycle.edges.length) :
    ((point.readingsAt same inside).samples index).value = (point.readings.samples index).value := by
  cases same
  rfl

/-- Read the already sampled branch parameter at the actual original packet edge. -/
@[expose] def get (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    Gaussian.Basic.Canonical := (point.2.2.get index).1.val

/-- Read the already sampled affine base of the same actual original packet point program. -/
@[expose] def affine (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    Gaussian.Basic.Canonical := (point.2.2.get index).2.val

/-- The cached scalar is an actual sample of the same stored packet parameter input. -/
theorem get_eq (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    point.get index = (point.readings.overlap index).input.sample stage := (point.2.2.get index).1.property

/-- Equal-time transport keeps the same cached parameter sample of the original packet program. -/
theorem get_eq_at (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (same : point.endpoint.parameter = time) (inside : 0 ≤ time ∧ time ≤ 1) :
    point.get index = ((point.readingsAt same inside).overlap index).input.sample stage := by
  cases same
  exact point.get_eq index

/-- The cached affine base belongs to the same original signed packet occurrence and retained time. -/
theorem affine_eq (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    point.affine index = (boundary.occurrence (cycle.source index).position).point point.endpoint.parameter :=
  (point.2.2.get index).2.property.trans ((point.readings.samples index).input_sample 0)

/-- The same cached parameter and affine readings pay their original curve equation at the retained sample stage. -/
theorem curve_residual (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (point.get index ^ sheets - curve.polynomial.eval (point.affine index)) ≤
      quarterRadius 1 stage := by
  rewrite [point.get_eq index, point.affine_eq index]
  exact point.readings.parameter_residual index stage

/-- The original polynomial is nonzero at the same cached affine reading of every retained packet point. -/
theorem affine_nonzero (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    curve.polynomial.eval (point.affine index) ≠ 0 := by
  intro zero
  have lower := (overlaps.parameters.clearance.lower _
    (boundary.point_onBoundary (cycle.source index).position point.endpoint.inside)).trans_eq
      (Gaussian.Norm.Basic.normSq_eq_canonical _).symm
  have positive := overlaps.parameters.clearance.positive.trans_le lower
  rewrite [← point.affine_eq index, zero, Gaussian.Norm.Basic.normSq_zero] at positive
  exact positive.2 (Rat.Fraction.Order.Basic.le_refl 0)

/-- The cached affine base uses the same actual indexed packet edge's retained ordered endpoints. -/
theorem affine_eq_line (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    point.affine index = Affine.line (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
      (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish -
        vertices.coordinate (cycle.edges[index.val]'index.isLt).start) point.endpoint.parameter :=
  (point.affine_eq index).trans (source_point cycle index point.endpoint.parameter)

/-- The original packet's positive quadrance floor holds for each same cached parameter sample. -/
theorem lower (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq (point.get index) :=
  (point.readings.parameter_lower index stage).trans_eq (congrArg Gaussian.Norm.Basic.normSq (point.get_eq index)).symm

/-- Each cached parameter sample lies in the same original branch cap. -/
theorem inside (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    overlaps.cap.box.Contains (point.get index) :=
  (point.get_eq index).symm ▸ point.readings.cap_inside index stage

/-- The same retained affine reading belongs to the original selected branch cell. -/
theorem affine_inside (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains (point.affine index) := by
  rewrite [point.affine_eq index]
  exact boundary.point_inside (cycle.source index).position point.endpoint.inside

/-- Two original paired observations satisfy the same branch cell's quantitative inverse estimate. -/
theorem affine_inverse_bound {firstStage secondStage : Nat}
    (first : ParameterPoint overlaps firstStage) (second : ParameterPoint overlaps secondStage)
    (firstIndex secondIndex : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) ≤
      4 * Gaussian.Norm.Basic.normSq
        (curve.polynomial.eval (first.affine firstIndex) - curve.polynomial.eval (second.affine secondIndex)) /
          (neighborhoods.separation higher).margin :=
  domains.inverse_bound (faces.holes[hole.val]'hole.isLt).index
    (first.affine_inside firstIndex) (second.affine_inside secondIndex)

/-- The retained power multiplier and actual sample residuals control separation of two paired observations.

The same affine inverse estimate is multiplied by its original positive
margin. Two finite triangle estimates compare the actual polynomial
values through the stored parameter powers. Both residual terms use the
original shared sample stage, and the power difference uses the one
retained cap multiplier.
-/
theorem affine_separation (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps stage) (firstIndex secondIndex : Fin cycle.edges.length) :
    (neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) ≤
      16 * sampling.lipschitz * Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex) +
        24 * quarterRadius 1 stage := by
  have inverse := (Fraction.Order.Field.le_div_iff_pos
    (neighborhoods.separation higher).margin_pos).mp (first.affine_inverse_bound second firstIndex secondIndex)
  have power := sampling.power_bound (first.inside firstIndex) (second.inside secondIndex)
  have firstResidual := (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (first.curve_residual firstIndex)
  have lastResidual := second.curve_residual secondIndex
  have middle := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (first.get firstIndex ^ sheets) (second.get secondIndex ^ sheets)
    (curve.polynomial.eval (second.affine secondIndex))).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct power lastResidual) (by decide : (0 : Fraction.Rational) ≤ 2))
  have values := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (curve.polynomial.eval (first.affine firstIndex)) (first.get firstIndex ^ sheets)
    (curve.polynomial.eval (second.affine secondIndex))).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstResidual middle) (by decide : (0 : Fraction.Rational) ≤ 2))
  have scaled := inverse.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct values
    (by decide : (0 : Fraction.Rational) ≤ 4))
  exact (Fraction.Field.mul_comm _ _).trans_le (scaled.trans_eq (by ring1))

/-- The original observations retain a computed lower bound on their actual parameter separation.

The residual correction remains explicit, so a nonpositive lower bound
makes no apartness claim. Refining the same sample stage decreases that
correction without changing either original affine observation.
-/
theorem parameter_distance_lower (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps stage) (firstIndex secondIndex : Fin cycle.edges.length) :
    ((neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) -
        24 * quarterRadius 1 stage) / (16 * sampling.lipschitz) ≤
          Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex) := by
  apply (Fraction.Order.Field.div_le_iff_pos
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 16) sampling.lipschitz_positive)).mpr
  have paid := Arithmetic.sub_le_sub_right_direct (first.affine_separation sampling second firstIndex secondIndex)
    (24 * quarterRadius 1 stage)
  exact paid.trans_eq (by ring1)

/-- A positive computed separation margin proves apartness of the same original parameter readings. -/
theorem parameter_ne (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps stage) (firstIndex secondIndex : Fin cycle.edges.length)
    (paid : 24 * quarterRadius 1 stage < (neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex)) :
    first.get firstIndex ≠ second.get secondIndex := by
  intro same
  have bound := first.affine_separation sampling second firstIndex secondIndex
  rewrite [same, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero, Fraction.Field.mul_zero_direct,
    Fraction.Field.zero_add] at bound
  exact paid.not_ge bound

/-- Resample the original retained parameter programs while reusing every complete affine reading.

The original endpoint, whole packet-reading bank and stored affine values
are preserved. Only the parameter channel is sampled at the requested
stage; this operation prepares no inverse, root family or point program.
-/
@[expose] def resample (point : ParameterPoint overlaps stage) (later : Nat) : ParameterPoint overlaps later :=
  let points := DependentVector.ofFn fun index =>
    (⟨⟨(point.readings.overlap index).input.sample later, rfl⟩, (point.2.2.get index).2⟩ :
      ParameterReading overlaps point.readings later index)
  ⟨point.endpoint, point.readings, points⟩

/-- Resampling preserves the same complete original time record. -/
theorem resample_endpoint (point : ParameterPoint overlaps stage) (later : Nat) :
    (point.resample later).endpoint = point.endpoint := rfl

/-- Resampling keeps the identical whole packet-reading bank. -/
theorem resample_readings (point : ParameterPoint overlaps stage) (later : Nat) :
    HEq (point.resample later).readings point.readings := by rfl

/-- The resampled parameter is the requested reading of the same original cached input program. -/
theorem resample_get (point : ParameterPoint overlaps stage) (later : Nat) (index : Fin cycle.edges.length) :
    (point.resample later).get index = (point.readings.overlap index).input.sample later := by
  unfold resample get
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Resampling preserves every original stored affine value without reading that channel again. -/
theorem resample_affine (point : ParameterPoint overlaps stage) (later : Nat) (index : Fin cycle.edges.length) :
    (point.resample later).affine index = point.affine index := by
  unfold resample affine
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Resampling preserves the complete original program bank transported to the same specified time. -/
theorem resample_readingsAt (point : ParameterPoint overlaps stage) (later : Nat) {time : Fraction.Rational}
    (same : point.endpoint.parameter = time) (inside : 0 ≤ time ∧ time ≤ 1) :
    (point.resample later).readingsAt
      ((congrArg Subdivision.Endpoint.parameter (point.resample_endpoint later)).trans same) inside =
        point.readingsAt same inside := by
  cases same
  rfl

/-- The original finite-search receipt with its cached target tied to two retained affine observations. -/
abbrev SeparationRequest (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps stage) (firstIndex secondIndex : Fin cycle.edges.length) : Type :=
  (target : {value : Fraction.Rational // value = (neighborhoods.separation higher).margin *
    Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) / 48}) ×
    Search.Selection 1 sampling.stage target.val

/-- A positive affine distance and original derivative margin give a positive separation request. -/
private theorem separationTarget_positive {margin distance : Fraction.Rational}
    (marginPositive : 0 < margin) (distancePositive : 0 < distance) : 0 < margin * distance / 48 :=
  Fraction.Order.Field.div_pos_direct (Arithmetic.mul_pos_direct marginPositive distancePositive)
    (Fraction.Cast.Order.natCast_pos_direct (n := 48) (by decide))

/-- Compute a retained sample-stage request separating two original distinct affine observations.

The original cap supplies its cached neighborhood certificate as data.
The actual affine distance and that same margin determine one positive
request, retained beside the existing certified finite search receipt.
No geometric separation or successful-search certificate is supplied.
-/
def separationRequest (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps stage) (firstIndex secondIndex : Fin cycle.edges.length)
    (different : first.affine firstIndex ≠ second.affine secondIndex) :
    SeparationRequest sampling first second firstIndex secondIndex :=
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let distance := Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex)
  let target := margin * distance / 48
  have marginEq : margin = (neighborhoods.separation higher).margin :=
    congrArg (fun family : Neighborhoods curve => (family.separation higher).margin) overlaps.cap.neighborhoods_eq
  have distancePositive : 0 < distance := Gaussian.Norm.Basic.normSq_pos
    (fun zero => different (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero))
  have targetPositive : 0 < target := separationTarget_positive
    (overlaps.cap.neighborhoods.separation higher).margin_pos distancePositive
  ⟨⟨target, congrArg (fun value : Fraction.Rational => value * distance / 48) marginEq⟩,
    Search.Selection.build 1 (by decide) sampling.stage target targetPositive⟩

/-- The retained request gives a positive quantitative lower bound after resampling the same two observations.

The request's actual returned stage pays both original residuals. The
parameter separation is bounded below by the same original affine distance,
derivative margin and cached cap power multiplier.
-/
theorem separationRequest_distance (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps stage) (firstIndex secondIndex : Fin cycle.edges.length)
    (request : SeparationRequest sampling first second firstIndex secondIndex) :
    (neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) / (32 * sampling.lipschitz) <
        Gaussian.Norm.Basic.normSq ((first.resample request.2.stage).get firstIndex -
          (second.resample request.2.stage).get secondIndex) := by
  have accurate := (request.2.later_accurate (Nat.le_refl _)).trans_eq request.1.property
  have paid := (Fraction.Order.Field.lt_div_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 48) (by decide))).mp accurate
  have bound := (first.resample request.2.stage).affine_separation sampling
    (second.resample request.2.stage) firstIndex secondIndex
  rewrite [first.resample_affine, second.resample_affine] at bound
  have twice := Arithmetic.mul_le_mul_of_nonneg_left_direct bound (by decide : (0 : Fraction.Rational) ≤ 2)
  have left : 2 * ((neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex)) =
        (neighborhoods.separation higher).margin *
          Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) +
            (neighborhoods.separation higher).margin *
              Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) := by ring1
  have right : 2 * (16 * sampling.lipschitz *
      Gaussian.Norm.Basic.normSq ((first.resample request.2.stage).get firstIndex -
        (second.resample request.2.stage).get secondIndex) + 24 * quarterRadius 1 request.2.stage) =
      (32 * sampling.lipschitz) * Gaussian.Norm.Basic.normSq ((first.resample request.2.stage).get firstIndex -
        (second.resample request.2.stage).get secondIndex) + quarterRadius 1 request.2.stage * 48 := by ring1
  rewrite [left, right] at twice
  have strict := twice.trans_lt (Arithmetic.add_lt_add_left_direct paid _)
  have cancelled := Arithmetic.lt_of_add_lt_add_right_direct strict
  apply (Fraction.Order.Field.div_lt_iff_pos
    (separationMultiplier_positive sampling.lipschitz_positive)).mpr
  exact cancelled.trans_eq (Fraction.Field.mul_comm _ _)

/-- Sample a supplied original packet-program vector once while retaining the complete identical vector.

The actual endpoint and programs remain linked to the result. Only the
finite vector of scalar readings is constructed; no point program or
branch inverse is prepared by this operation.
-/
@[expose] def ofReadings (overlaps : BranchOverlaps cycle start capSquare)
    (stage : Nat) (endpoint : Subdivision.Endpoint)
    (readings : overlaps.At endpoint.parameter endpoint.inside) :
    {point : ParameterPoint overlaps stage // point.endpoint = endpoint ∧ HEq point.readings readings} :=
  let points := DependentVector.ofFn fun index =>
    (⟨⟨(readings.overlap index).input.sample stage, rfl⟩,
      (readings.samples index).input.sample 0, rfl⟩ : ParameterReading overlaps readings stage index)
  ⟨⟨endpoint, readings, points⟩, rfl, by rfl⟩

/-- A supplied program bank is sampled exactly once at its requested retained stage and indexed occurrence. -/
theorem ofReadings_get (overlaps : BranchOverlaps cycle start capSquare) (stage : Nat) (endpoint : Subdivision.Endpoint)
    (readings : overlaps.At endpoint.parameter endpoint.inside) (index : Fin cycle.edges.length) :
    (ofReadings overlaps stage endpoint readings).val.get index = (readings.overlap index).input.sample stage := by
  unfold ofReadings get
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Materialize the original packet programs once at a rational time and cache each actual parameter sample once. -/
@[expose] def ofEndpoint (overlaps : BranchOverlaps cycle start capSquare)
    (stage : Nat) (endpoint : Subdivision.Endpoint) :
    {point : ParameterPoint overlaps stage // point.endpoint = endpoint} :=
  let readings := overlaps.atParameter endpoint.parameter endpoint.inside
  let point := ofReadings overlaps stage endpoint readings
  ⟨point.val, point.property.1⟩

/-- Point construction retains the supplied complete original time record. -/
theorem ofEndpoint_endpoint (overlaps : BranchOverlaps cycle start capSquare)
    (stage : Nat) (endpoint : Subdivision.Endpoint) :
    (ofEndpoint overlaps stage endpoint).val.endpoint = endpoint := (ofEndpoint overlaps stage endpoint).property

/-- The cached point is an actual reading of its same original signed inverse program at the retained cofinal stage. -/
theorem original_sample (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    point.get index = (point.readings.samples index).geometric.sample
      (max (point.readings.overlap index).floor stage) :=
  (point.get_eq index).trans (((point.readings.overlap index).input_sample stage).trans
    (congrArg (fun source : GeometricApproximation =>
      source.sample (max (point.readings.overlap index).floor stage)) (point.readings.overlap index).source_eq))

/-- Read the same original sheet source box from the point's retained coordinate track.

The point program supplies the actual source owner. Its box is the original
signed occurrence's inverse frame box, independently of the sample stage
and without reconstructing an inverse bank from the point's type.
-/
def sheetBox (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) : Geometry.Rational.Box :=
  (point.readings.samples index).coordinate.source.initial.box

/-- The point's retained sheet box is the original signed frame box at its actual packet label. -/
theorem sheetBox_eq (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    point.sheetBox index = Occurrence.Coordinates.sourceBox
      (boundary.occurrence (cycle.source index).position)
      (overlaps.coordinates.get (cycle.source index).position) (cycle.source index).sheet :=
  (point.readings.samples index).source_box_eq

/-- Every actual retained parameter reading stays in its original sheet source box. -/
theorem get_inside_sheetBox (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    (point.sheetBox index).Contains (point.get index) := by
  rewrite [point.sheetBox_eq, point.original_sample]
  exact (point.readings.samples index).geometric_inside _

/-- All retained points and independent stages of one original packet row have the same sheet source box. -/
theorem sheetBox_same {otherStage : Nat} (first : ParameterPoint overlaps stage)
    (last : ParameterPoint overlaps otherStage) (index : Fin cycle.edges.length) :
    first.sheetBox index = last.sheetBox index :=
  (first.sheetBox_eq index).trans (last.sheetBox_eq index).symm

/-- Different retained sheets over the same original occurrence have separated point source boxes.

The actual packet labels supply both original sheet indices. Transporting
only their displayed occurrence equality preserves the same retained
coordinate bank and its original source-frame separation.
-/
theorem sheetBox_separated {otherStage : Nat} (first : ParameterPoint overlaps stage)
    (last : ParameterPoint overlaps otherStage) {firstIndex lastIndex : Fin cycle.edges.length}
    (position : (cycle.source firstIndex).position = (cycle.source lastIndex).position)
    (different : (cycle.source firstIndex).sheet ≠ (cycle.source lastIndex).sheet) :
    (first.sheetBox firstIndex).Separated (last.sheetBox lastIndex) := by
  have lastBox := (last.sheetBox_eq lastIndex).trans
    (congrArg (fun place : Fin boundary.keys.length => Occurrence.Coordinates.sourceBox
      (boundary.occurrence place) (overlaps.coordinates.get place) (cycle.source lastIndex).sheet) position.symm)
  rewrite [first.sheetBox_eq, lastBox]
  exact Occurrence.Coordinates.sourceBox_separated _ _ different

/-- Read the point coordinate's same first strict box through its retained shared cache. -/
def innerSheetBox (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) : Geometry.Rational.Box :=
  ((point.readings.samples index).coordinate.state 1).box

/-- The point's first cached box lies strictly inside the same original sheet source box. -/
theorem innerSheetBox_strict (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    (point.innerSheetBox index).StrictInterior (point.sheetBox index) := by
  rewrite [point.sheetBox_eq]
  exact (point.readings.samples index).first_state_strict

/-- Compute the original finite request entering this point program's same strict cached box. -/
def interiorRequest (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    Occurrence.Samples.InteriorRequest (point.readings.samples index) :=
  (point.readings.samples index).interiorRequest

/-- A parameter reading beyond its retained request belongs to that same first strict point box. -/
theorem get_inside_innerSheetBox (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length)
    (request : Occurrence.Samples.InteriorRequest (point.readings.samples index)) (later : request.stage ≤ stage) :
    (point.innerSheetBox index).Contains (point.get index) := by
  rewrite [point.original_sample]
  exact (point.readings.samples index).geometric_inside_first_state request
    (later.trans ((Nat.Order.max_eq_natMax (point.readings.overlap index).floor stage).symm ▸
      Nat.Order.le_max_right (point.readings.overlap index).floor stage))

/-- The same original squared strict-box clearance retained by the point's root coordinate. -/
abbrev sheetClearance (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) : Fraction.Rational :=
  (point.readings.samples index).coordinate.interiorClearance

/-- The original point coordinate supplies a positive sheet-box clearance. -/
theorem sheetClearance_positive (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    0 < point.sheetClearance index := (point.readings.samples index).coordinate.interiorClearance_positive

/-- A point close to a paid retained reading stays in the same original sheet source box.

Both the finite stage request and positive displacement budget belong to
that reading's original coordinate cache. They retain the original frame
owner when a nearby endpoint is compared with this actual sample.
-/
theorem sheetBox_contains_of_near (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length)
    (request : Occurrence.Samples.InteriorRequest (point.readings.samples index)) (later : request.stage ≤ stage)
    {other : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (other - point.get index) ≤ point.sheetClearance index) :
    (point.sheetBox index).Contains other :=
  (point.readings.samples index).coordinate.contains_of_near (point.get_inside_innerSheetBox index request later) near

/-- Each retained affine reading lies in the original polynomial root ambient. -/
theorem affine_source_inside (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    (largeSquareBox curve.polynomial).Contains (point.affine index) :=
  (neighborhoods.source higher (faces.holes[hole.val]'hole.isLt).index).refinesAmbient.contains
    ((domains.val.bank.cell_refines_source (faces.holes[hole.val]'hole.isLt).index).contains
      (point.affine_inside index))

/-- Each retained parameter reading belongs to its original full branch parameter box. -/
theorem power_inside (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains (point.get index) :=
  overlaps.cap.parameter_inside (point.inside index)

/-- The actual stored parameter reading has the original boundary's uniform power-derivative margin. -/
theorem power_derivative_lower (sampling : ParameterSampling overlaps requested)
    (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    overlaps.parameters.derivativeMargin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (point.get index)) := by
  rewrite [sampling.powerPolynomial_eq, point.get_eq index]
  exact point.readings.parameter_derivative_lower index stage

/-- The original branch cell supplies a positive derivative margin at every same cached affine reading.

The retained exact affine point stays in its original selected cell.
That cell's cap-power allowance pays the original source separation
threshold, and the cap's stored family identity preserves its margin.
-/
theorem affine_derivative_lower (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    (overlaps.cap.neighborhoods.separation higher).margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (point.affine index)) := by
  let branch := (faces.holes[hole.val]'hole.isLt).index
  have residual := (domains.capBound branch (point.affine_inside index)).trans
    ((domains.allowance_eq branch).trans_le ((neighborhoods.capPowerAllowance_le branch).trans
      (neighborhoods.powerAllowance_le_threshold higher branch)))
  have lower := (neighborhoods.separation higher).lower (point.affine_source_inside index) residual
  exact (congrArg (fun family : Neighborhoods curve => (family.separation higher).margin)
    overlaps.cap.neighborhoods_eq).trans_le lower

/-- The same cached power multiplier bounds the actual sheet-power derivative quadrance at every retained reading. -/
theorem power_derivative_upper (sampling : ParameterSampling overlaps requested)
    (point : ParameterPoint overlaps stage) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (point.get index)) ≤ sampling.lipschitz :=
  (normSq_derivative_eval_le_denseLipschitzBound sampling.powerPolynomial (point.inside index)).trans_eq
    sampling.lipschitz_eq.symm

/-- The actual linearized parameter displacement has the original branch margin and cached power multiplier.

The original affine displacement remains explicit. Its derivative at the
retained base has the branch cell's positive margin, while the same
power multiplier bounds the denominator derivative above. The retained
boundary clearance keeps that denominator nonzero at every sample stage.
-/
theorem linear_displacement_lower (sampling : ParameterSampling overlaps requested)
    {firstStage secondStage : Nat} (first : ParameterPoint overlaps firstStage)
    (second : ParameterPoint overlaps secondStage) (firstIndex secondIndex : Fin cycle.edges.length) :
    (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) / sampling.lipschitz ≤
      Gaussian.Norm.Basic.normSq
        ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex) *
          (first.affine firstIndex - second.affine secondIndex) /
            (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)) := by
  let source := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex)
  let target := (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)
  let displacement := first.affine firstIndex - second.affine secondIndex
  have targetPositive : 0 < Gaussian.Norm.Basic.normSq target :=
    overlaps.parameters.derivativeMargin_positive.trans_le (second.power_derivative_lower sampling secondIndex)
  have targetNonzero : target ≠ 0 := by
    intro zero
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at targetPositive
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) targetPositive
  have sourceLower := Arithmetic.mul_le_mul_of_nonneg_right_direct (second.affine_derivative_lower secondIndex)
    (Gaussian.Norm.Basic.normSq_nonneg displacement)
  calc
    _ ≤ Gaussian.Norm.Basic.normSq source * Gaussian.Norm.Basic.normSq displacement / sampling.lipschitz :=
      Fraction.Order.Field.divide_mono sourceLower sampling.lipschitz_positive
    _ ≤ Gaussian.Norm.Basic.normSq source * Gaussian.Norm.Basic.normSq displacement /
        Gaussian.Norm.Basic.normSq target :=
      Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg source)
          (Gaussian.Norm.Basic.normSq_nonneg displacement)) targetPositive
        (second.power_derivative_upper sampling secondIndex)
    _ = _ := by
      rewrite [Gaussian.Field.normSq_div _ _ targetNonzero, Gaussian.Norm.Basic.normSq_mul]
      exact Fraction.Field.div_eq_mul_inv_direct _ _

/-- Actual same-edge readings obey the original inverse bank's movement bound at independent sample stages.

Both complete point-program banks are retained. Their original cofinal
indices pay the two displayed residual terms separately, while the same
signed source occurrence supplies its cached movement scale and margin.
-/
theorem movement_bound {firstStage secondStage : Nat}
    (first : ParameterPoint overlaps firstStage) (second : ParameterPoint overlaps secondStage)
    (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (first.get index - second.get index) ≤
      16 * ((boundary.occurrence (cycle.source index).position).movementScale *
        (first.endpoint.parameter - second.endpoint.parameter) ^ 2 +
          quarterRadius 1 firstStage + quarterRadius 1 secondStage) /
            (boundary.occurrence (cycle.source index).position).derivativeMargin := by
  have bounded := Occurrence.Samples.movement_bound (first.readings.samples index)
    (second.readings.samples index) (max (first.readings.overlap index).floor firstStage)
      (max (second.readings.overlap index).floor secondStage)
  have firstResidual := quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide)
    (Nat.Order.le_max_right (first.readings.overlap index).floor firstStage)
  have secondResidual := quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide)
    (Nat.Order.le_max_right (second.readings.overlap index).floor secondStage)
  have numerator := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl
        ((boundary.occurrence (cycle.source index).position).movementScale *
          (first.endpoint.parameter - second.endpoint.parameter) ^ 2)) firstResidual) secondResidual)
    (show (0 : Fraction.Rational) ≤ 16 by decide)
  have estimate := bounded.trans (Fraction.Order.Field.divide_mono numerator
    (boundary.occurrence (cycle.source index).position).derivativeMargin_positive)
  exact (congrArg Gaussian.Norm.Basic.normSq
    (congrArg₂ (fun left right => left - right) (first.original_sample index)
      (second.original_sample index))).trans_le estimate

/-- Actual paired curve readings have a quadratic graph remainder with both finite residual payments.

The original branch inverse and cap supply their same cached Taylor
coefficients. The slope uses the actual derivative values at the retained
base reading, and division is paid by the original boundary clearance.
No analytic or interpolation certificate is supplied by the caller.
-/
theorem graph_remainder_bound (sampling : ParameterSampling overlaps requested) {firstStage secondStage : Nat}
    (first : ParameterPoint overlaps firstStage) (second : ParameterPoint overlaps secondStage)
    (firstIndex secondIndex : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex -
      (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex) *
        (first.affine firstIndex - second.affine secondIndex) /
          (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)) ≤
      4 * (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
          Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) ^ 2 +
        overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex) ^ 2 +
          quarterRadius 1 firstStage + quarterRadius 1 secondStage) / overlaps.parameters.derivativeMargin := by
  have bounded := Inverse.normSq_graph_taylor_remainder_le curve.polynomial sampling.powerPolynomial
    overlaps.parameters.derivativeMargin_positive (first.affine_source_inside firstIndex)
      (second.affine_source_inside secondIndex) (first.power_inside firstIndex) (second.power_inside secondIndex)
        (second.power_derivative_lower sampling secondIndex)
  have targetCoefficient : Taylor.denseTaylorRemainderBound sampling.powerPolynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) = overlaps.cap.coefficient :=
    (congrArg (fun polynomial => Taylor.denseTaylorRemainderBound polynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index)) sampling.powerPolynomial_eq).trans
        overlaps.cap.coefficient_eq.symm
  rewrite [targetCoefficient,
    ← overlaps.cap.neighborhoods.sourceTaylor_eq higher (faces.holes[hole.val]'hole.isLt).index,
    sampling.powerPolynomial_eval, sampling.powerPolynomial_eval] at bounded
  exact bounded.trans (Fraction.Order.Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) (first.curve_residual firstIndex))
          (second.curve_residual secondIndex)) (show (0 : Fraction.Rational) ≤ 4 by decide))
    overlaps.parameters.derivativeMargin_positive)

/-- A squared parameter width and two residual payments bound the same-edge first-order remainder.

The spatial contribution is quadratic in the squared width. The target
contribution uses the same signed inverse bank's actual movement estimate;
its retained derivative margin remains separate from the power margin.
-/
theorem interval_remainder_bound (sampling : ParameterSampling overlaps requested) {firstStage secondStage : Nat}
    (first : ParameterPoint overlaps firstStage) (second : ParameterPoint overlaps secondStage)
    (index : Fin cycle.edges.length) {width residual : Fraction.Rational}
    (small : (first.endpoint.parameter - second.endpoint.parameter) ^ 2 ≤ width)
    (paid : quarterRadius 1 firstStage + quarterRadius 1 secondStage ≤ residual) :
    Gaussian.Norm.Basic.normSq (first.get index - second.get index -
      (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine index) *
        (first.affine index - second.affine index) /
          (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get index)) ≤
      overlaps.remainderBound index width residual := by
  have affine : Gaussian.Norm.Basic.normSq (first.affine index - second.affine index) ≤
      Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1) * width := by
    rewrite [first.affine_eq index, second.affine_eq index, Occurrence.point_eq, Occurrence.point_eq,
      Affine.normSq_line_sub]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct small (Gaussian.Norm.Basic.normSq_nonneg _)
  have movement := Arithmetic.mul_le_mul_of_nonneg_left_direct small
    (boundary.occurrence (cycle.source index).position).movementScale_nonneg
  have inputs := Arithmetic.add_le_add_direct movement paid
  have inputIdentity : (boundary.occurrence (cycle.source index).position).movementScale *
      (first.endpoint.parameter - second.endpoint.parameter) ^ 2 +
        (quarterRadius 1 firstStage + quarterRadius 1 secondStage) =
      (boundary.occurrence (cycle.source index).position).movementScale *
        (first.endpoint.parameter - second.endpoint.parameter) ^ 2 +
          quarterRadius 1 firstStage + quarterRadius 1 secondStage := by ring1
  rewrite [inputIdentity] at inputs
  have parameter := (first.movement_bound second index).trans
    (Fraction.Order.Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct inputs (show (0 : Fraction.Rational) ≤ 16 by decide))
      (boundary.occurrence (cycle.source index).position).derivativeMargin_positive)
  have source := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) affine 2)
      (overlaps.cap.neighborhoods.sourceTaylor_positive higher (faces.holes[hole.val]'hole.isLt).index).le
  have coefficientPositive : 0 < overlaps.cap.coefficient := by
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  have target := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) parameter 2) coefficientPositive.le
  have numerator := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct source target) paid
  have original := first.graph_remainder_bound sampling second index index
  have associated :
      overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
        Gaussian.Norm.Basic.normSq (first.affine index - second.affine index) ^ 2 +
      overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get index - second.get index) ^ 2 +
        quarterRadius 1 firstStage + quarterRadius 1 secondStage =
      (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
        Gaussian.Norm.Basic.normSq (first.affine index - second.affine index) ^ 2 +
      overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get index - second.get index) ^ 2) +
        (quarterRadius 1 firstStage + quarterRadius 1 secondStage) := by ring1
  exact original.trans (Fraction.Order.Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (associated.trans_le numerator)
      (show (0 : Fraction.Rational) ≤ 4 by decide)) overlaps.parameters.derivativeMargin_positive)

/-- A close replacement of a same-row endpoint retains the original movement budget.

The first two observations use the same signed occurrence and paid squared
parameter width. The replacement may use another retained row; its squared
gap from the original endpoint is paid by the fourth-order width.
-/
theorem retarget_movement_bound (sampling : ParameterSampling overlaps requested)
    (first middle last : ParameterPoint overlaps sampling.stage) (index lastIndex : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 ≤ width)
    (residual : quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage ≤ width ^ 2)
    (gap : Gaussian.Norm.Basic.normSq (middle.get index - last.get lastIndex) ≤ width ^ 2) :
    Gaussian.Norm.Basic.normSq (first.get index - last.get lastIndex) ≤
      2 * (16 * ((boundary.occurrence (cycle.source index).position).movementScale + 1) /
        (boundary.occurrence (cycle.source index).position).derivativeMargin) * width := by
  let occurrence := boundary.occurrence (cycle.source index).position
  let factor := 16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin
  have scaleLarge : 1 ≤ occurrence.movementScale + 1 :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct occurrence.movementScale_nonneg (Basic.le_refl _))
  have factorLarge : 16 ≤ factor :=
    (Fraction.Order.Field.le_div_iff_pos occurrence.derivativeMargin_positive).mpr
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (occurrence.derivativeMargin_le_one.trans scaleLarge)
        (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le)
  have squareSmall : width ^ 2 ≤ width := by
    rewrite [pow_two]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2 inside.1).trans_eq (Fraction.Field.one_mul _)
  have inputBound : occurrence.movementScale * (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 +
      quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage ≤
        (occurrence.movementScale + 1) * width :=
    (show _ = occurrence.movementScale * (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 +
      (quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage) by ring1).trans_le
        ((Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct small occurrence.movementScale_nonneg)
          (residual.trans squareSmall)).trans_eq (by ring1))
  have oldBound : Gaussian.Norm.Basic.normSq (first.get index - middle.get index) ≤ factor * width :=
    (first.movement_bound middle index).trans
      ((Fraction.Order.Field.divide_mono
        (Arithmetic.mul_le_mul_of_nonneg_left_direct inputBound
          (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le)
        occurrence.derivativeMargin_positive).trans_eq (by
          simp only [-eq_self, -iff_self, factor, Fraction.Field.div_eq_mul_inv_direct]
          ring1))
  have gapBudget : 6 * width ^ 2 ≤ factor * width :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squareSmall
      (show (0 : Fraction.Rational) ≤ 6 by decide)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        ((Fraction.Cast.Order.natCast_le_direct (m := 6) (n := 16) (by decide)).trans factorLarge) inside.1)
  have halfGap : 3 * width ^ 2 ≤ (factor * width) / 2 :=
    (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
      ((show (3 * width ^ 2) * 2 = 6 * width ^ 2 by ring1).trans_le gapBudget)
  have rearrange : first.get index - last.get lastIndex =
      (middle.get index - last.get lastIndex) + (first.get index - middle.get index) := by ring1
  have combine (value : Fraction.Rational) : value / 2 + (3 / 2) * value = 2 * value := by
    calc
      _ = ((1 : Fraction.Rational) / 2 + 3 / 2) * value := by
        simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := congrArg (fun scalar : Fraction.Rational => scalar * value)
        (show (1 / 2 + 3 / 2 : Fraction.Rational) = 2 by decide)
  exact (congrArg Gaussian.Norm.Basic.normSq rearrange).trans_le
    ((Gaussian.Norm.Bounds.normSq_add_le_three_one_and_half _ _).trans
      ((Arithmetic.add_le_add_direct
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct gap
          (show (0 : Fraction.Rational) ≤ 3 by decide)).trans halfGap)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct oldBound
          (show (0 : Fraction.Rational) ≤ 3 / 2 by decide))).trans_eq
            ((combine (factor * width)).trans (by
              change 2 * (factor * width) = 2 * factor * width
              ring1))))

/-- The original row coefficient pays the common numerator for both endpoint linearizations after replacement.

The replacement retains the original affine endpoint and the same finite
residual and gap payments. Only squared differences enter this budget,
so reversing the two endpoints preserves the complete numerical bound.
-/
private theorem retarget_remainder_budget (sampling : ParameterSampling overlaps requested)
    (first middle last : ParameterPoint overlaps sampling.stage) (index lastIndex : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 ≤ width)
    (residual : quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage ≤ width ^ 2)
    (gap : Gaussian.Norm.Basic.normSq (middle.get index - last.get lastIndex) ≤ width ^ 2)
    (affine : last.affine lastIndex = middle.affine index) :
    4 * (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
        Gaussian.Norm.Basic.normSq (first.affine index - last.affine lastIndex) ^ 2 +
      overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get index - last.get lastIndex) ^ 2 +
        quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage) / overlaps.parameters.derivativeMargin ≤
      16 * overlaps.remainderBound index 1 1 * width ^ 2 := by
  let occurrence := boundary.occurrence (cycle.source index).position
  let direction := Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1)
  let source := overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index
  let target := overlaps.cap.coefficient
  let movement := 16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin
  have sourcePositive : 0 < source :=
    overlaps.cap.neighborhoods.sourceTaylor_positive higher (faces.holes[hole.val]'hole.isLt).index
  have targetPositive : 0 < target := by
    change 0 < overlaps.cap.coefficient
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  have affineBound : Gaussian.Norm.Basic.normSq
      (first.affine index - last.affine lastIndex) ≤ direction * width := by
    rewrite [affine, first.affine_eq index, middle.affine_eq index,
      Occurrence.point_eq, Occurrence.point_eq, Affine.normSq_line_sub]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct small (Gaussian.Norm.Basic.normSq_nonneg _)
  have narrow := first.retarget_movement_bound sampling middle last index lastIndex inside small residual gap
  have nonnegative := (Gaussian.Norm.Basic.normSq_nonneg _).trans narrow
  have parameterBound : Gaussian.Norm.Basic.normSq (first.get index - last.get lastIndex) ≤
      4 * movement * width :=
    narrow.trans (((Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Fraction.Rational) ≤ 2 by decide)
        nonnegative)).trans_eq (by ring1))
  have sourceBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) affineBound 2) sourcePositive.le
  have targetBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) parameterBound 2) targetPositive.le
  have numerator := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct sourceBound targetBound) residual
  have grouped : source *
      Gaussian.Norm.Basic.normSq (first.affine index - last.affine lastIndex) ^ 2 +
      target * Gaussian.Norm.Basic.normSq (first.get index - last.get lastIndex) ^ 2 +
        quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage =
      (source * Gaussian.Norm.Basic.normSq (first.affine index - last.affine lastIndex) ^ 2 +
        target * Gaussian.Norm.Basic.normSq (first.get index - last.get lastIndex) ^ 2) +
          (quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage) := by ring1
  have estimate := Fraction.Order.Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (grouped.trans_le numerator)
      (show (0 : Fraction.Rational) ≤ 4 by decide)) overlaps.parameters.derivativeMargin_positive
  have sixteen := Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 16) (by decide)
  have sourceScaled : source * (direction * width) ^ 2 ≤ 16 * (source * direction ^ 2) * width ^ 2 :=
    ((Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct sixteen
        (Arithmetic.mul_nonneg_direct sourcePositive.le (Arithmetic.sq_nonneg_direct (direction * width))))).trans_eq
          (by ring1)
  have targetScaled : target * (4 * movement * width) ^ 2 = 16 * (target * movement ^ 2) * width ^ 2 := by ring1
  have residualScaled : width ^ 2 ≤ 16 * width ^ 2 :=
    (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct sixteen (Arithmetic.sq_nonneg_direct width))
  have total := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct sourceScaled targetScaled.le) residualScaled
  exact estimate.trans
    ((Fraction.Order.Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct total (show (0 : Fraction.Rational) ≤ 4 by decide))
      overlaps.parameters.derivativeMargin_positive).trans_eq (by
        simp only [-eq_self, -iff_self, remainderBound, occurrence, direction, source, target, movement,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1))

/-- Replacing a close affine-coincident endpoint retains a quadratic remainder about that actual replacement.

The original same-row observations pay the spatial movement. The retained
replacement supplies its own derivative values, while the same row's
cached unit coefficient controls the complete fourth-order remainder.
-/
theorem retarget_remainder_bound (sampling : ParameterSampling overlaps requested)
    (first middle last : ParameterPoint overlaps sampling.stage) (index lastIndex : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 ≤ width)
    (residual : quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage ≤ width ^ 2)
    (gap : Gaussian.Norm.Basic.normSq (middle.get index - last.get lastIndex) ≤ width ^ 2)
    (affine : last.affine lastIndex = middle.affine index) :
    Gaussian.Norm.Basic.normSq (first.get index - last.get lastIndex -
      (Dense.Gaussian.GCD.derivative curve.polynomial).eval (last.affine lastIndex) *
        (first.affine index - last.affine lastIndex) /
          (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (last.get lastIndex)) ≤
      16 * overlaps.remainderBound index 1 1 * width ^ 2 :=
  (first.graph_remainder_bound sampling last index lastIndex).trans
    (retarget_remainder_budget sampling first middle last index lastIndex inside small residual gap affine)

/-- The same close endpoint replacement retains a quadratic remainder about the original source observation.

The graph estimate uses the actual source derivatives. Its numerator
contains the same two squared differences and both retained residuals,
so the original row coefficient also pays this reversed expansion.
-/
theorem retarget_remainder_bound_at_source (sampling : ParameterSampling overlaps requested)
    (first middle last : ParameterPoint overlaps sampling.stage) (index lastIndex : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 ≤ width)
    (residual : quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage ≤ width ^ 2)
    (gap : Gaussian.Norm.Basic.normSq (middle.get index - last.get lastIndex) ≤ width ^ 2)
    (affine : last.affine lastIndex = middle.affine index) :
    Gaussian.Norm.Basic.normSq (last.get lastIndex - first.get index -
      (Dense.Gaussian.GCD.derivative curve.polynomial).eval (first.affine index) *
        (last.affine lastIndex - first.affine index) /
          (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (first.get index)) ≤
      16 * overlaps.remainderBound index 1 1 * width ^ 2 := by
  have original := last.graph_remainder_bound sampling first lastIndex index
  rewrite [Gaussian.Norm.Bounds.normSq_sub_symm (last.affine lastIndex) (first.affine index),
    Gaussian.Norm.Bounds.normSq_sub_symm (last.get lastIndex) (first.get index)] at original
  exact original.trans (retarget_remainder_budget sampling first middle last index lastIndex
    inside small residual gap affine)

/-- A close affine-coincident endpoint replacement has a paid curve residual throughout its complete chord.

Both original endpoint equations and the retained Taylor coefficients bound
the interpolated curve equation. The sharper movement estimate absorbs the
seam gap into the original row scale, so twice the same unit coefficient
pays the complete fourth-order residual without another spatial request.
-/
theorem retarget_segment_residual_bound (sampling : ParameterSampling overlaps requested)
    (first middle last : ParameterPoint overlaps sampling.stage) (index lastIndex : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (first.endpoint.parameter - middle.endpoint.parameter) ^ 2 ≤ width)
    (residual : quarterRadius 1 sampling.stage + quarterRadius 1 sampling.stage ≤ width ^ 2)
    (gap : Gaussian.Norm.Basic.normSq (middle.get index - last.get lastIndex) ≤ width ^ 2)
    (affine : last.affine lastIndex = middle.affine index)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (Affine.line (first.affine index) (last.affine lastIndex - first.affine index) time) -
        (Affine.line (first.get index) (last.get lastIndex - first.get index) time) ^ sheets) ≤
      2 * overlaps.remainderBound index 1 1 * width ^ 2 := by
  let occurrence := boundary.occurrence (cycle.source index).position
  let direction := Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1)
  let source := overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index
  let target := overlaps.cap.coefficient
  let movement := 16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin
  let coefficient := source * direction ^ 2 + target * movement ^ 2 + 1
  have sourcePositive : 0 < source :=
    overlaps.cap.neighborhoods.sourceTaylor_positive higher (faces.holes[hole.val]'hole.isLt).index
  have targetPositive : 0 < target := by
    change 0 < overlaps.cap.coefficient
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  have stageNonnegative := quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) sampling.stage
  have singleResidual : quarterRadius 1 sampling.stage ≤ width ^ 2 :=
    ((Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct stageNonnegative (Fraction.Order.Basic.le_refl _))).trans residual
  have endpointResidual (point : ParameterPoint overlaps sampling.stage) (row : Fin cycle.edges.length) :
      Gaussian.Norm.Basic.normSq (curve.polynomial.eval (point.affine row) -
        sampling.powerPolynomial.eval (point.get row)) ≤ width ^ 2 := by
    rewrite [sampling.powerPolynomial_eval]
    exact ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (point.curve_residual row)).trans singleResidual
  have bounded := Taylor.normSq_graph_segment_residual_le curve.polynomial sampling.powerPolynomial
    (first.affine_source_inside index) (last.affine_source_inside lastIndex)
    (first.power_inside index) (last.power_inside lastIndex)
    (endpointResidual first index) (endpointResidual last lastIndex) unit
  have powerCoefficient : Taylor.denseTaylorRemainderBound sampling.powerPolynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) = target :=
    (congrArg (fun polynomial => Taylor.denseTaylorRemainderBound polynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index)) sampling.powerPolynomial_eq).trans
      overlaps.cap.coefficient_eq.symm
  rewrite [powerCoefficient,
    ← overlaps.cap.neighborhoods.sourceTaylor_eq higher (faces.holes[hole.val]'hole.isLt).index,
    sampling.powerPolynomial_eval] at bounded
  have affineBound : Gaussian.Norm.Basic.normSq (last.affine lastIndex - first.affine index) ≤ direction * width := by
    rewrite [Gaussian.Norm.Bounds.normSq_sub_symm, affine, first.affine_eq index, middle.affine_eq index,
      Occurrence.point_eq, Occurrence.point_eq, Affine.normSq_line_sub]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct small (Gaussian.Norm.Basic.normSq_nonneg _)
  have parameterBound : Gaussian.Norm.Basic.normSq (last.get lastIndex - first.get index) ≤
      2 * movement * width :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      (first.retarget_movement_bound sampling middle last index lastIndex inside small residual gap)
  have sourceBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) affineBound 2) sourcePositive.le
  have targetBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) parameterBound 2) targetPositive.le
  have common := Arithmetic.add_le_add_right_direct (Arithmetic.add_le_add_direct sourceBound targetBound) (width ^ 2)
  have four : (1 : Fraction.Rational) ≤ 4 := by decide
  have sourceScaled : source * (direction * width) ^ 2 ≤ 4 * (source * direction ^ 2) * width ^ 2 :=
    ((Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct four
        (Arithmetic.mul_nonneg_direct sourcePositive.le (Arithmetic.sq_nonneg_direct (direction * width))))).trans_eq
          (by ring1)
  have targetScaled : target * (2 * movement * width) ^ 2 = 4 * (target * movement ^ 2) * width ^ 2 := by ring1
  have residualScaled : width ^ 2 ≤ 4 * width ^ 2 :=
    (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct four (Arithmetic.sq_nonneg_direct width))
  have numerator := (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct sourceScaled targetScaled.le) residualScaled).trans_eq
      (show _ = 4 * coefficient * width ^ 2 by ring1)
  have estimate := bounded.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (common.trans numerator)
    (show (0 : Fraction.Rational) ≤ 16 by decide))
  have coefficientNonnegative : 0 ≤ coefficient :=
    Arithmetic.add_le_add_direct
      ((Fraction.Field.zero_add (0 : Fraction.Rational)).symm.trans_le
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct sourcePositive.le (Arithmetic.sq_nonneg_direct direction))
          (Arithmetic.mul_nonneg_direct targetPositive.le (Arithmetic.sq_nonneg_direct movement))))
      (show (0 : Fraction.Rational) ≤ 1 by decide)
  have commonNonnegative := Arithmetic.mul_nonneg_direct coefficientNonnegative (Arithmetic.sq_nonneg_direct width)
  have marginSmall : overlaps.parameters.derivativeMargin ≤ 1 / 8 := Fraction.Order.Basic.min_le_left _ _
  have marginPaid := (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 8 by decide)).mp marginSmall
  have paid : 16 * (4 * coefficient * width ^ 2) ≤ (8 * (coefficient * width ^ 2)) /
      overlaps.parameters.derivativeMargin := by
    apply (Fraction.Order.Field.le_div_iff_pos overlaps.parameters.derivativeMargin_positive).mpr
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct marginPaid
      (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 8 by decide) commonNonnegative)
    exact (show (16 * (4 * coefficient * width ^ 2)) * overlaps.parameters.derivativeMargin =
      (8 * (coefficient * width ^ 2)) * (overlaps.parameters.derivativeMargin * 8) by ring1).trans_le
        (scaled.trans_eq (Fraction.Field.mul_one_direct _))
  exact estimate.trans (paid.trans_eq (by
    simp only [-eq_self, -iff_self, remainderBound, coefficient, source, target, direction, movement, occurrence,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1))

/-- The original linear margin and quadratic remainder bound the chord's forward projection.

The projection uses the actual parameter displacement and its linearized
displacement at the retained base. Polarization removes the nonnegative
actual displacement quadrance. Both spatial and residual budgets are the
same ones paid by the original signed inverse bank.
-/
theorem interval_projection_lower (sampling : ParameterSampling overlaps requested)
    {firstStage secondStage : Nat} (first : ParameterPoint overlaps firstStage)
    (second : ParameterPoint overlaps secondStage) (index : Fin cycle.edges.length)
    {width residual : Fraction.Rational}
    (small : (first.endpoint.parameter - second.endpoint.parameter) ^ 2 ≤ width)
    (paid : quarterRadius 1 firstStage + quarterRadius 1 secondStage ≤ residual) :
    ((overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (first.affine index - second.affine index) / sampling.lipschitz -
      overlaps.remainderBound index width residual) / 2 ≤
      (first.get index - second.get index).re *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine index) *
            (first.affine index - second.affine index) /
              (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get index)).re +
        (first.get index - second.get index).im *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine index) *
            (first.affine index - second.affine index) /
              (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get index)).im := by
  let actual := first.get index - second.get index
  let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine index) *
    (first.affine index - second.affine index) /
      (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get index)
  have polarization (left right : Gaussian.Basic.Canonical) :
      Gaussian.Norm.Basic.normSq left + Gaussian.Norm.Basic.normSq right -
        Gaussian.Norm.Basic.normSq (left - right) = 2 * (left.re * right.re + left.im * right.im) := by
    simp only [-eq_self, -iff_self, Gaussian.Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have remainder := first.interval_remainder_bound sampling second index small paid
  have lower := first.linear_displacement_lower sampling second index index
  have scaled : (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (first.affine index - second.affine index) / sampling.lipschitz -
      overlaps.remainderBound index width residual ≤ 2 * (actual.re * linear.re + actual.im * linear.im) := by
    calc
      _ ≤ Gaussian.Norm.Basic.normSq linear - Gaussian.Norm.Basic.normSq (actual - linear) :=
        Arithmetic.sub_le_sub_direct lower remainder
      _ = 0 + (Gaussian.Norm.Basic.normSq linear - Gaussian.Norm.Basic.normSq (actual - linear)) :=
        (Fraction.Field.zero_add _).symm
      _ ≤ Gaussian.Norm.Basic.normSq actual +
          (Gaussian.Norm.Basic.normSq linear - Gaussian.Norm.Basic.normSq (actual - linear)) :=
        Arithmetic.add_le_add_right_direct (Gaussian.Norm.Basic.normSq_nonneg actual) _
      _ = Gaussian.Norm.Basic.normSq actual + Gaussian.Norm.Basic.normSq linear -
          Gaussian.Norm.Basic.normSq (actual - linear) := by ring1
      _ = _ := polarization actual linear
  apply (Fraction.Order.Field.div_le_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
  exact scaled.trans_eq (Fraction.Field.mul_comm _ _)

/-- A stored node compares uniformly to the actual same-edge parameter program at every later sample stage.

The two retained programs may have different cofinal floors. Their actual
sample indices both pay the original occurrence's shared residual request,
and its stored spatial depth pays the displayed parameter discrepancy.
-/
theorem close_reading (sampling : ParameterSampling overlaps requested)
    (point : ParameterPoint overlaps sampling.stage) {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (readings : overlaps.At time inside) (index : Fin cycle.edges.length) {readingStage : Nat}
    (later : sampling.stage ≤ readingStage)
    (small : (point.endpoint.parameter - time) ^ 2 ≤ quarterRadius 1 sampling.depth) :
    Gaussian.Norm.Basic.normSq (point.get index - (readings.overlap index).input.sample readingStage) <
      sampling.accuracy := by
  let firstIndex := max (point.readings.overlap index).floor sampling.stage
  let secondIndex := max (readings.overlap index).floor readingStage
  have bounded := (point.readings.samples index).movement_lt (readings.samples index)
    (sampling.get (cycle.source index).position) sampling.accuracy_positive
    (sampling.depth_ge (cycle.source index).position) small
    ((sampling.stage_ge (cycle.source index).position).trans (Nat.Order.le_max_right _ _))
    ((sampling.stage_ge (cycle.source index).position).trans (later.trans (Nat.Order.le_max_right _ _)))
    (firstIndex := firstIndex) (secondIndex := secondIndex)
  have secondSame : (readings.overlap index).input.sample readingStage =
      (readings.samples index).geometric.sample secondIndex :=
    ((readings.overlap index).input_sample readingStage).trans
      (congrArg (fun source : GeometricApproximation => source.sample secondIndex) (readings.overlap index).source_eq)
  exact (congrArg Gaussian.Norm.Basic.normSq (congrArg₂ (fun first second => first - second)
    (point.original_sample index) secondSame)).trans_lt bounded

/-- A shared sampling preparation compares any two retained packet nodes on the same original signed edge. -/
theorem close (sampling : ParameterSampling overlaps requested)
    (first second : ParameterPoint overlaps sampling.stage) (index : Fin cycle.edges.length)
    (small : (first.endpoint.parameter - second.endpoint.parameter) ^ 2 ≤ quarterRadius 1 sampling.depth) :
    Gaussian.Norm.Basic.normSq (first.get index - second.get index) < sampling.accuracy :=
  (congrArg Gaussian.Norm.Basic.normSq
    (congrArg (fun value => first.get index - value) (second.get_eq index))).trans_lt
      (first.close_reading sampling second.readings index (Nat.le_refl _) small)

end ParameterPoint

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
