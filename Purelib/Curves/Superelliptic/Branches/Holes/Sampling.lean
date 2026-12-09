module

public import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Shared sampling plans for original hole-parameter programs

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

/-- Clip the squared request by the same packet's positive parameter floor and retained power-evaluation budget.

The supplied positive Lipschitz multiplier controls the power map on the
original cap. The original polynomial boundary clearance pays its powered
approximation error as well as the requested parameter error.
-/
@[expose] def parameterAccuracy (overlaps : BranchOverlaps cycle start capSquare)
    (lipschitz requested : Fraction.Rational) : Fraction.Rational :=
  min (overlaps.parameters.lower / 64)
    (min (requested / 4) (overlaps.parameters.clearance.bound / (64 * lipschitz)))

/-- Every positive request gives the packet a positive squared approximation accuracy. -/
theorem parameterAccuracy_positive (overlaps : BranchOverlaps cycle start capSquare) {lipschitz : Fraction.Rational}
    (lipschitzPositive : 0 < lipschitz) (positive : 0 < requested) :
    0 < overlaps.parameterAccuracy lipschitz requested :=
  Fraction.Order.Basic.lt_min
    (Fraction.Order.Field.div_pos_direct overlaps.parameters.positive
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)))
    (Fraction.Order.Basic.lt_min
      (Fraction.Order.Field.div_pos_direct positive (show (0 : Fraction.Rational) < 4 by decide))
      (Fraction.Order.Field.div_pos_direct overlaps.parameters.clearance.positive
        (Arithmetic.mul_pos_direct
          (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)) lipschitzPositive)))

/-- The clipped accuracy pays one quarter of the original packet's quadrance floor. -/
theorem parameterAccuracy_le_quarter (overlaps : BranchOverlaps cycle start capSquare)
    (lipschitz requested : Fraction.Rational) :
    overlaps.parameterAccuracy lipschitz requested ≤ overlaps.parameters.lower / 4 :=
  (Fraction.Order.Basic.min_le_left _ _).trans
    (Fraction.Order.Field.div_le_div_of_nonneg_left_direct overlaps.parameters.positive.le
      (show (0 : Fraction.Rational) < 4 by decide)
      (Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 64) (by decide)))

/-- Four times the clipped accuracy pays a quarter of the original packet's quadrance floor.

The original one-sixty-fourth clip leaves room for the squared triangle
bound when a chord is joined to its retained cyclic connector. No sampling
request or selected observation is changed.
-/
theorem parameterAccuracy_join_paid (overlaps : BranchOverlaps cycle start capSquare)
    (lipschitz requested : Fraction.Rational) :
    4 * overlaps.parameterAccuracy lipschitz requested ≤ overlaps.parameters.lower / 4 := by
  have bound : overlaps.parameterAccuracy lipschitz requested ≤ overlaps.parameters.lower / 16 :=
    (Basic.min_le_left _ _).trans
      (Fraction.Order.Field.div_le_div_of_nonneg_left_direct overlaps.parameters.positive.le
        (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
        (Fraction.Cast.Order.natCast_le_direct (m := 16) (n := 64) (by decide)))
  have paid := (Fraction.Order.Field.le_div_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))).mp bound
  exact (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
    ((show (4 * overlaps.parameterAccuracy lipschitz requested) * 4 =
      overlaps.parameterAccuracy lipschitz requested * 16 by ring1).trans_le paid)

/-- Four times the clipped squared accuracy is paid by the same original finite request. -/
theorem parameterAccuracy_paid (overlaps : BranchOverlaps cycle start capSquare)
    (lipschitz requested : Fraction.Rational) :
    4 * overlaps.parameterAccuracy lipschitz requested ≤ requested :=
  (Fraction.Field.mul_comm _ _).trans_le
    ((Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mp
      ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)))

/-- The clipped squared accuracy pays the power-evaluation multiplier against its original boundary clearance. -/
theorem parameterAccuracy_power_paid (overlaps : BranchOverlaps cycle start capSquare) {lipschitz : Fraction.Rational}
    (positive : 0 < lipschitz) (requested : Fraction.Rational) :
    (64 * lipschitz) * overlaps.parameterAccuracy lipschitz requested ≤ overlaps.parameters.clearance.bound :=
  (Fraction.Field.mul_comm _ _).trans_le
    ((Fraction.Order.Field.le_div_iff_pos (Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)) positive)).mp
        ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)))

set_option genInjectivity false in
/-- The original boundary occurrences' sampling preparations with one retained accuracy, depth and sample stage.

The same requested accuracy remains an index. Each original positional
occurrence is prepared once, independently of its transported sheet labels.
The power polynomial and its cap Lipschitz multiplier are retained before
the clipped accuracy and positional requests. Both maxima read those same
stored entries without repeating the polynomial bound or the requests.
The common depth and stage may increase while retaining those same entries.
-/
structure ParameterSampling (overlaps : BranchOverlaps cycle start capSquare) (requested : Fraction.Rational) :
    Type 1 where
  /-- The retained root power polynomial for the curve's sheet count. -/
  polynomialData : {value : CoefficientPolynomial //
    value = Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩}
  /-- The retained cap Lipschitz bound on the power polynomial. -/
  lipschitzData : {value : Fraction.Rational //
    value = denseLipschitzBound polynomialData.val overlaps.cap.box}
  /-- The retained positive clipped sampling accuracy. -/
  accuracyData : {value : Fraction.Rational //
    value = overlaps.parameterAccuracy lipschitzData.val requested ∧ 0 < value}
  /-- The retained positional sampling preparations across the hole boundary. -/
  entries : DependentVector fun position : Fin boundary.keys.length =>
    Occurrence.Sampling (boundary.occurrence position) accuracyData.val overlaps.floor
  /-- The retained common spatial dyadic depth dominating every positional entry. -/
  depthData : {value : Nat // entries.maximum (fun _ entry => entry.depth) ≤ value}
  /-- The retained common residual sample stage dominating every positional entry. -/
  stageData : {value : Nat // entries.maximum (fun _ entry => entry.stage) ≤ value}

namespace ParameterSampling

variable {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the same complete power polynomial retained before positional sampling is prepared. -/
@[expose] def powerPolynomial (sampling : ParameterSampling overlaps requested) :
    CoefficientPolynomial := sampling.polynomialData.val

/-- The retained power polynomial has the same original sheet count and zero target. -/
theorem powerPolynomial_eq (sampling : ParameterSampling overlaps requested) :
    sampling.powerPolynomial = Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩ :=
  sampling.polynomialData.property

/-- Evaluating the same retained polynomial gives the original curve's parameter power. -/
theorem powerPolynomial_eval (sampling : ParameterSampling overlaps requested) (point : Gaussian.Basic.Canonical) :
    sampling.powerPolynomial.eval point = point ^ sheets := by
  rewrite [sampling.powerPolynomial_eq, Power.Gaussian.rootPolynomial_eval, Gaussian.Basic.sub_zero]
  rfl

/-- Read the cap power map's same cached positive squared-distance multiplier. -/
@[expose] def lipschitz (sampling : ParameterSampling overlaps requested) : Fraction.Rational :=
  sampling.lipschitzData.val

/-- The retained multiplier is the exact original fold on the same stored power polynomial and cap. -/
theorem lipschitz_eq (sampling : ParameterSampling overlaps requested) :
    sampling.lipschitz = denseLipschitzBound sampling.powerPolynomial overlaps.cap.box :=
  sampling.lipschitzData.property

/-- The retained multiplier is at least one. -/
theorem one_le_lipschitz (sampling : ParameterSampling overlaps requested) :
    (1 : Fraction.Rational) ≤ sampling.lipschitz := by
  rewrite [sampling.lipschitz_eq, denseLipschitzBound]
  exact Fraction.Order.Basic.le_max_left _ _

/-- The retained cap power multiplier is positive. -/
theorem lipschitz_positive (sampling : ParameterSampling overlaps requested) : 0 < sampling.lipschitz :=
  (show (0 : Fraction.Rational) < 1 by decide).trans_le sampling.one_le_lipschitz

/-- The cached power multiplier controls the original parameter powers of any two points of the same retained cap. -/
theorem power_bound (sampling : ParameterSampling overlaps requested) {first last : Gaussian.Basic.Canonical}
    (firstInside : overlaps.cap.box.Contains first) (lastInside : overlaps.cap.box.Contains last) :
    Gaussian.Norm.Basic.normSq (first ^ sheets - last ^ sheets) ≤
      sampling.lipschitz * Gaussian.Norm.Basic.normSq (first - last) := by
  have bounded := normSq_eval_sub_eval_le_denseLipschitzBound
    sampling.powerPolynomial firstInside lastInside
  rewrite [sampling.powerPolynomial_eval first, sampling.powerPolynomial_eval last, ← sampling.lipschitz_eq] at bounded
  exact bounded

/-- Read the same clipped accuracy retained outside all positional sampling preparations. -/
@[expose] def accuracy (sampling : ParameterSampling overlaps requested) : Fraction.Rational :=
  sampling.accuracyData.val

/-- The stored accuracy is exactly the original request clipped by the same packet's positive floor. -/
theorem accuracy_eq (sampling : ParameterSampling overlaps requested) :
    sampling.accuracy = overlaps.parameterAccuracy sampling.lipschitz requested := sampling.accuracyData.property.1

/-- The shared cached accuracy is positive for every positive original request. -/
theorem accuracy_positive (sampling : ParameterSampling overlaps requested) : 0 < sampling.accuracy :=
  sampling.accuracyData.property.2

/-- The shared cached accuracy pays one quarter of the packet's original quadrance floor. -/
theorem accuracy_le_quarter (sampling : ParameterSampling overlaps requested) :
    sampling.accuracy ≤ overlaps.parameters.lower / 4 :=
  sampling.accuracy_eq.trans_le (overlaps.parameterAccuracy_le_quarter sampling.lipschitz requested)

/-- Four times the original retained accuracy pays the quarter-floor needed to join a chord and connector. -/
theorem join_paid (sampling : ParameterSampling overlaps requested) :
    4 * sampling.accuracy ≤ overlaps.parameters.lower / 4 :=
  (congrArg (fun accuracy : Fraction.Rational => 4 * accuracy) sampling.accuracy_eq).trans_le
    (overlaps.parameterAccuracy_join_paid sampling.lipschitz requested)

/-- Four times the same cached squared accuracy is paid by its original finite request. -/
theorem accuracy_paid (sampling : ParameterSampling overlaps requested) : 4 * sampling.accuracy ≤ requested :=
  (congrArg (fun accuracy : Fraction.Rational => 4 * accuracy) sampling.accuracy_eq).trans_le
    (overlaps.parameterAccuracy_paid sampling.lipschitz requested)

/-- The same clipped sampling accuracy pays the retained power multiplier against the original polynomial clearance. -/
theorem power_paid (sampling : ParameterSampling overlaps requested) :
    (64 * sampling.lipschitz) * sampling.accuracy ≤ overlaps.parameters.clearance.bound :=
  (congrArg (fun accuracy => (64 * sampling.lipschitz) * accuracy) sampling.accuracy_eq).trans_le
    (overlaps.parameterAccuracy_power_paid sampling.lipschitz_positive requested)

/-- The retained sampling accuracy pays the combined power perturbation and original curve residual. -/
theorem power_error_paid (sampling : ParameterSampling overlaps requested) :
    2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy) ≤
      overlaps.parameters.clearance.bound / 2 := by
  have residual : sampling.accuracy ≤ sampling.lipschitz * sampling.accuracy :=
    (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct sampling.one_le_lipschitz
        sampling.accuracy_positive.le)
  have total := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl
      (sampling.lipschitz * (4 * sampling.accuracy))) residual)
        (show (0 : Fraction.Rational) ≤ 2 by decide)
  have regroup : 2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.lipschitz * sampling.accuracy) =
      10 * (sampling.lipschitz * sampling.accuracy) := by ring1
  have coarse := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 10) (n := 32) (by decide))
    (Arithmetic.mul_nonneg_direct sampling.lipschitz_positive.le sampling.accuracy_positive.le)
  have payment : 32 * (sampling.lipschitz * sampling.accuracy) ≤ overlaps.parameters.clearance.bound / 2 :=
    (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
      ((show (32 * (sampling.lipschitz * sampling.accuracy)) * 2 =
        (64 * sampling.lipschitz) * sampling.accuracy by ring1).trans_le sampling.power_paid)
  exact (total.trans_eq regroup).trans (coarse.trans payment)

/-- The retained power bound controls its complete approximation budget in the same clipped accuracy. -/
theorem power_error_budget (sampling : ParameterSampling overlaps requested) :
    2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy) ≤
      16 * sampling.lipschitz * sampling.accuracy := by
  have residual : sampling.accuracy ≤ sampling.lipschitz * sampling.accuracy :=
    (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct sampling.one_le_lipschitz sampling.accuracy_positive.le)
  have total := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (sampling.lipschitz * (4 * sampling.accuracy)))
      residual) (by decide : (0 : Fraction.Rational) ≤ 2)
  have regroup : 2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.lipschitz * sampling.accuracy) =
      10 * (sampling.lipschitz * sampling.accuracy) := by ring1
  have coarse := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 10) (n := 16) (by decide))
    (Arithmetic.mul_nonneg_direct sampling.lipschitz_positive.le sampling.accuracy_positive.le)
  exact (total.trans_eq regroup).trans (coarse.trans_eq (by ring1))

/-- Nearby retained cap parameters and their curve residual bound the error in the same clipped accuracy. -/
theorem power_error_bound (sampling : ParameterSampling overlaps requested)
    {first last target : Gaussian.Basic.Canonical}
    (firstInside : overlaps.cap.box.Contains first) (lastInside : overlaps.cap.box.Contains last)
    (small : Gaussian.Norm.Basic.normSq (first - last) < 4 * sampling.accuracy)
    (residual : Gaussian.Norm.Basic.normSq (last ^ sheets - target) < sampling.accuracy) :
    Gaussian.Norm.Basic.normSq (first ^ sheets - target) <
      2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy) := by
  have power := (sampling.power_bound firstInside lastInside).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct sampling.lipschitz_positive small)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via (first ^ sheets) (last ^ sheets) target).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide)
      (Arithmetic.add_lt_add_direct power residual))

/-- Nearby retained cap parameters with a paid curve residual have powers within half the original boundary clearance.

The same cached power multiplier controls the displayed input discrepancy.
Its numerical payment combines that perturbation with the actual supplied
power residual, retaining both parameter points and the original target.
-/
theorem power_error (sampling : ParameterSampling overlaps requested)
    {first last target : Gaussian.Basic.Canonical}
    (firstInside : overlaps.cap.box.Contains first) (lastInside : overlaps.cap.box.Contains last)
    (small : Gaussian.Norm.Basic.normSq (first - last) < 4 * sampling.accuracy)
    (residual : Gaussian.Norm.Basic.normSq (last ^ sheets - target) < sampling.accuracy) :
    Gaussian.Norm.Basic.normSq (first ^ sheets - target) < overlaps.parameters.clearance.bound / 2 :=
  (sampling.power_error_bound firstInside lastInside small residual).trans_le sampling.power_error_paid

/-- Read the same cached preparation at an original bounded boundary position. -/
@[expose] def get (sampling : ParameterSampling overlaps requested) (position : Fin boundary.keys.length) :
    Occurrence.Sampling (boundary.occurrence position) sampling.accuracy overlaps.floor :=
  sampling.entries.get position

/-- Read the common stored dyadic depth without repeating any finite search or maximum fold. -/
@[expose] def depth (sampling : ParameterSampling overlaps requested) : Nat := sampling.depthData.val

/-- Every original occurrence's spatial request is paid by the retained common depth. -/
theorem depth_ge (sampling : ParameterSampling overlaps requested) (position : Fin boundary.keys.length) :
    (sampling.get position).depth ≤ sampling.depth :=
  (sampling.entries.get_le_maximum (fun _ entry => entry.depth) position).trans sampling.depthData.property

/-- Read the common stored sample stage without repeating any finite search or maximum fold. -/
@[expose] def stage (sampling : ParameterSampling overlaps requested) : Nat := sampling.stageData.val

/-- Every original occurrence's residual request is paid by the retained common sample stage. -/
theorem stage_ge (sampling : ParameterSampling overlaps requested) (position : Fin boundary.keys.length) :
    (sampling.get position).stage ≤ sampling.stage :=
  (sampling.entries.get_le_maximum (fun _ entry => entry.stage) position).trans sampling.stageData.property

/-- Every later original residual stage pays the same stored clipped squared accuracy. -/
theorem residual_paid (sampling : ParameterSampling overlaps requested) (position : Fin boundary.keys.length)
    {stage : Nat} (later : sampling.stage ≤ stage) : quarterRadius 1 stage < sampling.accuracy :=
  ((quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide)
    ((sampling.stage_ge position).trans later)).trans_lt (sampling.get position).stage_paid).trans_le
      ((sampling.get position).allowance_le sampling.accuracy_positive)

/-- Raise the common sample stage while retaining the original accuracy, positional preparations and spatial depth. -/
@[expose] def withStageFloor (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    ParameterSampling overlaps requested :=
  ⟨sampling.polynomialData, sampling.lipschitzData, sampling.accuracyData, sampling.entries, sampling.depthData,
    ⟨max floor sampling.stage, sampling.stageData.property.trans (Nat.Order.le_max_right _ _)⟩⟩

/-- Raising the stage keeps the entire same original power polynomial. -/
theorem withStageFloor_powerPolynomial (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withStageFloor floor).powerPolynomial = sampling.powerPolynomial := rfl

/-- Raising the stage keeps the identical cached cap power multiplier. -/
theorem withStageFloor_lipschitz (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withStageFloor floor).lipschitz = sampling.lipschitz := rfl

/-- Raising the stage keeps the same original clipped accuracy. -/
theorem withStageFloor_accuracy (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withStageFloor floor).accuracy = sampling.accuracy := rfl

/-- Raising the stage keeps every complete original positional sampling preparation. -/
theorem withStageFloor_get (sampling : ParameterSampling overlaps requested) (floor : Nat)
    (position : Fin boundary.keys.length) :
    (sampling.withStageFloor floor).get position = sampling.get position := rfl

/-- Raising the stage keeps the same original spatial depth. -/
theorem withStageFloor_depth (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withStageFloor floor).depth = sampling.depth := rfl

/-- The new common stage pays the additional finite floor. -/
theorem withStageFloor_ge (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    floor ≤ (sampling.withStageFloor floor).stage := Nat.Order.le_max_left _ _

/-- Raising the common stage preserves every original residual request as well as the additional floor. -/
theorem withStageFloor_stage_ge (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    sampling.stage ≤ (sampling.withStageFloor floor).stage := Nat.Order.le_max_right _ _

/-- Raise the spatial depth while retaining every original polynomial, multiplier and positional request.

Only the common depth becomes the maximum of its old value and the
additional floor. The sample stage and all original occurrence preparations
remain the identical retained values.
-/
@[expose] def withDepthFloor (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    ParameterSampling overlaps requested :=
  ⟨sampling.polynomialData, sampling.lipschitzData, sampling.accuracyData, sampling.entries,
    ⟨max floor sampling.depth, sampling.depthData.property.trans (Nat.Order.le_max_right _ _)⟩,
    sampling.stageData⟩

/-- Raising the depth keeps the complete original power polynomial. -/
theorem withDepthFloor_powerPolynomial (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withDepthFloor floor).powerPolynomial = sampling.powerPolynomial := rfl

/-- Raising the depth keeps the identical cached cap power multiplier. -/
theorem withDepthFloor_lipschitz (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withDepthFloor floor).lipschitz = sampling.lipschitz := rfl

/-- Raising the depth keeps the same original clipped accuracy. -/
theorem withDepthFloor_accuracy (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withDepthFloor floor).accuracy = sampling.accuracy := rfl

/-- Raising the depth keeps every complete original positional sampling preparation. -/
theorem withDepthFloor_get (sampling : ParameterSampling overlaps requested) (floor : Nat)
    (position : Fin boundary.keys.length) :
    (sampling.withDepthFloor floor).get position = sampling.get position := rfl

/-- Raising the depth keeps the same original common sample stage. -/
theorem withDepthFloor_stage (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    (sampling.withDepthFloor floor).stage = sampling.stage := rfl

/-- The new common spatial depth pays the additional finite floor. -/
theorem withDepthFloor_ge (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    floor ≤ (sampling.withDepthFloor floor).depth := Nat.Order.le_max_left _ _

/-- Raising the common depth preserves every original spatial request. -/
theorem withDepthFloor_depth_ge (sampling : ParameterSampling overlaps requested) (floor : Nat) :
    sampling.depth ≤ (sampling.withDepthFloor floor).depth := Nat.Order.le_max_right _ _

/-- Compute one retained residual request paying the square of the sampling plan's original squared dyadic width.

The original depth and current sample stage determine the positive target.
The same bounded quarter-radius selection retains its fuel, returned stage
and attained allowance; no positional or inverse preparation is repeated.
-/
def interpolationRequest (sampling : ParameterSampling overlaps requested) :
    Search.Selection 1 sampling.stage ((quarterRadius 1 sampling.depth) ^ 2 / 2) :=
  let width := quarterRadius 1 sampling.depth
  have positive : 0 < width := quarterRadius_pos (by decide) sampling.depth
  Search.Selection.build 1 (by decide) sampling.stage (width ^ 2 / 2)
    (Fraction.Order.Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (by decide))

/-- The computed interpolation request pays both independent later sample residuals by the fourth-order width. -/
theorem interpolationRequest_paid (sampling : ParameterSampling overlaps requested)
    (request : Search.Selection 1 sampling.stage ((quarterRadius 1 sampling.depth) ^ 2 / 2))
    {firstStage secondStage : Nat} (firstLater : request.stage ≤ firstStage)
    (secondLater : request.stage ≤ secondStage) :
    quarterRadius 1 firstStage + quarterRadius 1 secondStage < (quarterRadius 1 sampling.depth) ^ 2 := by
  have sum := Arithmetic.add_lt_add_direct (request.later_accurate firstLater)
    (request.later_accurate secondLater)
  have identity : (quarterRadius 1 sampling.depth) ^ 2 / 2 +
      (quarterRadius 1 sampling.depth) ^ 2 / 2 = (quarterRadius 1 sampling.depth) ^ 2 := by
    calc
      _ = ((quarterRadius 1 sampling.depth) ^ 2 / 2) * 2 := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)
  exact sum.trans_eq identity

/-- Prepare original positional requests from the same supplied complete power polynomial and cap bound.

Both retained numerical inputs belong to the original packet and cap.
The clipped accuracy, occurrence bank and two maxima consume those exact
values, allowing earlier geometric budgeting to reuse one power fold.
-/
def ofPowerBound (overlaps : BranchOverlaps cycle start capSquare)
    (polynomial : {value : CoefficientPolynomial //
      value = Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩})
    (lipschitz : {value : Fraction.Rational // value = denseLipschitzBound polynomial.val overlaps.cap.box})
    (requested : Fraction.Rational) (positive : 0 < requested) : ParameterSampling overlaps requested :=
  have lipschitzPositive : 0 < lipschitz.val := by
    rewrite [lipschitz.property]
    exact denseLipschitzBound_pos _ _
  let accuracy := overlaps.parameterAccuracy lipschitz.val requested
  let entries := DependentVector.ofFn fun position =>
    Occurrence.Sampling.ofOccurrence (boundary.occurrence position) accuracy
      (overlaps.parameterAccuracy_positive lipschitzPositive positive) overlaps.floor
  let depth := entries.maximum (fun _ entry => entry.depth)
  let stage := entries.maximum (fun _ entry => entry.stage)
  ⟨polynomial, lipschitz, ⟨accuracy, rfl, overlaps.parameterAccuracy_positive lipschitzPositive positive⟩,
    entries, ⟨depth, Nat.le_refl _⟩, ⟨stage, Nat.le_refl _⟩⟩

/-- The positional constructor retains the same original supplied power polynomial. -/
theorem ofPowerBound_powerPolynomial (overlaps : BranchOverlaps cycle start capSquare)
    (polynomial : {value : CoefficientPolynomial //
      value = Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩})
    (lipschitz : {value : Fraction.Rational // value = denseLipschitzBound polynomial.val overlaps.cap.box})
    (requested : Fraction.Rational) (positive : 0 < requested) :
    (ofPowerBound overlaps polynomial lipschitz requested positive).powerPolynomial = polynomial.val := by rfl

/-- The positional constructor retains the same original supplied cap multiplier. -/
theorem ofPowerBound_lipschitz (overlaps : BranchOverlaps cycle start capSquare)
    (polynomial : {value : CoefficientPolynomial //
      value = Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩})
    (lipschitz : {value : Fraction.Rational // value = denseLipschitzBound polynomial.val overlaps.cap.box})
    (requested : Fraction.Rational) (positive : 0 < requested) :
    (ofPowerBound overlaps polynomial lipschitz requested positive).lipschitz = lipschitz.val := by rfl

/-- Prepare the original boundary positions once and retain their shared accuracy, spatial and residual maxima. -/
def ofOverlaps (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    ParameterSampling overlaps requested :=
  let polynomial := Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩
  let lipschitz := denseLipschitzBound polynomial overlaps.cap.box
  ofPowerBound overlaps ⟨polynomial, rfl⟩ ⟨lipschitz, rfl⟩ requested positive

end ParameterSampling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
