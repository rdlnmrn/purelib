module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.OrdinaryLoss
import Purelib.Approximation.Rational.Geometric.Search.FirstAccepted
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # One original spatial and loss request for a common ordinary footprint floor -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Integration.InverseModel
open Purelib.Roots

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {coefficients : GaussianVector curve.differentialDimension}

namespace InverseSources.EnergyPayments

/-- Half of the affine footprint floor using the fixed reading and area lower bounds. -/
@[expose] public def commonProbeHalfFloor (lower area : Rational) : Rational :=
  ((lower / 4 / 256) * area) / 2

/-- Both positive common floors give a strictly positive ordinary energy lower. -/
public theorem commonProbeHalfFloor_positive {lower area : Rational} (lowerPositive : 0 < lower)
    (areaPositive : 0 < area) : 0 < commonProbeHalfFloor lower area := by
  have clip := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  exact Field.div_pos_direct (Arithmetic.mul_pos_direct
    (Field.div_pos_direct (Field.div_pos_direct lowerPositive (by decide : (0 : Rational) < 4)) clip)
    areaPositive) (by decide)

/-- A selected original probe's affine half floor bounds the common half floor.

Its lower quadrance and exact saved triangle area each supply the
corresponding factor, with the original ordinary clipping normalization.
-/
public theorem commonProbeHalfFloor_le {polynomial : CoefficientPolynomial} {box : Box}
    {primitive : DensePrimitive polynomial box} {center reading : Canonical}
    {radius epsilon lower area : Rational} (saved : PreparedTriangle primitive center radius epsilon reading)
    (readingLower : lower ≤ normSq reading) (areaLower : area ≤ saved.step ^ 2 / 2)
    (lowerNonnegative : 0 ≤ lower) (areaNonnegative : 0 ≤ area) :
    commonProbeHalfFloor lower area ≤ saved.affineFootprintFloor / 2 := by
  have quarter : (0 : Rational) < 4 := by decide
  have clip := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  have readingBound := Field.divide_mono (Field.divide_mono readingLower quarter) clip
  have readingNonnegative := Field.div_nonneg_direct
    (Field.div_nonneg_direct lowerNonnegative quarter.le) clip.le
  have factors := Arithmetic.mul_le_mul_direct readingBound areaLower areaNonnegative
    (readingNonnegative.trans readingBound)
  exact Field.divide_mono factors (by decide)

/-- Allocate the common half floor over the original cell count and its spare share. -/
@[expose] public def commonProbeLoss (lower area : Rational) (cellCount : Nat) : Rational :=
  commonProbeHalfFloor lower area / ((cellCount : Rational) + 1)

/-- The common loss share is positive when the original reading and area floors are positive. -/
public theorem commonProbeLoss_positive {lower area : Rational} (lowerPositive : 0 < lower)
    (areaPositive : 0 < area) (cellCount : Nat) :
    0 < commonProbeLoss lower area cellCount :=
  Field.div_pos_direct (commonProbeHalfFloor_positive lowerPositive areaPositive)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Rat.Fraction.Cast.Order.natCast_le_direct
      (Nat.zero_le cellCount)) (by decide))

/-- A paid original positive probe's loss request admits the common tighter share. -/
public theorem commonProbeLoss_le {polynomial : CoefficientPolynomial} {box : Box}
    {primitive : DensePrimitive polynomial box} {center reading : Canonical}
    {radius epsilon lower area : Rational} (saved : PreparedTriangle primitive center radius epsilon reading)
    (readingLower : lower ≤ normSq reading) (areaLower : area ≤ saved.step ^ 2 / 2)
    (lowerNonnegative : 0 ≤ lower) (areaNonnegative : 0 ≤ area) (cellCount : Nat) :
    commonProbeLoss lower area cellCount ≤ saved.affineLossRequest cellCount :=
  Field.divide_mono (commonProbeHalfFloor_le saved readingLower areaLower lowerNonnegative areaNonnegative)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Rat.Fraction.Cast.Order.natCast_le_direct
      (Nat.zero_le cellCount)) (by decide))

/-- The full original cell family can pay the common requests from the selected triangle's half floor. -/
public theorem commonProbeLosses_le {polynomial : CoefficientPolynomial} {box : Box}
    {primitive : DensePrimitive polynomial box} {center reading : Canonical}
    {radius epsilon lower area : Rational} (saved : PreparedTriangle primitive center radius epsilon reading)
    (readingLower : lower ≤ normSq reading) (areaLower : area ≤ saved.step ^ 2 / 2)
    (lowerPositive : 0 < lower) (areaPositive : 0 < area)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (cellCount : Nat) :
    sumFin (fun _ : Fin cellCount => commonProbeLoss lower area cellCount) ≤ saved.affineFootprintFloor / 2 :=
  (sumFin_mono _ _ (fun _ => commonProbeLoss_le saved readingLower areaLower lowerPositive.le areaPositive.le
    cellCount)).trans
      (saved.affineLossRequests_le radiusPositive epsilonPositive (lowerPositive.trans_le readingLower) cellCount)

/-- Pay one spatial request and the actual ordinary loss family before selecting a probe.

The spatial scan uses the common slope times diagonal ceiling. The
original per-cell loss builder uses its actual retained source and the
same absolute depth. Its returned maximum pays every original cell.
-/
public def ofCommonProbeFloor (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (scale lower area : Rational) (scaleNonnegative : 0 ≤ scale)
    (lowerPositive : 0 < lower) (areaPositive : 0 < area) (coarseDepth floor : Nat) :
    (spatial : Selection scale 0 (lower / 384)) ×
      EnergyPayments rows sources (commonProbeLoss lower area faces.regulars.length)
        (max floor (coarseDepth + spatial.stage)) :=
  let target := lower / 384
  have divisor : (0 : Rational) < 384 := by decide +kernel
  let spatial := Selection.build scale scaleNonnegative 0 target (Field.div_pos_direct lowerPositive divisor)
  let request := commonProbeLoss lower area faces.regulars.length
  let losses := build rows sources request (commonProbeLoss_positive lowerPositive areaPositive faces.regulars.length)
    (max floor (coarseDepth + spatial.stage))
  ⟨spatial, losses⟩

/-- The same common spatial scan dominates the selected original descendant scan.

Only actual scales and the original reading lower enter the comparison.
The first-accepted law proves the depth bound for the exact saved scan,
without repeating it or changing its target or fuel.
-/
public theorem commonProbeSpatial_stage_le {scale actual lower : Rational} {reading : Canonical}
    (spatial : Selection scale 0 (lower / 384)) (original : Selection actual 0 (normSq reading / 384))
    (scaleBound : actual ≤ scale) (readingLower : lower ≤ normSq reading) :
    original.stage ≤ spatial.stage :=
  original.stage_le_of_dominates spatial (Nat.le_refl _) scaleBound
    (Field.divide_mono readingLower (by decide +kernel))

/-- The same absolute common depth encloses the selected descendant's exact original depth. -/
public theorem commonProbeSpatial_depth_le {scale actual lower : Rational} {reading : Canonical}
    (spatial : Selection scale 0 (lower / 384)) (original : Selection actual 0 (normSq reading / 384))
    (scaleBound : actual ≤ scale) (readingLower : lower ≤ normSq reading) (coarseDepth floor : Nat) :
    coarseDepth + original.stage ≤ max floor (coarseDepth + spatial.stage) := by
  let depth := coarseDepth + spatial.stage
  have retained : depth ≤ max floor depth :=
    (Data.Nat.Order.le_max_right floor depth).trans_eq (Data.Nat.Order.max_eq_natMax floor depth).symm
  exact (Nat.add_le_add_left (commonProbeSpatial_stage_le spatial original scaleBound readingLower) coarseDepth).trans
    retained

end InverseSources.EnergyPayments

namespace Refinement.Coordinates

open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)

variable {depth : Nat} {coarse : Refinement cells depth} {coordinates : Coordinates coarse}
  {sources : InverseSources cells savedPolynomial constants ceiling} {current start stage : Nat}
  {rows : curve.RowPolynomials coefficients}

namespace LeafPrimitives

/-- Sum the actual retained leaf sheet scales before selecting the large probe.

Each original sheet uses its already materialized coarse primitive and
its original aligned model box. The common diagonal is the exact native
leaf, so every eventual probe's original spatial scale fits this sum.
-/
public def prepareLeafProbeSpatialScale (models : LeafModels coordinates sources current start)
    (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count) :
    {scale : Rational // 0 ≤ scale ∧ ∀ sheet : Fin degree.value,
      denseLipschitzBound (((primitives.get cell).get row).get sheet).polynomial
        (((models.get cell).get row).get sheet).2.val.aligned.domain.2.val *
        ((coordinates.get cell).leaf (coarse.mesh cell) row).1.val.diagonalSq ≤ scale} := by
  let mixed := (primitives.get cell).get row
  let retained := (models.get cell).get row
  let leaf := ((coordinates.get cell).leaf (coarse.mesh cell) row).1.val
  let slope (sheet : Fin degree.value) :=
    denseLipschitzBound (mixed.get sheet).polynomial (retained.get sheet).2.val.aligned.domain.2.val
  have nonnegative (sheet : Fin degree.value) : 0 ≤ slope sheet := (denseLipschitzBound_pos _ _).le
  exact ⟨sumFin slope * leaf.diagonalSq,
    Arithmetic.mul_nonneg_direct (weight_sum_nonnegative _ nonnegative) leaf.diagonalSq_nonneg,
    fun sheet => Arithmetic.mul_le_mul_of_nonneg_right_direct
      (weight_le_sum slope nonnegative sheet) leaf.diagonalSq_nonneg⟩

end LeafPrimitives

namespace LeafRefinements

variable {models : LeafModels coordinates sources current start} {tolerance : Rational}

/-- The actual original chart observation floor common to all physical sheets of one retained leaf. -/
public def leafObservationStage (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    (row : Fin (coordinates.get cell).count) : Nat :=
  ((paid.1.get cell).get row).maximum (fun _ payment => payment.clock.stage)

/-- The common original leaf clock pays the unchanged budget on each physical sheet. -/
public theorem clock_le_leafObservationStage (paid : LeafRefinements models tolerance)
    (cell : Fin faces.regulars.length) (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :
    (paid.get cell position).clock.stage ≤ paid.leafObservationStage cell position.1 :=
  DependentVector.get_le_maximum (fun _ receipt => receipt.clock.stage)
    ((paid.1.get cell).get position.1) position.2.1

end LeafRefinements
end Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
