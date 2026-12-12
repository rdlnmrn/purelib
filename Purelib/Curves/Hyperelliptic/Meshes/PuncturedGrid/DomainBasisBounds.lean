module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Vector.Dependent
public import Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy
public import Purelib.Curves.Hyperelliptic.Integration.RectangularPrimitiveDerivative
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring
public import Purelib.Curves.Hyperelliptic.Readings.RectangularObservationEnergy

open Purelib.Integration.Rectangular

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation.Rational.Budget

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Data.Rat

open Purelib.Data.Vector

open Purelib.Integration.Energy

open Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex

open Purelib.Curves.Hyperelliptic.Comparison

open Purelib.Integration.Rectangular.PrimitiveEdgeComparison

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation

open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy

open Purelib.Curves.Hyperelliptic.Integration.RectangularPrimitiveDerivative

open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.Readings

public section

/-!
# Coefficient-independent ceilings for retained domain basis readings

The fixed model derivatives and monomial bounds are cached before choosing
a spatial depth. Requests for all basis rows are synchronized at one finite
maximum index. Every estimate consumes the actual supplied domain primitives
and their shared owner readings.
-/

section

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds)
open Purelib.Integration.InverseModel.RectangularInverseModels (Bank Geometry)
open Purelib.Curves.Hyperelliptic.Integration.RectangularPrimitiveDerivative (DerivativeBank)
open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation (ModelTriangle OwnedTriangulation)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives (SharedPrimitiveValues)
open Purelib.Integration.Energy.AffineTriangle (affinePrimitiveIncrement affinePrimitiveIncrementError)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_mul_left)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg normSq_mul)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy (BasisReadings)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (ambient_numerator_inverse_le)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face} {sheet :
    Fin 2}
  {domain : PeriodDomain models sheet}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds

/-- A finite sum of nonnegative rational terms is nonnegative. -/
private theorem sum_nonnegative {count : Nat} (values : Fin count → Coordinate) (nonnegative : ∀
  index, 0 ≤ values index) :
    0 ≤ FiniteSum.Fin.sumFin values := by
  have estimate := Order.Positivity.sumFin_mono (fun _ => 0) values nonnegative
  simpa only [FiniteSum.Fin.sumFin_zero] using estimate

/-- A finite constant sum equals the retained index count times its value. -/
private theorem sum_constant (count : Nat) (value : Coordinate) : FiniteSum.Fin.sumFin (fun _ :
  Fin count => value) = (count : Coordinate) * value := by
  induction count with
  | zero => change 0 = 0 * value; ring1
  | succ count ih => rw [FiniteSum.Fin.sumFin_succ, ih, Nat.cast_succ]; ring1

/-- Cached coefficient-independent derivative and overlap ceilings for one retained face-sheet domain.

The original models and standard-differential rows determine both scales before spatial refinement or linear-combination
coefficients are selected. -/
structure EnergyPreflight (domain : PeriodDomain models sheet) where
  /-- The cached derivative bank on the exact retained coarse inverse models. -/ derivatives :
    DerivativeBank face.clearance domain.patch.models
  /-- The cached derivative bounds for each actual standard-differential numerator. -/ numerators :
    DependentVector (fun row : Fin genus =>
    DerivativeBank.Numerator derivatives (PreparedPrimitiveSamples.differentialNumerator
      (PeriodMatrix.standardDifferential row)))
  /-- The cached primitive-overlap bounds for every retained basis row. -/ overlaps : DependentVector (fun
    row : Fin genus =>
    PrimitiveOverlapBounds face.clearance (PreparedPrimitiveSamples.differentialNumerator
      (PeriodMatrix.standardDifferential row)))
  /-- The cached common scale bounding finite affine coefficients. -/ coefficientScale :
    Coordinate
  /-- The coefficient scale is the exact genus-weighted sum of the retained numerator and inverse bounds. -/
    coefficientScale_eq : coefficientScale = (genus : Coordinate) * FiniteSum.Fin.sumFin (fun row
    =>
    (overlaps.get row).numeratorUpper * (overlaps.get row).inverseUpper)
  /-- The cached common scale bounding finite affine-increment remainders. -/ taylorScale :
    Coordinate
  /-- The Taylor scale is the exact genus-weighted sum of the retained derivative totals. -/ taylorScale_eq :
    taylorScale = 8 * (genus : Coordinate) * FiniteSum.Fin.sumFin (fun row => (numerators.get
    row).total)

constructive_injectivity EnergyPreflight

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds

section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds.EnergyPreflight

/-- Cache all retained basis-row derivative and overlap bounds before selecting a mesh depth. -/
@[expose] def build (domain : PeriodDomain models sheet) :
  EnergyPreflight domain :=
  let derivatives := DerivativeBank.build face.clearance domain.patch.models domain.patch.cell_refines
  let numerators := DependentVector.ofFn fun row : Fin genus =>
    derivatives.forNumerator (PreparedPrimitiveSamples.differentialNumerator (PeriodMatrix.standardDifferential row))
  let overlaps := DependentVector.ofFn fun row : Fin genus =>
    PrimitiveOverlapBounds.build face.clearance (PreparedPrimitiveSamples.differentialNumerator
      (PeriodMatrix.standardDifferential row))
  { derivatives := derivatives
    numerators := numerators
    overlaps := overlaps
    coefficientScale := Aggregate.countCoordinate genus * FiniteSum.Fin.sumFin (fun row =>
      (overlaps.get row).numeratorUpper * (overlaps.get row).inverseUpper)
    coefficientScale_eq := by rw [Aggregate.countCoordinate_eq]
    taylorScale := 8 * Aggregate.countCoordinate genus * FiniteSum.Fin.sumFin (fun row => (numerators.get row).total)
    taylorScale_eq := by rw [Aggregate.countCoordinate_eq] }

/-- The retained common coefficient scale is nonnegative. -/
theorem coefficientScale_nonnegative (preflight :
  EnergyPreflight domain) : 0 ≤ preflight.coefficientScale
  := by
  rw [preflight.coefficientScale_eq]
  exact Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
    (DomainBasisBounds.sum_nonnegative _ (fun row =>
      Arithmetic.mul_nonneg_direct
      (preflight.overlaps.get row).numeratorUpper_nonnegative (preflight.overlaps.get row).inverseUpper_positive.le))

/-- The retained common Taylor-error scale is nonnegative. -/
theorem taylorScale_nonnegative (preflight : EnergyPreflight
  domain) : 0 ≤ preflight.taylorScale := by
  rw [preflight.taylorScale_eq]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le
      genus)))
    (DomainBasisBounds.sum_nonnegative _ (fun row => (preflight.numerators.get
      row).total_nonnegative))

/-- The common index is selected before any requested inverse polynomial or primitive is built. All rows retain their
individual exact error reports. -/
structure Request (preflight : EnergyPreflight domain)
  (target : Coordinate) where
  /-- The cached common polynomial index of all retained row requests. -/ index : Nat
  /-- The original retained basis-row accuracy requests at the common index. -/ rows : DependentVector (fun
    row => RectangularPrimitiveAccuracy.GridPrimitiveAccuracy (preflight.overlaps.get row) domain.steps target)
  /-- Every actual retained row request has exactly the common index. -/ index_eq : ∀ row, (rows.get row).index = index

constructive_injectivity Request

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds.EnergyPreflight

section

variable {preflight : DomainBasisBounds.EnergyPreflight domain}
  {target : Coordinate}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds.EnergyPreflight.Request

/-- Synchronize every original basis-row accuracy request at the exact finite maximum index before constructing
primitive polynomials. -/
@[expose] def build (preflight : EnergyPreflight domain)
  (target : Coordinate) (positive : 0 < target) :
  Request preflight target :=
  let initial := DependentVector.ofFn fun row => GridPrimitiveAccuracy.build (preflight.overlaps.get row) domain.steps
    target positive
  let index := initial.maximum (fun _ request => request.index)
  { index := index
    rows := DependentVector.ofFn fun row => GridPrimitiveAccuracy.atIndex (initial.get row) index
      (initial.get_le_maximum (fun _ request => request.index) row)
    index_eq := fun row => by rw [DependentVector.ofFn_get]; rfl }

/-- Raise all retained basis-row requests to a supplied later common index without replacing their error owners. -/
@[expose] def refineIndex (request : Request
  preflight target) (index : Nat) (later : request.index ≤ index) :
  Request preflight target :=
  { index := index
    rows := DependentVector.ofFn fun row =>
      GridPrimitiveAccuracy.atIndex (request.rows.get row) index ((request.index_eq row).trans_le later)
    index_eq := fun row => by rw [DependentVector.ofFn_get]; rfl }

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds.EnergyPreflight.Request

end
end

section

variable {stage : Nat}
  {cached : (row : Fin genus) → DomainPrimitives
    domain (PeriodMatrix.standardDifferential row) stage}
  {triangles : List (ModelTriangle domain.geometry)} {surface
    : OwnedTriangulation triangles}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy.BasisReadings

/-- Each retained affine coefficient satisfies its cached row-specific numerator/inverse bound. -/
theorem row_coefficient_bound
  (readings : BasisReadings cached surface) (preflight :
  DomainBasisBounds.EnergyPreflight domain)
    (row : Fin genus) (index : Fin (triangles.map ModelTriangle.triangle).length) :
    Basic.normSq (readings.affine.coefficients row index) ≤
      (preflight.overlaps.get row).numeratorUpper * (preflight.overlaps.get row).inverseUpper := by
  rw [readings.coefficients_eq, SharedPrimitiveValues.faceCoefficients, Basic.vectorOfFn_apply,
    (cached row).primitives.coefficient_eq]
  rw [Basic.normSq_eq_canonical]
  exact RectangularPrimitiveModels.ambient_numerator_inverse_le (preflight.overlaps.get row) _
    (preflight.derivatives.refines _ _) (surface.face_inside index).1

/-- Each actual affine increment is bounded by its retained row coefficient ceiling times the supplied squared movement
bound. -/
theorem row_affine_bound
  (readings : BasisReadings cached surface) (preflight :
  DomainBasisBounds.EnergyPreflight domain)
    (row : Fin genus) (index : Fin (triangles.map ModelTriangle.triangle).length) (last : Fin
      surface.mesh.vertices.length)
    {distance : Coordinate} (movement : Basic.normSq
      (surface.mesh.coordinate last -
      surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) ≤ distance) :
    Basic.normSq (AffineTriangle.affinePrimitiveIncrement
      (readings.affine.coefficients row index)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) (surface.mesh.coordinate last)) ≤
      ((preflight.overlaps.get row).numeratorUpper * (preflight.overlaps.get row).inverseUpper) * distance := by
  have equal : AffineTriangle.affinePrimitiveIncrement (readings.affine.coefficients row index)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) (surface.mesh.coordinate last) =
      readings.affine.coefficients row index *
        (surface.mesh.coordinate last - surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) := by
    unfold AffineTriangle.affinePrimitiveIncrement; ring1
  rw [equal, Basic.normSq_mul]
  exact Arithmetic.mul_le_mul_direct (readings.row_coefficient_bound preflight row index) movement
    (Basic.normSq_nonneg _) (Arithmetic.mul_nonneg_direct
      (preflight.overlaps.get row).numeratorUpper_nonnegative (preflight.overlaps.get row).inverseUpper_positive.le)

/-- Each retained affine-increment error is bounded by the paid row target and cached fourth-order movement remainder.
-/
theorem row_error_bound
  (readings : BasisReadings cached surface) (preflight :
  DomainBasisBounds.EnergyPreflight domain)
    {target : Coordinate} (request : preflight.Request target) (stage_eq : stage = request.index)
    (row : Fin genus) (index : Fin (triangles.map ModelTriangle.triangle).length) (last : Fin
      surface.mesh.vertices.length)
    (inside : (domain.geometry.box (surface.faceSource index).column (surface.faceSource index).row).Contains
      (surface.mesh.coordinate last)) :
    Basic.normSq (AffineTriangle.affinePrimitiveIncrementError
      (readings.affine.coefficients row index)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) (surface.mesh.coordinate last)
      (readings.affine.values row (surface.mesh.triangulation.faces index).first) (readings.affine.values row last)) ≤
      32 * target + 8 * (preflight.numerators.get row).total *
        Basic.normSq (surface.mesh.coordinate last - surface.mesh.coordinate
          (surface.mesh.triangulation.faces index).first) ^ 2 := by
  have estimate := (preflight.numerators.get row).shared_increment_bound (request.rows.get row)
    (stage_eq.trans (request.index_eq row).symm) (readings.rows.get row)
    (surface.faceSource index).column (surface.faceSource index).row
    (surface.mesh.triangulation.faces index).first last (surface.face_inside index).1 inside
  rw [← Basic.normSq_eq_canonical] at estimate
  rw [← Basic.normSq_eq_canonical] at estimate
  have upper : 32 * (request.rows.get row).globalBound +
      8 * (((preflight.numerators.get row).entries.get (surface.faceSource index).column).get (surface.faceSource
        index).row).bound *
        Basic.normSq (surface.mesh.coordinate last - surface.mesh.coordinate
          (surface.mesh.triangulation.faces index).first) ^ 2 ≤
      32 * target + 8 * (preflight.numerators.get row).total *
        Basic.normSq (surface.mesh.coordinate last - surface.mesh.coordinate
          (surface.mesh.triangulation.faces index).first) ^ 2 := add_le_add
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (request.rows.get row).accurate.le (by
        decide +kernel : (0 : Coordinate) ≤ 32))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((preflight.numerators.get row).entry_le_total _ _) (by decide : (0 : Coordinate) ≤ 8))
          (Arithmetic.sq_nonneg_direct _))
  rw [readings.coefficients_eq, readings.values_eq, readings.values_eq, SharedPrimitiveValues.faceCoefficients,
    Basic.vectorOfFn_apply]
  unfold AffineTriangle.affinePrimitiveIncrementError AffineTriangle.affinePrimitiveIncrement
  rw [← mul_sub]
  exact estimate.trans upper

/-- The finite genus-weighted sum of retained affine increments satisfies the shared coefficient-scale ceiling. -/
theorem affine_scale_bound
  (readings : BasisReadings cached surface) (preflight :
  DomainBasisBounds.EnergyPreflight domain)
    (index : Fin (triangles.map ModelTriangle.triangle).length) (last : Fin surface.mesh.vertices.length)
    {distance : Coordinate} (movement : Basic.normSq
      (surface.mesh.coordinate last -
      surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) ≤ distance) :
    (genus : Coordinate) * FiniteSum.Fin.sumFin (fun row =>
      Basic.normSq (AffineTriangle.affinePrimitiveIncrement (readings.affine.coefficients
      row index)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) (surface.mesh.coordinate last))) ≤
      preflight.coefficientScale * distance := by
  have estimate := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Positivity.sumFin_mono _ _ (fun row => readings.row_affine_bound preflight row index last movement))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
  rw [FiniteSum.Fin.sumFin_mul_right] at estimate
  exact estimate.trans_eq (by rw [preflight.coefficientScale_eq]; ring1)

/-- The finite genus-weighted sum of retained affine errors satisfies the common target and Taylor-scale ceiling. -/
theorem error_scale_bound
  (readings : BasisReadings cached surface) (preflight :
  DomainBasisBounds.EnergyPreflight domain)
    {target : Coordinate} (request : preflight.Request target) (stage_eq : stage = request.index)
    (index : Fin (triangles.map ModelTriangle.triangle).length) (last : Fin surface.mesh.vertices.length)
    (inside : (domain.geometry.box (surface.faceSource index).column (surface.faceSource index).row).Contains
      (surface.mesh.coordinate last))
    {distance : Coordinate} (movement : Basic.normSq
      (surface.mesh.coordinate last -
      surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) ≤ distance) :
    (genus : Coordinate) * FiniteSum.Fin.sumFin (fun row =>
      Basic.normSq (AffineTriangle.affinePrimitiveIncrementError
      (readings.affine.coefficients row index)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first) (surface.mesh.coordinate last)
      (readings.affine.values row (surface.mesh.triangulation.faces index).first) (readings.affine.values row last))) ≤
      32 * (genus : Coordinate) ^ 2 * target + preflight.taylorScale * distance ^ 2 := by
  have pointwise (row : Fin genus) := (readings.row_error_bound preflight request stage_eq row index last inside).trans
    (add_le_add (le_refl (32 * target))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.pow_le_pow_direct (Basic.normSq_nonneg _) movement 2)
        (Arithmetic.mul_nonneg_direct (by decide) (preflight.numerators.get row).total_nonnegative)))
  have estimate := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Positivity.sumFin_mono _ _ pointwise) (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
  rw [FiniteSum.Fin.sumFin_add, DomainBasisBounds.sum_constant,
    FiniteSum.Fin.sumFin_mul_right, FiniteSum.Fin.sumFin_mul_left] at estimate
  exact estimate.trans_eq (by rw [preflight.taylorScale_eq]; ring1)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy.BasisReadings

end
end
