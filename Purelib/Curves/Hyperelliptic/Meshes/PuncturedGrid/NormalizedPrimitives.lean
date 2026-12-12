module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
public import Purelib.Curves.Hyperelliptic.Integration.RectangularPrimitiveTranslation
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring
import Purelib.Integration.Rectangular.RectangularPrimitiveOverlap

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Norm

/-! Fix the additive constant using the retained lower-left corner reading. -/
public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
open Purelib
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Integration.RectangularPrimitiveTranslation
open Purelib.Curves.Hyperelliptic.Integration.RectangularPrimitiveTranslation.RectangularInverseModels
open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Approximation.InverseRootPolynomial (Polynomial)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (Primitives)
open Purelib.Integration.Rectangular.RectangularPrimitiveGluing (PrimitiveAnchors)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation (OwnedVertex)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners.FaceCorners (point)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid}

variable {numerator : Polynomial} {pairs : Nat}

namespace DomainPrimitives
variable {face : RegularFace bank} {models :
  FaceModels frames face} {sheet :
  Fin 2}
  {domain : PeriodDomain models sheet} {differential :
    Differential genus} {index : Nat}

/-- Shift cached offsets and corners while retaining the actual numerator, odd inverse power, primitives and anchors. -/
@[expose]
def normalize (cached : DomainPrimitives domain differential index numerator pairs) : DomainPrimitives
  domain differential index numerator pairs :=
  ⟨cached.primitives, cached.anchors,
    Offsets.translate cached.offsets (-cached.corners.values 0),
    PointReadings.translate
      cached.corners (-cached.corners.values 0)⟩

/-- Normalizing the cached primitive subtracts its retained lower-left value from every corner reading. -/
theorem normalize_corner (cached : DomainPrimitives domain differential index numerator pairs) (corner : Fin 4) :
    cached.normalize.corners.values corner = cached.corners.values corner - cached.corners.values 0 := by
  change (PointReadings.translate
    cached.corners (-cached.corners.values 0)).values corner = _
  rw [PointReadings.translate_value]
  rfl

/-- The normalized retained lower-left corner reading is zero. -/
theorem normalize_origin (cached : DomainPrimitives domain differential index numerator pairs) :
    cached.normalize.corners.values 0 = 0 := by
  rw [cached.normalize_corner, sub_self]

/-- Normalization preserves every exact retained corner increment. -/
theorem normalize_increment (cached : DomainPrimitives domain differential index numerator pairs) (first last : Fin 4) :
    cached.normalize.corners.values last - cached.normalize.corners.values first =
      cached.corners.values last - cached.corners.values first := by
  rw [cached.normalize_corner, cached.normalize_corner]
  ring1

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners.FaceCorners
/-- Every normalized aligned primitive value is shifted by the same retained lower-left reading. -/
theorem normalize_alignedValue (cached : DomainPrimitives domain differential index numerator pairs)
    (column row : _) (point : Gaussian) :
    cached.normalize.anchors.alignedValue cached.normalize.offsets column row point =
      cached.anchors.alignedValue cached.offsets column row point - cached.corners.values 0 := by
  exact PrimitiveAnchors.alignedValue_translate
    cached.anchors cached.offsets (-cached.corners.values 0) column row point

/-- Each normalized cell reading at the retained anchor is bounded by four times the paid global overlap error.

The original cached anchors, offsets and lower-left reading supply the zero reference. Subtracting that zero transports
the same retained overlap estimate. -/
theorem normalized_anchor_bound
    {bounds : PrimitiveOverlapBounds face.clearance numerator}
    {target : InverseRootPolynomial.Coordinate}
    (request : GridPrimitiveAccuracy bounds domain.steps target pairs)
    (cached : DomainPrimitives domain differential request.index numerator pairs)
    (column row : Fin (domain.steps + 1))
    (inside : (domain.geometry.box column row).Contains (point face.cell.box 0)) :
    Basic.normSq
      (cached.normalize.anchors.alignedValue cached.normalize.offsets column row (point face.cell.box 0)) ≤
        4 * request.globalBound := by
  let fixed := cached.normalize.corners
  have fixedInside : (domain.geometry.box (fixed.owners 0).column (fixed.owners 0).row).Contains
      (point face.cell.box 0) := by
    rw [← fixed.point_eq 0]
    exact (fixed.owners 0).contains
  have zero : cached.normalize.anchors.alignedValue cached.normalize.offsets
      (fixed.owners 0).column (fixed.owners 0).row (point face.cell.box 0) = 0 := by
    rw [← fixed.point_eq 0, ← fixed.value_eq 0]
    exact cached.normalize_origin
  have estimate := request.overlap_bound cached.normalize.anchors cached.normalize.offsets
    domain.patch.cell_refines column (fixed.owners 0).column row (fixed.owners 0).row inside fixedInside
  rw [zero, Data.Gaussian.Basic.sub_zero, ← Basic.normSq_eq_canonical] at estimate
  exact estimate

/-- With unit target, each normalized cell reading at the retained anchor has squared norm at most four. -/
theorem normalized_anchor_le_four
    {bounds : PrimitiveOverlapBounds face.clearance numerator}
    (request : GridPrimitiveAccuracy bounds domain.steps 1 pairs)
    (cached : DomainPrimitives domain differential request.index numerator pairs)
    (column row : Fin (domain.steps + 1))
    (inside : (domain.geometry.box column row).Contains (point face.cell.box 0)) :
    Basic.normSq
      (cached.normalize.anchors.alignedValue cached.normalize.offsets column row (point face.cell.box 0)) ≤ 4 := by
  have estimate := cached.normalized_anchor_bound request column row inside
  exact estimate.trans ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct request.accurate.le
    (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 4)).trans_eq (by ring1))

/-- Any actual normalized point-owner reading at the retained anchor has squared norm at most four under the unit
request. -/
theorem normalized_reading_anchor_le_four
    {bounds : PrimitiveOverlapBounds face.clearance numerator}
    (request : GridPrimitiveAccuracy bounds domain.steps 1 pairs)
    (cached : DomainPrimitives domain differential request.index numerator pairs)
    {count : Nat} {points : Fin count → Gaussian}
    (readings : PointReadings cached.normalize.anchors cached.normalize.offsets points)
    (vertex : Fin count) (equal : points vertex = point face.cell.box 0) :
    Basic.normSq (readings.values vertex) ≤ 4 := by
  rw [readings.value_eq, readings.point_eq, equal]
  apply cached.normalized_anchor_le_four request
  rw [← equal, ← readings.point_eq]
  exact (readings.owners vertex).contains

/-- A zero retained anchor reading bounds every other cell's anchor value by the paid overlap error.

The original cached anchors, offsets and lower-left reading supply the zero reference. Subtracting that zero transports
the same retained overlap estimate. -/
theorem anchor_bound_of_zero
    {bounds : PrimitiveOverlapBounds face.clearance numerator}
    {target : InverseRootPolynomial.Coordinate}
    (request : GridPrimitiveAccuracy bounds domain.steps target pairs)
    (cached : DomainPrimitives domain differential request.index numerator pairs)
    (originZero : cached.corners.values 0 = 0)
    (column row : Fin (domain.steps + 1))
    (inside : (domain.geometry.box column row).Contains (point face.cell.box 0)) :
    Basic.normSq
      (cached.anchors.alignedValue cached.offsets column row (point face.cell.box 0)) ≤
        4 * request.globalBound := by
  let fixed := cached.corners
  have fixedInside : (domain.geometry.box (fixed.owners 0).column (fixed.owners 0).row).Contains
      (point face.cell.box 0) := by
    rw [← fixed.point_eq 0]
    exact (fixed.owners 0).contains
  have zero : cached.anchors.alignedValue cached.offsets
      (fixed.owners 0).column (fixed.owners 0).row (point face.cell.box 0) = 0 := by
    rw [← fixed.point_eq 0, ← fixed.value_eq 0]
    exact originZero
  have estimate := request.overlap_bound cached.anchors cached.offsets
    domain.patch.cell_refines column (fixed.owners 0).column row (fixed.owners 0).row inside fixedInside
  rw [zero, Data.Gaussian.Basic.sub_zero, ← Basic.normSq_eq_canonical] at estimate
  exact estimate

/-- A zero retained anchor and a unit accuracy request bound every cell's anchor value by four. -/
theorem anchor_le_four_of_zero
    {bounds : PrimitiveOverlapBounds face.clearance numerator}
    (request : GridPrimitiveAccuracy bounds domain.steps 1 pairs)
    (cached : DomainPrimitives domain differential request.index numerator pairs)
    (originZero : cached.corners.values 0 = 0)
    (column row : Fin (domain.steps + 1))
    (inside : (domain.geometry.box column row).Contains (point face.cell.box 0)) :
    Basic.normSq
      (cached.anchors.alignedValue cached.offsets column row (point face.cell.box 0)) ≤ 4 := by
  have estimate := cached.anchor_bound_of_zero request originZero column row inside
  exact estimate.trans ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct request.accurate.le
    (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 4)).trans_eq (by ring1))

/-- Any actual owner reading at a zero retained anchor has squared norm at most four under the unit request. -/
theorem reading_anchor_le_four_of_zero
    {bounds : PrimitiveOverlapBounds face.clearance numerator}
    (request : GridPrimitiveAccuracy bounds domain.steps 1 pairs)
    (cached : DomainPrimitives domain differential request.index numerator pairs)
    (originZero : cached.corners.values 0 = 0)
    {count : Nat} {points : Fin count → Gaussian}
    (readings : PointReadings cached.anchors cached.offsets points)
    (vertex : Fin count) (equal : points vertex = point face.cell.box 0) :
    Basic.normSq (readings.values vertex) ≤ 4 := by
  rw [readings.value_eq, readings.point_eq, equal]
  apply cached.anchor_le_four_of_zero request originZero
  rw [← equal, ← readings.point_eq]
  exact (readings.owners vertex).contains

end DomainPrimitives

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData

end
