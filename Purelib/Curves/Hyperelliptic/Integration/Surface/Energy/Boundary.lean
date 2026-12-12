module
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
public import Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Content
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Integration.Energy.AffineTriangle.Box
import Purelib.Integration.Energy.Cell
import Purelib.Integration.Path.Lifted.ConstantComparison
public import Purelib.Integration.Polynomial.ConstantComparison
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Constant
public import Purelib.Integration.Program.Gaussian.Sampling.Readback
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.Integration
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Preparation.Bank.Adaptive
public import Purelib.Topology.Polygon.Stokes.Commutator.Triangulation
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Geometric

open Purelib.Approximation.Rational

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Integration.Energy

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared.PreparedEnergy

open Purelib.Data.Gaussian

open Purelib.Data.Rat

open Purelib.Geometry.Rational.Box

open Purelib.Geometry.Rational.Box.Gaussian

open Purelib.Integration.Energy

open Purelib.Integration.Energy.Cell
open _root_.Purelib.Integration.Energy renaming Cell -> Cell

open Purelib.Integration.Path.Lifted

open Purelib.Integration.Polynomial

open Purelib.Integration.Polynomial.Gaussian.Path.Basic

open Purelib.Integration.Program.Gaussian.Sampling

open Purelib.LinearAlgebra.Gaussian

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Polynomial.Clearance.Box

open Purelib.Polynomial.Geometry

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Topology

open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Roots.SquareRoot.Preparation.Bank

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes

open Purelib.Topology.Polygon.Stokes.Commutator

section
@[expose] public section

/-!
# Triangulated finite surface energy

This module supplies the two-dimensional algebraic bridge for the second
Riemann bilinear relation.  A finite sample consists of a genuine oriented
triangulation, primitive values at its vertices, an exact identification of
its outer boundary with the displayed A/B period commutators, and a checked
lower-energy inequality on every face.  Incidence cancellation and finite
summation then derive the global surface lower theorem consumed by
`PreparedEnergy`; it is not repeated as an assumption.
-/

namespace Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

open Purelib.Data.Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (PeriodData sampledMatrix sampledMatrix_apply)

namespace SurfaceCell

/-- The checked denominator lower bound supplies a horizontal clearance on the bottom side of the rational surface box.
-/
def bottomClearance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    Line.Basic.HorizontalLineClearance curve.polynomial cell.box
      cell.box.yLower where
  bound := cell.denominatorLower
  positive := cell.denominatorLower_positive
  lower := by
    intro x lower upper
    have scalar := cell.denominator_apart (Components.Basic.point x cell.box.yLower)
      ⟨lower, upper, le_rfl, cell.box.y_valid⟩
    rw [normSq_eq_canonical] at scalar
    exact scalar

/-- The original denominator lower bound certifies polynomial clearance along the top side. -/
def topClearance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    Line.Basic.HorizontalLineClearance curve.polynomial cell.box
      cell.box.yUpper where
  bound := cell.denominatorLower
  positive := cell.denominatorLower_positive
  lower := by
    intro x lower upper
    have scalar := cell.denominator_apart (Components.Basic.point x cell.box.yUpper)
      ⟨lower, upper, cell.box.y_valid, le_rfl⟩
    rw [normSq_eq_canonical] at scalar
    exact scalar

/-- The original denominator lower bound certifies polynomial clearance along the left side. -/
def leftClearance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    Line.Basic.VerticalLineClearance curve.polynomial cell.box
      cell.box.xLower where
  bound := cell.denominatorLower
  positive := cell.denominatorLower_positive
  lower := by
    intro y lower upper
    have scalar := cell.denominator_apart (Components.Basic.point cell.box.xLower y)
      ⟨le_rfl, cell.box.x_valid, lower, upper⟩
    rw [normSq_eq_canonical] at scalar
    exact scalar

/-- The original denominator lower bound certifies polynomial clearance along the right side. -/
def rightClearance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    Line.Basic.VerticalLineClearance curve.polynomial cell.box
      cell.box.xUpper where
  bound := cell.denominatorLower
  positive := cell.denominatorLower_positive
  lower := by
    intro y lower upper
    have scalar := cell.denominator_apart (Components.Basic.point cell.box.xUpper y)
      ⟨cell.box.x_valid, le_rfl, lower, upper⟩
    rw [normSq_eq_canonical] at scalar
    exact scalar

/-- Counterclockwise bottom edge of the automatically clear box boundary. -/
def bottomSegment {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    ClearPath.ClearSegment curve.polynomial cell.box
      (Corners.lowerLeft cell.box)
        (Corners.lowerRight cell.box) := by
  unfold Corners.lowerLeft
    Corners.lowerRight
  exact .horizontal cell.box.xLower cell.box.xUpper cell.box.yLower
    le_rfl cell.box.x_valid cell.box.x_valid le_rfl
      (bottomClearance cell)

/-- The upward oriented right side with its retained polynomial-clearance proof. -/
def rightSegment {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    ClearPath.ClearSegment curve.polynomial cell.box
      (Corners.lowerRight cell.box)
        (Corners.upperRight cell.box) := by
  unfold Corners.lowerRight
    Corners.upperRight
  exact .vertical cell.box.xUpper cell.box.yLower cell.box.yUpper
    le_rfl cell.box.y_valid cell.box.y_valid le_rfl
      (rightClearance cell)

/-- The leftward oriented top side with its retained polynomial-clearance proof. -/
def topSegment {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    ClearPath.ClearSegment curve.polynomial cell.box
      (Corners.upperRight cell.box)
        (Corners.upperLeft cell.box) := by
  unfold Corners.upperRight
    Corners.upperLeft
  exact .horizontal cell.box.xUpper cell.box.xLower cell.box.yUpper
    cell.box.x_valid le_rfl le_rfl cell.box.x_valid
      (topClearance cell)

/-- The downward oriented left side with its retained polynomial-clearance proof. -/
def leftSegment {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    ClearPath.ClearSegment curve.polynomial cell.box
      (Corners.upperLeft cell.box)
        (Corners.lowerLeft cell.box) := by
  unfold Corners.upperLeft
    Corners.lowerLeft
  exact .vertical cell.box.xLower cell.box.yUpper cell.box.yLower
    cell.box.y_valid le_rfl le_rfl cell.box.y_valid
      (leftClearance cell)

/-- Every point of the oriented bottom segment lies in the original cell box. -/
theorem bottomSegment_within {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    (bottomSegment cell).WithinAmbient :=
  ⟨le_rfl, cell.box.y_valid⟩

/-- Every point of the oriented right segment lies in the original cell box. -/
theorem rightSegment_within {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    (rightSegment cell).WithinAmbient :=
  ⟨cell.box.x_valid, le_rfl⟩

/-- Every point of the oriented top segment lies in the original cell box. -/
theorem topSegment_within {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    (topSegment cell).WithinAmbient :=
  ⟨cell.box.y_valid, le_rfl⟩

/-- Every point of the oriented left segment lies in the original cell box. -/
theorem leftSegment_within {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    (leftSegment cell).WithinAmbient :=
  ⟨le_rfl, cell.box.x_valid⟩

/-- Counterclockwise four-edge boundary path of the checked surface box. -/
def boundaryPath {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    ClearPath curve.polynomial cell.box
      (Corners.lowerLeft cell.box) (Corners.lowerLeft cell.box) :=
  .cons (bottomSegment cell)
    (.cons (rightSegment cell)
      (.cons (topSegment cell)
        (.cons (leftSegment cell) (.nil (Corners.lowerLeft
          cell.box)))))

/-- Every segment of the four-edge boundary stays within the original cell box. -/
theorem boundaryPath_within {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) :
    (boundaryPath cell).WithinAmbient :=
  .cons (bottomSegment_within cell)
    (.cons (rightSegment_within cell)
      (.cons (topSegment_within cell)
        (.cons (leftSegment_within cell) (.nil
          (Corners.lowerLeft cell.box)))))

/-- Either explicitly indexed square-root owner at the lower-left corner can seed continuation around the entire clear
box boundary. -/
def boundaryOwner {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (sheet : Fin 2) :
    SquareRootContinuationChain.Owner
      (curve.polynomial.eval (Corners.lowerLeft cell.box)) :=
  Owner.independent
    (bottomSegment cell).start_eval_ne_zero sheet

/-- Total prepared square-root continuation and integration geometry around the checked box. The sufficient dyadic
depths are computed internally for the requested positive root diameter. -/
def preparedBoundary {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (sheet : Fin 2)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter) :
    PreparedPath (boundaryPath cell)
      ((boundaryOwner cell) sheet) :=
  Adaptive.preparePath (boundaryPath cell)
    (boundaryPath_within cell)
      ((boundaryOwner cell) sheet) rootDiameter
      rootDiameterPositive

/-- The prepared boundary immediately supplies the certified finite integration model for any standard algebraic
differential. -/
def certifiedBoundary {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (sheet : Fin 2)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (differential : Differentials.Basic.Differential genus) :
    PreparedPath.Certified curve
      differential sheet
      ((preparedBoundary cell) sheet rootDiameter
        rootDiameterPositive) :=
  PreparedPath.certify curve differential
    sheet
    ((preparedBoundary cell) sheet rootDiameter
      rootDiameterPositive)

end SurfaceCell
namespace SurfaceCell

/-- The automatically certified clear box boundary is cellwise constant, as inherited from every accepted prepared
subdivision. -/
def boundaryConstantCells {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (sheet : Fin 2)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (differential : Differentials.Basic.Differential genus) :
    PathModel.ConstantCells
      ((certifiedBoundary cell) sheet rootDiameter
        rootDiameterPositive
        differential).cells :=
  PreparedPath.certify_constantCells
    curve differential sheet
      ((preparedBoundary cell) sheet rootDiameter
        rootDiameterPositive)

/-- On the closed prepared box boundary the affine endpoint increment is zero. Hence the complete displayed boundary
sample is exactly its finite weighted coefficient-error sum relative to any rational reference. -/
theorem
  boundaryIntegralSample_eq_referenceError
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (sheet : Fin 2)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (differential : Differentials.Basic.Differential genus)
    (reference : Basic.Canonical) :
    (PathModel.mk
      ((certifiedBoundary cell) sheet rootDiameter
        rootDiameterPositive
        differential).cells).integralSample =
      Norm.Sum.Basic.gaussianSum
        (ConstantComparison.constantReferenceErrorTerms
          ((boundaryConstantCells cell) sheet rootDiameter
            rootDiameterPositive
            differential) reference) := by
  let certified := (certifiedBoundary cell) sheet
    rootDiameter
    rootDiameterPositive differential
  let constant := (boundaryConstantCells cell) sheet
    rootDiameter
    rootDiameterPositive differential
  have comparison :=
    ConstantComparison.constantFollowedPathIntegralSample_eq_affine_add_error constant
      certified.certificates.toFollowedBy reference
  simpa only [certified, constant, AffineTriangle.affinePrimitiveIncrement,
    _root_.sub_self,
    Basic.zero_add] using comparison

/-- The computed finite reference allowance bounds the complete prepared closed-boundary residual. -/
theorem
  boundaryIntegralSample_normSq_le_referenceAllowance
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (sheet : Fin 2)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (differential : Differentials.Basic.Differential genus)
    (reference : Basic.Canonical) :
    Norm.Basic.normSq
        ((PathModel.mk
          ((certifiedBoundary cell) sheet rootDiameter
            rootDiameterPositive
            differential).cells).integralSample) <=
      ConstantComparison.constantReferenceErrorAllowance
        ((boundaryConstantCells cell) sheet rootDiameter
          rootDiameterPositive
          differential) reference := by
  rw [(boundaryIntegralSample_eq_referenceError cell) sheet
    rootDiameter
    rootDiameterPositive differential reference]
  exact ConstantComparison.constantReferenceErrorSum_le
    ((boundaryConstantCells cell) sheet rootDiameter
      rootDiameterPositive
      differential) reference

end SurfaceCell

/-- A rational affine coefficient whose squared norm dominates the checked cell density turns the exact two-triangle box
identity into the required local surface-energy lower bound. -/
theorem
  SurfaceCell.contribution_le_boxAffineTriangleEnergy
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {coefficients : PreparedEnergySurface.GaussianVector genus}
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients) (coefficient : Basic.Canonical)
    (densityLower : cell.densityLower <=
      Norm.Basic.normSq coefficient) :
    Cell.contribution cell.toEnergyCell <=
      AffineTriangle.Box.lowerBoxAffineTriangleEnergy cell.box coefficient +
        AffineTriangle.Box.upperBoxAffineTriangleEnergy cell.box coefficient := by
  rw [AffineTriangle.Box.boxAffineTriangleEnergy_add]
  unfold Cell.contribution
    SurfaceCell.toEnergyCell
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    densityLower (Content.boxContent_nonneg cell.box)

end Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

end
