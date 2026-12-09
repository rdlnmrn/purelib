module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.SelectionSampleFloor.Payment
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Localization

/-!
# Payments for a selected retained parameter root

The actual paid comparison bounds the affine segment between later
sampler observations at its original cached reference.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent Comparison)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section ParameterFrameHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint.CacheHeader

/-- The same paid reference root bounds every unit clock between two actual later sampler readings.

Both readings use the left index of the existing floor comparison. Their
affine segment stays in the same quarter-quadrance ball around the actual
right sample, keeping its original positive lower bound.
-/
theorem Selection.line_lower
    (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) (selection : header.Selection program)
    {programStart rootStart : Nat}
    (floor : Selection.PaidSampleFloor header program selection programStart rootStart)
    (first last : Nat) (firstPaid : floor.val.leftIndex ≤ first) (lastPaid : floor.val.leftIndex ≤ last)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    header.parameterFloor / 4 ≤
      normSq (Affine.line (program.sample first) (program.sample last - program.sample first) time) := by
  let roots := selection.roots.val
  let index := Power.Localization.ownerIndex selection.selected
  let reference := (roots.parameter index).sample floor.val.rightIndex
  have referenceLower : header.parameterFloor ≤ normSq reference :=
    Selection.reference_sample_lower header program selection floor.val.rightIndex
  have quarterLower : header.parameterFloor / 4 ≤ normSq reference / 4 :=
    Field.divide_mono referenceLower (by decide)
  have firstClose : normSq (program.sample first - reference) ≤ header.parameterFloor / 4 :=
    (floor.val.close firstPaid (Nat.le_refl _)).le
  have lastClose : normSq (program.sample last - reference) ≤ header.parameterFloor / 4 :=
    (floor.val.close lastPaid (Nat.le_refl _)).le
  have fixed : Affine.line reference (reference - reference) time = reference := by
    rw [Gaussian.Basic.sub_self]
    change reference + Gaussian.Cast.Path.ofCoordinate time * 0 = reference
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
  have segment := Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds
    (program.sample first) (program.sample last) reference reference firstClose lastClose unit
  rw [fixed] at segment
  have near : normSq (reference - Affine.line (program.sample first)
      (program.sample last - program.sample first) time) ≤ normSq reference / 4 :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (segment.trans quarterLower)
  exact quarterLower.trans (Gaussian.Norm.Bounds.quarter_normSq_le_of_close reference _ near)

end ComponentPoint.CacheHeader

end ParameterFrameHeaders

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
