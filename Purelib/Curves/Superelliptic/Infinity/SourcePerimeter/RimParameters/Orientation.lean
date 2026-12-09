module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.Join
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Signed orientation of a paid original installed rim face -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Rational
open Purelib.Integration.Energy.AffineTriangle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

/-- At zero the measured cross energy is half the signed affine determinant. -/
private theorem crossEnergy_eq_half_determinant (first last : Canonical) :
    crossEnergy first last = Affine.Triangle.determinant 0 first last / 2 := by
  unfold crossEnergy Affine.Triangle.determinant Gaussian.Basic.conj
  simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.mul_im,
    Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual dyadic child clocks give the positive forward base margin of the installed rim position. -/
public theorem sourceChild_crossEnergy_margin
    (coarse : Fin grid.sources.positions.length) (depth : Nat) (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges depth .first .last)
    (ordinal : Fin intervals.length) :
    let edge := intervals.get ordinal
    let occurrence := grid.occurrences.get coarse
    let det := Affine.Triangle.determinant 0 occurrence.key.1 occurrence.key.2
    let margin : Rational := ((edge.right.parameter - edge.left.parameter) * det) / 4
    0 < margin ∧
      2 * margin ≤ crossEnergy (occurrence.point edge.left.parameter) (occurrence.point edge.right.parameter) := by
  intro edge occurrence det margin
  have keyPositive : 0 < det := sourceKey_origin_determinant_pos grid coarse
  have edgeIn : edge ∈ intervals := List.getElem_mem ordinal.isLt
  have member : edge ∈ Subdivision.dyadicEdges depth .first .last :=
    Eq.mp (congrArg (fun word => edge ∈ word) intervalsRead) edgeIn
  have ordered := Subdivision.dyadicEdges_strict depth .first .last (by decide) edge member
  have width : 0 < edge.right.parameter - edge.left.parameter := Arithmetic.sub_pos_direct ordered
  have positive : 0 < margin := Field.div_pos_direct (Arithmetic.mul_pos_direct width keyPositive) (by decide)
  have baseRead := sourcePoint_origin_determinant grid coarse edge.left.parameter edge.right.parameter
  have sizeRead : ((edge.right.parameter - edge.left.parameter) * det) / 2 = 2 * margin := by
    dsimp only [margin]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    rw [show (2 : Rational)⁻¹ = 2 * (4 : Rational)⁻¹ by decide]
    ring1
  exact ⟨positive, ((crossEnergy_eq_half_determinant _ _).trans
    ((congrArg (fun determinant : Rational => determinant / 2) baseRead).trans sizeRead)).symm.le⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
