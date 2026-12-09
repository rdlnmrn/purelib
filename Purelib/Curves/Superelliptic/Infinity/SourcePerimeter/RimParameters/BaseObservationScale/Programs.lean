module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.BaseObservation.Scale
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Observing the original paid child through its installed program readbacks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Both observed endpoints have the same positive floor and the two exact inverse-power error bounds. -/
@[expose] public def RimPairBaseError (degree : Nat)
    (first last baseStart baseFinish : Canonical) (lower error : Rational) : Prop :=
  0 < lower ∧ lower ≤ normSq first ∧ lower ≤ normSq last ∧
    normSq ((first ^ degree)⁻¹ - baseStart) ≤ error ∧
    normSq ((last ^ degree)⁻¹ - baseFinish) ≤ error

set_option cleanup.letToHave false in
/-- Scalar equality of the installed and original programs preserves the exact two paid endpoint estimates.

Both original point programs, their directed affine readings and their
common scale are selected by the same retained native child owner.
The readbacks transport only the two concrete observed values.
-/
public theorem childRimParameters_base_error_of_programs
    (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) (first last : GeometricApproximation) (stage : Nat) :
    let native := childRimParameters payments seed source bounded intervals intervalsRead child
    let lower := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let edge := intervals.get child
    let base := (saved.occurrences.get source).point
    let error := quarterRadius (childRimEndpointErrorScale
      payments seed source bounded intervals intervalsRead child) stage
    first = native.2.1.val → last = native.2.2.val →
    RimPairBaseError curve.infinityBasePower (first.sample stage) (last.sample stage)
      (base edge.left.parameter) (base edge.right.parameter) lower error := by
  intro native lower edge base error readFirst readLast
  let sample (program : GeometricApproximation) := program.sample stage
  let claim (left right : Canonical) :=
    RimPairBaseError curve.infinityBasePower left right
      (base edge.left.parameter) (base edge.right.parameter) lower error
  have original : claim (native.2.1.val.sample stage) (native.2.2.val.sample stage) :=
    childRimParameters_base_error_le payments seed source bounded intervals intervalsRead child stage
  exact (congrArg₂ claim (congrArg sample readFirst) (congrArg sample readLast)).mpr original

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
