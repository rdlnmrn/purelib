module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Algebra.FiniteSum.Fin.Rational

/-! # One finite affine base-observation stage for the retained signed clock word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open SourceComponentSampling (BranchPayments)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested}


open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum
open Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_scale_mono)
open Purelib.Approximation.Rational.Geometric.Search (Selection)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

namespace ClockWord

variable {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints)

/-- The largest original finite affine base error scale of the stored endpoint observations. -/
@[expose] public def baseObservationScale : Rational :=
  maximum fun index => 2 * ((pointAt payments word index).boundaryBaseErrorScale + 1)

/-- Select one common observation stage for all points of the same retained signed word.

The original bounded clocks contribute their actual base error scales.
A single finite geometric search pays the supplied positive allowance
above the original requested floor.
-/
public def prepareBaseObservation (current : Nat) (target : Rational) (positive : 0 < target) :
    Selection (baseObservationScale payments word) current target :=
  Selection.build _ (maximum_nonnegative _) current target positive

/-- Every later observation of every actual retained Point pays the same affine base error bound. -/
public theorem base_error_le {current : Nat} {target : Rational}
    (payment : Selection (baseObservationScale payments word) current target)
    (index : Fin endpoints.length) (stage : Nat) (later : payment.stage ≤ stage) :
    let entry := pointAt payments word index
    normSq (((entry.boundaryParameter.sample stage) ^ curve.infinityBasePower)⁻¹ - entry.point.val) ≤ target := by
  let entry := pointAt payments word index
  have scale : 2 * (entry.boundaryBaseErrorScale + 1) ≤ baseObservationScale payments word :=
    le_maximum _ index
  exact (entry.boundaryParameter_base_error stage).2.2.trans
    ((quarterRadius_scale_mono scale stage).trans (payment.later_accurate later).le)

end ClockWord

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
