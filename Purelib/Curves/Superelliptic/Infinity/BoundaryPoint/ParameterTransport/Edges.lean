module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment.Edges

/-! # The original paid edge of one retained q parameter transport -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.ParameterTransport

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat}
  {anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first}
  {rightPoint : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.last}
  {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  {parameterAt : Rational → Canonical}
  {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
  {targets : List Subdivision.Endpoint}
  {points : WordEntries (saved := saved) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
  {allowance : Rational}

/-- Read the original signed endpoints, fibres and move at the retained fine trace's bounded edge.

The trace and the signed point word stay indexed by the supplied
transport. The retained word equality aligns their original order and
the trace payment supplies the frame and movement bounds.
-/
public def readFineEdge
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget
      parameterAt parameter_eq targets points allowance)
    (index : Fin (Subdivision.parameterEdgesFrom Subdivision.Endpoint.first actual.fineTrace.targets).length) :
    TracePayment.Edge anchor degree_eq budget parameterAt parameter_eq (lower_bound actual) allowance
      ((Subdivision.parameterEdgesFrom Subdivision.Endpoint.first actual.fineTrace.targets).get index) := by
  let trace := actual.fineTrace
  have geometry : FineAgreement actual trace := actual.2.2.2.2.2.1.property
  let exactEntries := castWord geometry.1.symm points
  exact TracePayment.readEdge (parameter_eq := parameter_eq) Subdivision.Endpoint.first anchor
    (firstFibre actual) trace exactEntries (geometry.2 geometry.1) index

end ParameterTransport
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
