module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Coverage
import Purelib.RootIsolation.Power.Frame.TraceComparison

/-! # The original signed reciprocal trace covers the whole original affine interval -/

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

set_option cleanup.letToHave false in
/-- The fine trace and the packed transport reach the same exact final clock.

The same stored target word identifies their terminal clocks, while the
fine trace keeps its own retained fibre and its original Point-payment law.
-/
public theorem fine_endpoint
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget
      parameterAt parameter_eq targets points allowance) :
    actual.fineTrace.endpoint = Subdivision.Endpoint.last := by
  let packed := actual.packedData
  let fine := actual.fineTrace
  have fineWord : fine.targets = targets := actual.2.2.2.2.2.1.property.1
  have packedWord : packed.trace.targets = targets := actual.packed.property.1
  exact (ParameterBudget.Trace.endpoint_of_targets_eq packed.trace fine (fineWord.trans packedWord.symm)).trans
    packed.endpoint

set_option cleanup.letToHave false in
/-- Read an original fine-trace edge covering any clock on the signed source.

The lookup returns its original occurrence and the original whole-image
Rouché allowance. The source parameter function still reads the actual
reciprocal affine point at every clock in the returned edge.
-/
public def coveringEdge
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget
      parameterAt parameter_eq targets points allowance) (clock : Subdivision.Endpoint) :
    let edges := Subdivision.parameterEdgesFrom Subdivision.Endpoint.first actual.fineTrace.targets
    {index : Fin edges.length //
      let edge := edges.get index
      edge.left.parameter ≤ clock.parameter ∧ clock.parameter ≤ edge.right.parameter ∧
        ParameterBudget.ImageSmall budget parameterAt edge.left edge.right} := by
  have upper : clock.parameter ≤ actual.fineTrace.endpoint.parameter :=
    clock.inside.2.trans_eq (congrArg Subdivision.Endpoint.parameter actual.fine_endpoint).symm
  have positive : Subdivision.Endpoint.first.parameter < actual.fineTrace.endpoint.parameter :=
    (show (0 : Rational) < 1 by decide).trans_eq (congrArg Subdivision.Endpoint.parameter actual.fine_endpoint).symm
  exact actual.fineTrace.selectCoveringEdge clock.parameter clock.inside.1 upper positive

end BoundaryGrid.ComponentPoint.ParameterTransport
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
