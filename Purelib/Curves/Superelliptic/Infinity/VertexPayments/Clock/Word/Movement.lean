module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordMovement.Edge
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word

/-! # A common observation floor of the original scheduled signed word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open SourceComponentSampling (BranchPayments)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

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

open Purelib.Data.List (DependentProduct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open ComponentSampling.PaidVertices (depth)
open ComponentPoint.NativeSteps.Chords (movementRate)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (EndpointWord ParameterEdge dyadicEdges)

namespace ClockWord

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
  (intervals : List ParameterEdge) {spatialDepth : Nat}
  (host : Fin intervals.length) {additional : Nat}
  (endpoints : EndpointWord additional (intervals.get host).left (intervals.get host).right)
  (word : ClockWord payments endpoints.val)

/-- All original child movement payments with a common later observation stage.

The actual rows live in their original child-edge order. The common
floor pays those rows at the same stage of the actual cached word.
-/
@[expose] public def Movement (error : Rational) : Type 1 :=
  let edges := dyadicEdges additional (intervals.get host).left (intervals.get host).right
  (_rows : DependentVector (fun child : Fin edges.length => ChildMovement payments intervals host endpoints word
    child error)) ×
    {floor : Nat // ∀ stage, floor ≤ stage → ∀ child : Fin edges.length,
      let edge := edges.get child
      normSq (reciprocalAt payments word stage (endpoints.leftIndex child) -
        reciprocalAt payments word stage (endpoints.rightIndex child)) ≤
        (8 * (movementRate saved source) ^ 2) * (edge.right.parameter - edge.left.parameter) ^ 2 + 8 * error ^ 2}

/-- Pay all original adjacent child movements once and retain one common observation stage.

Each child consumes its two already materialized endpoint fibres. The
finite maximum folds over the retained row values and pays all their
bounds without rerunning any child comparison.
-/
public def prepareMovement
    (intervalsRead : intervals = dyadicEdges spatialDepth .first .last)
    (entries : DependentProduct endpoints.val (QEntryAt payments word))
    (traceFits : depth saved.radius branch payments.values ≤ spatialDepth + additional)
    (error : Rational) (positive : 0 < error) : Movement payments intervals host endpoints word error :=
  let edges := dyadicEdges additional (intervals.get host).left (intervals.get host).right
  let rows : DependentVector (fun child : Fin edges.length =>
      ChildMovement payments intervals host endpoints word child error) :=
    DependentVector.ofFn fun child =>
      prepareChildMovement payments intervals intervalsRead host endpoints word entries traceFits child error positive
  let observe (child : Fin edges.length) (row : ChildMovement payments intervals host endpoints word child error) :=
    row.val
  let floor := rows.maximum observe
  ⟨rows, ⟨floor, fun stage later child =>
    (rows.get child).property stage ((rows.get_le_maximum observe child).trans later)⟩⟩

end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
