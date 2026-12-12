module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Subinterval
public import Purelib.Polynomial.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed primitive increments along the retained mixed seam word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.RefinedEntry

open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current ordinarySeed : Nat}

variable {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current ordinarySeed}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- An increment of a difference adds the oppositely traversed second increment. -/
private theorem opposite_increment (capFirst capLast hostFirst hostLast : Canonical) :
    (capLast - hostLast) - (capFirst - hostFirst) = (capLast - capFirst) + (hostFirst - hostLast) := by
  ring1

set_option cleanup.letToHave false in
/-- Compose the measured signed increments of one cap and its original retained fine host.

The accuracy selection and word are the results of `EndpointWord.prepareIncrementSubdivision`.
Every adjacent pair reuses the same cap stream and sample stage at its shared
word position. Each ordinary reading uses the same saved leaf primitive at
its complementary clock. The bounds pay the selected word's full signed
width and count-adjusted observation allowance.
-/
public theorem host_paid_signed_increment_lt_of_word
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
    {capPolynomial : CoefficientPolynomial} {capBox : Geometry.Rational.Box}
    (capPrimitive : DensePrimitive capPolynomial capBox)
    {first last : Subdivision.Endpoint} {wordStart : Nat}
    {quartic target : Fraction.Rational}
    (payment : Selection (quartic * ((last.parameter - first.parameter) ^ 2) ^ 2) wordStart (target / 2))
    (word : Subdivision.EndpointWord payment.stage first last)
    (capInput : Fin word.val.length → GeometricApproximation) (sampleStage : Fin word.val.length → Nat)
    (quadratic : Fraction.Rational) :
    let capValue (position : Fin word.val.length) :=
      capPrimitive.value.eval ((capInput position).sample (sampleStage position))
    let ordinary := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
      (entry.hostPrimitive spatial words primitives)
    let hostValue (time : Fraction.Rational) := ordinary.primitive.value.eval
      (entry.hostPoint fine spatial words (1 - time))
    (∀ index : Fin (Subdivision.dyadicEdges payment.stage first last).length,
      let before := word.leftIndex index
      let after := word.rightIndex index
      let l := (word.get before).parameter
      let r := (word.get after).parameter
      let square := (r - l) ^ 2
      normSq ((capValue after - capValue before) + (hostValue l - hostValue r)) ≤
        quadratic * square + quartic * square ^ 2 +
          Subdivision.EndpointWord.incrementObservationAllowance payment.stage target) →
    normSq ((capValue word.last - capValue word.first) +
      (hostValue first.parameter - hostValue last.parameter)) <
      quadratic * (last.parameter - first.parameter) ^ 2 + target := by
  intro capValue ordinary hostValue paidEdges
  let value (position : Fin word.val.length) := capValue position - hostValue (word.get position).parameter
  have localBound (index : Fin (Subdivision.dyadicEdges payment.stage first last).length) :
      let edge := (Subdivision.dyadicEdges payment.stage first last).get index
      let square := (edge.right.parameter - edge.left.parameter) ^ 2
      normSq (value (word.rightIndex index) - value (word.leftIndex index)) ≤
        quadratic * square + quartic * square ^ 2 +
          Subdivision.EndpointWord.incrementObservationAllowance payment.stage target := by
    intro edge square
    have leftRead := congrArg Subdivision.Endpoint.parameter (word.get_leftIndex index)
    have rightRead := congrArg Subdivision.Endpoint.parameter (word.get_rightIndex index)
    have width : ((word.get (word.rightIndex index)).parameter - (word.get (word.leftIndex index)).parameter) ^ 2 =
        square := congrArg (· ^ 2) (congrArg₂ (· - ·) rightRead leftRead)
    have increment := opposite_increment (capValue (word.leftIndex index)) (capValue (word.rightIndex index))
      (hostValue (word.get (word.leftIndex index)).parameter) (hostValue (word.get (word.rightIndex index)).parameter)
    exact (congrArg normSq increment).le.trans ((paidEdges index).trans_eq (congrArg
      (fun span => quadratic * span + quartic * span ^ 2 +
        Subdivision.EndpointWord.incrementObservationAllowance payment.stage target) width))
  have total := word.increment_lt_of_paid_edges payment value quadratic localBound
  have firstRead := congrArg (fun endpoint : Subdivision.Endpoint => hostValue endpoint.parameter) word.get_first
  have lastRead := congrArg (fun endpoint : Subdivision.Endpoint => hostValue endpoint.parameter) word.get_last
  have increment := opposite_increment (capValue word.first) (capValue word.last)
    (hostValue (word.get word.first).parameter) (hostValue (word.get word.last).parameter)
  have same := increment.trans
    (congrArg (fun host => (capValue word.last - capValue word.first) + host) (congrArg₂ (· - ·) firstRead lastRead))
  exact (congrArg normSq same).symm.trans_lt total

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
