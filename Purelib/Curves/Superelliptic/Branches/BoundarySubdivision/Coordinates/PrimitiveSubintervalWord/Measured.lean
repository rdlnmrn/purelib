module

import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Word
public import Purelib.Polynomial.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment
public import Purelib.Algebra.FiniteSum.Fin.Rational
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Quantities
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Telescope actual measured coefficients on an original mixed host word -/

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

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Fraction.Order.Arithmetic

set_option cleanup.letToHave false in
/-- The original signed local increment bounds along a retained host and cap word. -/
@[expose] public def HostMeasuredEdges
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
    {capPolynomial : CoefficientPolynomial} {capBox : Geometry.Rational.Box}
    (capPrimitive : DensePrimitive capPolynomial capBox)
    {depth : Nat} {first last : Subdivision.Endpoint}
    (word : Subdivision.EndpointWord depth first last)
    (capInput : Fin word.val.length → GeometricApproximation) (sampleStage : Nat)
    (quadratic : Fin word.val.length → Fraction.Rational) (quartic allowance : Fraction.Rational) : Prop :=
  let capValue (position : Fin word.val.length) :=
    capPrimitive.value.eval ((capInput position).sample sampleStage)
  let ordinary := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
    (entry.hostPrimitive spatial words primitives)
  let hostValue (time : Fraction.Rational) := ordinary.primitive.value.eval
    (entry.hostPoint fine spatial words (1 - time))
  ∀ index : Fin (Subdivision.dyadicEdges depth first last).length,
    let before := word.leftIndex index
    let after := word.rightIndex index
    let l := (word.get before).parameter
    let r := (word.get after).parameter
    let square := (r - l) ^ 2
    normSq ((capValue after - capValue before) + (hostValue l - hostValue r)) ≤
      quadratic before * square + quartic * square ^ 2 + allowance

set_option cleanup.letToHave false in
/-- At a common sample stage, the maximum of the original local quadratic terms pays the complete host word.

Each original adjacent bound uses its actual before-position coefficient.
The same saved quartic and absolute allowance pay the original word, and
both evaluations retain the model used by the original fine host.
-/
public theorem host_measured_increment_lt_of_word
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
    (capInput : Fin word.val.length → GeometricApproximation) (sampleStage : Nat)
    (quadratic : Fin word.val.length → Fraction.Rational) :
    let capValue (position : Fin word.val.length) :=
      capPrimitive.value.eval ((capInput position).sample sampleStage)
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
        quadratic before * square + quartic * square ^ 2 +
          Subdivision.EndpointWord.incrementObservationAllowance payment.stage target) →
    normSq ((capValue word.last - capValue word.first) +
      (hostValue first.parameter - hostValue last.parameter)) <
      maximum quadratic * (last.parameter - first.parameter) ^ 2 + target := by
  intro capValue ordinary hostValue measured
  apply entry.host_paid_signed_increment_lt_of_word spatial words primitives capPrimitive payment word capInput
    (fun _ => sampleStage) (maximum quadratic)
  intro index
  let before := word.leftIndex index
  let after := word.rightIndex index
  let square := ((word.get after).parameter - (word.get before).parameter) ^ 2
  have width := sq_nonneg_direct ((word.get after).parameter - (word.get before).parameter)
  have magnitude := mul_le_mul_of_nonneg_right_direct (le_maximum quadratic before) width
  exact (measured index).trans (add_le_add_right_direct
    (add_le_add_right_direct magnitude (quartic * square ^ 2))
    (Subdivision.EndpointWord.incrementObservationAllowance payment.stage target))

set_option cleanup.letToHave false in
/-- Telescope the actual measured edge payments in the same retained word at its original sample stage. -/
public theorem host_reverse_measured_increment_lt_of_word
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
    (capInput : Fin word.val.length → GeometricApproximation) (sampleStage : Nat)
    (quadratic : Fin word.val.length → Fraction.Rational)
    (edges : entry.HostMeasuredEdges spatial words primitives capPrimitive word capInput sampleStage
      quadratic quartic (Subdivision.EndpointWord.incrementObservationAllowance payment.stage target)) :
    normSq ((capPrimitive.value.eval ((capInput word.last).sample sampleStage) -
      capPrimitive.value.eval ((capInput word.first).sample sampleStage)) +
      entry.hostReverseIncrement spatial words primitives first.parameter last.parameter) <
      maximum quadratic * (last.parameter - first.parameter) ^ 2 + target :=
  entry.host_measured_increment_lt_of_word spatial words primitives capPrimitive payment word capInput
    sampleStage quadratic edges

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
