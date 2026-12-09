module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Adjacent.OneSided
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Adjacent.TwoSided
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Inputs
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Equivalence
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Apartness of adjacent strip programs away from the common endpoint

The retained endpoint bank pays one original comparison for each possible
pattern of positive time gaps. The one-sided and two-sided distance laws
exclude equivalence of the corresponding original strip programs.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

open Purelib.Geometry

/-- Adjacent original strip programs away from their common endpoint cannot be operationally equivalent.

The complete proposition retains the original endpoint bank and its exact
construction identity, arbitrary supplied preparations at both unit edge
times, and both unit fibre parameters. The only time restriction excludes
the shared endpoint pair; no comparison, request or geometric payment is
supplied by the caller.
-/
@[expose] public def StripInputsAdjacentApart
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (index next : Fin G.polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation G.polygon index u uUnit)
    (atV : Preparation G.polygon next v vUnit) (_apart : u < 1 ∨ 0 < v)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1) (_lastUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1),
    NamedEquivalent (stripInput G atU firstFibre).toApproximation.toNamed
      (stripInput G atV lastFibre).toApproximation.toNamed → False

/-- Original adjacent strip inputs outside the common endpoint pair exclude named equivalence.

Each positive gap computes its original pair-specific residual request.
The saved scalar comparison bound and a positive one-sided margin pay
one actual seam comparison. At a zero gap the supplied preparation is
compared operationally with the same retained endpoint preparation;
independent samples and their original stages are never identified.
-/
public theorem stripInput_not_equivalent_of_adjacent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : StripInputsAdjacentApart G := by
  intro bank index next next_eq u v uUnit vUnit atU atV apart firstFibre lastFibre firstUnit lastUnit
  let path := G.retainedPath
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let join := collar.inner next
  have embedded : polygon.Embedded :=
    (Separation.ofDirections overlaps G.samplingPreparation
      G.localPreparation.balanced.2.2.val G.localPreparation.retained).embedded polygon
  have ratioPositive : 0 < scales.ratio.val.val := scales.ratio.val.property.1
  have lengthPositive : 0 < scales.length.val := scales.length.property.1
  have stepPositive : 0 < quarterRadius 1 path.sampling.depth :=
    quarterRadius_pos (by decide) _
  have paymentPositive (gap : Fraction.Rational) (positive : 0 < gap) :
      0 < gap * scales.ratio.val.val * scales.length.val * quarterRadius 1 path.sampling.depth :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive ratioPositive) lengthPositive) stepPositive
  by_cases atTarget : u = 1
  · subst u
    have outgoingPositive : 0 < v := apart.elim (fun below => (below.ne rfl).elim) (fun positive => positive)
    let chord := BoundaryCurve.chord polygon next
    let request := path.curveDirectionRequest chord (BoundaryCurve.chord_mem polygon next) v 0 outgoingPositive.ne'
    let incoming := Collar.innerPoint polygon collar index 1
    let outgoing := Collar.innerPoint polygon collar next v
    let payment := v * scales.ratio.val.val * scales.length.val * quarterRadius 1 path.sampling.depth
    let margin := EndpointBank.sideMargin payment
    have marginPaid := EndpointBank.sideMargin_paid (paymentPositive v outgoingPositive)
    let bound := EndpointBank.comparisonBound polygon bank.val index next (bank.val.target index) atV
      join incoming outgoing
    have bounds := EndpointBank.comparisonBound_bounds polygon bank.val index next (bank.val.target index) atV
      join incoming outgoing
    let seam := EndpointBank.compare_seam polygon bank.val collar.count collar.count_eq bank.property embedded
      index next next_eq path.sampling.stage request.stage margin bound marginPaid.1 bounds.1
    have separate := stripInput_not_equivalent_from_target_of_comparison G bank.val index next next_eq
      atV outgoingPositive request seam.2 (Nat.le_refl _) marginPaid.1 bounds.1
      (marginPaid.2.trans_le (Basic.le_refl _))
      bounds.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2.1 firstFibre lastFibre firstUnit lastUnit
    have endpoint := stripInput_same_time_equivalent G atU (bank.val.target index) firstFibre firstUnit
      (stripInput G atU firstFibre) (stripInput G (bank.val.target index) firstFibre) rfl rfl
    intro same
    exact separate (endpoint.symm.trans same)
  · have incomingPositive : u < 1 :=
      ⟨uUnit.2, fun reverse => atTarget (Basic.le_antisymm _ _ uUnit.2 reverse)⟩
    by_cases atSource : v = 0
    · subst v
      let chord := BoundaryCurve.chord polygon index
      let request := path.curveDirectionRequest chord (BoundaryCurve.chord_mem polygon index) 1 u incomingPositive.ne'
      let incoming := Collar.innerPoint polygon collar index u
      let outgoing := Collar.innerPoint polygon collar next 0
      let payment := (1 - u) * scales.ratio.val.val * scales.length.val * quarterRadius 1 path.sampling.depth
      let margin := EndpointBank.sideMargin payment
      have marginPaid := EndpointBank.sideMargin_paid
        (paymentPositive (1 - u) (Arithmetic.sub_pos_direct incomingPositive))
      let bound := EndpointBank.comparisonBound polygon bank.val index next atU (bank.val.source next)
        join incoming outgoing
      have bounds := EndpointBank.comparisonBound_bounds polygon bank.val index next atU (bank.val.source next)
        join incoming outgoing
      let seam := EndpointBank.compare_seam polygon bank.val collar.count collar.count_eq bank.property embedded
        index next next_eq request.stage path.sampling.stage margin bound marginPaid.1 bounds.1
      have separate := stripInput_not_equivalent_to_source_of_comparison G bank.val index next next_eq
        atU incomingPositive request seam.2 (Nat.le_refl _) marginPaid.1 bounds.1
        (marginPaid.2.trans_le (Basic.le_refl _))
        bounds.2.1 bounds.2.2.2.1 bounds.2.2.2.2.2.2 firstFibre lastFibre firstUnit lastUnit
      have endpoint := stripInput_same_time_equivalent G atV (bank.val.source next) lastFibre lastUnit
        (stripInput G atV lastFibre) (stripInput G (bank.val.source next) lastFibre) rfl rfl
      intro same
      exact separate (same.trans endpoint)
    · have outgoingPositive : 0 < v :=
        ⟨vUnit.1, fun reverse => atSource (Basic.le_antisymm _ _ reverse vUnit.1)⟩
      let incomingChord := BoundaryCurve.chord polygon index
      let outgoingChord := BoundaryCurve.chord polygon next
      let incomingRequest := path.curveDirectionRequest incomingChord (BoundaryCurve.chord_mem polygon index)
        1 u incomingPositive.ne'
      let outgoingRequest := path.curveDirectionRequest outgoingChord (BoundaryCurve.chord_mem polygon next)
        v 0 outgoingPositive.ne'
      let incoming := Collar.innerPoint polygon collar index u
      let outgoing := Collar.innerPoint polygon collar next v
      let incomingPayment := (1 - u) * scales.ratio.val.val * scales.length.val * quarterRadius 1 path.sampling.depth
      let outgoingPayment := v * scales.ratio.val.val * scales.length.val * quarterRadius 1 path.sampling.depth
      let payment := min incomingPayment outgoingPayment
      let margin := EndpointBank.sideMargin payment
      have positive : 0 < payment := Basic.lt_min
        (paymentPositive (1 - u) (Arithmetic.sub_pos_direct incomingPositive))
        (paymentPositive v outgoingPositive)
      have marginPaid := EndpointBank.sideMargin_paid positive
      have incomingPaid : 160 * margin ≤ incomingPayment :=
        marginPaid.2.trans_le (Basic.min_le_left _ _)
      have outgoingPaid : 160 * margin ≤ outgoingPayment :=
        marginPaid.2.trans_le (Basic.min_le_right _ _)
      let bound := EndpointBank.comparisonBound polygon bank.val index next atU atV join incoming outgoing
      have bounds := EndpointBank.comparisonBound_bounds polygon bank.val index next atU atV join incoming outgoing
      let seam := EndpointBank.compare_seam polygon bank.val collar.count collar.count_eq bank.property embedded
        index next next_eq incomingRequest.stage outgoingRequest.stage margin bound marginPaid.1 bounds.1
      exact stripInput_not_equivalent_of_adjacent_comparison G bank.val index next next_eq atU atV incomingPositive
        outgoingPositive incomingRequest outgoingRequest seam.2 (Nat.le_refl _) (Nat.le_refl _) marginPaid.1 bounds.1
        incomingPaid outgoingPaid bounds.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2.1
        firstFibre lastFibre firstUnit lastUnit

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
