module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Curves.Hyperelliptic.Branches.NewtonRequestedCutComparison
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBoundaryDepthRefinement

import Purelib.Curves.Hyperelliptic.Meshes.Newton.OriginalExteriorLapRequest
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedCutPairing
public import Purelib.Curves.Hyperelliptic.Normalization.NewtonOriginalDeterminantDecay
import Purelib.Curves.Hyperelliptic.Normalization.NewtonCanonicalDeterminantRequest
import Purelib.Curves.Hyperelliptic.Branches.NewtonRequestedCutBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedBoundaryLoops
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedExteriorDepth
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedBoundary
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Normalization.NewtonResplitDeterminantBound
import Purelib.Curves.Hyperelliptic.Meshes.Newton.TerminalExteriorBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

public section

/-! Acquire the actual numerical and annular readings that certify arbitrary
requested decay of the original corrected period-model determinant. -/
namespace Purelib.Curves.Hyperelliptic.Normalization.NewtonOriginalDeterminantRequest

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (Prepared)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedBoundary (BoundaryPreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison.NewtonPreparation (FamilyAreaRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedCutPairing (CutPairingRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearRequests (BilinearRequest)
open Purelib.Curves.Hyperelliptic.Normalization.NewtonCanonicalDeterminantRequest (CanonicalDeterminantRequest)
open Purelib.Curves.Hyperelliptic.Normalization.NewtonResplitDeterminantBound (ResplitExteriorPreparation)
open Purelib.Curves.Hyperelliptic.Normalization.NewtonOriginalDeterminantDecay (OriginalDeterminantComparison
  OriginalDeterminantDecay)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    BasedBranchBank lifted}
    {sheet : Fin 2}
  {ordered :
    Ordered bank
    sheet} {paired : Paired ordered}
  {preparation : NewtonPreparation base.bank.toBranchCellBank}
  {error radius : Rational} {first second : Fin genus} {minimum : Nat}

open Purelib.Data.Rat in
/-- The original Newton boundary request with determinant error divided by 1634. -/
@[expose] def OriginalRequestedBoundary (preparation : NewtonPreparation base.bank.toBranchCellBank)
    (first second : Fin genus) (error radius : Rational) (minimum : Nat) :=
  BoundaryPreparation preparation first second (error / 1634) radius minimum

open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The exact identity between the retained refined boundary and the original exterior-depth refinement. -/
@[expose] def OriginalRefinementEq (boundary : OriginalRequestedBoundary preparation first second error radius minimum)
    (exterior : ResplitExteriorPreparation paired boundary)
    (refined : OriginalRequestedBoundary preparation first second error radius minimum) : Prop :=
  refined = NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth boundary exterior.source.depth

section
open Purelib.Curves.Hyperelliptic
/-- The original canonical determinant comparison at the retained refined boundary. -/
@[expose] def OriginalRequestedComparison (prepared : Prepared paired)
    (refined : OriginalRequestedBoundary preparation first second error radius minimum) :=
  CanonicalDeterminantRequest prepared refined (error / 1634) minimum

/-- The actual numerical cache indexed by the retained refined domains and threshold. -/
@[expose] def OriginalRequestedNumerics (refined : OriginalRequestedBoundary preparation first second error radius
  minimum)
    (threshold : Nat) := Numerics refined.domains threshold

/-- The original cut readings indexed by their actual retained numerical cache. -/
@[expose] def OriginalRequestedReadings (refined : OriginalRequestedBoundary preparation first second error radius
  minimum)
    {threshold : Nat} (cache : OriginalRequestedNumerics refined threshold) :=
  CutPairingRequest.Readings refined.paid.cut cache

end

open Purelib.Curves.Hyperelliptic.Branches in
/-- The original annular comparisons indexed by the retained cut readings. -/
@[expose] def OriginalRequestedAnnuli (refined : OriginalRequestedBoundary preparation first second error radius
  minimum)
    {threshold : Nat} {cache : OriginalRequestedNumerics refined threshold}
    (readings : OriginalRequestedReadings refined cache) :=
  NewtonRequestedCutComparison.CutAnnularReadings refined.comparison readings

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- The original period determinant is below the requested error at every stage past the retained threshold. -/
@[expose] def OriginalDeterminantSmall (prepared : Prepared paired) (first
  second : Fin genus)
    (error : Rational) (threshold : Nat) : Prop :=
  ∀ stage, threshold ≤ stage → normSq
    (BilinearRequest.determinant prepared first second stage) < error

/-- The numerical cache, cut readings, and annular comparisons at a refined boundary threshold. -/
structure OriginalDeterminantReadings
    (refined : OriginalRequestedBoundary preparation first second error radius minimum)
    (threshold : Nat) where
  /-- The actual original numerical cache at the retained threshold. -/
  cache : OriginalRequestedNumerics refined threshold
  /-- The cut readings built from that exact retained numerical cache. -/
  readings : OriginalRequestedReadings refined cache
  /-- The actual annular comparisons for those original readings. -/
  annuli : OriginalRequestedAnnuli refined readings

/-- Refinement identity, threshold floor, and determinant-accuracy laws for an original determinant request. -/
structure OriginalDeterminantLaws (prepared : Prepared paired)
    (boundary : OriginalRequestedBoundary preparation first second error radius minimum)
    (exterior : ResplitExteriorPreparation paired boundary)
    (refined : OriginalRequestedBoundary preparation first second error radius minimum)
    (threshold : Nat) : Prop where
  /-- The refined cache is exactly the original exterior-depth refinement. -/
  refined_eq : OriginalRefinementEq boundary exterior refined
  /-- The threshold respects the original requested minimum. -/
  minimum_le : minimum ≤ threshold
  /-- Every later original period stage satisfies the requested determinant error. -/
  accurate : OriginalDeterminantSmall prepared first second error threshold

/-- A complete original determinant request with retained geometric and numerical preparations.

The original boundary and exterior, exact refined identity, canonical comparison, cache, cut readings and annuli jointly
certify the later-stage determinant bound. -/
structure OriginalDeterminantRequest (prepared : Prepared paired)
    (preparation : NewtonPreparation base.bank.toBranchCellBank) (first second : Fin genus)
    (error radius : Rational) (minimum : Nat) where
  /-- The original boundary prepared at the divided determinant error. -/
  boundary : OriginalRequestedBoundary preparation first second error radius minimum
  /-- The retained original resplit-exterior preparation for that boundary. -/
  exterior : ResplitExteriorPreparation paired boundary
  /-- The cached boundary at the original exterior's required depth. -/
  refined : OriginalRequestedBoundary preparation first second error radius minimum
  /-- The retained canonical determinant request for the exact refined boundary. -/
  comparison : OriginalRequestedComparison prepared refined
  /-- The selected common determinant comparison threshold. -/
  threshold : Nat
  /-- The retained numerical cache, cut readings, and annular comparisons at this threshold. -/
  numerics : OriginalDeterminantReadings refined threshold
  /-- The refinement identity, threshold floor, and determinant accuracy laws. -/
  laws : OriginalDeterminantLaws prepared boundary exterior refined threshold

constructive_injectivity OriginalDeterminantRequest

namespace OriginalDeterminantRequest

/-- The refined cache is exactly the original exterior-depth refinement. -/
theorem refined_eq {prepared : Prepared paired}
    (request : OriginalDeterminantRequest prepared preparation first second error radius minimum) :
    OriginalRefinementEq request.boundary request.exterior request.refined :=
  request.laws.refined_eq

/-- The threshold respects the original requested minimum. -/
theorem minimum_le {prepared : Prepared paired}
    (request : OriginalDeterminantRequest prepared preparation first second error radius minimum) :
    minimum ≤ request.threshold :=
  request.laws.minimum_le

/-- The actual original numerical cache at the retained threshold. -/
abbrev cache {prepared : Prepared paired}
    (request : OriginalDeterminantRequest prepared preparation first second error radius minimum) :
    OriginalRequestedNumerics request.refined request.threshold :=
  request.numerics.cache

/-- The cut readings built from that exact retained numerical cache. -/
abbrev readings {prepared : Prepared paired}
    (request : OriginalDeterminantRequest prepared preparation first second error radius minimum) :
    OriginalRequestedReadings request.refined request.cache :=
  request.numerics.readings

/-- The actual annular comparisons for those original readings. -/
abbrev annuli {prepared : Prepared paired}
    (request : OriginalDeterminantRequest prepared preparation first second error radius minimum) :
    OriginalRequestedAnnuli request.refined request.readings :=
  request.numerics.annuli

/-- Every later original period stage satisfies the requested determinant error. -/
theorem accurate {prepared : Prepared paired}
    (request : OriginalDeterminantRequest prepared preparation first second error radius minimum) :
    OriginalDeterminantSmall prepared first second error request.threshold :=
  request.laws.accurate

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Curves.Hyperelliptic.Normalization in
open Purelib.Curves.Hyperelliptic.Periods in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Retain an original exterior preparation and construct its exact determinant request cache.

The exterior depth fixes the refined boundary; the selected threshold builds the actual standard-differential cache, cut
readings and annular comparisons, preserving the factor-1634 payment. -/
@[expose] def ofExterior (prepared : Prepared paired)
    (boundary : OriginalRequestedBoundary preparation first second error radius minimum)
    (exterior : ResplitExteriorPreparation paired boundary) :
    OriginalDeterminantRequest prepared preparation first second error radius minimum := by
  let refined := NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth boundary exterior.source.depth
  let request := NewtonOriginalDeterminantDecay.ResplitExteriorPreparation.originalDeterminantRequest exterior prepared
    minimum
  let cache := Vector.DependentVector.ofFn (fun differential =>
    FacePrimitiveBank.build (PeriodMatrix.standardDifferential differential)
      request.2.val refined.domains)
  let readings := CutPairingRequest.Readings.build refined.paid.cut cache
  let annuli := NewtonRequestedCutComparison.CutAnnularReadings.build refined.comparison readings
  refine ⟨boundary, exterior, refined, request.1, request.2.val, ⟨cache, readings, annuli⟩,
    ⟨rfl, request.2.property.1, ?_⟩⟩
  intro stage later
  have accurate := request.2.property.2 request.2.val cache readings annuli le_rfl stage later
  have divisorPositive : (0 : Rational) < 1634 := Fraction.Cast.Order.natCast_pos_direct (n := 1634) (by
    decide)
  exact accurate.trans_eq ((Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt
    divisorPositive)))

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Curves.Hyperelliptic.Normalization in
open Purelib.Curves.Hyperelliptic.Periods in
open Purelib.Curves.Hyperelliptic.RootContinuation in

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
/-- Prepare the original determinant request from positive error and radius targets.

The original Newton preparation and differential pair determine the divided boundary budget and exterior components,
then retain their exact refinement and numerical caches. -/
@[expose] def build (prepared : Prepared paired) (preparation :
  NewtonPreparation base.bank.toBranchCellBank)
    (first second : Fin genus) (error radius : Rational)
    (positive : 0 < error) (radiusPositive : 0 < radius) (minimum : Nat) :
    OriginalDeterminantRequest prepared preparation first second error radius minimum :=
  let divisorPositive : (0 : Rational) < 1634 := Fraction.Cast.Order.natCast_pos_direct (n := 1634) (by decide)
  let boundary := BoundaryPreparation.build preparation first second (error / 1634) radius
    (Fraction.Order.Field.div_pos_direct positive divisorPositive) radiusPositive minimum
  let exterior := ResplitExteriorPreparation.build paired boundary
    (Meshes.Newton.OriginalExteriorLapRequest.build_exterior_components preparation first second (error / 1634) radius
      (Fraction.Order.Field.div_pos_direct positive divisorPositive) radiusPositive minimum)
  ofExterior prepared boundary exterior

end OriginalDeterminantRequest
end Purelib.Curves.Hyperelliptic.Normalization.NewtonOriginalDeterminantRequest
