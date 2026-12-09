module

public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Chain
public import Purelib.Curves.Legendre.Periods.Jets.Variation.Point.Range.Shifted
public import Purelib.Polynomial.Geometry.ClearPath.Region
public import Purelib.Riemann.Paths.PreparedPathPrimitiveCover.Acquisition.Parents
import Purelib.Data.Rat.AccuracyRequest
import Purelib.Riemann.Paths.PreparedClearPathModels
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Data.Rat (AccuracyRequest)
/-! # Whole shifted physical parents from the original total acquisition chain

The same original affine parent is re-cleared under the changed polynomial
on its identical physical box. The original total width-paid acquisition
constructs its whole continued subdivision and finish owner. Canonical
centers and complete coverage consume that exact paid result once. The
count allocations and six-channel sources consume that actual connected path.
No second mesh walker, independent shifted sheet or returning owner is
introduced, and parameter derivative/integral comparisons remain separate.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParent

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Riemann.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Riemann.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Riemann.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath
open Purelib.Riemann.Paths.PreparedClearPathModels (ownerAtStart)
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence (ownerRootName)

attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] Purelib.Riemann.RootContinuation.CertifiedSquareRoot.rawRoot

variable {parameter increment : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
    {parent : CenteredEdge (Fibre.frameCurve frame) basis} {patch : PreparedPatch parent} {count : Nat}
    {covered : (patch.neighborhood count).box.Contains (parent.edge.point 1)}
    (range : Variation.Point.Range (patch.neighborhood count)) (target : Paths.Frame (parameter + increment))
    (admitted : Norm.Basic.normSq increment ≤ range.shiftedBound)
    {firstSample : ContinuedNeighborhood.Point (patch.neighborhood count) (startPoint parent).coordinate}
    {firstTarget_eq :
      (Paths.polynomial (parameter + increment)).eval (startPoint parent).coordinate =
        (Paths.polynomial (parameter + increment)).eval (startPoint parent).coordinate}
    (firstStep : Variation.Point.Step firstSample increment
      ((Paths.polynomial (parameter + increment)).eval (startPoint parent).coordinate) firstTarget_eq)
    (width : AccuracyRequest)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.RootContinuation
open Purelib.Data.Rat

attribute [local irreducible]
  Paths.polynomial
  Purelib.Riemann.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Fraction.square
  CoherentRoot.StateCache.Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add
  Fraction.mul Fraction.add Fraction.sub

set_option genInjectivity false in
/-- Factory equalities for the retained shifted clearance, segment, total acquisition and covered parents. -/
structure ShiftedAcquisitionLaws
    (clearance : RegionClearance (Fibre.frameCurve target).polynomial (patch.neighborhood count).box)
    (segment : ClearSegment (Fibre.frameCurve target).polynomial (patch.neighborhood count).box
      (startPoint parent).coordinate (finishPoint parent).coordinate)
    (within : segment.WithinAmbient)
    (acquired : Acquisition.Segment (segment := segment) (within := within) (owner := firstStep.owner) width)
    (parents : Acquisition.Segment.Parents (curve := Fibre.frameCurve target)
      basis parent.edge.sheet count acquired) : Prop where
  /-- The complete stored clearance is the retained Range's exact changed-parameter factory result. -/
  clearance_eq : clearance = range.shiftedClearance increment admitted
  /-- The whole stored shifted segment is the region-backed reclearance of the exact old local segment. -/
  segment_eq : segment = parent.edge.localSegment.reclear clearance
    (start_inside patch count) (finish_inside patch count covered)
  /-- The entire acquisition is the original total factory on this exact segment, owner and actual width request. -/
  acquired_eq : acquired = Acquisition.Segment.build
    (segment := segment) (within := within) (owner := firstStep.owner) width
  /-- The whole parent cover is the original factory on the same stored paid subdivision and terminal cache. -/
  parents_eq : parents = Acquisition.Segment.Parents.build (curve := Fibre.frameCurve target)
    basis parent.edge.sheet count acquired

set_option genInjectivity false in
/-- Stored actual shifted clearance, same physical segment, total acquisition and its complete covered parents.

Each original factory executes once. Its whole defining equation remains
attached to the resulting cache, including the real paid subdivision,
terminal owner, width requests, chosen mesh and canonical centers.
-/
structure ShiftedAcquisition where
  /-- The same shifted-polynomial region certificate on the original physical box. -/
  clearance : RegionClearance (Fibre.frameCurve target).polynomial (patch.neighborhood count).box
  /-- The literal original affine parent endpoints and orientation under the actual shifted polynomial. -/
  segment : ClearSegment (Fibre.frameCurve target).polynomial (patch.neighborhood count).box
    (startPoint parent).coordinate (finishPoint parent).coordinate
  /-- The retained all-point ambient containment of that same shifted segment. -/
  within : segment.WithinAmbient
  /-- The complete original total acquisition, including its exact continued source/finish owners and paid mesh. -/
  acquired : Acquisition.Segment (segment := segment) (within := within) (owner := firstStep.owner) width
  /-- The canonical centers and complete covered-parent family built on that same actual acquisition. -/
  parents : Acquisition.Segment.Parents (curve := Fibre.frameCurve target)
    basis parent.edge.sheet count acquired
  /-- Factory equalities certifying the stored clearance, segment, acquisition and covered parents. -/
  laws : ShiftedAcquisitionLaws (covered := covered) range target admitted firstStep width
    clearance segment within acquired parents

end

namespace ShiftedAcquisition

variable {range target admitted firstStep width}

/-- Acquire and cover the entire identical physical parent using the original total width-paid procedure.

The retained target Step owner is the acquisition's literal source owner.
The original procedure supplies its internal endpoint-index transport,
actual sufficient depth and all continued finish-owner handoffs. Coverage
consumes the same result, without a second acquisition or mesh search.
-/
def build (range : Variation.Point.Range (patch.neighborhood count)) (target : Paths.Frame (parameter + increment))
    (admitted : Norm.Basic.normSq increment ≤ range.shiftedBound)
    (firstStep : Variation.Point.Step firstSample increment
      ((Paths.polynomial (parameter + increment)).eval (startPoint parent).coordinate) firstTarget_eq)
    (width : AccuracyRequest) :
    ShiftedAcquisition (covered := covered) range target admitted firstStep width := by
  let clearance : RegionClearance (Fibre.frameCurve target).polynomial (patch.neighborhood count).box :=
    range.shiftedClearance increment admitted
  let segment := parent.edge.localSegment.reclear clearance
    (start_inside patch count) (finish_inside patch count covered)
  have within := parent.edge.localSegment.reclear_withinAmbient clearance
    (start_inside patch count) (finish_inside patch count covered)
  let acquired := Acquisition.Segment.build (segment := segment) (within := within) (owner := firstStep.owner) width
  let parents := Acquisition.Segment.Parents.build (curve := Fibre.frameCurve target)
    basis parent.edge.sheet count acquired
  exact ⟨clearance, segment, within, acquired, parents, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The complete stored clearance is the retained Range's exact changed-parameter factory result. -/
theorem clearance_eq (retained : ShiftedAcquisition (covered := covered) range target admitted firstStep width) :
    retained.clearance = range.shiftedClearance increment admitted :=
  retained.laws.clearance_eq

/-- The whole stored shifted segment is the region-backed reclearance of the exact old local segment. -/
theorem segment_eq (retained : ShiftedAcquisition (covered := covered) range target admitted firstStep width) :
    retained.segment = parent.edge.localSegment.reclear retained.clearance
      (start_inside patch count) (finish_inside patch count covered) :=
  retained.laws.segment_eq

/-- The entire acquisition is the original total factory on this exact segment, owner and actual width request. -/
theorem acquired_eq (retained : ShiftedAcquisition (covered := covered) range target admitted firstStep width) :
    retained.acquired = Acquisition.Segment.build
      (segment := retained.segment) (within := retained.within) (owner := firstStep.owner) width :=
  retained.laws.acquired_eq

/-- The whole parent cover is the original factory on the same stored paid subdivision and terminal cache. -/
theorem parents_eq (retained : ShiftedAcquisition (covered := covered) range target admitted firstStep width) :
    retained.parents = Acquisition.Segment.Parents.build (curve := Fibre.frameCurve target)
      basis parent.edge.sheet count retained.acquired :=
  retained.laws.parents_eq

variable (retained : ShiftedAcquisition (covered := covered) range target admitted firstStep width)

/-- Every original affine parent point remains the identical physical point after the parameter changes. -/
theorem point_eq (fraction : Paths.Coordinate) : retained.segment.pointAt fraction = parent.edge.point fraction := by
  rewrite [retained.segment_eq]
  exact parent.edge.localSegment.reclear_pointAt retained.clearance
    (start_inside patch count) (finish_inside patch count covered) fraction

/-- The original internal pointAt-zero owner transport preserves the exact retained target Step's initial root name. -/
theorem initial_name_eq : ownerRootName (ownerAtStart retained.segment firstStep.owner).parameterNonzero
    (ownerAtStart retained.segment firstStep.owner) = firstStep.root.value.name := by
  have original := Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence.ownerRootName_castOwnerParameter
    (congrArg (Fibre.frameCurve target).polynomial.eval retained.segment.pointAt_zero.symm) firstStep.owner
  change ownerRootName (ownerAtStart retained.segment firstStep.owner).parameterNonzero
    (ownerAtStart retained.segment firstStep.owner) = ownerRootName firstStep.owner.parameterNonzero firstStep.owner
    at original
  exact original.trans (congrArg (fun certificate => certificate.value.name) firstStep.root_eq.symm)

/-- The actual acquisition trace finish agrees with the SAME retained covered subdivision's terminal root name. -/
theorem finish_name_eq : ownerRootName retained.acquired.traced.finishOwner.parameterNonzero
    retained.acquired.traced.finishOwner =
      ownerRootName retained.parents.covered.subdivision.terminalOwner.parameterNonzero
        retained.parents.covered.subdivision.terminalOwner :=
  retained.parents.finishName_eq

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.RootContinuation
open Purelib.Data.Rat

attribute [local irreducible]
  Paths.polynomial
  Purelib.Riemann.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Fraction.square
  CoherentRoot.StateCache.Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add
  Fraction.mul Fraction.add Fraction.sub

set_option genInjectivity false in
/-- Factory equalities for the retained shifted chain, targets, prepared parents and ordered source path. -/
structure PreparedLaws (floor stage : Nat)
    (chain : CenteredPathChain retained.parents.covered.parents
      (start := startPoint parent) (finish := finishPoint parent))
    (targets : CellEndpoints.Targets chain.path stage)
    (sources : PreparedParents retained.parents.coveredParents floor targets)
    (path : Path (parameter + increment) chain.path) : Prop where
  /-- The whole retained chain is the existing original connected-cover construction on the same stored parents. -/
  chain_eq : chain = retained.parents.covered.chain
  /-- The complete target cache is the original finite-count allocation factory on the identical new chain. -/
  targets_eq : targets = CellEndpoints.Targets.build chain.path stage
  /-- The whole stored source product is the existing once-materialized cover factory on the same target cache. -/
  sources_eq : sources = prepareCovered retained.parents.coveredParents floor targets
  /-- The stored ordered source path joins the SAME actual parent preparations and retained tail caches. -/
  path_eq : path = PreparedParents.sources retained.parents.coveredParents sources chain

set_option genInjectivity false in
/-- Actual connected-chain, count allocations and six-channel source caches on the complete shifted parent cover.

All allocations use this NEW actual covered chain's own finite cell count.
The original prepared source product is materialized once, then its literal
cells are joined along the same stored chain. No root/bank admission or
independent same-point agreement is assumed by this local source producer.
-/
structure Prepared (floor stage : Nat) where
  /-- The same connected shifted parent spine with its exact original lifted endpoints and sheet. -/
  chain : CenteredPathChain retained.parents.covered.parents
    (start := startPoint parent) (finish := finishPoint parent)
  /-- The retained count allocations computed from this exact actual shifted lifted chain. -/
  targets : CellEndpoints.Targets chain.path stage
  /-- Every retained original endpoint/query/model source cache at its actual new parent occurrence. -/
  sources : PreparedParents retained.parents.coveredParents floor targets
  /-- The literal ordered six-channel spatial source path without rejoining or resampling its entries. -/
  path : Path (parameter + increment) chain.path
  /-- Factory equalities certifying the stored chain, targets, prepared parents and source path. -/
  laws : PreparedLaws retained floor stage chain targets sources path

end

namespace Prepared

variable {retained} {floor stage : Nat}

/-- The whole retained chain is the existing original connected-cover construction on the same stored parents. -/
theorem chain_eq (prepared : Prepared retained floor stage) :
    prepared.chain = retained.parents.covered.chain :=
  prepared.laws.chain_eq

/-- The complete target cache is the original finite-count allocation factory on the identical new chain. -/
theorem targets_eq (prepared : Prepared retained floor stage) :
    prepared.targets = CellEndpoints.Targets.build prepared.chain.path stage :=
  prepared.laws.targets_eq

/-- The whole stored source product is the existing once-materialized cover factory on the same target cache. -/
theorem sources_eq (prepared : Prepared retained floor stage) :
    prepared.sources = prepareCovered retained.parents.coveredParents floor prepared.targets :=
  prepared.laws.sources_eq

/-- The stored ordered source path joins the SAME actual parent preparations and retained tail caches. -/
theorem path_eq (prepared : Prepared retained floor stage) :
    prepared.path = PreparedParents.sources retained.parents.coveredParents prepared.sources prepared.chain :=
  prepared.laws.path_eq

/-- Materialize all genuine count-paid shifted source cells on the identical actual covered subdivision once. -/
def build (retained : ShiftedAcquisition (covered := covered) range target admitted firstStep width)
    (floor stage : Nat) : Prepared retained floor stage := by
  let chain := retained.parents.covered.chain
  let targets := CellEndpoints.Targets.build chain.path stage
  let prepared := prepareCovered (frame := target) retained.parents.coveredParents floor targets
  let path := PreparedParents.sources retained.parents.coveredParents prepared chain
  exact ⟨chain, targets, prepared, path, ⟨rfl, rfl, rfl, rfl⟩⟩

end Prepared

end ShiftedAcquisition

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParent

end
