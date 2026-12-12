module

public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.ShiftedAcquisition.RootComparison
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.Acquisition.Parents.RootChain
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence

open Purelib.Roots.Coherent

open Purelib.Data.Rat (AccuracyRequest)
/-! # Linked actual shifted acquisitions at retained original endpoints

The two original parameter Steps, actual shifted acquisition, materialized
trace and original comparison cache are supplied unchanged. One actual
geometric chain and one cache-derived open RootChain are stored before the
global source request is allocated. This construction creates no source,
root, transport, center, subdivision, target allocation or acquisition.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParent.ShiftedAcquisition

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence (ownerRootName)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain)
open Purelib.Curves.Hyperelliptic.Topology

variable {parameter increment : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
    {parent : CenteredEdge (Fibre.frameCurve frame) basis} {patch : PreparedPatch parent} {count floor : Nat}
    {covered : (patch.neighborhood count).box.Contains (parent.edge.point 1)}
    {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
    {targets : CellEndpoints.Targets original stage}
    (source : PreparedParent patch count floor covered targets)
    (range : Variation.Point.Range (patch.neighborhood count)) (target : Paths.Frame (parameter + increment))
    (admitted : Norm.Basic.normSq increment ≤ range.shiftedBound)
    (strip : Norm.Basic.normSq increment ≤ range.stripBound) (width : AccuracyRequest)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Purelib.Data.Rat

attribute [local irreducible]
  Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Fraction.square
  CoherentRoot.StateCache.Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add
  Fraction.mul Fraction.add Fraction.sub

/-- Actual endpoint Steps, shifted acquisition, trace and comparisons with their once-built geometric and root chains.

The source preparation and its exact old allocation remain nominal inputs.
All root Owners are the original retained occurrences. The new two chains
consume that same actual acquisition and comparison cache, preserving
complete factory equations without locally preparing any shifted sources.
-/
structure Linked where
  /-- The same independently retained source-endpoint parameter Step. -/
  first : Variation.Point.Step source.firstSample increment
  /-- The same independently retained finish-endpoint parameter Step. -/
  last : Variation.Point.Step source.lastSample increment
  /-- The same original full shifted acquisition, including its actual centers and covering patches. -/
  shifted : ShiftedAcquisition (covered := covered) range target admitted first width
  /-- The actual already materialized trace and its original complete factory identity. -/
  actual :
    { path : OwnerPath (Fibre.frameCurve target).polynomial (startPoint parent).coordinate first.owner
        (finishPoint parent).coordinate shifted.acquired.traced.finishOwner //
      path = shifted.acquired.traced.trace.get }
  /-- The same retained original strip/reference/root comparison cache. -/
  comparison : RootComparison shifted strip actual.val actual.property
  /-- The once-retained geometric chain on the exact original covered centered list. -/
  geometry : CenteredPathChain shifted.parents.covered.parents
    (start := startPoint parent) (finish := finishPoint parent)
  /-- The whole cached geometric chain uses the identical actual acquired subdivision and covered centers. -/
  geometry_eq : geometry = shifted.parents.covered.chain
  /-- The once-retained cache-aware open root chain of those identical actual parents. -/
  roots : RootChain shifted.parents.covered.parents
    (ownerRootName first.owner.parameterNonzero first.owner)
    (ownerRootName shifted.acquired.traced.finishOwner.parameterNonzero shifted.acquired.traced.finishOwner)
  /-- The complete cached root chain consumes this SAME actual comparison cache and Parents centers. -/
  roots_eq : roots = shifted.parents.rootChain comparison.paths.rootViews

end

namespace Linked

variable {source range target admitted strip width}

/-- Retain the same supplied acquisition chain and derive/store its actual open root chain exactly once. -/
def ofRetained (first : Variation.Point.Step source.firstSample increment)
    (last : Variation.Point.Step source.lastSample increment)
    (shifted : ShiftedAcquisition (covered := covered) range target admitted first width)
    (actual : OwnerPath (Fibre.frameCurve target).polynomial (startPoint parent).coordinate first.owner
      (finishPoint parent).coordinate shifted.acquired.traced.finishOwner)
    (actual_eq : actual = shifted.acquired.traced.trace.get)
    (comparison : RootComparison shifted strip actual actual_eq) : Linked source range target admitted strip width :=
  let geometry := shifted.parents.covered.chain
  let roots := shifted.parents.rootChain comparison.paths.rootViews
  ⟨first, last, shifted, ⟨actual, actual_eq⟩, comparison, geometry, rfl, roots, rfl⟩

variable (linked : Linked source range target admitted strip width)

/-- The SAME actual covered acquisition has at least one original centered parent, even for zero displacement. -/
theorem parents_ne_nil : linked.shifted.parents.covered.parents ≠ [] := by
  intro empty
  have sizes := linked.shifted.parents.covered.parents_length.trans
    linked.shifted.parents.covered.mesh.edgeCount_eq
  have zero : 0 = 2 ^ linked.shifted.parents.covered.mesh.depth := by
    rewrite [empty] at sizes
    exact sizes
  have powers : ∀ depth : Nat, 0 < (2 : Nat) ^ depth := by
    intro depth
    induction depth with
    | zero => exact Nat.zero_lt_succ 0
    | succ depth previous =>
        rewrite [Nat.pow_succ]
        exact Nat.mul_pos previous (by decide +kernel : 0 < (2 : Nat))
  have positive := powers linked.shifted.parents.covered.mesh.depth
  rewrite [← zero] at positive
  exact Nat.lt_irrefl 0 positive

/-- Attach the original endpoint Step names to the cached root chain using its derived actual finishing comparison.

The independent last Step is not identified by a coordinate or label.
Its actual source/seed refinements pay the original root comparison; all
existing acquisition and comparison cache data remain unchanged.
-/
def endpointRoots : RootChain linked.shifted.parents.covered.parents
    linked.first.root.value.name linked.last.root.value.name := by
  have firstName : ownerRootName linked.first.owner.parameterNonzero linked.first.owner =
      linked.first.root.value.name := by
    rewrite [linked.first.root_eq]
    rfl
  let roots := PreparedBankRootChains.RootChain.castNames firstName rfl linked.roots
  exact PreparedBankRootChains.RootChain.changeFinish roots (linked.comparison.finishEquivalent linked.last)

end Linked

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParent.ShiftedAcquisition

end
