module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ContinuedComparison.Entry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
public import Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetPropagation
import Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetReadings
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.TransportedFaceInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.EdgeSides
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedEdgeFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedFaceLookup
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits

open Purelib.Polynomial.Geometry.ClearPath

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetPropagation

open Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetPropagation.InverseRootPolynomial

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding

open Purelib.Roots.Continuation.ClearBoxPaths

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace

open Purelib.Roots.Continuation.ClearBoxRootTransport

open Purelib.Roots.Continuation.RootOwnerFrames

@[expose] public section

/-!
# Original period-request signs in shared face models

The retained fragment entry supplies the operational root agreement. The
comparison reads the original request's polynomial index, including indices
zero and one. The analytic split propagates this initial sign to every cell.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PrimitiveComparison

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Roots.Continuation.RootOwnerFrames (OwnerFrame)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open _root_.Purelib.Geometry.Rectangle renaming AxisPartition -> Partition
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Curves.Hyperelliptic.Normalization.RegularFaceInverseModels
open Purelib.Curves.Hyperelliptic.Normalization.TransportedFaceInverseModels (TransportedCell)
open Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetPropagation.InverseRootPolynomial (RootAligned)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces (RegularPrimitiveFragment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries.RegularPrimitiveFragment (SheetEntry)
open Purelib.Approximation.InverseRootPolynomial
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {frames : Roots.SquareRoot.Grid.RootFrames base.bank.grid} {source :
    Differential genus}
  {axes : PrimitiveAxes base.bank.grid}
    {parent : CenteredEdge curve source}
  {cuts : List Data.Rat.Fraction.Rational}
  {partition : Geometry.Rectangle.AxisPartition 0 1 cuts}
    {interval : Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval}
  {fragment : RegularPrimitiveFragment axes
    parent partition interval}
  {domains : Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomainBank frames
    base.faces.regulars}
  {count : Nat} {target : InverseRootPolynomial.Coordinate} {request :
    LocalRequest parent count target}
  {inner : Purelib.Geometry.Rational.Box}

/-- A local cell's sign agrees with the original parent's operational query, even when the original parent extends
beyond this face. -/
theorem original_aligned (assigned : RegularPrimitiveFragment.SheetEntry fragment domains request)
    (cell : TransportedFaceInverseModels.TransportedCell (RegularPrimitiveFragment.domainCache fragment
      domains).models.bounds
      ((RegularPrimitiveFragment.domainCache fragment domains).models.frame.owners assigned.entry.sheet) inner)
    (inside : inner.Contains fragment.located.first) (index : Nat) :
    InverseRootPolynomial.RootAligned ((Model.overlapRefine cell.model) index) fragment.located.first
      (parent.edge.rootName interval.lower assigned.fractionInside) := by
  let original := assigned.original
  intro otherCount patch patchInside sample roots otherIndex
  exact ContinuedComparison.entry_aligned assigned.entry cell source inside index
    patch patchInside sample (original.symm.trans roots) otherIndex

/-- No extra Newton-step floor is imposed on the already retained request. -/
theorem nearest (assigned : RegularPrimitiveFragment.SheetEntry fragment domains request)
    (cell : TransportedFaceInverseModels.TransportedCell (RegularPrimitiveFragment.domainCache fragment
      domains).models.bounds
      ((RegularPrimitiveFragment.domainCache fragment domains).models.frame.owners assigned.entry.sheet) inner)
    (inside : inner.Contains fragment.located.first) (leftIndex rightIndex : Nat) :
    Data.Gaussian.Norm.Basic.normSq ((cell.model.refine (leftIndex + 2)).value.eval fragment.located.first -
      (request.neighborhood.base.refine rightIndex).value.eval fragment.located.first) ≤
    Data.Gaussian.Norm.Basic.normSq ((cell.model.refine (leftIndex + 2)).value.eval fragment.located.first +
      (request.neighborhood.base.refine rightIndex).value.eval fragment.located.first) := by
  have patchInside : request.neighborhood.box.Contains fragment.located.first := by
    rw [fragment.located.first_eq]
    exact (PrimitiveSplits.endpoints_inside partition fragment.located.member request).1
  let original := assigned.original
  exact PreparedPolynomialSheetReadings.nearest_at_index
    (original_aligned assigned cell inside
    leftIndex) inside
    request.neighborhood patchInside assigned.sample original rightIndex

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PrimitiveComparison
