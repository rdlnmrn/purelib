module
import Purelib.Data.List.Append
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ExteriorTotal
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Roots.SquareRoot.Grid.Walk.ChainComparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.PolarizedExterior
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Topology.Surface.Boundary

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.PolarizedExterior

public section

/-! The remaining terminal correction is a polarized product of a bounded
ordered prefix factor and the actual original exterior total. -/
section

open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic
open Purelib.Roots
open Purelib

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ExteriorTotal (resplitExteriorFactor
  resplitPhysicalExteriorCorrection)

variable {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base next : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered} {current :
    Meshes.LiftedPuncturedGrid next}
  (included : Geometry.Grid.Extension.CoordinateInclusion base.bank.grid next.bank.grid)
  {domains : Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomainBank current.frames next.faces.regulars}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalExteriorProduct

/-- The original physical exterior correction polarizes to the paired area of its retained prefix factor and literal
exterior total. -/
theorem product_readback (newSheet : Fin 2)
    (first second : Topology.Polygon.Stokes.OrientedEdge current.vertices.count → Gaussian.Basic.Canonical) :
    BilinearPolarization.extract (fun coefficient =>
      Inclusion.ExteriorTotal.resplitPhysicalExteriorCorrection (paired := paired)
      included current.edges current.vertices newSheet
        (BilinearPolarization.mix first second coefficient))
        =
    Topology.Polygon.Stokes.edgeArea (⟨resplitExteriorFactor (paired := paired) included current.edges current.vertices
      newSheet first,
      Inclusion.ExteriorTotal.resplitExteriorFactor (paired := paired) included
        current.edges current.vertices newSheet second⟩ : Topology.Polygon.Stokes.PrimitivePoint)
      (⟨current.edges.chainValue current.vertices first (included.resplit base.bank.exterior
        (BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet,
        current.edges.chainValue current.vertices second (included.resplit base.bank.exterior
          (BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet⟩ :
          Topology.Polygon.Stokes.PrimitivePoint) := open Purelib.Integration in by
  have equal (coefficient : Gaussian.Basic.Canonical) :=
    PolarizedExteriorRequest.factor_mix (paired :=
    paired) included newSheet first second coefficient
  have scalar (coefficient : Gaussian.Basic.Canonical) :
      Inclusion.ExteriorTotal.resplitPhysicalExteriorCorrection (paired := paired)
        included current.edges current.vertices newSheet
        (BilinearPolarization.mix first second coefficient) =
      Path.BoundaryRibbon.area
        (Gaussian.Basic.conj (Inclusion.ExteriorTotal.resplitExteriorFactor
          (paired := paired) included current.edges current.vertices newSheet first) +
          coefficient * Inclusion.ExteriorTotal.resplitExteriorFactor (paired :=
            paired) included current.edges current.vertices newSheet second)
        (Gaussian.Basic.conj (current.edges.chainValue current.vertices first
          (included.resplit base.bank.exterior
            (BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet) +
          coefficient * current.edges.chainValue current.vertices second
            (included.resplit base.bank.exterior
              (BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet)
              := by
    rw [Inclusion.ExteriorTotal.resplitPhysicalExteriorCorrection, equal coefficient,
      SquareRoot.Grid.RootEdgeBank.chainValue,
      BilinearPolarization.word_mix]
    rfl
  have readback := BilinearPolarization.extract_congr scalar
  exact readback.trans (BilinearPolarization.extract_area _ _
    _ _)

/-- The original exterior product is bounded by four times the larger retained factor bound times the common exterior
tolerance. -/
theorem product_bound {i j : Fin genus}
    (first : Face.MagnitudeBank.FaceMagnitudeBank domains
      (Periods.PeriodMatrix.standardDifferential i))
    (second : Face.MagnitudeBank.FaceMagnitudeBank domains
      (Periods.PeriodMatrix.standardDifferential j))
    (newSheet : Fin 2) {stage : Nat}
    {leftBank : Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential i) stage domains}
    {rightBank : Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential j) stage domains}
    (left : TrianglePrimitiveReadings.TriangleReadings leftBank current.mesh) (right
      : TrianglePrimitiveReadings.TriangleReadings rightBank current.mesh)
    (firstLater : first.index ≤ stage) (secondLater : second.index ≤ stage)
    {tolerance : Fraction.Rational}
    (leftSmall : Gaussian.Norm.Basic.normSq (current.edges.chainValue current.vertices
      (CanonicalEdgeValues.edgeValuation current.mesh left.values)
      (included.resplit base.bank.exterior
        (BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet) ≤
        tolerance)
    (rightSmall : Gaussian.Norm.Basic.normSq (current.edges.chainValue current.vertices
      (CanonicalEdgeValues.edgeValuation current.mesh right.values)
      (included.resplit base.bank.exterior
        (BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet) ≤
        tolerance) :
    Gaussian.Norm.Basic.normSq
      (BilinearPolarization.extract (fun coefficient =>
      Inclusion.ExteriorTotal.resplitPhysicalExteriorCorrection (paired := paired)
      included current.edges current.vertices newSheet
      (BilinearPolarization.mix
        (CanonicalEdgeValues.edgeValuation current.mesh left.values)
        (CanonicalEdgeValues.edgeValuation current.mesh right.values) coefficient)))
        ≤
      4 * max (PolarizedExteriorRequest.factorBound
        (paired := paired) included first)
        (PolarizedExteriorRequest.factorBound (paired :=
          paired) included second) * tolerance := by
  rw [PhysicalExteriorProduct.product_readback]
  have canonicalBound {point : Gaussian.Basic.Canonical} {limit : Fraction.Rational}
      (h : Gaussian.Norm.Basic.normSq point ≤ limit) :
      Gaussian.Basic.Canonical.normSq point ≤ limit := by
    change Fraction.Order.Basic.LessEqual _ _ at h ⊢
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
    exact h
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  exact PrimitiveAreaBounds.PrimitivePoint.area_bound
    ⟨canonicalBound
      ((PolarizedExteriorRequest.factor_bounded included
      first newSheet left firstLater).trans (Fraction.Order.Basic.le_max_left
      (PolarizedExteriorRequest.factorBound (paired :=
      paired) included first)
      (PolarizedExteriorRequest.factorBound (paired :=
      paired) included second))),
      canonicalBound
        ((PolarizedExteriorRequest.factor_bounded
        included second newSheet right secondLater).trans (Fraction.Order.Basic.le_max_right
        (PolarizedExteriorRequest.factorBound (paired :=
        paired) included first)
        (PolarizedExteriorRequest.factorBound (paired :=
        paired) included second)))⟩
    ⟨canonicalBound leftSmall, canonicalBound rightSmall⟩

/-- Flattening the original ordered pairs gives exactly twice their retained list length. -/
private theorem pair_length {Alpha : Type} (pairs : List (Alpha × Alpha)) :
    (pairs.flatMap (fun pair => [pair.1, pair.2])).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      change ((rest.flatMap (fun pair => [pair.1, pair.2])).length + 1) + 1 = 2 * (rest.length + 1)
      rw [ih]
      omega

/-- Odd polynomial degree forces the odd ending of the actual ordered
branch split, so its terminal factor is exactly zero. -/
theorem factor_zero_of_odd (degree : curve.polynomial.natDegree = 2 * genus + 1)
    (newSheet : Fin 2) (value : Topology.Polygon.Stokes.OrientedEdge current.vertices.count → Gaussian.Basic.Canonical)
      :
    Inclusion.ExteriorTotal.resplitExteriorFactor (paired := paired) included
      current.edges current.vertices newSheet value = 0 := by
  have labels := ((OrderedBranchPairs.Ordered.labels_length ordered).trans
    branches.count_eq).trans degree
  have count := congrArg List.length paired.split.labels_eq
  rw [Append.length_append, PhysicalExteriorProduct.pair_length,
    paired.split.count_eq] at count
  unfold Inclusion.ExteriorTotal.resplitExteriorFactor
  cases ending : paired.split.ending with
  | odd reference => rfl
  | even reference last =>
      rw [ending] at count
      change ordered.prepared.labels.length = 2 * genus + 2 at count
      omega

/-- Odd polynomial degree makes the original polarized physical exterior product exactly zero. -/
theorem product_zero_of_odd (degree : curve.polynomial.natDegree = 2 * genus + 1)
    (newSheet : Fin 2) (first second : Topology.Polygon.Stokes.OrientedEdge current.vertices.count →
      Gaussian.Basic.Canonical) :
    BilinearPolarization.extract (fun coefficient =>
      Inclusion.ExteriorTotal.resplitPhysicalExteriorCorrection (paired := paired)
      included current.edges current.vertices newSheet
        (BilinearPolarization.mix first second coefficient))
        = 0 := by
  rw [PhysicalExteriorProduct.product_readback,
    PhysicalExteriorProduct.factor_zero_of_odd included degree,
    PhysicalExteriorProduct.factor_zero_of_odd included degree]
  change Topology.Polygon.Stokes.edgeArea Topology.Polygon.Stokes.PrimitivePoint.zero _ = 0
  unfold Topology.Polygon.Stokes.edgeArea Topology.Polygon.Stokes.PrimitivePoint.zero
  ring1

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalExteriorProduct

end
