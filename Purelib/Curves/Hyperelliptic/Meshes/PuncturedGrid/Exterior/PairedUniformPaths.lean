module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularPathRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Integration.Path.PairedAreaBlocks
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.DyadicBilinearBoundaryRibbon
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularUniform
import Purelib.Integration.Path.Dyadic.DyadicPairedPrimitivePaths
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularSides
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ReciprocalCapPreparation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches

open Purelib.Integration.Periods

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Integration.Path.Dyadic

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularUniform

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

open Purelib

@[expose] public section

/-! Common-depth regular polynomial paths on the two retained differential
banks have the same original parameterized geometry. These are unsigned
polynomial paths; root-sign and approximation comparisons remain separate. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins.SideBank

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {source :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap}

/-- Both polynomial components are sampled on each retained parent, at the
same parameter vertices. No zip can silently discard unmatched increments. -/
def pairedUniformPaths (left right : InverseRootPolynomial.Polynomial) (depth : Nat) :
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve source)} → {covers :
      UniformReciprocalCover.ParentCovers parents} →
    SideBank regular covers → List (List
      Topology.Polygon.Stokes.PrimitivePoint)
  | [], _, .nil => []
  | parent :: _, _, .cons _ tail =>
      DyadicPairedPrimitivePaths.increments (fun parameter =>
        ⟨left.eval ((parent.edge.point parameter)⁻¹), right.eval ((parent.edge.point parameter)⁻¹)⟩) depth 0 1 ::
        tail.pairedUniformPaths left right depth

/-- The left projection of the complete paired uniform paths is the original left polynomial path bank. -/
theorem pairedUniformPaths_left (left right : InverseRootPolynomial.Polynomial) (depth : Nat)
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve source)} {covers :
      UniformReciprocalCover.ParentCovers parents}
    (bank : SideBank regular covers) :
    (bank.pairedUniformPaths left right depth).map (List.map Topology.Polygon.Stokes.PrimitivePoint.left) =
      SideBank.uniformPrimitivePaths left depth bank := by
  induction bank with
  | nil => rfl
  | cons head tail ih =>
      change List.map Topology.Polygon.Stokes.PrimitivePoint.left
        (DyadicPairedPrimitivePaths.increments _ depth 0 1) :: _ = _
      rw [DyadicPairedPrimitivePaths.increments_left, ih]
      rfl

/-- The right projection of the complete paired uniform paths is the original right polynomial path bank. -/
theorem pairedUniformPaths_right (left right : InverseRootPolynomial.Polynomial) (depth : Nat)
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve source)} {covers :
      UniformReciprocalCover.ParentCovers parents}
    (bank : SideBank regular covers) :
    (bank.pairedUniformPaths left right depth).map (List.map Topology.Polygon.Stokes.PrimitivePoint.right) =
      SideBank.uniformPrimitivePaths right depth bank := by
  induction bank with
  | nil => rfl
  | cons head tail ih =>
      change List.map Topology.Polygon.Stokes.PrimitivePoint.right
        (DyadicPairedPrimitivePaths.increments _ depth 0 1) :: _ = _
      rw [DyadicPairedPrimitivePaths.increments_right, ih]
      rfl

/-- Every parent contributes its actual dyadic boundary minus its endpoint
chord. The polygon joining parent totals is retained by `area_flatten`. -/
theorem pairedUniformPaths_areas (left right : InverseRootPolynomial.Polynomial) (depth : Nat)
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve source)} {covers :
      UniformReciprocalCover.ParentCovers parents}
    (bank : SideBank regular covers) :
    (bank.pairedUniformPaths left right depth).map Path.PairedIncrementArea.area =
      parents.map (fun parent =>
        let values := fun parameter => (⟨left.eval ((parent.edge.point parameter)⁻¹),
          right.eval ((parent.edge.point parameter)⁻¹)⟩ : Topology.Polygon.Stokes.PrimitivePoint)
        DyadicBilinearBoundaryRibbon.dyadicArea values depth 0 1 -
          Topology.Polygon.Stokes.edgeArea (values 0) (values 1)) := by
  induction bank with
  | nil => rfl
  | cons head tail ih =>
      change Path.PairedIncrementArea.area (DyadicPairedPrimitivePaths.increments _ depth 0 1) :: _ = _
      rw [DyadicPairedPrimitivePaths.increments_area, ih]
      rfl

/-- The complete paired uniform path area is the sum of original parent areas and the polygon of their retained totals.

Every parent contributes its dyadic boundary area minus its endpoint chord at the common explicit depth. -/
theorem pairedUniformPaths_area (left right : InverseRootPolynomial.Polynomial) (depth : Nat)
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve source)} {covers :
      UniformReciprocalCover.ParentCovers parents}
    (bank : SideBank regular covers) :
    Path.PairedIncrementArea.area (bank.pairedUniformPaths left right depth).flatten =
      Gaussian.Norm.Sum.Basic.gaussianSum (parents.map (fun parent =>
        let values := fun parameter => (⟨left.eval ((parent.edge.point parameter)⁻¹),
          right.eval ((parent.edge.point parameter)⁻¹)⟩ : Topology.Polygon.Stokes.PrimitivePoint)
        DyadicBilinearBoundaryRibbon.dyadicArea values depth 0 1 -
          Topology.Polygon.Stokes.edgeArea (values 0) (values 1))) +
      Path.PairedIncrementArea.area ((bank.pairedUniformPaths left right depth).map Path.PairedIncrementArea.total) :=
        by
  rw [Path.PairedAreaBlocks.area_flatten, bank.pairedUniformPaths_areas]

/-- Recasting preserves every original parent path. Covers can have different
internal depths; the explicit common depth fixes the sampled vertices. -/
theorem uniformPrimitivePaths_recast (target : Differentials.Basic.Differential genus) (value :
  InverseRootPolynomial.Polynomial) (depth : Nat)
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve source)} {covers :
      UniformReciprocalCover.ParentCovers parents}
    (first : SideBank regular covers) :
    ∀ {otherCovers : UniformReciprocalCover.ParentCovers (parents.map
      (Integration.PreparedEdgeRecasting.recastCenteredEdge target))}
      (last : SideBank regular otherCovers),
      SideBank.uniformPrimitivePaths value depth last =
        SideBank.uniformPrimitivePaths value depth first := by
  induction first with
  | nil => intro otherCovers last; cases last; rfl
  | cons head tail ih =>
      intro otherCovers last
      cases last with
      | cons otherHead otherTail =>
          exact congrArg (List.cons
            (Preparation.uniformPrimitivePath head value depth)) (ih
            otherTail)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins.SideBank

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid
namespace ExteriorProgram
namespace SurfaceOccurrence

open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (AllSurfacePreparation SurfaceOccurrence)
variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}

/-- The second differential's polynomial may be evaluated on the original
bank's exact parent paths, with no endpoint-chord replacement. -/
theorem paired_uniform_paths (prepared :
  AllSurfacePreparation
  regular domains differential)
    (occurrence :
      SurfaceOccurrence
      regular domains differential) (member : occurrence ∈ prepared.occurrences)
    (target : Differentials.Basic.Differential genus) (value :
      InverseRootPolynomial.Polynomial) (depth : Nat) :
    SideBank.uniformPrimitivePaths value depth
      (occurrence.pairedCap prepared member target).path.bank =
      SideBank.uniformPrimitivePaths value depth
        occurrence.cap.path.bank :=
  occurrence.cap.path.bank.uniformPrimitivePaths_recast target value depth
    (occurrence.pairedCap prepared member target).path.bank

/-- The paired path's second component is the actual recast cap path; the
first component is read from the original occurrence by `pairedUniformPaths_left`. -/
theorem paired_uniform_right (prepared :
  AllSurfacePreparation
  regular domains differential)
    (occurrence :
      SurfaceOccurrence
      regular domains differential) (member : occurrence ∈ prepared.occurrences)
    (target : Differentials.Basic.Differential genus) (left right :
      InverseRootPolynomial.Polynomial) (depth : Nat) :
    (occurrence.cap.path.bank.pairedUniformPaths left right depth).map
        (List.map Topology.Polygon.Stokes.PrimitivePoint.right) =
      SideBank.uniformPrimitivePaths right depth
        (occurrence.pairedCap prepared member target).path.bank :=
  (occurrence.cap.path.bank.pairedUniformPaths_right left right depth).trans
    (occurrence.paired_uniform_paths prepared member target right depth).symm

/-- Read the requested uniform replacement's actual cached path back on the
first occurrence's parent geometry. The full regular cap area stays explicit. -/
theorem paired_uniform_area_error (prepared :
  AllSurfacePreparation
  regular domains differential)
    (occurrence :
      SurfaceOccurrence
      regular domains differential) (member : occurrence ∈ prepared.occurrences)
    {target : Differentials.Basic.Differential genus} {stage fine common readingIndex minimum floor : Nat}
      {box : Rational.Box}
    {sample : Charts.Reciprocal.Cap.Primitives.Sample cap target stage box}
    {error totalTarget areaTarget : InverseRootPolynomial.Coordinate}
    {capRequest : Charts.Reciprocal.Disk.RegularPathRequest.RegularRequest
      (occurrence.pairedCap prepared member target).path totalTarget areaTarget floor}
    {original : Charts.Reciprocal.Disk.RegularPathRequest.RegularRequest.Evaluation capRequest sample fine
      readingIndex}
    {request : Path.UniformAreaRequest
      (occurrence.pairedCap prepared member target).path sample error minimum}
    (evaluated : Path.UniformAreaRequest.Evaluation request original
      common) :
    Gaussian.Norm.Basic.normSq
      (Path.IncrementArea.pathArea (SideBank.uniformPrimitivePaths
        sample.primitive.value common occurrence.cap.path.bank).flatten -
        original.cap.area) < error := by
  have paths := evaluated.paths_eq.trans (occurrence.paired_uniform_paths prepared member target sample.primitive.value
    common)
  have area := evaluated.summary.area_eq.trans (congrArg Path.IncrementArea.pathArea
    (evaluated.path_eq.trans (congrArg List.flatten paths)))
  exact (congrArg (fun value => Gaussian.Norm.Basic.normSq (value - original.cap.area)) area).symm.trans_lt
    evaluated.area_error

end SurfaceOccurrence
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
