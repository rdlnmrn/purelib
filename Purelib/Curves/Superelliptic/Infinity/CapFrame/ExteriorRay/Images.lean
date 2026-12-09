module

import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Retag.Reader
public import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Retag
import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Selection
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components
import Purelib.Curves.Superelliptic.Infinity.Orbit.ExteriorRay.Named.Preparation
public import Purelib.Curves.Superelliptic.Infinity.Orbit.ExteriorRay.Named
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Both original affine images on the actual exterior cap ray -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {collars : Collars (domains := domains) realized collarStart collarRequest}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Apply the original named image program to the known fine ray inputs. -/
private def namedImagesReader
    {extra : Nat} {seed : Fin sheets} {query : Canonical}
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (payments : SourcePayments grid initial requested)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last) :
    RefinedRayReader ⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ extra query seed
      (NamedExteriorAtSeed payments seed query) :=
  fun fine realized assembly sides boundary sources occurrences regulars words actions prefixes native
      incoming position ray =>
    prepareNamedExteriorAtSeed (sheets := sheets) (curve := curve) (products := products) (charts := charts)
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      (initial := initial) (requested := requested) (saved := grid) (extra := extra)
      (fineExteriors := realized.sewn.1) (fineSewing := realized.sewn.2)
      (fineVertices := realized.vertices) (fineIdentified := realized.identified) (fineMeshes := realized.meshes)
      (fineAssembly := assembly) (fineNeighbors := sides.neighbors) (fineSides := sides.sides)
      (fineBoundary := boundary) (fineSources := sources) (fineRegulars := regulars)
      (fineWords := words) (fineActions := actions) (fineNative := native) (finePrefixes := prefixes)
      fine payments occurrences incoming seed position ray intervals intervalsRead

/-- Prepare both named affine images of an exterior query on its actual capped seed chart.

The physical cap retains the original signed ray, incoming sheet and
return position. Their exact ordinary-owner transport carries that one ray
to the existing affine program, keeping its named parameter and chart.
-/
public def prepareCappedExteriorImages
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (same :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (payments : SourcePayments grid initial requested)
    (perimeter : attached.Perimeter) (positions : perimeter.decomposition.Positions)
    (seed : Fin sheets) (query : Canonical) (outside : ¬ domains.val.bank.ambient.StrictContains query)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) :
    NamedExteriorAtSeed payments seed query :=
  RefinedRaySource.read (cappedExteriorRaySource grid same perimeter positions seed query outside)
    (namedImagesReader grid payments intervals intervalsRead)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
