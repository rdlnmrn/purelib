module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Observation
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.HostImages
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Compare the original fine subdivision host primitive to its same-sheet parameter -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Normalization
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafRefinements LeafPrimitives)
open Exteriors.Sewing.Vertices.Meshes (Incidence)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.BoundaryCurve
namespace RefinedEntry

open ParameterPath.SpatialRefinement (FineWords)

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

variable {fineSewing : fineExteriors.Sewing} {fineVertices : VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}

variable {retained : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling} {current modelStart : Nat}
  {models : CellMeshes.Refinement.Coordinates.LeafModels retained sources current modelStart}
  {tolerance : Fraction.Rational} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

set_option cleanup.letToHave false in
/-- Retain the reciprocal observation type of this exact fine host and its ordinary query clock. -/
public abbrev HostReciprocalAtClock
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (assembly : Incidence meshes) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (ordinaryQuery : entry.HostQuery spatial words retained assembly time unit)
    (parameter : GeometricApproximation) (parameterStart : Nat) (target : Fraction.Rational) : Type :=
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  @LeafPrimitives.HostReciprocalObservation (cells.depth + common) ⟨sheets, neighborhoods.sheetsPositive⟩
    DegreeShape curve neighborhoods higher domains.val.bank faces frames edges cells fine retained
    savedPolynomial constants ceiling sources current modelStart coefficients rows models tolerance
    fineExteriors fineSewing fineVertices fineIdentified meshes paid primitives assembly cell _ host
    time unit ordinaryQuery parameter parameterStart target

set_option cleanup.letToHave false in
/-- Choose reciprocal observations of the same original fine signed host and a matched parameter stream.

The matched parameter refers to the exact original fine signed samples.
The ordinary query is the same assembled host at that clock; its
primitive and earlier numerical payment come from the same saved leaf
and incoming sheet. The returned estimate covers all later parameter stages.
-/
public def prepareFineHostReciprocal
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (assembly : Incidence meshes) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (ordinaryQuery : entry.HostQuery spatial words retained assembly time unit)
    (fineCoordinates : entry.FineCoordinates spatial words)
    (fineSamples : entry.FineSamples spatial words fineCoordinates time unit)
    (ordered : sources.depth ≤ cells.depth + common)
    (parameter : GeometricApproximation)
    (matched : NamedEquivalent parameter.toApproximation.toNamed
      (entry.fineValue fine spatial words fineCoordinates time unit fineSamples).name)
    (parameterStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let selected := words.get (row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    @LeafPrimitives.HostReciprocalObservation (cells.depth + common) ⟨sheets, neighborhoods.sheetsPositive⟩
      DegreeShape curve neighborhoods higher domains.val.bank faces frames edges cells fine retained
      savedPolynomial constants ceiling sources current modelStart coefficients rows models tolerance
      fineExteriors fineSewing fineVertices fineIdentified meshes paid primitives assembly cell _ host
      time unit ordinaryQuery parameter parameterStart target := by
  intros selected globalPosition cell host
  let equivalent := (entry.ordinary_host_images spatial words retained assembly time unit ordinaryQuery
    fineCoordinates fineSamples).2
  exact @LeafPrimitives.prepareHostReciprocalObservation (cells.depth + common) ⟨sheets, neighborhoods.sheetsPositive⟩
    DegreeShape curve neighborhoods higher domains.val.bank faces frames edges cells fine retained
    savedPolynomial constants ceiling sources current modelStart coefficients rows models tolerance
    fineExteriors fineSewing fineVertices fineIdentified meshes paid primitives assembly cell _ host
    time unit ordinaryQuery ordered parameter (matched.trans equivalent.symm) parameterStart target positive

set_option cleanup.letToHave false in
/-- The same-sheet query of an original subdivision interval reads the fixed reciprocal radius of its saved host.

The selected leaf and its denominator floor are independent of the
complementary clock and of both observation start stages.
-/
public theorem prepareFineHostReciprocal_radius
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (assembly : Incidence meshes) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (ordinaryQuery : entry.HostQuery spatial words retained assembly time unit)
    (fineCoordinates : entry.FineCoordinates spatial words)
    (fineSamples : entry.FineSamples spatial words fineCoordinates time unit)
    (ordered : sources.depth ≤ cells.depth + common)
    (parameter : GeometricApproximation)
    (matched : NamedEquivalent parameter.toApproximation.toNamed
      (entry.fineValue fine spatial words fineCoordinates time unit fineSamples).name)
    (parameterStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let selected := words.get (row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let position := retained.hostPosition cell host
    let saved := (((models.get cell).get position.1).get position.2.1).2.val
    let payment := paid.get cell position
    (entry.prepareFineHostReciprocal spatial words paid primitives assembly time unit ordinaryQuery
      fineCoordinates fineSamples ordered parameter matched parameterStart target positive).2.2.val =
      max (1 + 4 / saved.region.bound) (payment.lower / 4)⁻¹ := by
  intros selected globalPosition cell host position saved payment
  unfold prepareFineHostReciprocal
  let equivalent := (entry.ordinary_host_images spatial words retained assembly time unit ordinaryQuery
    fineCoordinates fineSamples).2
  exact @LeafPrimitives.prepareHostReciprocalObservation_radius (cells.depth + common)
    ⟨sheets, neighborhoods.sheetsPositive⟩
    DegreeShape curve neighborhoods higher domains.val.bank faces frames edges cells fine retained
    savedPolynomial constants ceiling sources current modelStart coefficients rows models tolerance
    fineExteriors fineSewing fineVertices fineIdentified meshes paid primitives assembly cell _ host
    time unit ordinaryQuery ordered parameter (matched.trans equivalent.symm) parameterStart target positive

end RefinedEntry
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
