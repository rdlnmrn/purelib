module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Geometry.Rational.Affine

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! The original ordinary primitive on the retained fine subdivision host. -/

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
open PuncturedFaces.CellMeshes.Refinement.Coordinates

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

variable {coordinates : fine.Coordinates}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current ordinarySeed : Nat}

variable {models : LeafModels coordinates sources current ordinarySeed}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- Read the retained native fine host's original ordinary mixed primitive.

The same spatial index used for the original host clocks reads its stored
owner. The owner selects the paid primitive of the corresponding leaf
and lifted sheet.
-/
@[expose] public def hostPrimitive
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage) :
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let position := coordinates.hostPosition cell host
    rows.BoundaryPrimitive (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (((models.get cell).get position.1).get position.2.1).2.val stage :=
  let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  LeafPrimitives.atHost
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) primitives cell host

/-- The exact native zero and one clocks lie in the selected ordinary primitive's domain.

The clocks use the same host and retain its original direction. The
original uniform source-depth payment covers both endpoints.
-/
public theorem host_primitive_ends_inside
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (models : LeafModels coordinates sources current ordinarySeed)
    (ordered : sources.depth ≤ cells.depth + common) :
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let position := coordinates.hostPosition cell host
    let domain := (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val
    domain.Contains (entry.hostPoint fine spatial words 0) ∧
      domain.Contains (entry.hostPoint fine spatial words 1) := by
  intro selected globalPosition cell host position domain
  let read := (fine.mesh cell).vertices.coordinate
  have firstRead : entry.hostPoint fine spatial words 0 = read host.edge.start :=
    Affine.line_zero (read host.edge.start) (read host.edge.finish - read host.edge.start)
  have lastRead : entry.hostPoint fine spatial words 1 = read host.edge.finish :=
    Affine.line_one (read host.edge.start) (read host.edge.finish)
  have inside := LeafModels.host_ends_inside
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := coordinates)
    models ordered cell host
  exact ⟨(congrArg domain.Contains firstRead).mpr inside.1, (congrArg domain.Contains lastRead).mpr inside.2⟩

set_option cleanup.letToHave false in
/-- The selected ordinary primitive contains the original host at any native unit clock.

The saved host endpoints supply box membership along their original
affine interpolation. The same native host, position and selected local
primitive remain fixed throughout the interval.
-/
public theorem host_primitive_point_inside
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (models : LeafModels coordinates sources current ordinarySeed)
    (ordered : sources.depth ≤ cells.depth + common)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let position := coordinates.hostPosition cell host
    let domain := (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val
    domain.Contains (entry.hostPoint fine spatial words time) := by
  intro selected globalPosition cell host position domain
  let read := (fine.mesh cell).vertices.coordinate
  have inside := entry.host_primitive_ends_inside spatial words models ordered
  have firstRead : entry.hostPoint fine spatial words 0 = read host.edge.start :=
    Affine.line_zero (read host.edge.start) (read host.edge.finish - read host.edge.start)
  have lastRead : entry.hostPoint fine spatial words 1 = read host.edge.finish :=
    Affine.line_one (read host.edge.start) (read host.edge.finish)
  have first : domain.Contains (read host.edge.start) := (congrArg domain.Contains firstRead).mp inside.1
  have last : domain.Contains (read host.edge.finish) := (congrArg domain.Contains lastRead).mp inside.2
  change domain.Contains (Affine.line (read host.edge.start) (read host.edge.finish - read host.edge.start) time)
  exact Box.contains_line first last unit

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
