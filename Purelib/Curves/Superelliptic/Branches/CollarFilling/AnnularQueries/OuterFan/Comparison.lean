module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanComparison.Inputs
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.FineImages
import Purelib.Curves.Superelliptic.Branches.OuterWall.HostQuery.Comparison

import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.Host
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularReadings
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.HostImages
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Data.Fin.Product.Code
import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples

/-! # Compare the original cap and ordinary queries of one directed outer fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin.Product
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Exteriors.Sewing.Vertices.Meshes (Incidence)

set_option cleanup.letToHave false in
/-- Compare the original cap and ordinary query names through their same retained fine samples. -/
public def compareOuterFanQueries : OuterFanComparison :=
  fun {sheets} {DegreeShape} {curve} {neighborhoods} {higher} {original} {domains} {faces} {frames} {edges}
    {cells} {refined} {exteriors} {neighbors} {hole} {sewing} {vertices} {identified} {boundary} {continuations}
    {lifted} {base} {common} {fine} {fineExteriors} {fineSewing} {fineVertices} {cycle} {start} {requested}
    {square} {overlaps} {fineIdentified} {blockCount} {blockSizes} {blockTotal} {blockTotal_eq} {block}
    G {blockSize_eq} cap {_meshes} index fan time unit zero capQuery retains retained assembly
    capImages ordinaryImages ordinary fineSamples
    capImageRead =>
    let polygon := G.polygon
    let collar := G.collar
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    let spatial := outer.spatial
    let words := outer.words
    let reverseUnit := EdgeBank.Entry.orientedTime_inside true unit
    entry.compare_through_host spatial words retained assembly (1 - time) reverseUnit
      capImages ordinaryImages ordinary fineSamples.1 fineSamples.2
      (@compareOuterFanFineImages sheets DegreeShape curve neighborhoods higher original domains faces frames
        edges cells refined exteriors neighbors hole sewing vertices identified boundary continuations lifted base
        common fine fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
        blockCount
        blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zero capImages
        capQuery capImageRead retains fineSamples.1 fineSamples.2)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
