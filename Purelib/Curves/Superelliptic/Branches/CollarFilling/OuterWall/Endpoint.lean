module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.ImageComparison
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Images
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Endpoint.Common

/-! # The terminal images of a saved annular outer side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open PuncturedFaces
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

set_option cleanup.letToHave false in
/-- Compare both actual annular endpoint images to the same retained common-bank vertex.

The cap clock one reverses to signed fine clock zero. Both images retain
the original query and its supplied fine samples, using the selected
child's initial vertex in the existing finer common vertex map.
-/
public def outer_finish_images : OuterFinishImages := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
    blockTotal blockTotal_eq block G blockSize_eq cap index fan unit zeroUnit query retains
    polygon collar outer entry spatial words
  let signedUnit := EdgeBank.Entry.orientedTime_inside true unit
  let actual := image G cap query
  refine @RefinedEntry.compare_hostStart_samples sheets DegreeShape curve neighborhoods higher original
    domains faces frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
    continuations lifted base cycle start G.seed.budget square overlaps G.retainedPath polygon
    common fine fineExteriors outer.1 entry spatial words fineSewing fineVertices fineIdentified signedUnit
    actual.1.name actual.2.name ?_
  exact @fan_outer_images sheets DegreeShape curve neighborhoods higher original
    domains faces frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
    continuations lifted base common fine fineExteriors fineSewing fineVertices cycle start requested
    square overlaps fineIdentified blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap
    index fan 1 unit zeroUnit query retains

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
