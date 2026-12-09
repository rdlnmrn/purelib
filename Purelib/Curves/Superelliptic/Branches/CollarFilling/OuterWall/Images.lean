module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.ImageComparison
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Refinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Rows
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Data.Fin.Product.Code
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates

/-! # Actual annular fan images along their original reversed fine-host side -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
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
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

set_option cleanup.letToHave false in
/-- Compare the two actual saved annular image channels at the exact reverse fine clock. -/
def fan_outer_images : FanOuterImages := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
    blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zeroUnit query retains
    polygon collar subdivision entry spatial words fineCoordinates fineRetained
  exact (@BoundaryCurve.Preparation.StripCoordinate.refined_outer_images_at
    sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base cycle start requested
    square overlaps G) (common := common)
    (fine := fine) (fineExteriors := fineExteriors) entry spatial words retains time unit
    (Fin.cast G.collar.count_eq index) query.1.val.val query.1.val.property.1
    query.2.1 query.2.2
    (@fan_outer_row sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells
      refined exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
      fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
      blockTotal blockTotal_eq block G blockSize_eq cap index fan)
    (@fan_outer_parameters sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells
      refined exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
      fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
      blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zeroUnit query)
    fineCoordinates fineRetained

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
