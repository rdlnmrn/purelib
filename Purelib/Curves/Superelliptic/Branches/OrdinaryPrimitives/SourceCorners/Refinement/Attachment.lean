module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Refinement
public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Ordinary source stages in the original capped and closed corner banks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

/-- An original retained source still reads the same two ordered corners after one cap attachment. -/
private theorem included_increment {vertices target faces count : Nat}
    {source : Triangulation vertices faces} {map : Fin vertices → Fin target}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source map selected remaining count triangles)
    (ordinary : Fin faces → PrimitiveValues 3)
    (caps : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3)
    (edge : SourceEdge faces) :
    (family.embedSource (.inl edge)).increment (family.cornerValues ordinary caps) = edge.increment ordinary :=
  congrArg (fun values : PrimitiveValues 3 => (values edge.last - values edge.first : Canonical))
    (family.cornerValues_ordinary ordinary caps edge.source)

set_option cleanup.letToHave false in
/-- Each coherent ordinary stage reads its original source in the same complete closed corner table.

The first attachment gives the original source its finite-cap address.
The second is the original disk closure. Both retain the source's ordered
corners, and each bank supplies the corner values of its own saved stage.
-/
public theorem closedOrdinaryNative_refinement_sample
    (paid : (stage : Nat) → LeafRefinements models (quarterRadius 1 stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count)
    {cappedVertices capCount diskCount : Nat} {map : Fin vertices.count → Fin cappedVertices}
    {selected remaining : List (List (OrientedEdge vertices.count))}
    {triangles : Fin capCount → List (OrientedTriangle cappedVertices)}
    (finite : FamilyPreparation assembly.triangulation map selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge cappedVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (caps : Nat → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (disks : Nat → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3) :
    let position := Coordinates.sourcePosition refined coordinates assembly source
    let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
    ∀ (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound) (stage : Nat),
      let ordinary := (primitives stage).cornerValues assembly
      let finiteValues := finite.cornerValues ordinary (caps stage)
      let values := closed.2.val.cornerValues finiteValues (disks stage)
      ((prepareSourceRefinement paid primitives assembly ordered source bounds).model stage).integralSample =
        (closed.2.val.embedSource (.inl (finite.embedSource (.inl source)))).increment values := by
  intros position retained bounds stage ordinary finiteValues values
  exact (prepareSourceRefinement_sample paid primitives assembly ordered source bounds stage).trans
    ((included_increment finite ordinary (caps stage) source).symm.trans
      (included_increment closed.2.val finiteValues (disks stage) (finite.embedSource (.inl source))).symm)

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
