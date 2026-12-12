module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges.Contact
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The original paid primitive bound under a retained cap-family inclusion -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PolygonSewing.PolygonStokes (BoundarySplit)
open SewnPrimitiveContacts (SourceContact)
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Indexed)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {retained : Exteriors.Sewing.Coordinates sewing coordinates}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}

namespace OrdinaryCutPayment

variable {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}
  {internal : coordinates.InternalContacts} {exterior : Exteriors.Sewing.Contacts sewing coordinates retained}
  {target : Rational} {vertexCount capCount : Nat}

/-- The common ordinary primitive bound holds for positive contacts in the original prefix of a cap family.

Both signed sources are recovered through the same injective label map.
The supplied actual attached corner bank reads the original ordinary
primitive on that source prefix. Its other rows play no role here.
-/
public theorem attached_contact_mismatch_le (payment : OrdinaryCutPayment rows models internal exterior target)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (nonnegative : 0 ≤ target)
    {vertex : Fin vertices.count → Fin vertexCount} (vertexInjective : Function.Injective vertex)
    {selected remaining : List (List (OrientedEdge vertices.count))}
    {capTriangles : Fin capCount → List (OrientedTriangle vertexCount)}
    (family : FamilyPreparation assembly.triangulation vertex selected remaining capCount capTriangles)
    (indexed : (row : Fin capCount) → Indexed (capTriangles row))
    (actual : SourceContact family.attachment.indexed.faces)
    (leftSource : actual.left.source.val < assembly.count) (rightSource : actual.right.source.val < assembly.count)
    (order : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (values : Fin family.attachment.triangles.length → PrimitiveValues 3)
    (reads : ∀ face, values (FamilyPreparation.sourceIndex assembly.count capCount family face) =
      payment.cornerValues assembly face) : actual.mismatch values ≤ target := by
  let native := (family.ordinaryContactPreimage indexed vertexInjective actual leftSource rightSource).val
  let ordinary := payment.cornerValues assembly
  have cyclic := family.ordinaryContactPreimage_cyclic indexed vertexInjective actual leftSource rightSource
    order.1 order.2
  have read := family.ordinaryContactPreimage_mismatch indexed vertexInjective actual leftSource rightSource
    ordinary values reads
  exact read.trans_le (payment.contact_mismatch_le assembly ordered nonnegative native cyclic)

end OrdinaryCutPayment

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
