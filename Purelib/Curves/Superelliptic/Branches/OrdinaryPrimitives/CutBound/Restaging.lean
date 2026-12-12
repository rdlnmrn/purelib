module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutBound
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutRequest.Restaging
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges.Contact
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback
import Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The original ordinary contact rates on the exact paid source stages -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Indexed)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {retained : Exteriors.Sewing.Coordinates sewing coordinates}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {models : LeafModels coordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

variable {rows : curve.RowPolynomials coefficients} {internal : coordinates.InternalContacts}
  {exterior : Exteriors.Sewing.Contacts sewing coordinates retained}

/-- Every original ordinary contact satisfies the same quarter rate on these exact retained banks.

The fixed unit request is read before any stage. Its factors pay both
original contact families, and the stage uses the supplied original
Model refinements and complete primitive table.
-/
public theorem ordinary_contact_mismatch_quarter
    (unit : OrdinarySeamRequest rows models internal exterior 1) {stage : Nat}
    {paid : LeafRefinements models (quarterRadius 1 stage)}
    (primitives : LeafPrimitives rows models paid.stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (contact : SourceContact assembly.triangulation.faces)
    (cyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    contact.mismatch (primitives.cornerValues assembly) ≤ quarterRadius unit.scale stage := by
  let request := unit.atQuarter stage
  exact primitives.ordinary_contact_mismatch_le assembly internal exterior ordered request.property.1
    (quarterRadius_pos unit.scale_positive stage).le (request.internal_le paid) (request.exterior_le paid)
    contact cyclic

set_option cleanup.letToHave false in
/-- A contact of two ordinary sides of a cap attachment pays the original ordinary rate.

Both sides decode into the same original ordinary assembly. The attached
bank reads those exact primitive values in its prefix, and either side
keeps its original consecutive corner indices.
-/
public theorem attachedOrdinary_contact_mismatch_quarter
    (unit : OrdinarySeamRequest rows models internal exterior 1) {stage : Nat}
    {paid : LeafRefinements models (quarterRadius 1 stage)}
    (primitives : LeafPrimitives rows models paid.stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth)
    {vertexCount capCount : Nat} {vertex : Fin vertices.count → Fin vertexCount}
    (vertexInjective : Function.Injective vertex)
    {selected remaining : List (List (OrientedEdge vertices.count))}
    {capTriangles : Fin capCount → List (OrientedTriangle vertexCount)}
    (family : FamilyPreparation assembly.triangulation vertex selected remaining capCount capTriangles)
    (indexed : (row : Fin capCount) → Indexed (capTriangles row))
    (caps : (row : Fin capCount) → Fin (capTriangles row).length → PrimitiveValues 3)
    (contact : SourceContact family.attachment.indexed.triangulation.faces)
    (left : contact.left.source.val < assembly.count) (right : contact.right.source.val < assembly.count)
    (cyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    contact.mismatch (family.cornerValues (primitives.cornerValues assembly) caps) ≤ quarterRadius unit.scale stage :=
  let actual := contact.onFaces family.attachment.indexed.triangulation_faces
  let ordinary := primitives.cornerValues assembly
  let preimage := (family.ordinaryContactPreimage indexed vertexInjective actual left right).val
  let preimageCyclic :=
    family.ordinaryContactPreimage_cyclic indexed vertexInjective actual left right cyclic.1 cyclic.2
  let read := family.ordinaryContactPreimage_mismatch indexed vertexInjective actual left right ordinary
    (family.cornerValues ordinary caps) (family.cornerValues_ordinary ordinary caps)
  read.trans_le (primitives.ordinary_contact_mismatch_quarter unit assembly ordered preimage preimageCyclic)

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
