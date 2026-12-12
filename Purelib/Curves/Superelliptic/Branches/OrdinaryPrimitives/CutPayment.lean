module

import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutRequest
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutBound
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Increment

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Original ordinary primitives at a constructed common cut request -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PolygonSewing.PolygonStokes (BoundarySplit)
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact)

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

/-- The selected reciprocal request, original per-Model payments and materialized common-stage primitive bank. -/
@[expose] public def OrdinaryCutPayment (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) : Type 3 :=
  (request : OrdinarySeamRequest rows models internal exterior target) ×
    (paid : LeafRefinements models request.val) × LeafPrimitives rows models paid.stage

/-- Choose the common tolerance and prepare the same complete ordinary leaf primitive bank once. -/
public def prepareOrdinaryCutPayment (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) (positive : 0 < target) : OrdinaryCutPayment rows models internal exterior target :=
  let request := prepareOrdinarySeamRequest rows models internal exterior target positive
  let savings := preparePaidLeafPrimitives rows models request.val request.property.1
  ⟨request, savings⟩

namespace OrdinaryCutPayment

variable {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}
  {internal : coordinates.InternalContacts} {exterior : Exteriors.Sewing.Contacts sewing coordinates retained}
  {target : Rational}

/-- Read the common-stage corner table of the same paid ordinary primitive bank. -/
@[expose] public def cornerValues (retained : OrdinaryCutPayment rows models internal exterior target)
    (assembly : Incidence meshes) (face : Fin assembly.count) : PrimitiveValues 3 :=
  retained.2.2.cornerValues assembly face

set_option cleanup.letToHave false in
/-- Read a paid corner-table increment through the exact original signed host.

Both evaluations use the host's saved primitive from this payment's
common model stage and the original two ordered mesh points.
-/
public theorem host_increment (payment : OrdinaryCutPayment rows models internal exterior target)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    let source := sourceOfHost refined assembly cell host
    let polynomial := (payment.2.2.atHost cell host).primitive.value
    let point := (refined.mesh cell).vertices.coordinate
    source.increment (payment.cornerValues assembly) =
      polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start) :=
  payment.2.2.host_increment assembly cell host

/-- The same paid primitive bank bounds every positive ordinary source contact.

The contact may come directly from the native face table or by reading
the signed sources of a later attachment through its original vertices.
-/
public theorem contact_mismatch_le (retained : OrdinaryCutPayment rows models internal exterior target)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (nonnegative : 0 ≤ target)
    (actual : SourceContact assembly.triangulation.faces)
    (order : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first) :
    actual.mismatch (retained.cornerValues assembly) ≤ target :=
  retained.2.2.ordinary_contact_mismatch_le assembly internal exterior ordered retained.1.property.1 nonnegative
    (retained.1.internal_le retained.2.1) (retained.1.exterior_le retained.2.1) actual order

/-- Every opposite seam in the original ordinary cut meets the supplied tolerance using this one paid bank.

The proof uses the two original computed contact families and exact
diagonal cancellation. The same primitive table supplies every cut
corner, whichever direction the cut chose.
-/
public theorem cut_mismatch_le (retained : OrdinaryCutPayment rows models internal exterior target)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (nonnegative : 0 ≤ target)
    {firstIndices lastIndices : List (Fin assembly.count)}
    {firstBoundary lastBoundary : List (OrientedEdge vertices.count)}
    {first : CutPatch assembly.triangulation.faces firstIndices firstBoundary}
    {last : CutPatch assembly.triangulation.faces lastIndices lastBoundary}
    {firstBase : BoundarySplit firstBoundary} {lastBase : BoundarySplit lastBoundary}
    (seam : CutPatch.Seam first last firstBase lastBase) (opposite : lastBase.edge = firstBase.edge.reverse) :
    (SourceContact.ofSeam seam opposite).mismatch (retained.2.2.cornerValues assembly) ≤ target :=
  retained.contact_mismatch_le assembly ordered nonnegative (SourceContact.ofSeam seam opposite)
    (SourceContact.ofSeam_cyclic seam opposite)

end OrdinaryCutPayment

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
