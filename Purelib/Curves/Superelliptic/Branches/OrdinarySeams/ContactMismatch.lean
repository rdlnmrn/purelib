module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Finite sewing mismatch on a retained ordinary exterior contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.EdgeBank (signedKey)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {tolerance : Rational}
  {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

namespace ContactAt

variable {candidateIndex : Fin sewing.candidates.length}

/-- The common-directed increment gap of the two supplied primitive polynomials. -/
private def gap (first last : CoefficientPolynomial) (beginning finish : Canonical) : Rational :=
  normSq ((first.eval finish - first.eval beginning) - (last.eval finish - last.eval beginning))

/-- The actual exterior source contact's mismatch satisfies its original paid mixed-primitive bound.

The two original source faces select the same respective primitives as the
contact payment. The projected first edge supplies its signed zero and
unit clocks. The right increment is reversed by the stored contact law.
-/
public theorem sourceContact_mismatch_le (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) {paid : Refinement.Coordinates.LeafRefinements models tolerance}
    (primitives : Refinement.Coordinates.LeafPrimitives rows models paid.stage)
    (ordered : sources.depth ≤ chosenDepth) {sheet : Fin degree.value}
    (coefficient : contact.CoefficientPayment rows paid sheet) (positive : 0 < tolerance) :
    (contact.sourceContact assembly sheet).mismatch (primitives.cornerValues assembly) ≤
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq contact.direction * ((1 : Rational) - 0) ^ 2 := by
  let candidate := sewing.candidateAt candidateIndex
  let sewn := contact.sourceContact assembly sheet
  let firstPoly := primitives.facePolynomial assembly sewn.left.source
  let lastPoly := primitives.facePolynomial assembly sewn.right.source
  let firstPrimitive := (contact.firstLeafPrimitive primitives sheet).primitive.value
  let lastPrimitive := (contact.lastLeafPrimitive primitives sheet).primitive.value
  have firstRead : firstPoly = firstPrimitive :=
    primitives.facePolynomial_encode assembly candidate.first.face (contact.firstModelPosition sheet)
  have lastRead : lastPoly = lastPrimitive :=
    primitives.facePolynomial_encode assembly candidate.last.face (contact.lastModelPosition sheet)
  let edge := sewn.left.project assembly.triangulation.faces
  let axis := Affine.line contact.origin contact.direction
  let key := signedKey contact.seam.first.1 contact.seam.first.2.val
  have ends : (vertices.coordinate edge.start, vertices.coordinate edge.finish) = key :=
    contact.firstSource_key assembly sheet
  have beginning : vertices.coordinate edge.start = axis 0 :=
    (congrArg Prod.fst ends).trans (Affine.line_zero contact.origin contact.direction).symm
  have finish : vertices.coordinate edge.finish = axis 1 :=
    (congrArg Prod.snd ends).trans (Affine.line_one contact.origin key.2).symm
  have endpoints := congrArg₂ (gap firstPoly lastPoly) beginning finish
  have polynomials := congrArg₂ (fun first last => gap first last (axis 0) (axis 1)) firstRead lastRead
  have bounded := contact.increment_gap_le primitives ordered coefficient positive
    (first := 1) (last := 0) (by decide) (by decide)
  exact ((primitives.contact_mismatch assembly sewn).trans (endpoints.trans polynomials)).trans_le bounded

end ContactAt

namespace Contacts

/-- Certify all retained exterior source-contact mismatches at a single supplied sewing tolerance.

Each entry uses its own original signed axis and coefficient payment.
Both primitive readings come from the same saved full-row bank and its
common paid stage. The finite family may have different local bounds.
-/
public theorem sourceContacts_mismatch_le (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) {paid : Refinement.Coordinates.LeafRefinements models tolerance}
    (primitives : Refinement.Coordinates.LeafPrimitives rows models paid.stage)
    (ordered : sources.depth ≤ chosenDepth) (positive : 0 < tolerance)
    (coefficient : ∀ (index : Fin contacts.count) (sheet : Fin degree.value),
      (contacts.get index).CoefficientPayment rows paid sheet)
    {target : Rational}
    (bounded : ∀ (index : Fin contacts.count) (sheet : Fin degree.value),
      24 * SeamCoefficientPayment.bound (coefficient index sheet) * tolerance *
        normSq (contacts.get index).direction * ((1 : Rational) - 0) ^ 2 ≤ target) :
    ∀ edge ∈ contacts.sourceContacts assembly, edge.mismatch (primitives.cornerValues assembly) ≤ target := by
  intro edge member
  obtain ⟨index, sheet, read⟩ := (contacts.mem_sourceContacts assembly edge).mp member
  have localBound := (contacts.get index).sourceContact_mismatch_le assembly primitives ordered
    (coefficient index sheet) positive
  exact read ▸ localBound.trans (bounded index sheet)

end Contacts

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
