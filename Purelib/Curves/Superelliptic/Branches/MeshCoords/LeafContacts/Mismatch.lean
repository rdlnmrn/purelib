module

import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafDual
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Roots.Power.Mesh.Exterior
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paid primitive mismatch on the original internal leaf source contact -/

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
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {tolerance : Rational} {models : LeafModels coordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

/-- The projected first native source reads the two original signed endpoint coordinates. -/
private theorem contact_firstKey (contacts : coordinates.InternalContacts) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) (index : Fin (contacts.get cell).geometry.pairs.length)
    (sheet : Fin degree.value) :
    let retained := ((contacts.get cell).get index).2
    let source := assembly.internalLeafSourceContact coordinates cell retained sheet
    let edge := source.left.project assembly.triangulation.faces
    (vertices.coordinate edge.start, vertices.coordinate edge.finish) =
      signedKey retained.seam.first.1 retained.seam.first.2.val := by
  let retained := ((contacts.get cell).get index).2
  let source := assembly.internalLeafSourceContact coordinates cell retained sheet
  let seam := retained.seam
  let original := seam.first.1.indexedEdge seam.first.2.val sheet
  let key (edge : OrientedEdge vertices.count) := (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  have selected := congrArg (fun source : SourceEdge assembly.count => source.project assembly.triangulation.faces)
    (assembly.internalLeafSourceContact_left coordinates cell retained sheet)
  have native := selected.trans (sourceOfSide_project coordinates assembly cell retained.firstLocation seam.first.2.val
    sheet)
  have mapRead : key (VertexSewing.OrientedEdge.map (identified.cellMap cell) original) =
      ((refined.mesh cell).vertices.coordinate original.start,
        (refined.mesh cell).vertices.coordinate original.finish) :=
    Prod.ext (identified.cellMap_coordinate cell original.start).symm
      (identified.cellMap_coordinate cell original.finish).symm
  change key (source.left.project assembly.triangulation.faces) = signedKey seam.first.1 seam.first.2.val
  exact (congrArg key native).trans (mapRead.trans (seam.first.1.indexedEdge_coordinates seam.first.2.val sheet))

/-- The same-cell source contact meets the paid full-row primitive bound at its actual edge.

Both face polynomials read the same original leaf primitives as the
saved comparison. The order of the stored first edge supplies the two
signed endpoints, and the matched second increment uses their reversal.
-/
public theorem sourceContact_mismatch_le (contacts : coordinates.InternalContacts) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) (index : Fin (contacts.get cell).geometry.pairs.length)
    {paid : LeafRefinements models tolerance} (primitives : LeafPrimitives rows models paid.stage)
    (ordered : sources.depth ≤ chosenDepth) {sheet : Fin degree.value}
    (coefficient : contacts.CoefficientPayment cell index rows paid sheet) (positive : 0 < tolerance) :
    let retained := ((contacts.get cell).get index).2
    let sewn := assembly.internalLeafSourceContact coordinates cell retained sheet
    sewn.mismatch (primitives.cornerValues assembly) ≤
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq (contacts.direction cell index) * ((1 : Rational) - 0) ^ 2 := by
  let retained := ((contacts.get cell).get index).2
  let sewn := assembly.internalLeafSourceContact coordinates cell retained sheet
  let firstPoly := primitives.facePolynomial assembly sewn.left.source
  let lastPoly := primitives.facePolynomial assembly sewn.right.source
  let firstPrimitive := (contacts.firstPrimitive cell index primitives sheet).primitive.value
  let lastPrimitive := (contacts.lastPrimitive cell index primitives sheet).primitive.value
  have firstIndex := congrArg SourceEdge.source (assembly.internalLeafSourceContact_left coordinates cell retained
    sheet)
  have lastIndex := congrArg SourceEdge.source (assembly.internalLeafSourceContact_right coordinates cell retained
    sheet)
  have firstRead : firstPoly = firstPrimitive :=
    (congrArg (primitives.facePolynomial assembly) firstIndex).trans
      (primitives.facePolynomial_encode assembly cell (retained.firstPosition sheet))
  have lastRead : lastPoly = lastPrimitive :=
    (congrArg (primitives.facePolynomial assembly) lastIndex).trans
      (primitives.facePolynomial_encode assembly cell (retained.lastPosition sheet))
  let edge := sewn.left.project assembly.triangulation.faces
  let axis := Affine.line (contacts.origin cell index) (contacts.direction cell index)
  let key := signedKey retained.seam.first.1 retained.seam.first.2.val
  have ends := contacts.contact_firstKey assembly cell index sheet
  have beginning : vertices.coordinate edge.start = axis 0 :=
    (congrArg Prod.fst ends).trans (Affine.line_zero (contacts.origin cell index) (contacts.direction cell index)).symm
  have finish : vertices.coordinate edge.finish = axis 1 :=
    (congrArg Prod.snd ends).trans (Affine.line_one (contacts.origin cell index) key.2).symm
  let gap (first last : CoefficientPolynomial) (beginning finish : Canonical) :=
    normSq ((first.eval finish - first.eval beginning) - (last.eval finish - last.eval beginning))
  have endpoints := congrArg₂ (gap firstPoly lastPoly) beginning finish
  have polynomials := congrArg₂ (fun first last => gap first last (axis 0) (axis 1)) firstRead lastRead
  have bounded := contacts.increment_gap_le cell index primitives ordered coefficient positive
    (first := 1) (last := 0) (by decide) (by decide)
  exact ((primitives.contact_mismatch assembly sewn).trans (endpoints.trans polynomials)).trans_le bounded

end PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
