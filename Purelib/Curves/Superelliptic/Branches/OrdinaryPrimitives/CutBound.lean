module

import Purelib.Data.Fin.Cyclic.Successor

import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Mismatch
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison.Payment
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.ContactMismatch
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Cut
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Diagonal.Cut
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.CrossCell
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paid mismatch of every actual ordinary cut seam -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PolygonSewing.PolygonStokes (BoundarySplit)
open SewnPrimitiveContacts (SourceContact)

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
  {current start : Nat} {tolerance : Rational} {models : LeafModels coordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

/-- Every positive ordinary contact obeys the common bound of the original paid families.

The diagonal cancels exactly, while distinct leaves and distinct cells
use the corresponding retained primitive comparisons. All cases read
the same materialized common-stage primitive table.
-/
public theorem ordinary_contact_mismatch_le {paid : LeafRefinements models tolerance}
    (primitives : LeafPrimitives rows models paid.stage) (assembly : Incidence meshes)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (ordered : sources.depth ≤ chosenDepth) (positive : 0 < tolerance) {target : Rational} (nonnegative : 0 ≤ target)
    (internalBound : ∀ (cell : Fin faces.regulars.length) (index : Fin (internal.get cell).geometry.pairs.length)
        (sheet : Fin degree.value),
      let coefficient := internal.prepareCoefficientPayment cell index rows paid sheet positive
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq (internal.direction cell index) * ((1 : Rational) - 0) ^ 2 ≤ target)
    (exteriorBound : ∀ (index : Fin exterior.count) (sheet : Fin degree.value),
      let contact := exterior.get index
      let coefficient := contact.prepareCoefficientPayment rows paid sheet positive
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq contact.direction * ((1 : Rational) - 0) ^ 2 ≤ target)
    (actual : SourceContact assembly.triangulation.faces)
    (order : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first) :
    actual.mismatch (primitives.cornerValues assembly) ≤ target := by
  let first := sourcePosition refined coordinates assembly actual.left
  let last := sourcePosition refined coordinates assembly actual.right
  let values := primitives.cornerValues assembly
  by_cases sameCell : first.1 = last.1
  · by_cases sameLeaf : first.2.1.val = last.2.1.val
    · exact (primitives.sameLeaf_contact_mismatch assembly actual order sameCell sameLeaf).trans_le nonnegative
    · obtain ⟨index, sheet, equal⟩ := internal.native_contact_mismatch assembly actual order values sameCell sameLeaf
      let coefficient := internal.prepareCoefficientPayment first.1 index rows paid sheet positive
      have bounded := internal.sourceContact_mismatch_le assembly first.1 index primitives ordered coefficient positive
      exact equal.trans_le (bounded.trans (internalBound first.1 index sheet))
  · obtain ⟨index, sheet, equal⟩ := exterior.crossCell_contact_mismatch assembly actual order values sameCell
    let contact := exterior.get index
    let coefficient := contact.prepareCoefficientPayment rows paid sheet positive
    have bounded := contact.sourceContact_mismatch_le assembly primitives ordered coefficient positive
    exact equal.trans_le (bounded.trans (exteriorBound index sheet))

/-- Every actual ordinary cut seam obeys the common bound of the two paid contact families.

A diagonal uses one saved primitive and cancels exactly. Between
distinct leaves the retained dyadic pair gives the original bound.
Between distinct cells the corresponding original exterior pair gives
its bound. All cases use one original common-stage corner-value table.
-/
public theorem ordinary_cut_mismatch_le {paid : LeafRefinements models tolerance}
    (primitives : LeafPrimitives rows models paid.stage) (assembly : Incidence meshes)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (ordered : sources.depth ≤ chosenDepth) (positive : 0 < tolerance) {target : Rational} (nonnegative : 0 ≤ target)
    (internalBound : ∀ (cell : Fin faces.regulars.length) (index : Fin (internal.get cell).geometry.pairs.length)
        (sheet : Fin degree.value),
      let coefficient := internal.prepareCoefficientPayment cell index rows paid sheet positive
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq (internal.direction cell index) * ((1 : Rational) - 0) ^ 2 ≤ target)
    (exteriorBound : ∀ (index : Fin exterior.count) (sheet : Fin degree.value),
      let contact := exterior.get index
      let coefficient := contact.prepareCoefficientPayment rows paid sheet positive
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq contact.direction * ((1 : Rational) - 0) ^ 2 ≤ target)
    {firstIndices lastIndices : List (Fin assembly.count)}
    {firstBoundary lastBoundary : List (OrientedEdge vertices.count)}
    {first : CutPatch assembly.triangulation.faces firstIndices firstBoundary}
    {last : CutPatch assembly.triangulation.faces lastIndices lastBoundary}
    {firstBase : BoundarySplit firstBoundary} {lastBase : BoundarySplit lastBoundary}
    (seam : CutPatch.Seam first last firstBase lastBase) (opposite : lastBase.edge = firstBase.edge.reverse) :
    (SourceContact.ofSeam seam opposite).mismatch (primitives.cornerValues assembly) ≤ target :=
  primitives.ordinary_contact_mismatch_le assembly internal exterior ordered positive nonnegative
    internalBound exteriorBound (SourceContact.ofSeam seam opposite) (SourceContact.ofSeam_cyclic seam opposite)

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
