module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Slide
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.InverseModel
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.ContactLookup

/-! # Prepare the original exterior queries at the junction found by the polygonal partition -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth} {exteriors : refined.Exteriors}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

open Vertices.Meshes (Incidence)

variable {sewing : exteriors.Sewing} {coordinates : Refinement.Coordinates refined}
  {retained : Coordinates sewing coordinates} {index : Fin sewing.candidates.length}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}

/-- Prepare the two original chart queries at the exact crossing clock delivered by the finite contact lookup.

The already retained incoming sheet fixes the actual transported sheet.
Both original named comparisons accompany the same two returned queries.
-/
public def prepareLocatedJunction (contact : ContactAt sewing coordinates retained index)
    {assembly : Incidence meshes} {sheet : Fin degree.value} {first last : Fin assembly.count} {point : Canonical}
    (found : (contact.sourceContact assembly sheet).AtPoint vertices.coordinate first last point) :
    contact.QueryPair sheet found.val.2 found.property.2.1 :=
  preparePoint cells refined exteriors sewing coordinates retained index contact sheet
    found.val.2 found.property.2.1

/-- The two retained original input programs both read the exact junction located in the supplied path. -/
public theorem locatedJunction_point (contact : ContactAt sewing coordinates retained index)
    (assembly : Incidence meshes) (sheet : Fin degree.value) {first last : Fin assembly.count} {point : Canonical}
    (found : (contact.sourceContact assembly sheet).AtPoint vertices.coordinate first last point)
    (actual : contact.QueryPair sheet found.val.2 found.property.2.1) :
    actual.firstQuery.input.sample 0 = point ∧ actual.lastQuery.input.sample 0 = point := by
  let left := (contact.slideSourcePoint assembly sheet actual).1
  let exactPoint := left.trans found.property.2.2
  exact ⟨exactPoint, actual.input_point_eq.symm.trans exactPoint⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
