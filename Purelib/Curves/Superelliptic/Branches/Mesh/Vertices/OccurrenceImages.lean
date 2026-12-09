module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction

/-! # Both signed endpoint images on the same retained ordinary vertex bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational.Affine (line_zero line_one)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices

variable {depth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells depth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- Compare both actual signed source outputs with their same original included vertex.

The original signed move chooses the starting label, and the cached
ordinary identification preserves both its exact base coordinate and its
original prepared root program.
-/
public def occurrenceSourceImages (identified : sewing.Vertices vertices)
    (occurrence : exteriors.Occurrence) (coordinates : Occurrence.Coordinates occurrence) (sheet : Fin degree.value)
    (samples : Occurrence.Samples occurrence coordinates sheet 0 (by constructor <;> decide)) :
    let vertex := (identified.occurrenceEdge occurrence sheet).start
    NamedEquivalent samples.input.toApproximation.toNamed (CoherentNamed.Coherence.exact
      (vertices.coordinate vertex)).name × NamedEquivalent samples.value.name (vertices.value vertex).name := by
  let face := occurrence.face
  let owner := cells.get face
  let budget := owner.budget.withDepthFloor owner.comparison.floor |>.withDepthFloor depth
  let entry := occurrence.entry.1
  let signed := occurrence.entry.2
  let localEdge := entry.indexedEdge signed sheet
  let shared := identified.cellMap face localEdge.start
  have pointRead : occurrence.point 0 = vertices.coordinate shared :=
    (occurrence.point_eq 0).trans ((line_zero _ _).trans
      (congrArg Prod.fst (identified.occurrenceEdge_coordinates occurrence sheet)).symm)
  let base := Geometric.Coherent.Comparison.exact_agreesWith (vertices.coordinate shared) samples.input
    (fun stage => (samples.input_sample stage).trans pointRead)
  let value := EdgeBank.Entry.SignedSamples.source_equivalent budget (refined.mesh face) (refined.moves face)
    entry occurrence.bank_member coordinates signed sheet samples
  have localRead := congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name)
    (entry.indexedEdge_values signed sheet)
  exact ⟨base.symm, (value.transport rfl localRead.symm).trans (identified.cellMap_value face localEdge.start)⟩

/-- Compare both actual signed target outputs with their same original included vertex.

The original signed move supplies the transported label, including the
inverse label when traversed in reverse. The identified ordinary vertex
retains both original geometric readings at that exact target.
-/
public def occurrenceTargetImages (identified : sewing.Vertices vertices)
    (occurrence : exteriors.Occurrence) (coordinates : Occurrence.Coordinates occurrence) (sheet : Fin degree.value)
    (samples : Occurrence.Samples occurrence coordinates sheet 1 (by constructor <;> decide)) :
    let vertex := (identified.occurrenceEdge occurrence sheet).finish
    NamedEquivalent samples.input.toApproximation.toNamed (CoherentNamed.Coherence.exact
      (vertices.coordinate vertex)).name × NamedEquivalent samples.value.name (vertices.value vertex).name := by
  let face := occurrence.face
  let owner := cells.get face
  let budget := owner.budget.withDepthFloor owner.comparison.floor |>.withDepthFloor depth
  let entry := occurrence.entry.1
  let signed := occurrence.entry.2
  let localEdge := entry.indexedEdge signed sheet
  let shared := identified.cellMap face localEdge.finish
  have pointRead : occurrence.point 1 = vertices.coordinate shared :=
    (occurrence.point_eq 1).trans ((line_one _ _).trans
      (congrArg Prod.snd (identified.occurrenceEdge_coordinates occurrence sheet)).symm)
  let base := Geometric.Coherent.Comparison.exact_agreesWith (vertices.coordinate shared) samples.input
    (fun stage => (samples.input_sample stage).trans pointRead)
  let value := EdgeBank.Entry.SignedSamples.target_equivalent budget (refined.mesh face) (refined.moves face)
    entry occurrence.bank_member coordinates signed sheet samples
  have localRead := congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name)
    (entry.indexedEdge_values signed sheet)
  exact ⟨base.symm, (value.transport rfl localRead.symm).trans (identified.cellMap_value face localEdge.finish)⟩

/-- The two counted signed endpoints meeting at one original ordinary vertex have both geometric images equivalent. -/
public def occurrenceMeetingImages (identified : sewing.Vertices vertices) (first last : exteriors.Occurrence)
    (firstCoordinates : Occurrence.Coordinates first) (lastCoordinates : Occurrence.Coordinates last)
    (firstSheet lastSheet : Fin degree.value)
    (firstSamples : Occurrence.Samples first firstCoordinates firstSheet 1 (by constructor <;> decide))
    (lastSamples : Occurrence.Samples last lastCoordinates lastSheet 0 (by constructor <;> decide))
    (meeting : (identified.occurrenceEdge first firstSheet).finish = (identified.occurrenceEdge last lastSheet).start) :
    NamedEquivalent firstSamples.input.toApproximation.toNamed lastSamples.input.toApproximation.toNamed ×
      NamedEquivalent firstSamples.value.name lastSamples.value.name :=
  let outgoing := identified.occurrenceTargetImages first firstCoordinates firstSheet firstSamples
  let incoming := identified.occurrenceSourceImages last lastCoordinates lastSheet lastSamples
  let base := congrArg (fun index => (CoherentNamed.Coherence.exact (vertices.coordinate index)).name) meeting
  let value := congrArg (fun index => (vertices.value index).name) meeting
  ⟨(outgoing.1.transport rfl base).trans incoming.1.symm, (outgoing.2.transport rfl value).trans incoming.2.symm⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
