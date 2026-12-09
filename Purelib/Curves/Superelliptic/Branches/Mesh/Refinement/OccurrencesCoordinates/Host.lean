module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Exterior
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Geometry.Rational.Affine

/-! # Original signed subdivision samples of an assembled ordinary host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Sequence.Equivalence (approximationEquivalentOfSamplesEq)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Mesh.EdgeBank (Entry)
open Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Occurrence.Subdivision

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree} {edgeBank : Power.Grid.EdgeBank frames}
  {cells : faces.CellMeshes edgeBank} {oldDepth newDepth : Nat} {source : Refinement cells oldDepth}
  {fine : Refinement cells newDepth} {exteriors : Exteriors source} {fineExteriors : Exteriors fine}
  {occurrence : exteriors.Occurrence} {extra : Nat} {sheet : Fin degree.value}
  {intervals : List Subdivision.ParameterEdge}
  {sewing : fineExteriors.Sewing} {vertices : VertexBank fine} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {retained : Refinement.Coordinates fine} {assembly : Incidence meshes}
  {time : Rational} {unit : 0 ≤ time ∧ time ≤ 1}

set_option cleanup.letToHave false in
/-- Transport the original signed sample along the selected entry's exact exterior readback. -/
private def compareHostSample (cell : Fin faces.regulars.length)
    (position : Fin (fineExteriors.get cell).entries.length)
    (selected : Entry (fine.mesh cell).vertices × Bool)
    (entryRead : selected = (fineExteriors.get cell).entryAt position)
    (member : selected.1 ∈ (fine.moves cell).entries) (incoming : Fin degree.value)
    {edge : OrientedEdge (fine.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (fine.mesh cell) edge)
    (hostRead : host.edge = selected.1.indexedEdge selected.2 incoming)
    (query : Refinement.Coordinates.SourceQuery fine retained assembly
      (Refinement.Coordinates.sourceOfHost fine assembly cell host) time unit)
    (coordinates : Entry.Coordinates (fine.mesh cell) selected.1)
    (samples : Entry.SignedSamples _ (fine.mesh cell) (fine.moves cell) selected.1 member coordinates
      selected.2 incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.get.geometric.toApproximation).name
      (Entry.Samples.value (mesh := fine.mesh cell) (bank := fine.moves cell) (member := member)
        (inside := Entry.orientedTime_inside selected.2 unit)
        samples).name := by
  subst selected
  exact Refinement.Coordinates.sourceOfHost_edge_equivalent fine retained assembly cell (fineExteriors.get cell)
    position incoming time unit host hostRead query coordinates samples

/-- The selected move and propagated sheet recover the host's original oriented edge. -/
private theorem host_edge_read (word : Occurrence.Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin word.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face) (word.edges.get index)) :
    host.edge = (word.selected index).1.indexedEdge (word.selected index).2 (word.incoming index) :=
  host.edge_eq.trans ((word.2.val.getElem index).trans
    (congrArg ((word.selected index).1.indexedEdge (word.selected index).2) (word.incoming_eq index).symm))

set_option cleanup.letToHave false in
/-- The assembled host's root program agrees with the same retained signed child samples.

The original word supplies the exact exterior entry, orientation and
propagated sheet. The comparison consumes the provided word's samples at
the same native clock and the original query's already paid root output.
-/
public def hostSample_equivalent (word : Occurrence.Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin word.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face) (word.edges.get index))
    (query : Refinement.Coordinates.SourceQuery fine retained assembly
      (Refinement.Coordinates.sourceOfHost fine assembly occurrence.face host) time unit)
    (coordinates : Entry.Coordinates (fine.mesh occurrence.face) (word.selected index).1)
    (samples : Entry.SignedSamples _ (fine.mesh occurrence.face) (fine.moves occurrence.face) (word.selected index).1
      (word.selected_member index) coordinates (word.selected index).2 (word.incoming index) time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.get.geometric.toApproximation).name
      (Entry.Samples.value (mesh := fine.mesh occurrence.face) (bank := fine.moves occurrence.face)
        (member := word.selected_member index) (inside := Entry.orientedTime_inside (word.selected index).2 unit)
        samples).name := by
  let selected := word.selected index
  exact compareHostSample occurrence.face (word.exteriorPosition index) selected (word.selected_eq_entryAt index)
    (word.selected_member index) (word.incoming index) host (host_edge_read word index host) query coordinates samples

set_option cleanup.letToHave false in
/-- The exact affine base name of the original host agrees with its same signed child sample.

The directed edge and propagated sheet identify both stored endpoints.
Every base reading on each actual input program uses the same signed clock.
-/
public def hostSample_base_equivalent (word : Occurrence.Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin word.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face) (word.edges.get index))
    (query : Refinement.Coordinates.SourceQuery fine retained assembly
      (Refinement.Coordinates.sourceOfHost fine assembly occurrence.face host) time unit)
    (coordinates : Entry.Coordinates (fine.mesh occurrence.face) (word.selected index).1)
    (samples : Entry.SignedSamples _ (fine.mesh occurrence.face) (fine.moves occurrence.face) (word.selected index).1
      (word.selected_member index) coordinates (word.selected index).2 (word.incoming index) time unit) :
    NamedEquivalent query.get.input.toApproximation.toNamed
      (Entry.Samples.input (inside := Entry.orientedTime_inside (word.selected index).2 unit)
        samples).toApproximation.toNamed := by
  let selected := word.selected index
  let point := (fine.mesh occurrence.face).vertices.coordinate
  let endpoints (edge : OrientedEdge (fine.mesh occurrence.face).vertices.count) :=
    (point edge.start, point edge.finish)
  have same := (congrArg endpoints (host_edge_read word index host)).trans
    (selected.1.indexedEdge_coordinates selected.2 (word.incoming index))
  let atClock (key : Canonical × Canonical) := line key.1 (key.2 - key.1) time
  have toSigned := (congrArg atClock same).trans (selected.1.signedPoint_eq selected.2 time).symm
  exact approximationEquivalent_toNamed (approximationEquivalentOfSamplesEq _ _ (fun stage =>
    (Refinement.Coordinates.sourceOfHost_input_sample fine query stage).trans
      (toSigned.trans (Entry.Samples.input_sample (inside := Entry.orientedTime_inside selected.2 unit)
        samples stage).symm)))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Occurrence.Subdivision
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
