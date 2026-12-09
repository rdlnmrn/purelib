module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.RootIsolation.Power.MeshCoords.Exterior
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Topology.Polygon.Stokes
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Family

/-! Compare the saved original root program on an assembled exterior source to the same fine host samples. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Mesh.EdgeBank (Entry Exterior)
open Mesh.EdgeBank.Exterior (LiftedWord)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence sizeAt)

variable (refined : Refinement cells chosenDepth) {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Reindex the actual assembled query at its stored host's original local face.

Decoding the assembled encoded host recovers its exact cell and native
index. The transports retain the exact input and geometric programs.
-/
private def localHostQuery (retained : Coordinates refined) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined retained assembly (sourceOfHost refined assembly cell host) time unit) :
    let source := sourceOfHost refined assembly cell host
    let clocks := source.clocks time
    let inside := source.clocks_unit unit
    { actual : Mesh.Coordinates.FaceQuery _ (refined.mesh cell) (retained.get cell) host.owner.position
        clocks.1 clocks.2 inside.1 inside.2 //
        (actual.get.input, actual.get.geometric) = (query.get.input, query.get.geometric) } := by
  let source := sourceOfHost refined assembly cell host
  let clocks := source.clocks time
  let inside := source.clocks_unit unit
  let Owner := Fin.Family.Coordinate faces.regulars.length (sizeAt assembly.sizes)
  let current := assembly.decode source.source
  let chosen : Owner := ⟨cell, Fin.cast (assembly.sizes_eq cell).symm host.owner.position⟩
  let read (position : Owner) :=
    Mesh.Coordinates.FaceQuery _ (refined.mesh position.1) (retained.get position.1)
      (Fin.cast (assembly.sizes_eq position.1) position.2) clocks.1 clocks.2 inside.1 inside.2
  have sameOwner : current = chosen := assembly.decode_encode cell host.owner.position
  let saved : read current := query
  let translated : read chosen := Eq.mp (congrArg read sameOwner) saved
  let programs (index : Owner) (actual : read index) := (actual.get.input, actual.get.geometric)
  have ownerValue {first last : Owner} (same : first = last) (actual : read first) :
      programs last (Eq.mp (congrArg read same) actual) = programs first actual := by
    cases same
    rfl
  let localRead (index : Fin (refined.mesh cell).triangles.length) :=
    Mesh.Coordinates.FaceQuery _ (refined.mesh cell) (retained.get cell) index clocks.1 clocks.2 inside.1 inside.2
  let index := Fin.cast (assembly.sizes_eq cell) chosen.2
  have sameIndex : index = host.owner.position := Fin.ext rfl
  let actual : localRead host.owner.position := Eq.mp (congrArg localRead sameIndex) translated
  let localPrograms (index : Fin (refined.mesh cell).triangles.length) (saved : localRead index) :=
    (saved.get.input, saved.get.geometric)
  have indexValue {first last : Fin (refined.mesh cell).triangles.length} (same : first = last)
      (saved : localRead first) :
      localPrograms last (Eq.mp (congrArg localRead same) saved) = localPrograms first saved := by
    cases same
    rfl
  exact ⟨actual, (indexValue sameIndex translated).trans (ownerValue sameOwner saved)⟩

set_option cleanup.letToHave false in
/-- Read the same assembled query at the decoded position of the stored native host.

The original clock and both original approximation programs survive the
assembly and local position transports.
-/
public def queryAtHost (retained : Coordinates refined) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined retained assembly (sourceOfHost refined assembly cell host) time unit) :
    let source := sourceOfHost refined assembly cell host
    let clocks := source.clocks time
    let inside := source.clocks_unit unit
    let mesh := refined.mesh cell
    let bank := retained.get cell
    let position := Mesh.Coordinates.decode mesh bank host.owner.position
    {actual : Mesh.Coordinates.QueryAt _ mesh bank position clocks.1 clocks.2 inside.1 inside.2 //
      (actual.input, actual.geometric) = (query.get.input, query.get.geometric) } := by
  intros source clocks inside mesh bank position
  let decoded := localHostQuery refined retained assembly cell host time unit query
  have positionRead : decoded.val.position = position :=
    (Mesh.Coordinates.decode_encode mesh bank decoded.val.position).symm.trans
      (congrArg (Mesh.Coordinates.decode mesh bank) decoded.val.position_eq)
  let family (position : Mesh.Coordinates.FaceIndex bank) :=
    Mesh.Coordinates.QueryAt _ mesh bank position clocks.1 clocks.2 inside.1 inside.2
  let actual := Eq.mp (congrArg family positionRead) decoded.val.get
  have same {first last : Mesh.Coordinates.FaceIndex bank} (read : first = last) (saved : family first) :
      ((Eq.mp (congrArg family read) saved).input, (Eq.mp (congrArg family read) saved).geometric) =
        (saved.input, saved.geometric) := by
    cases read
    rfl
  exact ⟨actual, (same positionRead decoded.val.get).trans decoded.property⟩

/-- The same assembled exterior source query agrees with its original retained signed fine samples.

The decoded original cell, triangle and ordered source corners determine
the native side query through exact readback. Both computations were
already prepared. The retained side comparison supplies the root agreement.
-/
public def sourceOfHost_edge_equivalent (retained : Coordinates refined) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) (exterior : Exterior (refined.moves cell))
    (position : Fin exterior.entries.length) (incoming : Fin degree.value)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (hostRead : host.edge = (exterior.entryAt position).1.indexedEdge (exterior.entryAt position).2 incoming)
    (query : SourceQuery refined retained assembly (sourceOfHost refined assembly cell host) time unit)
    (edgeCoordinates : Entry.Coordinates (refined.mesh cell) (exterior.entryAt position).1)
    (samples : Entry.SignedSamples _ (refined.mesh cell) (refined.moves cell) (exterior.entryAt position).1
      (exterior.entryAt_mem position) edgeCoordinates (exterior.entryAt position).2 incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.get.geometric.toApproximation).name
      (Entry.Samples.value (mesh := refined.mesh cell) (bank := refined.moves cell)
        (member := exterior.entryAt_mem position)
        (inside := Entry.orientedTime_inside (exterior.entryAt position).2 unit) samples).name := by
  let mesh := refined.mesh cell
  let coordinates := retained.get cell
  let moves := refined.moves cell
  let selected := exterior.entryAt position
  let located := exterior.entryLocation mesh moves coordinates.count coordinates.count_eq position
  let source := sourceOfHost refined assembly cell host
  let clocks := source.clocks time
  let inside := source.clocks_unit unit
  let hostQuery := localHostQuery refined retained assembly cell host time unit query
  have native := Mesh.Coordinates.exterior_host_position mesh moves coordinates exterior position incoming host hostRead
  have clockRead : source.clocks time =
      (Mesh.Coordinates.sideOuter located.2.val selected.2 time,
        Mesh.Coordinates.sideInner located.2.val selected.2 time) :=
    (congrArg (fun corners : Fin 3 × Fin 3 => SourceEdge.cornerClocks corners.1 corners.2 time)
      native.2).trans (sideCorners_clocks located.2.val selected.2 time)
  let compared := Mesh.Coordinates.FaceQuery.exterior_host_equivalent mesh moves coordinates exterior
    position incoming time unit host hostRead clocks.1 clocks.2 inside.1 inside.2
    hostQuery.val edgeCoordinates samples clockRead
  exact compared.transport
    (congrArg (fun output : GeometricApproximation => (CoherentNamed.ofApproximation output.toApproximation).name)
      (congrArg Prod.snd hostQuery.property)) (Eq.refl _)

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
