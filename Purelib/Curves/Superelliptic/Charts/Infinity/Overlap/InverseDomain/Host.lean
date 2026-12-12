module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Inverse.Domain
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Geometry.Rational.Box.Segment

/-! # Ordinary mesh host queries in a retained component inverse domain -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.AtCoordinates.Inverse.Domain

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Branches
open Neighborhoods.BranchGrid
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {sheets : Nat} {curve : Curve sheets} {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {sourceNeighborhood : Power.Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}
  {coordinates : Power.Track.Neighborhood.Coordinates sourceNeighborhood}
  {point : Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero}
  {region : AtCoordinates curve coordinates anchor} {inverse : Inverse region}

variable {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : neighborhoods.BranchGrid higher} {faces : PuncturedFaces bank}
  {frames : Power.Grid.FrameBank bank.grid curve.rootDegree} {edges : Power.Grid.EdgeBank frames}
  {cells : faces.CellMeshes edges} {depth : Nat} {refined : Refinement cells depth}
  {exteriors : Exteriors refined} {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {retained : Coordinates refined} {assembly : Incidence meshes}
  {cell : Fin faces.regulars.length} {edge : OrientedEdge (refined.mesh cell).vertices.count}
  {host : LiftedWord.HostEntry (refined.mesh cell) edge}
  {time : Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- The retained inverse domain contains every sample of the original signed host input.

The two actual host vertices lie in the same saved affine square. The
original native source query reads their signed segment at its own clock.
-/
public theorem host_input_inside (domain : Domain inverse)
    (query : Coordinates.SourceQuery refined retained assembly (Coordinates.sourceOfHost refined assembly cell host)
      time unit)
    (first : domain.box.Contains ((refined.mesh cell).vertices.coordinate host.edge.start))
    (last : domain.box.Contains ((refined.mesh cell).vertices.coordinate host.edge.finish)) :
    ∀ stage, domain.box.Contains (query.get.input.sample stage) :=
  fun stage => (congrArg domain.box.Contains (Coordinates.sourceOfHost_input_sample refined query stage)).mpr
    (Box.contains_line first last unit)

/-- Read both charts on the identical input of the original directed host query.

The retained inverse domain provides both cache families and their affine
base and root agreements on that input. The host's exact endpoints suffice
for containment at every numerical stage of its original clock.
-/
public def prepareHost (domain : Domain inverse)
    (query : Coordinates.SourceQuery refined retained assembly (Coordinates.sourceOfHost refined assembly cell host)
      time unit)
    (first : domain.box.Contains ((refined.mesh cell).vertices.coordinate host.edge.start))
    (last : domain.box.Contains ((refined.mesh cell).vertices.coordinate host.edge.finish)) :
    domain.Prepared query.get.input (domain.host_input_inside query first last) :=
  domain.prepare query.get.input (domain.host_input_inside query first last)

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.AtCoordinates.Inverse.Domain
