module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Exterior
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coordinates
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Approximation.Gaussian.Sequence.Constant
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Equivalence

/-! The ordinary whole-face query and fine signed samples of the same retained annular host. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Sequence
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.BoundaryCurve
namespace RefinedEntry

/-- Transport the same signed samples through a complete retained Entry and orientation equality.

Both the coordinate bank and sample tuple are existing values. Their
original incoming label, local time and named root output are retained.
-/
private def samples_at_exterior
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Geometry.Rational.Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Power.Frame.Preparation.Region.Budget cell clearance degree} {mesh : Mesh budget} (moves : EdgeBank mesh)
    {first last : Entry mesh.vertices} {firstReversed lastReversed : Bool}
    (same : (first, firstReversed) = (last, lastReversed))
    {firstMember : first ∈ moves.entries} {lastMember : last ∈ moves.entries}
    (incoming : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (coordinates : @Entry.Coordinates polynomial baseAmbient degree cell clearance budget mesh first)
    (samples : @Entry.SignedSamples polynomial baseAmbient degree cell clearance budget mesh
      moves first firstMember coordinates firstReversed incoming time unit) :
    (coordinatesAt : @Entry.Coordinates polynomial baseAmbient degree cell clearance budget mesh last) ×
      {actual : @Entry.SignedSamples polynomial baseAmbient degree cell clearance budget mesh
        moves last lastMember coordinatesAt lastReversed incoming time unit //
        (Entry.Samples.value (mesh := mesh) (bank := moves) (member := lastMember)
          (inside := Entry.orientedTime_inside lastReversed unit) actual).name =
        (Entry.Samples.value (mesh := mesh) (bank := moves) (member := firstMember)
          (inside := Entry.orientedTime_inside firstReversed unit) samples).name} := by
  have entryRead := congrArg Prod.fst same
  have directionRead := congrArg Prod.snd same
  cases entryRead
  cases directionRead
  exact ⟨coordinates, samples, rfl⟩

open ParameterPath.SpatialRefinement (FineWords)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

variable {fineSewing : fineExteriors.Sewing} {fineVertices : VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}

/-- The original assembled point query of the same retained child host and ordered whole-face corners. -/
@[expose] public def HostQuery
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retained : CellMeshes.Refinement.Coordinates fine) (assembly : Incidence meshes)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get hostPosition
  CellMeshes.Refinement.Coordinates.SourceQuery fine retained assembly
    (CellMeshes.Refinement.Coordinates.sourceOfHost fine assembly cell host) time unit

/-- Compare both saved ordinary host programs at the same directed child clock.

The base channel reads the same native host span. The root channel
retains the original fine coordinates and signed samples while their
saved exterior occurrence supplies the whole-face comparison.
-/
public def ordinary_host_images
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retained : CellMeshes.Refinement.Coordinates fine) (assembly : Incidence meshes)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : entry.HostQuery spatial words retained assembly time unit)
    (fineCoordinates : entry.FineCoordinates spatial words)
    (fineSamples : entry.FineSamples spatial words fineCoordinates time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.get.input.toApproximation).name
      (Named.exact (entry.hostPoint fine spatial words time)) ×
    NamedEquivalent (CoherentNamed.ofApproximation query.get.geometric.toApproximation).name
      (entry.fineValue fine spatial words fineCoordinates time unit fineSamples).name := by
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get hostPosition
  let word := selected.subdivision
  let position := entry.finePosition spatial words
  let incoming := word.incoming position
  let exterior := fineExteriors.get cell
  let exteriorIndex := word.exteriorPosition position
  have sameIndex : hostPosition = Fin.cast selected.hosts.count_eq.symm position := Fin.ext rfl
  have wordEdge := (congrArg (fun index => (selected.hosts.get index).edge) sameIndex).trans
    (selected.host_edge_at position)
  have sameEntry := word.selected_eq_entryAt position
  have hostEdge : host.edge = (exterior.entryAt exteriorIndex).1.indexedEdge
      (exterior.entryAt exteriorIndex).2 incoming :=
    wordEdge.trans (congrArg (fun move : Entry (fine.mesh cell).vertices × Bool =>
      move.1.indexedEdge move.2 incoming) sameEntry)
  let moved := samples_at_exterior (fine.moves cell) sameEntry
    (firstMember := word.selected_member position) (lastMember := exterior.entryAt_mem exteriorIndex)
    incoming time unit fineCoordinates fineSamples
  let output := CellMeshes.Refinement.Coordinates.sourceOfHost_edge_equivalent fine retained assembly cell exterior
    exteriorIndex incoming time unit host hostEdge query moved.1 moved.2.val
  let point := entry.hostPoint fine spatial words time
  have samplePoint (stage : Nat) : query.get.input.sample stage = point :=
    CellMeshes.Refinement.Coordinates.sourceOfHost_input_sample fine (retained := retained) (assembly := assembly)
      (cell := cell) (host := host) (unit := unit) query stage
  let base := (Name.Exact.exact_toConstantNamed point).trans
    ((Equivalence.approximationEquivalentOfSamplesEq
      (Constant.constantApproximation point) query.get.input.toApproximation
      (fun stage => (samplePoint stage).symm)).toNamed)
  exact ⟨base.symm, output.transport (Eq.refl _) moved.2.property⟩

end RefinedEntry
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
