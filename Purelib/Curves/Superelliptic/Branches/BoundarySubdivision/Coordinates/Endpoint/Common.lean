module

import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Endpoint
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Compare the saved fine start in its common vertex bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Framed (ChartDomains)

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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
  {polygon : Polygon path}

namespace RefinedEntry

variable {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

set_option cleanup.letToHave false in
/-- Carry the two actual signed zero-clock image comparisons to the same common-bank start.

The original directed host and incoming sheet retain their values.
The same fine vertex is read through its existing common identification.
-/
public def compare_hostStart
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {fineSewing : fineExteriors.Sewing} {fineVertices : CellMeshes.Refinement.VertexBank fine}
    (fineIdentified : fineSewing.Vertices fineVertices)
    (coordinates : entry.FineCoordinates spatial words)
    (unit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (samples : entry.FineSamples spatial words coordinates 0 unit)
    {baseName rootName : Named}
    (compared : NamedEquivalent baseName (Named.exact (entry.hostPoint fine spatial words 0)) ×
      NamedEquivalent rootName (entry.fineValue fine spatial words coordinates 0 unit samples).name) :
    let vertex := entry.commonEndpoint spatial words fineIdentified false
    NamedEquivalent baseName (Named.exact (fineVertices.coordinate vertex)) ×
      NamedEquivalent rootName (fineVertices.value vertex).name := by
  intro vertex
  let selected := words.get (row polygon entry.parent.index)
  let face := (boundary.occurrence selected.source.position).face
  let startVertex := entry.hostStart spatial words
  have commonRead : vertex = fineIdentified.cellMap face startVertex :=
    entry.commonEndpoint_eq spatial words fineIdentified false
  let base := (fine.mesh face).vertices.coordinate startVertex
  have baseRead : entry.hostPoint fine spatial words 0 = base := entry.hostPoint_zero spatial words
  have mappedBase : base = fineVertices.coordinate vertex :=
    (fineIdentified.cellMap_coordinate face startVertex).trans
      (congrArg fineVertices.coordinate commonRead.symm)
  let fineComparison := entry.fineValue_zero_equivalent spatial words coordinates unit samples
  let commonComparison := fineIdentified.cellMap_value face startVertex
  have commonName := congrArg (fun v => (fineVertices.value v).name) commonRead.symm
  exact ⟨compared.1.transport rfl (congrArg Named.exact (baseRead.trans mappedBase)),
    (compared.2.trans fineComparison).trans (commonComparison.transport rfl commonName)⟩

set_option cleanup.letToHave false in
/-- Compose the same signed start comparison for each pair of retained fine samples. -/
@[inline] public def compare_hostStart_samples
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {fineSewing : fineExteriors.Sewing} {fineVertices : CellMeshes.Refinement.VertexBank fine}
    (fineIdentified : fineSewing.Vertices fineVertices)
    (unit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    {baseName rootName : Named}
    (compared : ∀ (coordinates : entry.FineCoordinates spatial words)
      (samples : entry.FineSamples spatial words coordinates 0 unit),
      NamedEquivalent baseName (Named.exact (entry.hostPoint fine spatial words 0)) ×
        NamedEquivalent rootName (entry.fineValue fine spatial words coordinates 0 unit samples).name) :
    ∀ (coordinates : entry.FineCoordinates spatial words)
      (_samples : entry.FineSamples spatial words coordinates 0 unit),
    let vertex := entry.commonEndpoint spatial words fineIdentified false
    NamedEquivalent baseName (Named.exact (fineVertices.coordinate vertex)) ×
      NamedEquivalent rootName (fineVertices.value vertex).name :=
  fun coordinates samples =>
    entry.compare_hostStart spatial words fineIdentified coordinates unit samples (compared coordinates samples)

end RefinedEntry

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
