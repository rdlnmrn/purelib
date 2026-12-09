module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Points
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Points
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Data.Fin
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Rat.Fraction
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! The retained old vertex images and original saved new outer-point
images give one total label assignment on the same refined strip bank.
Only bounded label dispatch and original stored-image readers are used. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin (addCases addCases_left addCases_right)
open Purelib.Data.Fin.Product
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Mesh
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.OuterSubdivision.NewOuterPoints

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- Assign the same saved paired image to every retained or newly introduced refined-strip vertex label.

The supplied count and interior count are actual numerical values shared
by both bounded dispatches. Old outer and inner labels read the original
VertexPoints spines. A new label is already the original row-major code
for pointAtCode, so its branch reads the same saved point directly,
including when the new block is empty. No program or coordinate is prepared.
-/
public def vertexImages (polygon : Polygon path) {directions : polygon.CornerDirections}
    {collar : Collar polygon directions} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) →
    CoherentNamed × CoherentNamed :=
  let originalCount := count
  let interiorCount := interior
  let oldSize := 2 * originalCount
  let addedSize := interiorCount * originalCount
  let readOld := fun vertex : Fin oldSize =>
    addCases
      (fun index : Fin originalCount => old.outerImage (Fin.cast count_eq index))
      (fun index : Fin originalCount => old.innerImage (Fin.cast count_eq index))
      (Fin.cast (Nat.two_mul originalCount) vertex)
  let readNew := fun code : Fin addedSize =>
    (pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points code).2.image
  fun vertex => addCases (leftSize := oldSize) (rightSize := addedSize) readOld readNew vertex

/-- Every retained original label uses precisely the old outer/inner saved-image dispatch. -/
public theorem vertexImages_retained (polygon : Polygon path) {directions : polygon.CornerDirections}
    {collar : Collar polygon directions} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (vertex : Fin (2 * count)) :
    vertexImages polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
        (IndexedQuadrilaterals.retainVertex interior vertex) =
      addCases
        (fun index : Fin count => old.outerImage (Fin.cast count_eq index))
        (fun index : Fin count => old.innerImage (Fin.cast count_eq index))
        (Fin.cast (Nat.two_mul count) vertex) := by
  unfold vertexImages
  have same : IndexedQuadrilaterals.retainVertex interior vertex =
      Fin.castAdd (interior * count) vertex := by
    apply Fin.ext
    rfl
  exact (congrArg (fun index : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) =>
    (addCases _ _ index : CoherentNamed × CoherentNamed)) same).trans (addCases_left _ _ vertex)

/-- A retained original outer label reads the same supplied EndpointBank source's stored paired image. -/
public theorem vertexImages_outer (polygon : Polygon path) {directions : polygon.CornerDirections}
    {collar : Collar polygon directions} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (index : Fin count) :
    vertexImages polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
        (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)) =
      old.outerImage (Fin.cast count_eq index) := by
  let readOuter := fun position : Fin count => old.outerImage (Fin.cast count_eq position)
  let readInner := fun position : Fin count => old.innerImage (Fin.cast count_eq position)
  have same : Fin.cast (Nat.two_mul count) (IndexedQuadrilaterals.outerIndex index) =
      Fin.castAdd count index := by
    apply Fin.ext
    rfl
  exact (vertexImages_retained polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
    (IndexedQuadrilaterals.outerIndex index)).trans
      ((congrArg (fun vertex => addCases readOuter readInner vertex) same).trans
        (addCases_left readOuter readInner index))

/-- A retained original inner label reads the same original saved Cap.Point paired image. -/
public theorem vertexImages_inner (polygon : Polygon path) {directions : polygon.CornerDirections}
    {collar : Collar polygon directions} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (index : Fin count) :
    vertexImages polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
        (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.innerIndex index)) =
      old.innerImage (Fin.cast count_eq index) := by
  let readOuter := fun position : Fin count => old.outerImage (Fin.cast count_eq position)
  let readInner := fun position : Fin count => old.innerImage (Fin.cast count_eq position)
  have same : Fin.cast (Nat.two_mul count) (IndexedQuadrilaterals.innerIndex index) =
      Fin.natAdd count index := by
    apply Fin.ext
    rfl
  exact (vertexImages_retained polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
    (IndexedQuadrilaterals.innerIndex index)).trans
      ((congrArg (fun vertex => addCases readOuter readInner vertex) same).trans
        (addCases_right readOuter readInner index))

/-- An appended code reads the identical saved new point without decoding its row or child position. -/
public theorem vertexImages_code (polygon : Polygon path) {directions : polygon.CornerDirections}
    {collar : Collar polygon directions} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (code : Fin (interior * count)) :
    vertexImages polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
        (Fin.natAdd (2 * count) code) =
      (pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points code).2.image := by
  unfold vertexImages
  exact addCases_right _ _ code

/-- Each original row/native-child middle label reads that exact retained new point's paired image. -/
public theorem vertexImages_outerMiddle (polygon : Polygon path) {directions : polygon.CornerDirections}
    {collar : Collar polygon directions} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (index : Fin count) (child : Fin interior) :
    vertexImages polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
        (IndexedQuadrilaterals.outerMiddle index child) =
      (pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
        (Code.encode index child)).2.image := by
  have same : IndexedQuadrilaterals.outerMiddle index child =
      Fin.natAdd (2 * count) (Code.encode index child) := by
    apply Fin.ext
    rfl
  exact (congrArg (vertexImages polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old)
    same).trans
      (vertexImages_code polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old
        (Code.encode index child))

end ParameterPath.Polygon.BoundaryCurve.OuterSubdivision.NewOuterPoints

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
