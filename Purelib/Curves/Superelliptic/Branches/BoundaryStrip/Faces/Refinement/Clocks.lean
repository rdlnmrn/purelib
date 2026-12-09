module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Refinement
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Readings
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates

/-! # Original strip images at the refined outer side's exact clocks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Rational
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

namespace Preparation

open Purelib.Geometry.Rational.Polygon.Collar

namespace StripCoordinate

/-- Compare the actual strip image on the outer side after reading its original clocks.

The supplied index and parameter equalities change only the dependent
type of the same packet preparation and strip coordinate. The same fine
samples remain indexed by the retained child and its reverse clock.
-/
@[expose] public def RefinedOuterImagesAt
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 2 :=
  let path := G.retainedPath
  let polygon := G.polygon
  ∀ {common : Nat}
    {fine : PuncturedFaces.CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (_retains : PuncturedFaces.CellMeshes.Refinement.Retains refined fine)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (packetIndex : Fin polygon.joinedReadings.length)
    (parameters : Fraction.Rational × Fraction.Rational)
    (packetUnit : 0 ≤ parameters.1 ∧ parameters.1 ≤ 1)
    (prepared : Preparation polygon packetIndex parameters.1 packetUnit)
    (retained : StripCoordinate G prepared parameters.2)
    (_indexRead : packetIndex = entry.parent.index)
    (_parameterRead : parameters = (entry.right + (entry.left - entry.right) * time, 1))
    (fineCoordinates : entry.FineCoordinates spatial words)
    (fineRetained : entry.FineSamples spatial words fineCoordinates (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit)),
    NamedEquivalent retained.image.1.name
      (Named.exact (entry.hostPoint fine spatial words (1 - time))) ×
    NamedEquivalent retained.image.2.name
      (entry.fineValue fine spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit) fineRetained).name

/-- Apply the original refined comparison through the saved index and the same two scalar clocks. -/
public def refined_outer_images_at
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : RefinedOuterImagesAt G := by
  intro common fine fineExteriors saved entry spatial words retains time unit
    packetIndex parameters packetUnit prepared retained indexRead parameterRead fineCoordinates fineRetained
  subst packetIndex
  subst parameters
  exact refined_outer_images G entry spatial words retains time unit prepared retained fineCoordinates fineRetained

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
