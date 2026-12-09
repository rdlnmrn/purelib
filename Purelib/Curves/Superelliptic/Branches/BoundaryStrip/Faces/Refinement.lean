module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Readings
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! New outer-subdivision seams compare the same actual saved strip
coordinates and their two image channels. All intermediate geometry uses
the original collar and the unchanged second parameter triangle. -/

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
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

namespace Preparation

open Purelib.Geometry.Rational.Polygon.Collar

namespace StripCoordinate

/-- The exact paired-image comparison on a radial side between consecutive outer subtriangles. -/
@[expose] public def RefinedRadialImages
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 3 :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (index : Fin G.polygon.joinedReadings.length)
    (left middle right time : Fraction.Rational) (_unit : 0 ≤ time ∧ time ≤ 1)
    {firstUnit : 0 ≤ (outerTriangleParameters left middle (1 - time) 1).1 ∧
      (outerTriangleParameters left middle (1 - time) 1).1 ≤ 1}
    {lastUnit : 0 ≤ (outerTriangleParameters middle right 1 (1 - time)).1 ∧
      (outerTriangleParameters middle right 1 (1 - time)).1 ≤ 1}
    (first : Preparation G.polygon index
      (outerTriangleParameters left middle (1 - time) 1).1 firstUnit)
    (last : Preparation G.polygon index
      (outerTriangleParameters middle right 1 (1 - time)).1 lastUnit)
    (firstRetained : StripCoordinate G first (outerTriangleParameters left middle (1 - time) 1).2)
    (lastRetained : StripCoordinate G last (outerTriangleParameters middle right 1 (1 - time)).2),
    NamedEquivalent firstRetained.image.1.name lastRetained.image.1.name ×
      NamedEquivalent firstRetained.image.2.name lastRetained.image.2.name

/-- Consecutive outer subtriangles sew along the same radial parameter line using their actual saved images. -/
public def refined_radial_images
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : RefinedRadialImages G := by
  intro bank index left middle right time unit firstUnit lastUnit first last firstRetained lastRetained
  have parameters := outerTriangleParameters_seam left middle right time
  have firstRead := congrArg Prod.snd (outerTriangleParameters_right left middle time)
  have lastRead := (congrArg Prod.snd parameters).symm.trans firstRead
  have firstFibreUnit := Eq.mpr
    (congrArg (fun value : Fraction.Rational => 0 ≤ value ∧ value ≤ 1) firstRead) unit
  have lastFibreUnit := Eq.mpr
    (congrArg (fun value : Fraction.Rational => 0 ≤ value ∧ value ≤ 1) lastRead) unit
  exact image_equivalent_of_contact G bank index index
    (uUnit := firstUnit) (vUnit := lastUnit) first last
    (outerTriangleParameters left middle (1 - time) 1).2
    (outerTriangleParameters middle right 1 (1 - time)).2 firstFibreUnit lastFibreUnit
    firstRetained lastRetained (.inl ⟨rfl, congrArg Prod.fst parameters⟩) (congrArg Prod.snd parameters)

/-- The exact paired-image comparison between the last outer subtriangle and the unchanged second triangle. -/
@[expose] public def RefinedDiagonalImages
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 3 :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (index : Fin G.polygon.joinedReadings.length)
    (left outer : Fraction.Rational) (_unit : 0 ≤ outer ∧ outer ≤ 1)
    {firstUnit : 0 ≤ (outerTriangleParameters left 1 outer 1).1 ∧
      (outerTriangleParameters left 1 outer 1).1 ≤ 1}
    {lastUnit : 0 ≤ (stripParameters 1 outer 0).1 ∧ (stripParameters 1 outer 0).1 ≤ 1}
    (first : Preparation G.polygon index (outerTriangleParameters left 1 outer 1).1 firstUnit)
    (last : Preparation G.polygon index (stripParameters 1 outer 0).1 lastUnit)
    (firstRetained : StripCoordinate G first (outerTriangleParameters left 1 outer 1).2)
    (lastRetained : StripCoordinate G last (stripParameters 1 outer 0).2),
    NamedEquivalent firstRetained.image.1.name lastRetained.image.1.name ×
      NamedEquivalent firstRetained.image.2.name lastRetained.image.2.name

/-- Outer refinement retains the original diagonal and compares both actual cached image channels there. -/
public def refined_diagonal_images
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : RefinedDiagonalImages G := by
  intro bank index left outer unit firstUnit lastUnit first last firstRetained lastRetained
  have parameters := outerTriangleParameters_diagonal left outer
  have lastFibreUnit := (stripParameters_unit 1 unit
    (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from
      ⟨Basic.le_refl _, by decide⟩)).2
  have firstFibreUnit := Eq.mpr
    (congrArg (fun value : Fraction.Rational => 0 ≤ value ∧ value ≤ 1) (congrArg Prod.snd parameters))
    lastFibreUnit
  exact image_equivalent_of_contact G bank index index
    (uUnit := firstUnit) (vUnit := lastUnit) first last
    (outerTriangleParameters left 1 outer 1).2 (stripParameters 1 outer 0).2 firstFibreUnit lastFibreUnit
    firstRetained lastRetained (.inl ⟨rfl, congrArg Prod.fst parameters⟩) (congrArg Prod.snd parameters)

section OuterSide

variable {square : Geometry.Rational.Box} {outerOverlaps : BranchOverlaps cycle start square}

/-- Both actual outer image channels compare along every retained reversed child side.

The fine host runs at one minus cap time. The original packet reading and
fine signed samples are supplied caches, and the retained child supplies
the only endpoint anchor used by the original local-time comparison.
-/
@[expose] public def RefinedOuterImages
    (G : Collar.SeparatedBalancedPreparation cycle outerOverlaps requested) : Type 2 :=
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
    (prepared : Preparation polygon entry.parent.index
      (entry.right + (entry.left - entry.right) * time) (entry.outer_unit unit))
    (retained : StripCoordinate G prepared 1)
    (fineCoordinates : entry.FineCoordinates spatial words)
    (fineRetained : entry.FineSamples spatial words fineCoordinates (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit)),
    NamedEquivalent retained.image.1.name
      (Named.exact (entry.hostPoint fine spatial words (1 - time))) ×
    NamedEquivalent retained.image.2.name
      (entry.fineValue fine spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit) fineRetained).name

/-- The same saved cap side agrees with both channels of its actual fine signed host-side program.

Only the original outer packet comparison and the same-child local-time
comparison are composed. The unit clock and original prefix sheet come
from the saved child and fine word. No coordinate, point, inverse bank,
packet reading, strip image, host finder or interval word is rebuilt.
-/
public def refined_outer_images
    (G : Collar.SeparatedBalancedPreparation cycle outerOverlaps requested) : RefinedOuterImages G := by
  intro common fine fineExteriors saved entry spatial words retains time unit
    prepared retained fineCoordinates fineRetained
  let packet := outer_packet_images G prepared retained
  let values := entry.equivalent_outer_samples spatial words retains time unit prepared fineCoordinates fineRetained
  have base := entry.outer_host_point spatial words time
  exact ⟨packet.1.transport (Eq.refl _) (congrArg Named.exact base.symm), packet.2.trans values⟩

end OuterSide

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
