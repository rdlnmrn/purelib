module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Fin.Family
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularImages.DiagonalParameters
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularImages.Comparison
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FaceQueries
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularFan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularSecond
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularVertices

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Comparison of the retained annular diagonal images

The two original parameter families determine equality on the diagonal.
The saved comparisons consume both original strip image realizations.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace AnnularQuery

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
  {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
  {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- The complete original two-channel diagonal comparison on the same saved face queries. -/
@[expose] def DiagonalImages
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : Type 2 :=
  ImagesAtParameters G G.collar.count G.collar.count_eq
    (fun index outer unit => annularParameters G cap
      ⟨index, (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc⟩ outer 1 unit
        (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (fun index outer unit => annularParameters G cap
      ⟨index, Fin.last (cap.interior + 1)⟩ outer 0 unit
        (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))

/-- Both saved image channels agree on the whole unchanged diagonal of the same actual row.

The final native child pays its exact target clock one internally.
Only the two stored scalar pairs are compared; the original image
comparison consumes both actual saved Preparations and StripCoordinates.
No independently sampled endpoint or inverse output is identified.
-/
def diagonal_images
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : DiagonalImages G cap :=
  images_at_parameters G G.collar.count G.collar.count_eq
    (fun index outer unit => annularParameters G cap
      ⟨index, (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc⟩ outer 1 unit
        (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (fun index outer unit => annularParameters G cap
      ⟨index, Fin.last (cap.interior + 1)⟩ outer 0 unit
        (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    cap.stages.bank (fun index outer unit => diagonal_parameters G cap index outer unit)

end AnnularQuery

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Image comparison at the retained cap diagonal

The original mapped face queries supply the two saved annular images at
the same diagonal point.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace FaceQuery

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
  {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
  {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- The complete original two-channel diagonal comparison on the same saved face queries. -/
@[expose] def DiagonalImages
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : Type 2 :=
  ∀ (index : Fin G.collar.count) (outer : Fraction.Rational)
    (unit : 0 ≤ outer ∧ outer ≤ 1)
    (first : FaceQuery G cap (cap.annularIndex index
      (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc) outer 1 unit
        (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (last : FaceQuery G cap (cap.annularIndex index (Fin.last (cap.interior + 1))) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)),
    let firstImage := (annular G cap index
      (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc outer 1 unit
        (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) first).2.2.image
    let lastImage := (annular G cap index (Fin.last (cap.interior + 1)) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) last).2.2.image
    NamedEquivalent firstImage.1.name lastImage.1.name × NamedEquivalent firstImage.2.name lastImage.2.name

/-- Both channels of the actual returned cap-face queries agree on their complete unchanged diagonal. -/
def diagonal_images
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : DiagonalImages G cap := by
  intro index outer unit first last
  exact AnnularQuery.diagonal_images G cap index outer unit
    (annular G cap index (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc outer 1 unit (show (0 :
      Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) first) (annular G cap index
      (Fin.last (cap.interior + 1)) outer 0 unit (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1
      from ⟨by decide, by decide⟩) last)

universe u

end FaceQuery

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
