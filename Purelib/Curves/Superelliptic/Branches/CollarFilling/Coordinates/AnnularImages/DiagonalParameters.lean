module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed.Endpoints
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! The final native child clock of the retained original annular subdivision. -/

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

/-- Closed statement that the saved final native child has exact original local target clock one. -/
@[expose] def FinalEntryRightStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count),
    let subdivision := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Code.encode index (Fin.last cap.interior))
    entry.right = 1

/-- The same saved final native child has exact original local target clock one. -/
theorem final_entry_right : FinalEntryRightStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index
  let polygon := G.polygon
  let collar := G.collar
  let subdivision := cap.subdivisionTail
  let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property
    subdivision.indexed.val subdivision.indexed.property (Code.encode index (Fin.last cap.interior))
  have indices := OuterSubdivision.entryAtCode_indices polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property subdivision.indexed.val subdivision.indexed.property
    index (Fin.last cap.interior)
  have countRead : entry.parent.count = cap.interior + 1 :=
    (entry.parent.count_eq.trans
      ((congrArg List.length entry.parent.children_eq).trans
        (Subdivision.dyadicEdges_length _ _ _))).trans cap.stages.interior.property.symm
  have final : entry.index.val + 1 = entry.parent.count :=
    (congrArg (fun value : Nat => value + 1) indices.2).trans countRead.symm
  exact entry.right_one final

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! Scalar readbacks for the retained annular diagonal. -/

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

/-- Closed statement that the two saved unit parameter pairs agree along the unchanged row diagonal. -/
@[expose] def DiagonalParametersStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (outer : Fraction.Rational)
    (unit : 0 ≤ outer ∧ outer ≤ 1),
    (annularParameters G cap
      ⟨index, (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc⟩ outer 1 unit
        (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)).val =
    (annularParameters G cap ⟨index, Fin.last (cap.interior + 1)⟩ outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)).val

/-- The two saved unit parameter pairs agree along the unchanged row diagonal. -/
theorem diagonal_parameters : DiagonalParametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index outer unit
  let subdivision := cap.subdivisionTail
  let polygon := G.polygon
  let collar := G.collar
  let fan : Fin (cap.interior + 1) := ⟨0, Nat.succ_pos cap.interior⟩
  let select := fun native : Fin (cap.interior + 1) => OuterSubdivision.entryAtCode polygon
    collar.count collar.count_eq (cap.interior + 1) cap.stages.interior.property
    subdivision.indexed.val subdivision.indexed.property (Code.encode index native)
  have reversed : fan.rev = Fin.last cap.interior := Fin.ext rfl
  have rightRead : (select fan.rev).right = (select (Fin.last cap.interior)).right :=
    congrArg (fun native : Fin (cap.interior + 1) => (select native).right) reversed
  have rightOne : (select fan.rev).right = 1 :=
    rightRead.trans (final_entry_right G cap index)
  have firstRead := (annularParameters_fan G cap index fan outer 1 unit
    (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)).trans
      (congrArg (fun right => outerTriangleParameters (select fan.rev).left right outer 1) rightOne)
  have lastRead := annularParameters_second G cap index outer 0 unit
    (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
  have same :=
    firstRead.trans ((outerTriangleParameters_diagonal (select fan.rev).left outer).trans lastRead.symm)
  exact same

end AnnularQuery

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
