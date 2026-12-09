module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularReadings

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Scalar readbacks of the original annular fan

The original native child determines both saved coefficients and the
exact affine point of its fan triangle.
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

/-- Exact coefficient readback of a saved annular fan. -/
@[expose] def FanParametersReadback : Prop :=
  ∀ {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : AnnularQuery G cap ⟨index, fan.castSucc⟩ outer inner outerUnit innerUnit),
    let subdivision := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Code.encode index fan.rev)
    parameters G cap query = outerTriangleParameters entry.left entry.right outer inner

/-- An actual saved fan query retains the original affine parameter triangle on its same saved clocks. -/
theorem fan_parameters : FanParametersReadback := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
    blockTotal blockTotal_eq block G blockSize_eq cap index fan outer inner outerUnit innerUnit query
  exact (congrArg Subtype.val query.1.property).trans
      (annularParameters_fan G cap index fan outer inner outerUnit innerUnit)

/-- Exact affine point readback of a saved annular fan. -/
@[expose] def FanPointReadback : Prop :=
  ∀ {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : AnnularQuery G cap ⟨index, fan.castSucc⟩ outer inner outerUnit innerUnit),
    let subdivision := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Code.encode index fan.rev)
    (⟨(parameters G cap query).1, (parameters G cap query).2⟩ : Canonical) =
      Affine.Triangle.point ⟨entry.right, 1⟩ ⟨entry.left, 1⟩ ⟨0, 0⟩ outer inner

/-- The same saved fan query is exactly its nested affine parameter-triangle reading. -/
theorem fan_point : FanPointReadback := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
    blockTotal blockTotal_eq block G blockSize_eq cap index fan outer inner outerUnit innerUnit query
  exact (congrArg (fun pair : Fraction.Rational × Fraction.Rational => (⟨pair.1, pair.2⟩ : Canonical))
      (fan_parameters G cap index fan outer inner outerUnit innerUnit query)).trans
        (outerTriangleParameters_point _ _ outer inner)

end AnnularQuery

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
