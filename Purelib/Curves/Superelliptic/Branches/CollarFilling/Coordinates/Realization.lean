module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels

section

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Complete geometric readbacks of the original second annular face.
The exact Pi views keep the original cap and query domains abstract until
one retained cap is selected; no image or parameter query is prepared. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

variable {sheets : Nat} {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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

/-- The unchanged original second face has its saved labels and exact parameter triangle.

The original cyclic successor and final native child are read from the
same cap. Exposing this exact function type permits its original curried
queries without adding any data or certificate.
-/
@[expose] def SecondVertexParameters
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    : Prop :=
    ∀ (index : Fin G.collar.count) (outer inner : Fraction.Rational)
      (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
      (query : AnnularQuery G cap ⟨index, Fin.last (cap.interior + 1)⟩ outer inner outerUnit innerUnit),
    let subdivision := cap.subdivisionTail
    let positive := G.polygon.joinedReadings_pos.trans_eq
      G.collar.count_eq.symm
    let next := Fin.Cyclic.Successor.cyclicSuccessor positive index
    let entry := BoundaryCurve.OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Fin.Product.Code.encode index (Fin.last cap.interior))
    cap.indexed.faces (cap.annularIndex index (Fin.last (cap.interior + 1))) =
      ⟨cap.labelLift (Fin.castAdd G.collar.count
          (entry.commonEndpoint subdivision.spatial subdivision.words fineIdentified true)),
        cap.labelLift (Fin.natAdd fineVertices.count index),
        cap.labelLift (Fin.natAdd fineVertices.count next)⟩ ∧
      (⟨(AnnularQuery.parameters G cap query).1, (AnnularQuery.parameters G cap query).2⟩ : Gaussian.Basic.Canonical) =
        Geometry.Rational.Affine.Triangle.point (⟨1, 1⟩ : Gaussian.Basic.Canonical) ⟨0, 0⟩ ⟨1, 0⟩ outer inner

/-- Closed statement reading the unchanged second face's original labels and saved parameter point. -/
@[expose] def SecondVertexParametersStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (_retains : CellMeshes.Refinement.Retains refined fine)
    (_embedded : G.polygon.Embedded), SecondVertexParameters G cap

/-- Read the unchanged second face's original labels and saved parameter point. -/
theorem second_vertex_parameters : SecondVertexParametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap retains embedded
    index outer inner outerUnit innerUnit query
  exact ⟨(cap.indexed_annular_face index (Fin.last (cap.interior + 1))).trans
    (cap.second_vertices retains embedded index),
    AnnularQuery.second_point G cap index outer inner outerUnit innerUnit query⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

end

section

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Complete geometric readbacks of the same original annular queries.
The exact Pi views keep the original cap and query domains abstract until
one retained cap is selected; no image or parameter query is prepared. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

variable {sheets : Nat} {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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

/-- Every original annular fan has its saved labelled face and exact parameter triangle.

This exact function type quantifies over the original bounded row, fan,
clocks and saved query. Its body is exposed so curried clients retain
those original domains after one cap has been selected.
-/
@[expose] def FanVertexParameters
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    : Prop :=
    ∀ (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
      (outer inner : Fraction.Rational)
      (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
      (query : AnnularQuery G cap ⟨index, fan.castSucc⟩ outer inner outerUnit innerUnit),
    let subdivision := cap.subdivisionTail
    let entry := BoundaryCurve.OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Fin.Product.Code.encode index fan.rev)
    cap.indexed.faces (cap.annularIndex index fan.castSucc) =
      ⟨cap.labelLift (Fin.castAdd G.collar.count
          (entry.commonEndpoint subdivision.spatial subdivision.words fineIdentified true)),
        cap.labelLift (Fin.castAdd G.collar.count
          (entry.commonEndpoint subdivision.spatial subdivision.words fineIdentified false)),
        cap.labelLift (Fin.natAdd fineVertices.count index)⟩ ∧
      (⟨(AnnularQuery.parameters G cap query).1, (AnnularQuery.parameters G cap query).2⟩ : Gaussian.Basic.Canonical) =
        Geometry.Rational.Affine.Triangle.point ⟨entry.right, 1⟩ ⟨entry.left, 1⟩ ⟨0, 0⟩ outer inner

/-- Statement that every saved fan's labelled face and parameter point are read from the original cap. -/
@[expose] def fan_vertex_parametersStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq),
    CellMeshes.Refinement.Retains refined fine →
    G.polygon.Embedded →
    FanVertexParameters G cap

/-- Read every saved fan's labelled face and parameter point from the original cap.

The actual refinement retention and polygon embeddedness justify the
original label readback; the original saved query supplies its parameter
point. The complete function is produced before either is specialized.
-/
theorem fan_vertex_parameters : fan_vertex_parametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap retains embedded
    index fan outer inner outerUnit innerUnit query
  exact ⟨(cap.indexed_annular_face index fan.castSucc).trans
    (cap.fan_vertices retains embedded index fan),
    AnnularQuery.fan_point G cap index fan outer inner outerUnit innerUnit query⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

end
