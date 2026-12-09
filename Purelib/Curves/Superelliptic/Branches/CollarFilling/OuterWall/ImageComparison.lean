module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Parameters
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Refinement.Clocks
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Data.Fin.Product.Code
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates

/-! # Annular fan image comparison type -/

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

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

/-- Both saved outer fan images compare to those of the same original fine host.

The bounded native fan chooses the same saved child, including its source
row, signed host and incoming sheet. The fine samples are supplied at
`1 - time` in its original edge bank.
-/
@[expose] def FanOuterImages : Type 3 :=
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
    (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (query : AnnularQuery G cap ⟨index, fan.castSucc⟩ time 0 unit zeroUnit)
    (_retains : CellMeshes.Refinement.Retains refined fine),
    let polygon := G.polygon
    let collar := G.collar
    let subdivision := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Code.encode index fan.rev)
    let spatial := subdivision.spatial
    let words := subdivision.words
    ∀ (fineCoordinates : entry.FineCoordinates spatial words)
      (fineRetained : entry.FineSamples spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit)),
    NamedEquivalent (image G cap query).1.name
      (Named.exact (entry.hostPoint fine spatial words (1 - time))) ×
    NamedEquivalent (image G cap query).2.name
      (entry.fineValue fine spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit) fineRetained).name

set_option cleanup.letToHave false in
/-- The original annular terminal images compare to the selected fine common-bank vertex. -/
@[expose] public def OuterFinishImages : Type 3 :=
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
    (unit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (query : AnnularQuery G cap ⟨index, fan.castSucc⟩ 1 0 unit zeroUnit)
    (_retains : CellMeshes.Refinement.Retains refined fine),
    let polygon := G.polygon
    let collar := G.collar
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    let spatial := outer.spatial
    let words := outer.words
    ∀ (coordinates : entry.FineCoordinates spatial words)
      (_samples : entry.FineSamples spatial words coordinates 0
        (EdgeBank.Entry.orientedTime_inside true unit)),
    let vertex := entry.commonEndpoint spatial words fineIdentified false
    NamedEquivalent (image G cap query).1.name (Named.exact (fineVertices.coordinate vertex)) ×
      NamedEquivalent (image G cap query).2.name (fineVertices.value vertex).name

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
