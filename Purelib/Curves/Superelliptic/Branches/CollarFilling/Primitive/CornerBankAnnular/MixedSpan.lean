module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.MixedSpan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.MixedSpan
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanEndpoints
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.FanSeam.InnerCorner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Inner
import Purelib.Tactic.Ring

/-! # Mixed spans of the original annular face corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

set_option cleanup.letToHave false in
/-- Statement that the actual outer and inner-start corners of each fan have one local-row span. -/
@[expose] public def fan_corner_mixed_normSqStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1)) (stage : Nat),
    G.retainedPath.sampling.stage ≤ stage →
    let native := cap.annularIndex index fan.castSucc
    let point := fun corner => chartParameter G cap (queries G cap bank native corner) stage
    normSq (point 2 - point 0) ≤ G.mixedSecantScale ^ 2

set_option cleanup.letToHave false in
/-- The actual outer and inner-start corners of each fan have one local-row span.

The saved reversed outer child supplies its original first corner.
The inner anchor reads the original time-zero point of the same row.
-/
public theorem fan_corner_mixed_normSq : fan_corner_mixed_normSqStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap bank index fan stage later
    native point
  let polygon := G.polygon
  let collar := G.collar
  let position := Fin.cast collar.count_eq index
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := by decide
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := by decide
  let first := prepareAnnular G cap ⟨index, fan.castSucc⟩ 0 0 zero zero
  let third := prepareAnnular G cap ⟨index, fan.castSucc⟩ 1 1 one one
  have firstRead : point 0 = first.2.2.input.sample stage :=
    chartParameter_annular G cap bank index fan.castSucc 0 stage
  have thirdRead : point 2 = Collar.innerPoint polygon collar position 0 :=
    (chartParameter_annular G cap bank index fan.castSucc 2 stage).trans
      (AnnularQuery.fan_anchor_sample G cap index fan one third stage)
  have outer := congrArg Prod.snd (AnnularQuery.fan_outer_corner_parameters G cap index fan zero one).1
  have bound := AnnularQuery.AtParameters.outer_inner_start_normSq G position first outer stage later
  exact (congrArg₂ (fun finish start => normSq (finish - start)) thirdRead firstRead).trans_le
    ((Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le bound)

set_option cleanup.letToHave false in
/-- Statement that the second strip face's mixed side uses the same original row span. -/
@[expose] public def second_corner_mixed_normSqStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (index : Fin G.collar.count) (stage : Nat),
    G.retainedPath.sampling.stage ≤ stage →
    let native := cap.annularIndex index (Fin.last (cap.interior + 1))
    let point := fun corner => chartParameter G cap (queries G cap bank native corner) stage
    normSq (point 0 - point 1) ≤ G.mixedSecantScale ^ 2

set_option cleanup.letToHave false in
/-- The second strip face's mixed side uses the same original row span.

Its first corner is the exact original outer finish at fibre one.
Its next corner is the inner time-zero endpoint of that row.
-/
public theorem second_corner_mixed_normSq : second_corner_mixed_normSqStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap bank index stage later
    native point
  let polygon := G.polygon
  let collar := G.collar
  let position := Fin.cast collar.count_eq index
  let face := Fin.last (cap.interior + 1)
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := by decide
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := by decide
  let first := prepareAnnular G cap ⟨index, face⟩ 0 0 zero zero
  let second := prepareAnnular G cap ⟨index, face⟩ 1 0 one zero
  have firstRead : point 0 = first.2.2.input.sample stage :=
    chartParameter_annular G cap bank index face 0 stage
  have secondRead : point 1 = Collar.innerPoint polygon collar position 0 :=
    (chartParameter_annular G cap bank index face 1 stage).trans
      (AnnularQuery.second_inner_sample G cap index 0 one zero second stage)
  have clock := congrArg Prod.snd (annularParameters_second G cap index 0 0 zero zero)
  have fibre : (annularParameters G cap ⟨index, face⟩ 0 0 zero zero).val.2 = 1 :=
    clock.trans (by change (1 : Fraction.Rational) - 0 = 1; ring1)
  have bound := AnnularQuery.AtParameters.outer_inner_start_normSq G position first fibre stage later
  exact (congrArg₂ (fun start finish => normSq (start - finish)) firstRead secondRead).trans_le bound

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
