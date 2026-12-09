module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed.Endpoints
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.Ring

/-! The exact original boundary clocks of the two outer row-contact corners. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

/-- Closed statement that the outgoing second face's outer corner reads `(1, 1)`. -/
@[expose] public def SecondTargetCornerParametersStatement : Prop :=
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
    (index : Fin G.collar.count)
    (zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1),
    (annularParameters G cap ⟨index, Fin.last (cap.interior + 1)⟩ 0 0 zero zero).val = (1, 1)

set_option cleanup.letToHave false in
/-- The outgoing second face's outer corner reads its original target with fibre one. -/
public theorem second_target_corner_parameters : SecondTargetCornerParametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index zero
  exact (annularParameters_second G cap index 0 0 zero zero).trans
    (show stripParameters 1 0 0 = (1, 1) by
      change (1 - 0 + 0 * 0, 1 - 0) = (1, 1)
      apply Prod.ext <;> ring1)

/-- Closed statement that the final fan's second corner reads `(0, 1)`. -/
@[expose] public def FinalFanSourceCornerParametersStatement : Prop :=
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
    (index : Fin G.collar.count)
    (zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1),
    (annularParameters G cap ⟨index, (Fin.last cap.interior).castSucc⟩ 1 0 one zero).val = (0, 1)

set_option cleanup.letToHave false in
/-- The final fan's second corner reads its original row source with fibre one.

The final fan index retains the first original subdivision child by
the native reversed fan index, and that same child starts at time zero.
-/
public theorem final_fan_source_corner_parameters : FinalFanSourceCornerParametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index zero one
  let polygon := G.polygon
  let collar := G.collar
  let subdivision := cap.subdivisionTail
  let native := (Fin.last cap.interior).rev
  let entry := BoundaryCurve.OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property
    subdivision.indexed.val subdivision.indexed.property (Code.encode index native)
  have read := BoundaryCurve.OuterSubdivision.entryAtCode_indices polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property subdivision.indexed.val subdivision.indexed.property index native
  have nativeZero : native.val = 0 := by
    change cap.interior + 1 - (cap.interior + 1) = 0
    exact Nat.sub_self _
  have first := entry.left_zero (read.2.trans nativeZero)
  have clock : outerTriangleParameters entry.left entry.right 1 0 = (0, 1) :=
    (outerTriangleParameters_left entry.left entry.right 0).trans (by
      rw [first]
      apply Prod.ext <;> ring1)
  exact (annularParameters_fan G cap index (Fin.last cap.interior) 1 0 one zero).trans clock

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
