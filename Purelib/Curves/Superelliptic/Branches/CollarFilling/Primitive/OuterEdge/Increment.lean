module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.AnnularReadback
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Data.Gaussian.Basic

/-! The signed primitive increment of a native fan outer side at its two saved corner queries. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery

variable
    {sheets : Nat}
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
    {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {stage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}

set_option cleanup.letToHave false in
/-- The original signed outer source increment reads the two annular samples at the supplied observation stage.

The native source uses its first and second corner in that order.
Both values are evaluations of one retained primitive at the original
corner bank's annular queries. The primitive's density stage remains fixed.
-/
public theorem fan_outer_increment_at
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap)
    (sampleStage : Nat)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1) :
    let face := cap.annularIndex index fan.castSucc
    let endpoints := fanOuterCorners G cap queries index fan zeroUnit oneUnit
    (⟨face, 0, 1⟩ : SourceEdge cap.triangles.length).increment (cornerValuesAt G cap primitive queries sampleStage) =
      primitive.value.eval (endpoints.2.2.2.input.sample sampleStage) -
        primitive.value.eval (endpoints.1.2.2.input.sample sampleStage) := by
  intro face endpoints
  have firstParameter := chartParameter_annular G cap index fan.castSucc 0 0 zeroUnit zeroUnit
    (queries face 0) sampleStage
  have lastParameter := chartParameter_annular G cap index fan.castSucc 1 0 oneUnit zeroUnit
    (queries face 1) sampleStage
  let evaluate (point : Canonical) := primitive.value.eval point
  have first := (cornerValuesAt_get G cap primitive queries sampleStage face 0).trans (congrArg evaluate firstParameter)
  have last := (cornerValuesAt_get G cap primitive queries sampleStage face 1).trans (congrArg evaluate lastParameter)
  exact congrArg₂ (fun finish beginning : Canonical => finish - beginning) last first

set_option cleanup.letToHave false in
/-- The original signed outer source increment reads the two same-stage annular samples.

The native source uses its first and second corner in that order.
Both values are evaluations of one retained primitive at the original
corner bank's annular queries.
-/
public theorem fan_outer_increment
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1) :
    let face := cap.annularIndex index fan.castSucc
    let endpoints := fanOuterCorners G cap queries index fan zeroUnit oneUnit
    (⟨face, 0, 1⟩ : SourceEdge cap.triangles.length).increment (cornerValues G cap primitive queries) =
      primitive.value.eval (endpoints.2.2.2.input.sample stage) -
        primitive.value.eval (endpoints.1.2.2.input.sample stage) := by
  intro face endpoints
  have values := cornerValues_at_model_stage G cap (model := model) primitive queries face
  have read := congrArg (fun corners => corners 1 - corners 0) values
  exact read.trans (fan_outer_increment_at G cap (model := model) primitive queries stage index fan
    zeroUnit oneUnit)

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
