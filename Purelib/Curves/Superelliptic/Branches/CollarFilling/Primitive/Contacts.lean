module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

/-! Signed contact increments of the one synchronized primitive on retained cap faces. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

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
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

/-- The three original corner queries of every native cap face.

Each bounded occurrence is retained with its own original face kind.
The stationary corner clocks select the actual vertex of that face.
-/
@[expose] public def CornerQueries : Type 2 :=
  (face : Fin cap.triangles.length) → (corner : Fin 3) →
    let clocks := SourceEdge.cornerClocks corner corner 0
    let unit := SourceEdge.cornerClocks_unit corner corner
      (show 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
    FaceQuery G cap face clocks.1 clocks.2 unit.1 unit.2

/-- Evaluate one retained primitive at an independently paid corner sample stage.

The model is fixed at its original center stage. Every query is read at
the supplied observation stage, so paying later corner comparisons
does not rebuild the polynomial or its primitive.
-/
public def cornerValuesAt {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (sampleStage : Nat) (face : Fin cap.triangles.length) :
    PrimitiveValues 3 :=
  vectorOfFn fun slot => primitive.value.eval (chartParameter G cap (queries face slot) sampleStage)

/-- Each native corner is evaluated from the same saved query at the requested sample stage. -/
public theorem cornerValuesAt_get {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (sampleStage : Nat)
    (face : Fin cap.triangles.length) (corner : Fin 3) :
    cornerValuesAt G cap primitive queries sampleStage face corner =
      primitive.value.eval (chartParameter G cap (queries face corner) sampleStage) :=
  vectorOfFn_apply (fun slot => primitive.value.eval (chartParameter G cap (queries face slot) sampleStage)) corner

/-- Read every original cap face's three values from one synchronized primitive.

The supplied query table owns the actual annular or inner observations.
The same original density stage supplies the annular samples on every
face and the same dense primitive evaluates all resulting parameters.
-/
public def cornerValues {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (face : Fin cap.triangles.length) : PrimitiveValues 3 :=
  cornerValuesAt G cap primitive queries stage face

/-- The retained value at each original cap corner uses its actual face query. -/
public theorem cornerValues_get {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (face : Fin cap.triangles.length) (corner : Fin 3) :
    cornerValues G cap primitive queries face corner =
      primitive.value.eval (chartParameter G cap (queries face corner) stage) :=
  cornerValuesAt_get G cap primitive queries stage face corner

/-- The default corner table reads the original primitive at its own center stage. -/
public theorem cornerValues_at_model_stage {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (face : Fin cap.triangles.length) :
    cornerValues G cap primitive queries face = cornerValuesAt G cap primitive queries stage face := (rfl)

/-- Opposite native cap source increments cancel at equal reversed samples of any common stage.

Each occurrence uses its own actual original query. Their exact chart
parameters at the supplied observation stage identify the reversed endpoints;
all four readings then come from the same original dense primitive.
-/
public theorem contact_cancel_at {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (sampleStage : Nat) (contact : SourceContact cap.indexed.faces)
    (start : chartParameter G cap (queries contact.right.source contact.right.first) sampleStage =
      chartParameter G cap (queries contact.left.source contact.left.last) sampleStage)
    (finish : chartParameter G cap (queries contact.right.source contact.right.last) sampleStage =
      chartParameter G cap (queries contact.left.source contact.left.first) sampleStage) :
    contact.left.increment (cornerValuesAt G cap primitive queries sampleStage) +
      contact.right.increment (cornerValuesAt G cap primitive queries sampleStage) = 0 := by
  change
    (cornerValuesAt G cap primitive queries sampleStage contact.left.source contact.left.last -
      cornerValuesAt G cap primitive queries sampleStage contact.left.source contact.left.first) +
    (cornerValuesAt G cap primitive queries sampleStage contact.right.source contact.right.last -
      cornerValuesAt G cap primitive queries sampleStage contact.right.source contact.right.first) = 0
  rw [cornerValuesAt_get, cornerValuesAt_get, cornerValuesAt_get, cornerValuesAt_get, start, finish]
  ring1

/-- Opposite native cap source increments cancel at equal reversed chart endpoints.

Each occurrence uses its own actual original query. Their exact chart
parameters at the same retained stage identify the reversed endpoints;
all four readings then come from the same original dense primitive.
-/
public theorem contact_cancel {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (contact : SourceContact cap.indexed.faces)
    (start : chartParameter G cap (queries contact.right.source contact.right.first) stage =
      chartParameter G cap (queries contact.left.source contact.left.last) stage)
    (finish : chartParameter G cap (queries contact.right.source contact.right.last) stage =
      chartParameter G cap (queries contact.left.source contact.left.first) stage) :
    contact.left.increment (cornerValues G cap primitive queries) +
      contact.right.increment (cornerValues G cap primitive queries) = 0 :=
  contact_cancel_at G cap primitive queries stage contact start finish

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
