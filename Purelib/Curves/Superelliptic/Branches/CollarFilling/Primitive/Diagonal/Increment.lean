module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Diagonal
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction

/-! Exact cancellation of the two signed primitive increments on an original annular row diagonal. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

/-- Reversed differences of two equal evaluation pairs cancel to zero. -/
private theorem eval_pair_cancel (f : Canonical → Canonical) {a b a' b' : Canonical}
    (ha : a = a') (hb : b = b') :
    (f a - f b) + (f b' - f a') = 0 := by
  rw [← ha, ← hb]
  ring1

set_option cleanup.letToHave false in
/-- Closed statement that the first fan and unchanged second face cancel along their common signed diagonal. -/
@[expose] public def diagonal_primitive_cancelStatement : Prop :=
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
    {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {stage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1),
    let fan := (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc
    let second := Fin.last (cap.interior + 1)
    let first (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
      (prepareAnnular G cap ⟨index, fan⟩ time 1 unit oneUnit).2.2.input.sample stage
    let last (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
      (prepareAnnular G cap ⟨index, second⟩ time 0 unit zeroUnit).2.2.input.sample stage
    (primitive.value.eval (first 0 zeroUnit) - primitive.value.eval (first 1 oneUnit)) +
      (primitive.value.eval (last 1 oneUnit) - primitive.value.eval (last 0 zeroUnit)) = 0

set_option cleanup.letToHave false in
/-- The original first fan and unchanged second face cancel along their common signed diagonal.

The fan side runs from corner two to corner zero. The second side runs
from corner zero to corner one. Each uses the canonical retained query
at the same model stage and evaluates the same branch primitive.
-/
public theorem diagonal_primitive_cancel : diagonal_primitive_cancelStatement :=
  fun {_sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
      _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
      _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
      _blockSizes _blockTotal _blockTotal_eq _block} G {_blockSize_eq} cap index
      {_coefficients _rows stage _model} primitive zeroUnit oneUnit =>
    eval_pair_cancel primitive.value.eval
      (diagonal_input_sample G cap index 0 zeroUnit oneUnit zeroUnit stage)
      (diagonal_input_sample G cap index 1 oneUnit oneUnit zeroUnit stage)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
