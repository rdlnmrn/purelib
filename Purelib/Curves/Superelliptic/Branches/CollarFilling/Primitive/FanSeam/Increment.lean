module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.FanSeam
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction

/-! Exact cancellation on the original radial contact of successive annular fan faces. -/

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

/-- `1 - 0` lies in the unit interval. -/
private theorem one_sub_zero_mem_unit :
    0 ≤ 1 - (0 : Fraction.Rational) ∧ 1 - (0 : Fraction.Rational) ≤ 1 :=
  ⟨by decide, by decide⟩

/-- `1 - 1` lies in the unit interval. -/
private theorem one_sub_one_mem_unit :
    0 ≤ 1 - (1 : Fraction.Rational) ∧ 1 - (1 : Fraction.Rational) ≤ 1 :=
  ⟨by decide, by decide⟩

/-- Reversed differences of two equal evaluation pairs cancel to zero. -/
private theorem eval_pair_cancel (f : Canonical → Canonical) {a b a' b' : Canonical}
    (ha : a = a') (hb : b = b') :
    (f a - f b) + (f b' - f a') = 0 := by
  rw [← ha, ← hb]
  ring1

set_option cleanup.letToHave false in
/-- Closed statement that successive retained annular fan primitives cancel on their common signed radial edge. -/
@[expose] public def fan_seam_primitive_cancelStatement : Prop :=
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
    (index : Fin G.collar.count) (fan : Fin cap.interior)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {stage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1),
    let first (time : Fraction.Rational) (unit : 0 ≤ 1 - time ∧ 1 - time ≤ 1) :=
      (prepareAnnular G cap ⟨index, fan.castSucc.castSucc⟩ 1 (1 - time) oneUnit unit).2.2.input.sample stage
    let last (time : Fraction.Rational) (unit : 0 ≤ 1 - time ∧ 1 - time ≤ 1) :=
      (prepareAnnular G cap ⟨index, fan.succ.castSucc⟩ (1 - time) 1 unit oneUnit).2.2.input.sample stage
    let innerUnit : 0 ≤ 1 - (0 : Fraction.Rational) ∧ 1 - (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
    let outerUnit : 0 ≤ 1 - (1 : Fraction.Rational) ∧ 1 - (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
    (primitive.value.eval (first 0 innerUnit) - primitive.value.eval (first 1 outerUnit)) +
      (primitive.value.eval (last 1 outerUnit) - primitive.value.eval (last 0 innerUnit)) = 0

set_option cleanup.letToHave false in
/-- Successive retained annular fan primitives cancel on their common signed radial edge.

The earlier fan's second-to-third side runs from the shared outer point
to the inner anchor. The next fan's third-to-first side runs in reverse.
Both evaluate the same branch primitive at the one original stage.
-/
public theorem fan_seam_primitive_cancel : fan_seam_primitive_cancelStatement :=
  fun {_sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
      _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
      _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
      _blockSizes _blockTotal _blockTotal_eq _block} G {_blockSize_eq} cap index fan
      {_coefficients _rows stage _model} primitive oneUnit =>
    eval_pair_cancel primitive.value.eval
      (fan_seam_input_sample G cap index fan 0 oneUnit one_sub_zero_mem_unit stage)
      (fan_seam_input_sample G cap index fan 1 oneUnit one_sub_one_mem_unit stage)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
