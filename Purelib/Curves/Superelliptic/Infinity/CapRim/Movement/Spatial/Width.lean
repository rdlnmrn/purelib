module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Movement
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement.Total
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Dyadic
import Purelib.Tactic.Ring

/-! # A common dyadic width for the original capped rim motion -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength coordinateLength_nonnegative)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.DyadicCount (dyadic_count_cancel)
open Purelib.Approximation.Rational.Budget.Aggregate (perTerm perTerm_positive count_mul_perTerm_lt)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct natCast_lt_direct)
open Purelib.Algebra.FiniteSum.Fin.Rational (entry_le_sum)
open ComponentPoint.NativeSteps.Chords (movementRate)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Each original source's radius-normalized movement rate is nonnegative. -/
private theorem movementRate_nonnegative (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) : 0 ≤ movementRate grid source := by
  have factor : 0 ≤ (64 : Rational) := by decide +kernel
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct factor (Field.inv_pos_direct grid.framed.bank.radius_positive).le)
    (coordinateLength_nonnegative _)

/-- The entire original frame rate bounds every one of its original signed sources. -/
private theorem movementRate_le (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) : movementRate grid source ≤ 512 :=
  (entry_le_sum (movementRate grid) (movementRate_nonnegative grid) source).trans_eq (sum_movementRate grid)

/-- Bound one squared normalized movement charge by the whole original frame rate. -/
private theorem widthCharge_le (rate width : Rational) (minimum : Nat)
    (nonnegative : 0 ≤ rate) (bounded : rate ≤ 512)
    (small : width ^ 2 ≤ quarterRadius (1 : Rational) minimum) :
    (2 * (rate * width)) ^ 2 ≤ quarterRadius ((1024 : Rational) ^ 2) minimum := by
  have two : 0 ≤ (2 : Rational) := by decide
  have scaled : 2 * rate ≤ 1024 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded two).trans_eq (by decide +kernel)
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct two nonnegative) scaled 2
  have product := Arithmetic.mul_le_mul_direct squared small
    (Arithmetic.sq_nonneg_direct width) (Arithmetic.sq_nonneg_direct (1024 : Rational))
  have factor : (2 * (rate * width)) ^ 2 = (2 * rate) ^ 2 * width ^ 2 := by ring1
  exact factor.trans_le (product.trans_eq (by
    simp only [quarterRadius_eq_mul_pow]
    ring1))

set_option cleanup.letToHave false in
/-- Every original fine rim source obeys the same quadratic depth bound.

The width is read from its actual certified dyadic child and its original
coarse source supplies the movement rate. The original whole-frame rate
bounds each such source without selecting or reordering any positions.
-/
@[expose] public def FineRimSpatialChargeDepthBound : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (fineSource : Fin attached.2.1.positions.length)
    (minimum : Nat) (_enough : minimum ≤ fine.1),
    fineRimSpatialCharge (attached := attached) sameOrdinary intervals intervalsRead fineSource ^ 2 ≤
      quarterRadius ((1024 : Rational) ^ 2) minimum

set_option cleanup.letToHave false in
/-- The original signed source charge satisfies the common depth bound. -/
public theorem fineRimSpatialCharge_sq_le : FineRimSpatialChargeDepthBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead fineSource minimum enough
  let child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) :=
    rimChildSource grid (source := source) (domains := domains) (prepared := prepared) (realized := realized)
      (collars := collars) (fine := fine) (fineRealized := fineRealized) (caps := caps) (attached := attached)
      sameOrdinary fineSource
  let size := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
  let position := Fin.cast size.symm child.2
  let edge := intervals.get position
  let width := edge.right.parameter - edge.left.parameter
  let rate := movementRate grid child.1
  have originalMember : edge ∈ intervals := List.getElem_mem position.isLt
  have member : edge ∈ Subdivision.dyadicEdges fine.1 .first .last :=
    Eq.mp (congrArg (fun entries => edge ∈ entries) intervalsRead) originalMember
  have widths : width ^ 2 ≤ quarterRadius (1 : Rational) minimum :=
    Subdivision.dyadicEdges_width_le fine.1 minimum enough .first .last (by decide) edge member
  have rateNonnegative : 0 ≤ rate := movementRate_nonnegative grid child.1
  have rateBound : rate ≤ 512 := movementRate_le grid child.1
  have same : fineRimSpatialCharge (attached := attached) sameOrdinary intervals intervalsRead fineSource =
      2 * (rate * width) := rfl
  exact (congrArg (fun value : Rational => value ^ 2) same).trans_le
    (widthCharge_le rate width minimum rateNonnegative rateBound widths)

/-- Two original local tail allowances decay with the dyadic depth of their retained count. -/
private theorem countTail_le (depth count : Nat) (many : 2 ^ depth ≤ count) :
    2 * perTerm (1 / 2) count ≤ quarterRadius 1 depth := by
  let dyadic : Rational := ((2 ^ depth : Nat) : Rational)
  let n : Rational := count
  let allowance := perTerm (1 / 2) count
  have positive : 0 < allowance := perTerm_positive (by decide) count
  have dyadicPositive : 0 < dyadic := natCast_lt_direct (Nat.pow_pos (by decide))
  have countLe : dyadic ≤ n := natCast_le_direct many
  have dbl : (2 : Rational) * (n * (n * allowance)) < 1 :=
    (Arithmetic.mul_lt_mul_of_pos_left_direct
      (show (0 : Rational) < 2 by decide)
      (count_mul_perTerm_lt (by decide : (0 : Rational) < 1 / 2) count)).trans_eq
      (show 2 * (1 / 2 : Rational) = 1 by decide)
  have intermediate : dyadic * (dyadic * allowance) ≤ n * (n * allowance) :=
    Arithmetic.mul_le_mul_direct countLe
      (Arithmetic.mul_le_mul_of_nonneg_right_direct countLe positive.le)
      (Arithmetic.mul_nonneg_direct dyadicPositive.le positive.le) (dyadicPositive.le.trans countLe)
  have twice : (2 * allowance) * dyadic * dyadic ≤ (quarterRadius 1 depth * dyadic) * dyadic := by
    calc
      _ = 2 * (dyadic * (dyadic * allowance)) := by ring1
      _ ≤ 2 * (n * (n * allowance)) := Arithmetic.mul_le_mul_of_nonneg_left_direct intermediate (by decide)
      _ ≤ 1 := dbl.le
      _ = dyadic * (dyadic * quarterRadius 1 depth) := (dyadic_count_cancel 1 depth).symm
      _ = _ := by ring1
  exact Arithmetic.le_of_mul_le_mul_right_direct
    (Arithmetic.le_of_mul_le_mul_right_direct twice dyadicPositive) dyadicPositive

set_option cleanup.letToHave false in
/-- The actual native source and cyclic join allowance decreases on the same original refined outer frame. -/
public theorem rimTailAllowance_twice_le
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (minimum : Nat) (enough : minimum ≤ fine.1) :
    2 * rimTailAllowance (attached := attached) ≤ quarterRadius 1 minimum := by
  let first : Fin attached.2.1.positions.length :=
    ⟨0, attached.2.1.keys_positive.trans_eq attached.2.1.positions_length.symm⟩
  let held := rimChildSourceCertificate grid (source := source) (domains := domains)
    (prepared := prepared) (realized := realized) (collars := collars) (fine := fine)
    (fineRealized := fineRealized) (caps := caps) (attached := attached) sameOrdinary first
  have positive : 0 < grid.sources.positions.length :=
    grid.sources.keys_positive.trans_eq grid.sources.positions_length.symm
  have width : 2 ^ fine.1 ≤ attached.2.1.positions.length :=
    (Nat.le_mul_of_pos_right (2 ^ fine.1) positive).trans_eq held.property.1.symm
  have full : 2 ^ fine.1 ≤ sheets * attached.2.1.positions.length :=
    width.trans (Nat.le_mul_of_pos_left _ neighborhoods.sheetsPositive)
  exact (countTail_le fine.1 _ full).trans (quarterRadius_antitone (by decide) enough)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
