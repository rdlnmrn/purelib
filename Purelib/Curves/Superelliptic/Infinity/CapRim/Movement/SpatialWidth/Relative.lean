module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialWidth.Chord
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.ClockWidth
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial.Width
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Totals
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Tactic.Ring

/-! # Relative-width chord and join payments of the original installed rim -/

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
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Purelib.Approximation.Rational.Budget.Aggregate (perTerm_positive)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius)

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

set_option cleanup.letToHave false in
/-- The original cyclic motion pays the width-relative chord at every installed position.

The width is the actual unit child width at the held common depth.
The existing half-budget theorem uses the same native source motion
and terminal-to-successor comparison at the original stage.
-/
@[expose] public def CappedRimRelativeChordBound : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (programs : RimObservationPrograms perimeter) (stage : Nat)
    (width : Rational) (_positive : 0 < width) (_widthLe : width ≤ 1)
    (_squared : width ^ 2 = quarterRadius 1 fine.1),
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    let allowance := rimTailAllowance (attached := attached)
    CappedRimMovementAt perimeter programs spatial allowance stage →
    0 ≤ allowance ∧ allowance ≤ width ^ 2 ∧
      ∀ (component : Fin perimeter.decomposition.components.length)
        (position : Fin (perimeter.componentWordAt component).length),
        let next := nextRimPosition perimeter component position
        coordinateLength ((programs component position).1.sample stage - (programs component next).1.sample stage) ≤
          (2 * ((1024 : Rational) + 1)) * width

set_option cleanup.letToHave false in
/-- Bound the actual original joined rim chords and joins at their relative dyadic rates. -/
public theorem cappedRimMovementAt_chord_le_relative :
    CappedRimRelativeChordBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter programs stage width positive widthLe squared
    spatial allowance motion
  let maximum := (2 * ((1024 : Rational) + 1)) * width
  have budgets := relativeChord_halfBudgets positive widthLe squared
  have allowanceNonnegative : 0 ≤ allowance :=
    (perTerm_positive (by decide : (0 : Rational) < 1 / 2) _).le
  have doubled : allowance ≤ 2 * allowance :=
    (show allowance = allowance + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl allowance) allowanceNonnegative).trans_eq (by ring1))
  have tail : allowance ≤ width ^ 2 := doubled.trans
    ((rimTailAllowance_twice_le (grid := grid) (attached := attached) sameOrdinary fine.1 (Nat.le_refl _)).trans_eq
      squared.symm)
  have chords := cappedRimMovementAt_chord_le (grid := grid) (attached := attached) sameOrdinary
    intervals intervalsRead perimeter programs stage fine.1 (Nat.le_refl _) maximum budgets.1 budgets.2.1
    budgets.2.2 motion
  exact ⟨allowanceNonnegative, tail, chords⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
