module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedSide
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergyRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.RootRadialGeometry
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergy
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedCharts
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideChartConnections
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Data.Gaussian.Norm

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Approximation.Rational.Budget

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedCharts.ChartRequest

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergy

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergyRequests

open Purelib.Data.Rat

open Purelib.Integration.Energy

open Purelib.Integration.Path

open Purelib.Integration.Path.Dyadic

open Purelib.Integration.Path.Dyadic.RadialTriangles

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.RootContinuation

public section

/-!
# Requested odd energy for the complete acquired exterior path

The actual connected chart acquisition supplies every parent and reading.
One shared bound cache and common radial depth produce its full signed
energy. Original cell and parent counts are paid by the existing requests.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedEnergy

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins.Path (Preparation)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedSide (ConnectedRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedCharts (ChartRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedCharts.ChartRequest (Plan)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedCharts.ChartRequest.Plan (Evaluation)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergyRequests (EnergyPreparations EnergyData)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergy (EnergyConnection)

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap}
  {parents : List (Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)}
  {prepared : Preparation regular parents}
    {totalTarget areaTarget target : Coordinate} {minimum : Nat}
  {request : ConnectedRequest prepared totalTarget
    areaTarget minimum}
  {charts : ChartRequest request target}
  {index depth readingIndex : Nat} {box : Geometry.Rational.Box}
  {sample : Primitives.Sample cap differential index box} {plan :
    Plan charts sample}

/-- Allowance readback, positivity, budget payment and depth-maximum laws for `EnergyPreparation`. -/
structure EnergyPreparationLaws (evaluated : Evaluation plan depth readingIndex) (energyTarget : Coordinate)
    (energyFloor : Nat) (allowance : Coordinate)
    (preparations : EnergyPreparations allowance energyFloor evaluated.original.separated.parents
      evaluated.replacements)
    (minimum : Nat) : Prop where
  /-- The allowance is the target divided by the original parent count plus one. -/
  allowance_eq : allowance = energyTarget / ((parents.length : Coordinate) + 1)
  /-- The retained common parent allowance is strictly positive. -/
  allowance_positive : 0 < allowance
  /-- The original parent count times the allowance is strictly below the whole energy target. -/
  allowance_paid : (parents.length : Coordinate) * allowance < energyTarget
  /-- The common depth threshold is the actual retained preparation maximum. -/
  minimum_eq : minimum = preparations.maximum evaluated.original.separated.parents evaluated.replacements

/-- A common coefficient cache and retained parent fan requests for the complete acquired exterior path.

The original parent count pays the shared positive energy allowance before any common-depth fan is evaluated. -/
structure EnergyPreparation (evaluated : Evaluation plan depth readingIndex) (energyTarget :
  Coordinate) (energyFloor : Nat) where
  /-- The cached energy allowance per actual original parent. -/
  allowance : Coordinate
  /-- The shared original cap-polynomial coefficient bounds on the radial domain. -/
  bounds : EnergyBounds sample RootRadialGeometry.domain
  /-- The actual original parent fan requests on the acquired chart replacements. -/
  preparations : EnergyPreparations allowance energyFloor evaluated.original.separated.parents
    evaluated.replacements
  /-- The cached maximum of the original parent fan depths. -/
  minimum : Nat
  /-- Allowance readback, positivity, budget payment and depth-maximum laws. -/
  laws : EnergyPreparationLaws evaluated energyTarget energyFloor allowance preparations minimum

constructive_injectivity EnergyPreparation

namespace EnergyPreparation

/-- The allowance is the target divided by the original parent count plus one. -/
theorem allowance_eq {evaluated : Evaluation plan depth readingIndex} {energyTarget : Coordinate}
    {energyFloor : Nat} (preparation : EnergyPreparation evaluated energyTarget energyFloor) :
    preparation.allowance = energyTarget / ((parents.length : Coordinate) + 1) :=
  preparation.laws.allowance_eq

/-- The retained common parent allowance is strictly positive. -/
theorem allowance_positive {evaluated : Evaluation plan depth readingIndex} {energyTarget : Coordinate}
    {energyFloor : Nat} (preparation : EnergyPreparation evaluated energyTarget energyFloor) :
    0 < preparation.allowance :=
  preparation.laws.allowance_positive

/-- The original parent count times the allowance is strictly below the whole energy target. -/
theorem allowance_paid {evaluated : Evaluation plan depth readingIndex} {energyTarget : Coordinate}
    {energyFloor : Nat} (preparation : EnergyPreparation evaluated energyTarget energyFloor) :
    (parents.length : Coordinate) * preparation.allowance < energyTarget :=
  preparation.laws.allowance_paid

/-- The common depth threshold is the actual retained preparation maximum. -/
theorem minimum_eq {evaluated : Evaluation plan depth readingIndex} {energyTarget : Coordinate}
    {energyFloor : Nat} (preparation : EnergyPreparation evaluated energyTarget energyFloor) :
    preparation.minimum =
      preparation.preparations.maximum evaluated.original.separated.parents evaluated.replacements :=
  preparation.laws.minimum_eq

end EnergyPreparation

/-- The complete retained odd-energy evaluation at one common radial depth.

Every original parent fan shares the cached parameters; the connected summary retains all actual potential and
inter-parent corrections. -/
structure RequestedEnergy (evaluated : Evaluation plan depth readingIndex) (energyTarget :
  Coordinate) (energyFloor : Nat)
    extends EnergyPreparation evaluated energyTarget
      energyFloor where
  /-- The actual common radial depth used for all original parent fans. -/ depth : Nat
  /-- The common radial depth pays the original preparation maximum. -/ depth_later : minimum ≤ depth
  /-- The retained radial parameter mesh at that exact common depth. -/ parameters : Parameters depth
  /-- The actual original parent energy evaluations at the retained common depth. -/ parents :
    EnergyData allowance energyFloor depth evaluated.original.separated.parents
    evaluated.replacements
  /-- The cached complete connected energy summary starting at the original source value. -/ connected :
    EnergyConnection evaluated.original.separated.parents evaluated.replacements parents
    evaluated.original.firstValue

constructive_injectivity RequestedEnergy

namespace Evaluation

/-- Prepare every parent from a supplied shared bound cache before any fan is generated. -/
@[expose] def prepareEnergy (evaluated : Evaluation plan depth readingIndex)
    (bounds : EnergyBounds sample RootRadialGeometry.domain)
    (energyTarget : Coordinate) (positive : 0 < energyTarget) (energyFloor : Nat) :
      EnergyPreparation evaluated energyTarget energyFloor
      := by
  have countNonnegative : (0 : Coordinate) ≤ (parents.length : Coordinate)
    := Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have denominatorPositive : 0 < (parents.length : Coordinate) + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct countNonnegative (by decide)
  let allowance := energyTarget / ((parents.length : Coordinate) + 1)
  have allowancePositive : 0 < allowance := Field.div_pos_direct positive denominatorPositive
  have allowancePaid : (parents.length : Coordinate) * allowance < energyTarget := by
    have countLt : (parents.length : Coordinate) < (parents.length :
      Coordinate) + 1 := by
      exact (show (parents.length : Coordinate) = (parents.length :
        Coordinate) + 0 by ring1).trans_lt
        (Arithmetic.add_lt_add_left_direct (by decide : (0 : Coordinate) < 1) _)
    have bound := Arithmetic.mul_lt_mul_of_pos_right_direct countLt allowancePositive
    exact bound.trans_eq (by
        rw [Fraction.Field.mul_comm];
        exact Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')
  let preparations := SideEnergyRequests.prepareEnergy bounds allowance allowancePositive energyFloor
    evaluated.original.separated.parents evaluated.replacements
  exact ⟨allowance, bounds, preparations,
    preparations.maximum evaluated.original.separated.parents evaluated.replacements,
    ⟨rfl, allowancePositive, allowancePaid, rfl⟩⟩

end Evaluation

namespace EnergyPreparation

variable {evaluated : Evaluation
  plan depth readingIndex} {energyTarget : Coordinate} {energyFloor
  energyDepth : Nat}

/-- Evaluate once at the common depth chosen after all component preparations. -/
@[expose] def evaluate (preparation : EnergyPreparation
  evaluated energyTarget energyFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (oriented : ∀ parent ∈ parents, 0 < AffineTriangle.crossEnergy (parent.edge.point 0) (parent.edge.point 1))
    (parameters : Parameters energyDepth) (later : preparation.minimum ≤ energyDepth) :
    RequestedEnergy evaluated energyTarget energyFloor :=
  let energies := EnergyPreparations.evaluate branch parameters
    evaluated.original.separated.parents evaluated.replacements preparation.preparations oriented
    (preparation.minimum_eq ▸ later)
  let connected := EnergyConnection.build evaluated.original.separated.parents evaluated.replacements energies
    evaluated.original.firstValue
  ⟨preparation, energyDepth, later, parameters, energies, connected⟩

end EnergyPreparation

/-- Standalone acquisition uses the same shared-preparation implementation. -/
@[expose] def Evaluation.energy (evaluated : Evaluation plan depth readingIndex)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (oriented : ∀ parent ∈ parents, 0 < AffineTriangle.crossEnergy (parent.edge.point 0) (parent.edge.point 1))
    (energyTarget : Coordinate) (positive : 0 < energyTarget) (energyFloor : Nat) :
      RequestedEnergy evaluated energyTarget energyFloor :=
  let bounds := EnergyBounds.build sample RootRadialGeometry.domain
  let preparation := Evaluation.prepareEnergy evaluated
    bounds energyTarget positive energyFloor
  EnergyPreparation.evaluate preparation branch oriented
    (Parameters.build preparation.minimum) le_rfl

namespace RequestedEnergy

variable {evaluated : Evaluation
  plan depth readingIndex} {energyTarget : Coordinate} {energyFloor
  : Nat}

/-- The retained complete energy has signed lower bound strictly above the negative original target. -/
theorem lower (energy : RequestedEnergy evaluated
  energyTarget energyFloor) : -energyTarget < energy.connected.energy.im / 4 :=
  (Arithmetic.neg_lt_neg_direct energy.allowance_paid).trans_le energy.connected.lower

/-- Parent and cell counts are both paid independently of the final mesh. The remaining boundary is the explicit sum of
shifted potentials and actual inter-parent connector areas. -/
theorem boundary_close (energy : RequestedEnergy evaluated
  energyTarget energyFloor) :
    Basic.normSq (energy.connected.energy - (-evaluated.connected.summary.area -
      BoundaryRibbon.area evaluated.original.firstValue evaluated.connected.summary.total + energy.connected.boundary))
        <
        256 * (4 * target + ((totalTarget / 4) / 4) / 4) := by
  have chartPaid : (parents.length : Coordinate) ^ 2 * charts.parentTarget < target := by
    rw [charts.parentTarget_eq]
    simpa only [pow_two, Fraction.Field.mul_assoc] using Aggregate.count_mul_perTerm_lt charts.positive parents.length
  have chartScaled := Arithmetic.mul_lt_mul_of_pos_left_direct (by
      decide : (0 : Coordinate) < 4) chartPaid
  have joinPaid := Arithmetic.mul_lt_mul_of_pos_right_direct request.separated.total_paid
    (Field.inv_pos_direct (by decide : (0 : Coordinate) < 4))
  have paid := Arithmetic.mul_lt_mul_of_pos_left_direct (by
      decide +kernel : (0 : Coordinate) < 256)
    (Arithmetic.add_lt_add_direct chartScaled joinPaid)
  have scaled : (parents.length : Coordinate) ^ 2 * (256 * (4 * charts.parentTarget +
    request.separated.parentTarget / 4)) <
      256 * (4 * target + ((totalTarget / 4) / 4) / 4) := by
    refine (show _ = 256 * (4 * ((parents.length : Coordinate) ^ 2 * charts.parentTarget) +
      ((parents.length : Coordinate) * ((parents.length : Coordinate) *
        request.separated.parentTarget)) * (4 : Coordinate)⁻¹) by
        simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]; ring1).trans_lt ?_
    exact paid.trans_eq (by simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]; rfl)
  exact (EnergyConnection.boundary_error energy.connected evaluated.connected).trans_lt scaled

/-- The reference area is the original source comparison of this same complete exterior acquisition; no period program
or owner is replaced. -/
theorem source_boundary_close (energy : RequestedEnergy
  evaluated energyTarget energyFloor) :
    Basic.normSq (energy.connected.energy - (-evaluated.original.separated.left.area -
      BoundaryRibbon.area evaluated.original.firstValue evaluated.connected.summary.total + energy.connected.boundary))
        <
        2 * (256 * (4 * target + ((totalTarget / 4) / 4) / 4) + 2 * (areaTarget + target)) := by
  let rest := -BoundaryRibbon.area evaluated.original.firstValue evaluated.connected.summary.total +
    energy.connected.boundary
  have first : Basic.normSq (energy.connected.energy - (-evaluated.connected.summary.area +
    rest)) <
      256 * (4 * target + ((totalTarget / 4) / 4) / 4) :=
    (congrArg Basic.normSq (by dsimp only [rest]; ring1)).trans_lt
      (boundary_close energy)
  have second : Basic.normSq ((-evaluated.connected.summary.area + rest) -
    (-evaluated.original.separated.left.area + rest)) <
      2 * (areaTarget + target) := (congrArg Basic.normSq (by ring1)).trans_lt
        evaluated.area_close
  have close := (Bounds.normSq_sub_le_via energy.connected.energy (-evaluated.connected.summary.area
    + rest) (-evaluated.original.separated.left.area + rest)).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Coordinate) < 2)
      (Arithmetic.add_lt_add_direct first second))
  exact (congrArg Basic.normSq (by dsimp only [rest]; ring1)).trans_lt close

end RequestedEnergy
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedEnergy
