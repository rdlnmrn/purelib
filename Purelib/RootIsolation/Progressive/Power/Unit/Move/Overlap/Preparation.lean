module

public import Purelib.Data.Vector.Basic
import Purelib.RootIsolation.Owner.Family.Transport

public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap
public import Purelib.RootIsolation.Owner.Local.Preparation
import Purelib.RootIsolation.Owner.Bridge.Rouche
import Purelib.RootIsolation.Progressive.Power.Owner.Transport
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Budget

/-! # Original unit-move bridges consuming retained complete source owners -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap.Preparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

variable {source target : Canonical} (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo).Index)
    (prepared : Owner.Local.Preparation.Prepared
      ((Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo).owner index))

/-- Build the original forward bridge from its actual cached source owner.

The same coefficient move and clearance comparison consume the supplied box
and bound. The complete bridge readback preserves both original endpoint
polynomials and the original selected occurrence.
-/
def fromSource : { value : OwnerBridge
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).polynomial
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
    value = unitMoveBridge sourceUnit targetUnit degree degreeTwo small index } :=
  let same := Frame.robustChamberFrame_polynomial (nonzero_of_normSq_eq_one sourceUnit)
    sourceUnit degree degreeTwo
  let owner := Owner.Local.Transport.castOwner same prepared.owner
  have bound : normSq (source - target) < owner.clearance.bound := by
    rewrite [Owner.Local.Transport.castOwner_clearance_bound, prepared.owner_eq,
      Frame.robustChamberFrame_owner_clearance_bound]
    exact small.owner _
  let bridge := (OwnerBridge.ofForward owner
    (Owner.Transport.ownerMoveRouche (target := target) degree owner bound)).cast same.symm
    (Frame.unitTransportedFrame_polynomial sourceUnit targetUnit degree degreeTwo small).symm
  ⟨bridge, by
    rcases prepared with ⟨owner, same⟩
    cases same
    rfl⟩

/-- The first bridge reuses the exact supplied cached source box. -/
theorem fromSource_box :
    (fromSource sourceUnit targetUnit degree degreeTwo small index prepared).val.box = prepared.owner.box := by
  unfold fromSource
  rewrite [OwnerBridge.cast_box]
  exact Owner.Local.Transport.castOwner_box _ _

/-- The first bridge reuses the exact supplied cached source clearance bound. -/
theorem fromSource_leftBound :
    (fromSource sourceUnit targetUnit degree degreeTwo small index prepared).val.leftClearance.bound =
      prepared.owner.clearance.bound := by
  unfold fromSource
  rewrite [OwnerBridge.cast_leftClearance_bound]
  exact Owner.Local.Transport.castOwner_clearance_bound _ _

open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)

/-- The original forward bridge retains exactly the corresponding transported frame owner on its right side. -/
theorem unitMoveBridge_rightOwner {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).Index) :
    (unitMoveBridge sourceUnit targetUnit degree degreeTwo small index).rightOwner =
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).owner
        (Fin.cast (Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index) := by
  unfold unitMoveBridge
  rewrite [OwnerBridge.cast_rightOwner]
  unfold ChamberFrame.owner Frame.unitTransportedFrame
  rewrite [Owner.Family.Transport.castOwnerFamily_owner]
  rfl

/-- Build the first original move overlap from a complete saved forward-bridge vector.

The actual source frame supplies the count. Every bridge lookup reads one
stored original Rouché bridge; only its polynomial endpoint is transported
through the saved whole-frame identity, without another transport producer.
-/
def fromBridges {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (bridges : Data.Vector (OwnerBridge
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).polynomial
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial) sourceFrame.val.degree)
    (read : ∀ index : sourceFrame.val.Index, bridges index =
      unitMoveBridge sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index)) :
    Progressive.Chamber.Overlap.ChamberOverlap sourceFrame.val
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small) := by
  let degreeEq := congrArg ChamberFrame.degree sourceFrame.property
  let polynomialEq := congrArg ChamberFrame.polynomial sourceFrame.property
  exact
    { matching := Data.Fin.Bijection.cast
        (degreeEq.trans (Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo))
      bridge := fun index => (bridges index).cast polynomialEq.symm rfl
      bridge_refines_left := by
        intro index
        rewrite [OwnerBridge.cast_box, read]
        rcases sourceFrame with ⟨actual, same⟩
        cases same
        rewrite [unitMoveBridge_box]
        exact Geometry.Rational.Box.refines_refl _
      bridge_refines_right := by
        intro index
        rewrite [OwnerBridge.cast_box, read]
        rcases sourceFrame with ⟨actual, same⟩
        cases same
        rewrite [unitMoveBridge_box, Data.Fin.Bijection.cast_forward, Frame.unitTransportedFrame_owner_box]
        exact Geometry.Rational.Box.refines_refl _ }

/-- The original move overlap reads its supplied bridge at the same source occurrence. -/
theorem fromBridges_bridge {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (bridges : Data.Vector (OwnerBridge
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).polynomial
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial) sourceFrame.val.degree)
    (read : ∀ index : sourceFrame.val.Index, bridges index =
      unitMoveBridge sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index))
    (index : sourceFrame.val.Index) :
    (fromBridges sourceUnit targetUnit degree degreeTwo small sourceFrame bridges read).bridge index =
      (bridges index).cast (congrArg ChamberFrame.polynomial sourceFrame.property).symm rfl := (rfl)

/-- The retained first overlap keeps the original finite count cast as its complete matching. -/
theorem fromBridges_matching {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (bridges : Data.Vector (OwnerBridge
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).polynomial
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial) sourceFrame.val.degree)
    (read : ∀ index : sourceFrame.val.Index, bridges index =
      unitMoveBridge sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index)) :
    (fromBridges sourceUnit targetUnit degree degreeTwo small sourceFrame bridges read).matching =
      Data.Fin.Bijection.cast ((congrArg ChamberFrame.degree sourceFrame.property).trans
        (Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo)) := by rfl

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap.Preparation

end
