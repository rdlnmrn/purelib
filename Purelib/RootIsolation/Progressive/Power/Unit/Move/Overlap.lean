module

import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.Data.Nat.Positive
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Basic
import Purelib.RootIsolation.Owner.Bridge.Basic
import Purelib.RootIsolation.Owner.Bridge.Rouche
public import Purelib.RootIsolation.Owner.Bridge.Transport
import Purelib.RootIsolation.Owner.Local.Transport
import Purelib.RootIsolation.Power.Unit.Move.Budget
public import Purelib.RootIsolation.Progressive.Chamber.Overlap
import Purelib.RootIsolation.Progressive.Power.Owner.Transport
import Purelib.RootIsolation.Progressive.Power.Unit.Frame
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Frame
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Budget

/-! Rouché chamber overlaps for small unit-circle power-family moves. -/

public section

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap

open Purelib.Data.Gaussian

/-- Construct the original same-box Rouché bridge from a source robust owner to the transported target owner. -/
@[expose] def unitMoveBridge
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).Index) :
    OwnerBridge
      (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit
        degree degreeAtLeastTwo).polynomial
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
        small).polynomial := by
  let owner := Owner.Local.Transport.castOwner
    (Frame.robustChamberFrame_polynomial (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo)
    ((Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree
      degreeAtLeastTwo).owner index)
  let raw := OwnerBridge.ofForward owner
    (Owner.Transport.ownerMoveRouche (target := target) degree owner (by
      dsimp only [owner]
      rw [Owner.Local.Transport.castOwner_clearance_bound,
        Frame.robustChamberFrame_owner_clearance_bound]
      exact small.owner _))
  exact raw.cast
    (Frame.robustChamberFrame_polynomial (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).symm
    (Frame.unitTransportedFrame_polynomial sourceUnit targetUnit degree
      degreeAtLeastTwo small).symm

/-- The unit-move bridge retains the exact indexed source robust box. -/
@[simp] theorem unitMoveBridge_box
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).Index) :
    (unitMoveBridge sourceUnit targetUnit degree degreeAtLeastTwo small
      index).box =
      ((Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit
        degree degreeAtLeastTwo).owner index).box := by
  rw [unitMoveBridge, OwnerBridge.cast_box]
  exact Owner.Local.Transport.castOwner_box _ _

/-- Build the chamber overlap using the original finite index casts and same-box Rouché bridges. -/
@[expose] def unitMoveOverlap
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    Chamber.Overlap.ChamberOverlap
      (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit
        degree degreeAtLeastTwo)
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
        small) where
  matching := Data.Fin.Bijection.cast
    (Frame.unitMoveCountEq sourceUnit targetUnit degree degreeAtLeastTwo)
  bridge := unitMoveBridge sourceUnit targetUnit degree degreeAtLeastTwo small
  bridge_refines_left := by
    intro index
    rw [unitMoveBridge_box]
    exact Box.refines_refl _
  bridge_refines_right := by
    intro index
    rw (config := {transparency := .default}) [unitMoveBridge_box,
      Data.Fin.Bijection.cast_forward,
      Frame.unitTransportedFrame_owner_box]
    exact Box.refines_refl _

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap

end
