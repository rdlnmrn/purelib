module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Reference
import Purelib.RootIsolation.Owner.Bridge.Basic
import Purelib.RootIsolation.Owner.Bridge.Rouche
import Purelib.RootIsolation.Owner.Family.Basic
import Purelib.RootIsolation.Owner.Family.Transport
import Purelib.RootIsolation.Owner.Local.Basic
public import Purelib.RootIsolation.Owner.Local.Transport
public import Purelib.RootIsolation.Power.Unit.Move.Budget
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Power.Frame.Basic
public import Purelib.RootIsolation.Progressive.Power.Owner.Transport
public import Purelib.RootIsolation.Progressive.Power.Unit.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Budget
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Dominance.Sum
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Winding.Box.Rouche.Connection
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic

/-! Intermediate transported chamber frames for small unit-circle power-family moves. -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Frame

open Purelib.Polynomial.Power.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data
open Purelib
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Data.Gaussian

/-- A unit move preserves the retained power degree of its source and transported chamber frames. -/
theorem unitMoveCountEq
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (_targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree
      degreeAtLeastTwo).degree = (Power.Gaussian.reference target degree).degree := by
  rw [Frame.robustChamberFrame_degree,
    Power.Gaussian.reference_degree]

/-- Transport the source chamber index to the original power-degree index. -/
@[expose] def unitMoveSourceIndex
    {source target : Canonical}
    (sourceUnit : normSq source = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree
      degreeAtLeastTwo).Index :=
  Fin.cast ((Frame.robustChamberFrame_degree (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo).trans
    (Power.Gaussian.reference_degree target degree).symm).symm index

/-- Target-parameter chamber which retains the robust source boxes after the
finite Rouché comparison. -/
@[expose] def unitTransportedFrame
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    Chamber.Frame.ChamberFrame where
  reference := Power.Gaussian.reference target degree
  chamber := by
    let sourceFrame := Frame.robustChamberFrame
      (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeAtLeastTwo
    let sourceIndex : Fin (Power.Gaussian.reference target degree).degree →
        sourceFrame.Index :=
      unitMoveSourceIndex sourceUnit degree degreeAtLeastTwo
    let sourceOwner :
        (index : Fin (Power.Gaussian.reference target degree).degree) →
          Owner.Local.Basic.LocalOwner
            (Power.Gaussian.rootPolynomial source degree) := fun index =>
      Owner.Local.Transport.castOwner
        (Frame.robustChamberFrame_polynomial
          (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree
          degreeAtLeastTwo)
        (sourceFrame.owner (sourceIndex index))
    let rawOwners : Owner.Family.Basic.OwnerFamily
        (Power.Gaussian.rootPolynomial target degree)
        (Power.Gaussian.reference target degree).degree :=
      { owner := fun index => Owner.Transport.transportedOwner degree (sourceOwner index) (by
          dsimp only [sourceOwner]
          rw [Owner.Local.Transport.castOwner_clearance_bound]
          have sourceDegreeIndex : Fin degree.value := Fin.cast
            (Frame.robustChamberFrame_degree
              (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree
              degreeAtLeastTwo) (sourceIndex index)
          rw [Frame.robustChamberFrame_owner_clearance_bound]
          exact small.owner sourceDegreeIndex)
        pairwiseSeparated := by
          intro left right different
          have sourceDifferent : sourceIndex left ≠ sourceIndex right := by
            intro equal
            apply different
            apply Fin.ext
            have values := congrArg (fun index => index.val) equal
            change left.val = right.val at values
            exact values
          have separated := sourceFrame.pairwiseSeparated
            (sourceIndex left) (sourceIndex right) sourceDifferent
          have leftBox : (sourceOwner left).box =
              (sourceFrame.owner (sourceIndex left)).box :=
            Owner.Local.Transport.castOwner_box _ _
          have rightBox : (sourceOwner right).box =
              (sourceFrame.owner (sourceIndex right)).box :=
            Owner.Local.Transport.castOwner_box _ _
          simpa only [Owner.Transport.transportedOwner,
            OwnerBridge.rightOwner,
            OwnerBridge.ofForward,
            leftBox, rightBox] using separated }
    let owners : Owner.Family.Basic.OwnerFamily
        (Power.Gaussian.reference target degree).polynomial
        (Power.Gaussian.reference target degree).degree :=
      Owner.Family.Transport.castOwnerFamily
        (Power.Gaussian.reference_polynomial target degree).symm rawOwners
    let targetOriginal :=
      (Frame.Basic.chamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        degreeAtLeastTwo).chamber
    exact
      { degreeAtLeastTwo := targetOriginal.degreeAtLeastTwo
        squarefree := Power.Gaussian.referenceSquarefree
          (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        owners := owners
        referenceMaximality := targetOriginal.referenceMaximality }

/-- The transported frame retains exactly the original target squarefree field without building unused target owners. -/
theorem unitTransportedFrame_squarefree {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    (unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo small).chamber.squarefree =
      (Progressive.Power.Frame.Basic.chamberFrame
        (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeAtLeastTwo).chamber.squarefree :=
  (Progressive.Power.Frame.Basic.chamberFrame_squarefree
    (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeAtLeastTwo).symm

/-- The transported chamber frame retains exactly the supplied power degree. -/
@[simp] theorem unitTransportedFrame_degree
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    (unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
      small).degree = degree.value :=
  Power.Gaussian.reference_degree target degree

/-- Every transported chamber owner retains the corresponding source robust box. -/
@[simp] theorem unitTransportedFrame_owner_box
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).Index) :
    ((unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
      small).owner
        (Fin.cast (unitMoveCountEq sourceUnit targetUnit degree
          degreeAtLeastTwo) index)).box =
      ((Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit
        degree degreeAtLeastTwo).owner index).box := by
  simp only [Chamber.Frame.ChamberFrame.owner, unitTransportedFrame,
    unitMoveSourceIndex, Owner.Family.Transport.castOwnerFamily_owner_box,
    Owner.Transport.transportedOwner,
    OwnerBridge.rightOwner,
    OwnerBridge.ofForward]
  rewrite (config := {transparency := .default}) [Owner.Local.Transport.castOwner_box]
  rfl

/-- The transported chamber frame represents the original power polynomial at the target unit parameter. -/
@[simp] theorem unitTransportedFrame_polynomial
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    (unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
      small).polynomial = Power.Gaussian.rootPolynomial target degree :=
  Power.Gaussian.reference_polynomial target degree

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Frame

end
