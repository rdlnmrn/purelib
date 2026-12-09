module

import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.Data.Nat.Positive
public import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Move.Budget
import Purelib.RootIsolation.Progressive.Chamber.Path.Basic
public import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.RootIsolation.Progressive.Power.Unit.Frame
public import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap
public import Purelib.RootIsolation.Progressive.Power.Unit.Lift.Vertices
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Geometry
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Reference
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Chamber.Overlap
import Purelib.RootIsolation.Progressive.Power.Frame.Basic
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching
import Purelib.RootIsolation.State.WindingOne.Basic

/-! Three-overlap chamber paths and terminal-anchor identities for small unit-circle power-family moves. -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Path

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Data.Gaussian

/-- One complete robust move: Rouché transport, finite target ownership, and
the canonical same-polynomial rebase to the target robust frame. -/
@[expose] def unitSmallMovePath
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    ChamberPath
      (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree
        degreeAtLeastTwo)
      (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        targetUnit degree
        degreeAtLeastTwo) :=
  .cons (Overlap.unitMoveOverlap sourceUnit targetUnit degree degreeAtLeastTwo small)
    (.cons (Rebase.Overlap.unitRebaseOverlap sourceUnit targetUnit degree degreeAtLeastTwo
      small)
      (.cons (Frame.Overlap.isolationRobustOverlap
        (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        targetUnit degree degreeAtLeastTwo)
        (.nil (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
          targetUnit)
          targetUnit degree degreeAtLeastTwo))))

/-- The final index of the three-overlap move path equals the original selected target power-degree index. -/
theorem unitSmallMovePath_finalIndex_degree
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).Index) :
    Fin.cast
        (Frame.robustChamberFrame_degree (Norm.Nonzero.nonzero_of_normSq_eq_one
          targetUnit)
          targetUnit degree degreeAtLeastTwo)
        ((unitSmallMovePath sourceUnit targetUnit degree degreeAtLeastTwo small)
          |>.finalIndex index) =
      Rebase.Geometry.unitMoveTargetDegreeIndexFromSource sourceUnit targetUnit degree
        degreeAtLeastTwo small index := by
  let nonzero := Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit
  let moveCount := Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeAtLeastTwo
  let rebaseCount := Frame.Overlap.isolationRobustCountEq nonzero targetUnit degree degreeAtLeastTwo
  let robustDegree := Frame.robustChamberFrame_degree nonzero targetUnit degree degreeAtLeastTwo
  let isolatedDegree := Frame.Basic.chamberFrame_degree nonzero degree degreeAtLeastTwo
  let moved := Rebase.Geometry.unitMoveTransportedIndex (target := target) sourceUnit degree degreeAtLeastTwo index
  let matching := Rebase.Matching.unitRebaseMatching sourceUnit targetUnit degree degreeAtLeastTwo small
  let rebased := matching.forward moved
  let path := unitSmallMovePath sourceUnit targetUnit degree degreeAtLeastTwo small
  have original : path.finalIndex index = Fin.cast rebaseCount rebased := by
    unfold path unitSmallMovePath
    rewrite [ChamberPath.finalIndex_cons, ChamberPath.finalIndex_cons,
      ChamberPath.finalIndex_cons, ChamberPath.finalIndex_nil]
    change (Data.Fin.Bijection.cast rebaseCount).forward
      (matching.forward ((Data.Fin.Bijection.cast moveCount).forward index)) = _
    rewrite [Data.Fin.Bijection.cast_forward moveCount index]
    exact Data.Fin.Bijection.cast_forward rebaseCount rebased
  apply Fin.ext
  calc
    _ = (path.finalIndex index).val := Fin.val_cast robustDegree (path.finalIndex index)
    _ = (Fin.cast rebaseCount rebased).val := congrArg Fin.val original
    _ = rebased.val := Fin.val_cast rebaseCount rebased
    _ = _ := (Fin.val_cast isolatedDegree rebased).symm

/-- The retained lifted target anchor equals the exact final chamber owner anchor. -/
theorem unitMoveTargetAnchor_eq_finalOwnerAnchor
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).Index) :
    (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) targetUnit degree
      degreeAtLeastTwo
      (Rebase.Geometry.unitMoveTargetDegreeIndexFromSource sourceUnit targetUnit degree
        degreeAtLeastTwo small index)).anchor =
      ((Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        targetUnit
        degree degreeAtLeastTwo).owner
        ((unitSmallMovePath sourceUnit targetUnit degree degreeAtLeastTwo small)
          |>.finalIndex index)).box.anchor := by
  rw [Frame.robustChamberFrame_owner_box]
  rw [unitSmallMovePath_finalIndex_degree]

/-- Following the retained lifted vertices terminates at the exact final chamber owner anchor. -/
theorem unitMoveLift_terminal_eq_finalOwnerAnchor
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : (Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one
      sourceUnit)
      sourceUnit degree degreeAtLeastTwo).Index) :
    Polygon.Chain.terminal
        (Lift.Vertices.unitMoveLiftBase sourceUnit targetUnit degree degreeAtLeastTwo index)
        (Lift.Vertices.unitMoveLiftVertices sourceUnit targetUnit degree degreeAtLeastTwo small
          index) =
      ((Frame.robustChamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        targetUnit
        degree degreeAtLeastTwo).owner
        ((unitSmallMovePath sourceUnit targetUnit degree degreeAtLeastTwo small)
          |>.finalIndex index)).box.anchor := by
  simp only [Lift.Vertices.unitMoveLiftVertices, Polygon.Chain.terminal]
  exact unitMoveTargetAnchor_eq_finalOwnerAnchor sourceUnit targetUnit degree
    degreeAtLeastTwo small index

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Path

end
