module

public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic

public import Purelib.RootIsolation.Owner.Bridge.Interpolation
public import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap
public import Purelib.RootIsolation.Power.Unit.Source.Preparation
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation

/-! # Original robust rebase bridges consuming retained source states -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap.Preparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)

/-- Retain the original robust overlap while reading its count from the saved complete frame.

The original bridge selector is retained as a closure. Its finite identity
matching consumes the cached frame degree, so constructing the overlap does
not rerun the independent target isolation to recover that count.
-/
@[expose] def fromFrame {parameter : Canonical} (nonzero : parameter ≠ 0)
    (unit : normSq parameter = 1) (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (prepared : Frame.Preparation.Prepared nonzero degree degreeTwo) :
    { value : Progressive.Chamber.Overlap.ChamberOverlap prepared.frame
        (robustChamberFrame nonzero unit degree degreeTwo) //
      value = prepared.frame_eq.symm ▸ isolationRobustOverlap nonzero unit degree degreeTwo } :=
  let countEq := (congrArg Progressive.Chamber.Frame.ChamberFrame.degree prepared.frame_eq).trans
    (isolationRobustCountEq nonzero unit degree degreeTwo)
  let overlap : Progressive.Chamber.Overlap.ChamberOverlap prepared.frame
      (robustChamberFrame nonzero unit degree degreeTwo) :=
    { matching := Purelib.Data.Fin.Bijection.cast countEq
      bridge := fun index => (isolationRobustBridge nonzero unit degree degreeTwo
        (Fin.cast (congrArg Progressive.Chamber.Frame.ChamberFrame.degree prepared.frame_eq) index)).cast
          (congrArg Progressive.Chamber.Frame.ChamberFrame.polynomial prepared.frame_eq).symm rfl
      bridge_refines_left := by
        rcases prepared with ⟨frame, _, _, _, ⟨same, _, _, _⟩⟩
        cases same
        exact (isolationRobustOverlap nonzero unit degree degreeTwo).bridge_refines_left
      bridge_refines_right := by
        rcases prepared with ⟨frame, _, _, _, ⟨same, _, _, _⟩⟩
        cases same
        exact (isolationRobustOverlap nonzero unit degree degreeTwo).bridge_refines_right }
  ⟨overlap, by
    rcases prepared with ⟨frame, _, _, _, ⟨same, _, _, _⟩⟩
    cases same
    rfl⟩

variable {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (index : (Frame.Basic.chamberFrame nonzero degree degreeTwo).Index)
    (source : Power.Unit.Source.Preparation.Prepared nonzero unit degree degreeTwo
      (Fin.cast (Frame.Basic.chamberFrame_degree nonzero degree degreeTwo) index))

/-- Build the original isolation-to-robust bridge from its exact saved source.

The original robust-source occurrence supplies the actual shared box and
both clearance records. Its complete readback identifies the original bridge
without executing the canonical robust-source refinement again.
-/
def fromSource : { value : OwnerBridge
      (Frame.Basic.chamberFrame nonzero degree degreeTwo).polynomial
      (robustChamberFrame nonzero unit degree degreeTwo).polynomial //
    value = isolationRobustBridge nonzero unit degree degreeTwo index } :=
  let state := source.val
  let owner : Owner.Local.Basic.LocalOwner (Purelib.Polynomial.Power.Gaussian.rootPolynomial parameter degree) :=
    { box := state.box, proper := state.proper, clearance := state.clearance,
      rawWindingFour := state.rawWindingFour }
  let bridge := (OwnerBridge.reflexive owner).cast
    (Frame.Basic.chamberFrame_polynomial nonzero degree degreeTwo).symm
    (robustChamberFrame_polynomial nonzero unit degree degreeTwo).symm
  ⟨bridge, by
    rcases source with ⟨cached, same⟩
    cases same
    rfl⟩

/-- Every parameter of the retained robust bridge reads the same original power polynomial. -/
theorem fromSource_polynomialAt (time : Purelib.Data.Rat.Fraction.Rational) :
    (fromSource nonzero unit degree degreeTwo index source).val.connection.polynomialAt time =
      Purelib.Polynomial.Power.Gaussian.rootPolynomial parameter degree := by
  unfold fromSource
  rewrite [OwnerBridge.cast_polynomialAt]
  rfl

/-- The robust rebase bridge consumes the exact cached source box. -/
theorem fromSource_box :
    (fromSource nonzero unit degree degreeTwo index source).val.box = source.val.box := by
  unfold fromSource
  rewrite [OwnerBridge.cast_box]
  rfl

/-- Both robust rebase endpoint certificates reuse the exact cached source bound. -/
theorem fromSource_bounds :
    (fromSource nonzero unit degree degreeTwo index source).val.leftClearance.bound = source.val.clearance.bound ∧
      (fromSource nonzero unit degree degreeTwo index source).val.rightClearance.bound =
        source.val.clearance.bound := by
  constructor
  · unfold fromSource
    rewrite [OwnerBridge.cast_leftClearance_bound]
    rfl
  · unfold fromSource
    rewrite [OwnerBridge.cast_rightClearance_bound]
    rfl

open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)

/-- Build the final robust rebase from the actual saved source state at every target occurrence.

The actual isolated and robust frames retain their complete original
identities. Every bridge consumes its already saved robust-source state;
the original identity-labelled matching reads the actual frame count.
-/
def fromSources {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (prepared : Frame.Preparation.Prepared nonzero degree degreeTwo)
    (robust : {actual : ChamberFrame //
      actual = robustChamberFrame nonzero unit degree degreeTwo})
    (sources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Power.Unit.Source.Preparation.Prepared nonzero unit degree degreeTwo index)) :
    Progressive.Chamber.Overlap.ChamberOverlap prepared.frame robust.val := by
  let canonicalDegreeEq := congrArg ChamberFrame.degree prepared.frame_eq
  let degreeEq := canonicalDegreeEq.trans (Frame.Basic.chamberFrame_degree nonzero degree degreeTwo)
  let leftPolynomial := congrArg ChamberFrame.polynomial prepared.frame_eq
  let rightPolynomial := congrArg ChamberFrame.polynomial robust.property
  let bridgeAt := fun index : prepared.frame.Index =>
    ((fromSource nonzero unit degree degreeTwo (Fin.cast canonicalDegreeEq index)
      (sources.get (Fin.cast degreeEq index))).val).cast leftPolynomial.symm rightPolynomial.symm
  let bridges := Data.Vector.Basic.vectorOfFn bridgeAt
  exact
    { matching := Data.Fin.Bijection.cast
        (canonicalDegreeEq.trans ((isolationRobustCountEq nonzero unit degree degreeTwo).trans
          (congrArg ChamberFrame.degree robust.property).symm))
      bridge := fun index => bridges index
      bridge_refines_left := by
        intro index
        rewrite [Data.Vector.Basic.vectorOfFn_apply]
        rcases prepared with ⟨frame, _, _, _, ⟨frameEq, _, _, _⟩⟩
        rcases robust with ⟨actual, robustEq⟩
        cases frameEq
        cases robustEq
        rewrite [OwnerBridge.cast_box]
        have original := (isolationRobustOverlap nonzero unit degree degreeTwo).bridge_refines_left index
        exact (congrArg (fun bridge : OwnerBridge _ _ =>
          bridge.box.Refines ((Frame.Basic.chamberFrame nonzero degree degreeTwo).owner index).box)
            (fromSource nonzero unit degree degreeTwo index (sources.get
              (Fin.cast (Frame.Basic.chamberFrame_degree nonzero degree degreeTwo) index))).property).mpr original
      bridge_refines_right := by
        intro index
        rewrite [Data.Vector.Basic.vectorOfFn_apply]
        rcases prepared with ⟨frame, _, _, _, ⟨frameEq, _, _, _⟩⟩
        rcases robust with ⟨actual, robustEq⟩
        cases frameEq
        cases robustEq
        rewrite [OwnerBridge.cast_box]
        have original := (isolationRobustOverlap nonzero unit degree degreeTwo).bridge_refines_right index
        exact (congrArg (fun bridge : OwnerBridge _ _ => bridge.box.Refines
          ((robustChamberFrame nonzero unit degree degreeTwo).owner
            (Fin.cast (isolationRobustCountEq nonzero unit degree degreeTwo) index)).box)
              (fromSource nonzero unit degree degreeTwo index (sources.get
                (Fin.cast (Frame.Basic.chamberFrame_degree nonzero degree degreeTwo) index))).property).mpr original }

/-- The final overlap reads the original bridge prepared from its supplied saved source. -/
theorem fromSources_bridge {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (prepared : Frame.Preparation.Prepared nonzero degree degreeTwo)
    (robust : {actual : ChamberFrame //
      actual = robustChamberFrame nonzero unit degree degreeTwo})
    (sources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Power.Unit.Source.Preparation.Prepared nonzero unit degree degreeTwo index))
    (index : prepared.frame.Index) :
    (fromSources nonzero unit degree degreeTwo prepared robust sources).bridge index =
      ((fromSource nonzero unit degree degreeTwo (Fin.cast (congrArg ChamberFrame.degree prepared.frame_eq) index)
        (sources.get (Fin.cast ((congrArg ChamberFrame.degree prepared.frame_eq).trans
          (Frame.Basic.chamberFrame_degree nonzero degree degreeTwo)) index))).val).cast
        (congrArg ChamberFrame.polynomial prepared.frame_eq).symm
        (congrArg ChamberFrame.polynomial robust.property).symm := by
  unfold fromSources
  exact Data.Vector.Basic.vectorOfFn_apply _ _

/-- The saved final overlap retains the original complete identity-labelled degree cast. -/
theorem fromSources_matching {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (prepared : Frame.Preparation.Prepared nonzero degree degreeTwo)
    (robust : {actual : ChamberFrame //
      actual = robustChamberFrame nonzero unit degree degreeTwo})
    (sources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Power.Unit.Source.Preparation.Prepared nonzero unit degree degreeTwo index)) :
    (fromSources nonzero unit degree degreeTwo prepared robust sources).matching = Data.Fin.Bijection.cast
      ((congrArg ChamberFrame.degree prepared.frame_eq).trans
        ((isolationRobustCountEq nonzero unit degree degreeTwo).trans
          (congrArg ChamberFrame.degree robust.property).symm)) := by rfl

end Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap.Preparation

end
