module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Budget
public import Purelib.RootIsolation.FTA.Squarefree.Prepare
public import Purelib.RootIsolation.Newton.Restart.Separated.Overlap
public import Purelib.RootIsolation.Owner.Bridge.Specialization
public import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Owner.Local.Track
import Purelib.RootIsolation.Track.Newton.Build
import Purelib.RootIsolation.Subdivision.WindingOne
import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Carry an original winding owner through one paid affine step

The actual polynomial at the target parameter shares the original source
box by Rouché transport. Bounded safe subdivision supplies a single
refinement inside both that transported box and the restarted box. The
restarted target owner retains the boundary floor for the next step.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Elimination.Axis.Certificate.AxisSafeCuts (AxisEliminationCertificate)
open Purelib.RootIsolation
open Owner.Bridge.Basic (OwnerBridge)
open Owner.Local.Basic (LocalOwner)
open State.WindingOne.Basic (WindingOneState)
open Track.Basic (WindingOneTrack)
open Newton.Restart.Separated (Overlap)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}

set_option genInjectivity false in
/-- The squarefree input and one retained axis certificate for an original fibre.

Every root on that fibre uses the same original input and elimination.
The cached certificate concerns the literal specialized polynomial.
-/
public structure RootFibre (data : Prepared family origin direction interval) (parameter : Rational) where
  /-- The actual squarefree input for the literal original specialization. -/
  input : FTA.Squarefree.Input (data.polynomialAt parameter)
  /-- One cached axis elimination for the roots on that same fibre. -/
  elimination : AxisEliminationCertificate (data.polynomialAt parameter) input.eliminationDegree
  /-- The retained elimination is the exact one computed by this input. -/
  elimination_eq : elimination = input.elimination

constructive_injectivity RootFibre

namespace RootFibre

/-- Prepare one reusable original fibre input and its exact axis eliminants from the retained interval floors. -/
public def ofRegular (regular : data.Regular) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1)
    {parameter : Rational} (inside : interval.Contains parameter) : RootFibre data parameter := by
  let degree := family.coeffs.length - 1
  have degreePositive : 0 < degree := (show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo
  have tableBound : family.coeffs.length ≤ degree + 1 := by unfold degree; omega0
  have leading := regular.specializationLeading inside
  let admitted := Resultant.squarefreeAt family degree degreePositive tableBound
    (Affine.line origin direction parameter)
    leading.nonzero (data.resultant.eval_nonzero regular.resultantPositive inside)
  have squarefree : SquarefreeCertificate (data.polynomialAt parameter) :=
    Eq.mp (congrArg SquarefreeCertificate admitted.1.property) admitted.2
  let input : FTA.Squarefree.Input (data.polynomialAt parameter) :=
    ⟨squarefree, leading.degree_eq ▸ degreeAtLeastTwo⟩
  exact ⟨input, input.elimination, rfl⟩

/-- The original owner's refiner uses the same retained fibre squarefreeness and eliminants. -/
public def track {parameter : Rational} (fibre : RootFibre data parameter)
    (owner : LocalOwner (data.polynomialAt parameter)) : WindingOneTrack (data.polynomialAt parameter) owner.box :=
  Track.Newton.Build.ofInitial fibre.input.degreeAtLeastTwo fibre.input.squarefree fibre.elimination owner.initialState

/-- The track starts at the original local owner's exact box. -/
public theorem track_initialBox {parameter : Rational} (fibre : RootFibre data parameter)
    (owner : LocalOwner (data.polynomialAt parameter)) : (fibre.track owner).initial.box = owner.box := (rfl)

/-- Refine an original target owner by bounded safe subdivision before a prescribed restart.

The original owner's initial winding state and the retained fibre
eliminants supply the strict, accurate refinement consumed by the restart.
-/
public def restartTrack {parameter : Rational} (fibre : RootFibre data parameter)
    (owner : LocalOwner (data.polynomialAt parameter)) : WindingOneTrack (data.polynomialAt parameter) owner.box :=
  Subdivision.WindingOne.ofInitial fibre.input fibre.elimination owner.initialState

/-- The restart track occupies the exact original target owner's box. -/
public theorem restartTrack_initialBox {parameter : Rational} (fibre : RootFibre data parameter)
    (owner : LocalOwner (data.polynomialAt parameter)) : (fibre.restartTrack owner).initial.box = owner.box := by
  unfold restartTrack
  rewrite [Subdivision.WindingOne.ofInitial_initial]
  rfl

end RootFibre

namespace RootStepBudget

/-- A local winding owner in the common fibre box whose clearance pays the shared step floor. -/
public abbrev Carrier (budget : RootStepBudget bounds) (parameter : Rational) :=
  {owner : LocalOwner (data.polynomialAt parameter) //
    owner.box.Refines bounds.fibreBox ∧ budget.floor ≤ owner.clearance.bound}

set_option genInjectivity false in
/-- One restart with its exact original track overlap and new winding state.

The overlap retains the same selected refinement in the old and new boxes.
The centered state occupies the exact box chosen by that restart, and its
actual boundary clearance pays the shared continuation floor.
-/
public structure Recentered (budget : RootStepBudget bounds) {parameter : Rational} {parentBox : Box}
    (inside : interval.Contains parameter) (track : WindingOneTrack (data.polynomialAt parameter) parentBox) where
  /-- The actual original refinement and its centered restart input. -/
  overlap : Overlap track (bounds.atParameter inside) budget.radius
  /-- The new winding state produced from that same restart. -/
  centeredState : WindingOneState (data.polynomialAt parameter) overlap.input.centeredBox
  /-- The retained centered state occupies exactly the original computed restart box. -/
  box_eq : centeredState.box = overlap.input.centeredBox
  /-- The retained centered boundary pays the shared floor. -/
  floorPaid : budget.floor ≤ centeredState.clearance.bound

constructive_injectivity Recentered

/-- Restart the exact supplied track with the common budgets and retain its shared owner witness. -/
public def recenter (budget : RootStepBudget bounds) {parameter : Rational} {parentBox : Box}
    (inside : interval.Contains parameter) (track : WindingOneTrack (data.polynomialAt parameter) parentBox)
    (degreeAtLeastTwo : 2 ≤ (data.polynomialAt parameter).natDegree) :
    Recentered budget inside track := by
  have degreePositive := (show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo
  let overlap := Overlap.ofTrack (separation := bounds.atParameter inside) track degreePositive
    budget.radius budget.radiusPositive bounds.outsideClearance bounds.outsideClearancePositive
    (fun _ small => bounds.restartMargins inside small budget.radiusSmall) (budget.taylorPaid inside)
  let centered := overlap.input.centeredStateWithDerivativeBound degreeAtLeastTwo budget.derivativeBound
    budget.derivativePositive (budget.derivativeUpper inside)
  have enough := overlap.input.centeredStateWithDerivativeBound_clearance degreeAtLeastTwo budget.derivativeBound
    budget.derivativePositive (budget.derivativeUpper inside)
  rw [overlap.radius_eq, bounds.atParameter_margin inside, ← budget.floor_eq] at enough
  exact ⟨overlap, centered, overlap.input.centeredStateWithDerivativeBound_box degreeAtLeastTwo
    budget.derivativeBound budget.derivativePositive (budget.derivativeUpper inside), enough⟩

/-- Pass the exact restarted box and clearance to the next original parameter step. -/
public def Recentered.owner {budget : RootStepBudget bounds} {parameter : Rational} {parentBox : Box}
    {inside : interval.Contains parameter} {track : WindingOneTrack (data.polynomialAt parameter) parentBox}
    (restart : Recentered budget inside track) : budget.Carrier parameter :=
  let retained := restart.centeredState
  ⟨⟨retained.box, retained.proper, retained.clearance, retained.rawWindingFour⟩,
    retained.refinesAmbient.trans restart.overlap.input.centeredBox_refines, restart.floorPaid⟩

/-- The owner passed to the next step retains the original restarted box. -/
public theorem Recentered.owner_box {budget : RootStepBudget bounds} {parameter : Rational} {parentBox : Box}
    {inside : interval.Contains parameter} {track : WindingOneTrack (data.polynomialAt parameter) parentBox}
    (restart : Recentered budget inside track) :
    restart.owner.val.box = restart.centeredState.box := (rfl)

/-- Carry a paid local owner to the original specialization at the exact target parameter.

The actual target's normalized coefficient table and the exact two original
parameter points supply the Rouché connection on the original source box.
-/
public def bridgeAt (budget : RootStepBudget bounds) (regular : data.Regular) {start finish : Rational}
    (source : budget.Carrier start) (startInside : interval.Contains start) (finishInside : interval.Contains finish)
    (paid : budget.movement.cost * normSq (Affine.line origin direction finish - Affine.line origin direction start) <
      budget.floor) : OwnerBridge (data.polynomialAt start) (data.polynomialAt finish) :=
  OwnerBridge.ofSpecialization budget.movement source.val source.property.1 (bounds.parameterInside startInside)
    (bounds.parameterInside finishInside) (regular.specializationLeading finishInside).normalized
    (paid.trans_le source.property.2)

/-- A bridge to an original affine point keeps the exact starting owner box. -/
public theorem bridgeAt_box (budget : RootStepBudget bounds) (regular : data.Regular) {start finish : Rational}
    (source : budget.Carrier start) (startInside : interval.Contains start) (finishInside : interval.Contains finish)
    (paid : budget.movement.cost * normSq (Affine.line origin direction finish - Affine.line origin direction start) <
      budget.floor) :
    (budget.bridgeAt regular source startInside finishInside paid).box = source.val.box :=
  OwnerBridge.ofSpecialization_box budget.movement source.val source.property.1
    (bounds.parameterInside startInside) (bounds.parameterInside finishInside)
    (regular.specializationLeading finishInside).normalized (paid.trans_le source.property.2)

end RootStepBudget

set_option genInjectivity false in
/-- One actual affine root step with its original source owner, bridge and target restart.

The bridge retains exactly the source box. The target restart refines the
bridge's actual right owner by safe subdivision on the original target fibre.
-/
public structure RootStep (budget : RootStepBudget bounds) {start finish : Rational}
    (source : budget.Carrier start) (fibre : RootFibre data finish) (finishInside : interval.Contains finish) where
  /-- The exact Rouché transport on the original local source box. -/
  bridge : OwnerBridge (data.polynomialAt start) (data.polynomialAt finish)
  /-- The bridge carries the source's exact box. -/
  bridgeBox : bridge.box = source.val.box
  /-- The actual target-track refinement and restart. -/
  restarted : RootStepBudget.Recentered budget finishInside (fibre.restartTrack bridge.rightOwner)

constructive_injectivity RootStep

/-- Transport and restart the actual original source owner at a paid target parameter. -/
public def RootStep.build (budget : RootStepBudget bounds) (regular : data.Regular) {start finish : Rational}
    (source : budget.Carrier start) (fibre : RootFibre data finish)
    (startInside : interval.Contains start) (finishInside : interval.Contains finish)
    (paid : budget.movement.cost * normSq (Affine.line origin direction finish - Affine.line origin direction start) <
      budget.floor) : RootStep budget source fibre finishInside :=
  let bridge := budget.bridgeAt regular source startInside finishInside paid
  let same := budget.bridgeAt_box regular source startInside finishInside paid
  let restart := budget.recenter finishInside (fibre.restartTrack bridge.rightOwner) fibre.input.degreeAtLeastTwo
  ⟨bridge, same, restart⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
