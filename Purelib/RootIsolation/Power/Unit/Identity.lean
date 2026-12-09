module

public import Purelib.RootIsolation.Power.Unit.Nonidentity
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric

open Purelib.RootIsolation.Residual

/-!
# The original unit-power owner of the exact identity

One retained complete isolation selects the constant root one. Its original
bounded index, complete track and finite operational comparison identify
the same identity owner used by oriented power circuits.
-/

public section

namespace Purelib.RootIsolation.Power.Unit

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- A retained complete unit-power preparation with the fixed original owner of its exact root one.

The original positive degree and nontrivial sheet bound remain indices.
The selection keeps its actual localization and whole-program comparison
to the constant one, so its identity index is derived from original data.
-/
@[expose] def Identity (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) : Type :=
  (prepared : Global.Assignment.Preparation
    (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo)) ×
    prepared.RootSelection (GeometricApproximation.exact 1)

namespace Identity

variable {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}

/-- Select the exact root one's original unit owner using one complete isolation and its original elimination. -/
def ofDegree (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) : Identity degree atLeastTwo := by
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo
  let prepared := Global.Assignment.Preparation.ofInput input
  let source := GeometricApproximation.exact 1
  have power := Name.Coherent.Power.namedPower_exact_equivalent (1 : Gaussian.Basic.Canonical) degree.value
  rw [one_pow] at power
  have equation := (Name.Coherent.Power.namedPower_respects
    (CoherentNamed.ofApproximation source.toApproximation) (CoherentNamed.Coherence.exact 1)
    (Geometric.exact_equivalent 1).symm degree.value).trans power
  exact ⟨prepared, Power.Localization.selectRoot (by decide) degree atLeastTwo prepared source equation⟩

/-- Select the exact identity using the same already retained complete unit-power preparation.

The original exact source, unit power equation and root-selection operation
are unchanged. The supplied preparation remains the identity's actual parent;
the original selector and its comparison auxiliaries are reused.
-/
def ofPreparation (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo)) :
    Identity degree atLeastTwo := by
  let source := GeometricApproximation.exact 1
  have power := Name.Coherent.Power.namedPower_exact_equivalent (1 : Gaussian.Basic.Canonical) degree.value
  rw [one_pow] at power
  have equation := (Name.Coherent.Power.namedPower_respects
    (CoherentNamed.ofApproximation source.toApproximation) (CoherentNamed.Coherence.exact 1)
    (Geometric.exact_equivalent 1).symm degree.value).trans power
  exact ⟨prepared, Power.Localization.selectRoot (by decide) degree atLeastTwo prepared source equation⟩

/-- The identity constructor retains the supplied complete preparation exactly. -/
theorem ofPreparation_prepared (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo)) :
    (ofPreparation degree atLeastTwo prepared).1 = prepared := by
  rfl

/-- Read the identity's original selected isolation index at its same displayed positive power degree. -/
@[expose] def index (identity : Identity degree atLeastTwo) : Fin degree.value :=
  Power.Localization.ownerIndex identity.2

/-- Read the identity's same complete original root track from its retained isolation cache. -/
@[expose] def ownerTrack (identity : Identity degree atLeastTwo) :=
  identity.1.ownerTrack identity.2.1.2.owner

/-- The selected identity owner is the same original isolated unit-root track at its displayed index. -/
theorem ownerTrack_eq (identity : Identity degree atLeastTwo) :
    identity.ownerTrack =
      Power.Isolation.Track.isolatedTrack (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        degree atLeastTwo identity.index := Power.Localization.ownerTrack_eq_isolatedTrack identity.2

/-- The original identity owner box contains the exact Gaussian root one. -/
theorem inside (identity : Identity degree atLeastTwo) :
    ((owners degree atLeastTwo).owner identity.index).box.Contains 1 := by
  rw [owners_owner_box, ← identity.ownerTrack_eq]
  exact Global.Assignment.Preparation.RootSelection.exact_inside identity.2

/-- The exact identity program agrees with its same original complete root-owner program. -/
def equivalent (identity : Identity degree atLeastTwo) :
    NamedEquivalent (CoherentNamed.Coherence.exact 1).name
      (Purelib.Riemann.RootContinuation.CoherentRoot.named identity.ownerTrack).name :=
  (Geometric.exact_equivalent 1).trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed identity.2.2)

open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.Riemann.RootContinuation

/-- Transporting a retained root selection changes neither its original bounded owner nor its data. -/
private theorem transported_index
    (first last : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo))
    (same : first = last) (selected : first.RootSelection (GeometricApproximation.exact 1)) :
    Power.Localization.ownerIndex
      (Eq.mp (congrArg (fun prepared => prepared.RootSelection (GeometricApproximation.exact 1)) same) selected) =
        Power.Localization.ownerIndex selected := by
  cases same
  rfl

/-- The exact identity agrees with its same saved canonical Family output.

The supplied frame shares the identity's actual localization. The stored
root selection is transported to that same parent and its existing target
comparison is read through the actual retained Family approximation.
-/
def equivalent_output (identity : Identity degree atLeastTwo)
    (frame : Preparation.Prepared
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (same : identity.1 = frame.localization)
    (output : {value : GeometricApproximation // value = (frame.root roots identity.index).geometric}) :
    NamedEquivalent (CoherentNamed.Coherence.exact 1).name output.val.toApproximation.toNamed := by
  let selected : frame.localization.RootSelection (GeometricApproximation.exact 1) :=
    Eq.mp (congrArg (fun prepared => prepared.RootSelection (GeometricApproximation.exact 1)) same) identity.2
  have indexEq : Power.Localization.ownerIndex selected = identity.index :=
    transported_index identity.1 frame.localization same identity.2
  let actual : {value : GeometricApproximation // value =
      (frame.root roots (Power.Localization.ownerIndex selected)).geometric} :=
    ⟨output.val, output.property.trans (congrArg (fun index => (frame.root roots index).geometric) indexEq.symm)⟩
  exact (Geometric.exact_equivalent 1).trans
    (frame.selection_output_equivalent roots (GeometricApproximation.exact 1) selected actual)

/-- The saved identity-root product agrees with the same actual common factor.

The actual output and product are supplied stored values. Original pointwise
multiplication congruence uses the exact identity comparison and the same
factor; it does not construct a replacement multiplication output.
-/
def product_factor_equivalent (identity : Identity degree atLeastTwo)
    (frame : Preparation.Prepared
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (same : identity.1 = frame.localization)
    (output : {value : GeometricApproximation // value = (frame.root roots identity.index).geometric})
    (factor : GeometricApproximation)
    (product : {value : GeometricApproximation // value = output.val.mul factor}) :
    NamedEquivalent product.val.toApproximation.toNamed factor.toApproximation.toNamed := by
  let one := GeometricApproximation.exact 1
  let sameRoot := (identity.equivalent_output frame roots same output).symm.trans (Geometric.exact_equivalent 1)
  exact Name.Coherent.Arithmetic.Product.Congruence.pointwiseMul_respects
    output.val.toApproximation one.toApproximation factor.toApproximation product.val.toApproximation
    factor.toApproximation sameRoot
    (fun stage => (congrArg (fun value : GeometricApproximation => value.sample stage) product.property).trans
      (GeometricApproximation.mul_sample output.val factor stage))
    (fun stage => (Gaussian.Basic.one_mul (factor.sample stage)).symm)

/-- The same saved identity product selects the original owner of the actual common phase factor.

Both comparisons and both box containments concern the supplied saved programs.
Separated original owners exclude a different product index. The phase's
owner-box track is never identified with a canonical ambient track.
-/
theorem product_ownerIndex (identity : Identity degree atLeastTwo)
    (frame : Preparation.Prepared
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (same : identity.1 = frame.localization)
    (selected : Nonidentity degree (owners degree atLeastTwo))
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (products : Preparation.Prepared.Products frame roots factor.val) :
    Power.Localization.ownerIndex
      (Preparation.Prepared.Products.selection products identity.index) = selected.1 := by
  let source := Preparation.Prepared.Products.get products identity.index
  let owner := Preparation.Prepared.Products.selection products identity.index
  let index := Power.Localization.ownerIndex owner
  by_cases equal : index = selected.1
  · exact equal
  · let target := Preparation.Prepared.Products.get products index
    let certificate := frame.root roots index
    let sameProduct := identity.product_factor_equivalent frame roots same
      source.output factor.val source.product
    let toTarget := frame.selection_output_equivalent roots source.product.val owner target.output
    let equivalent := GeometricApproximation.equivalent_of_named target.output.val factor.val
      (toTarget.symm.trans sameProduct)
    have separated : ((owners degree atLeastTwo).owner index).box.Separated
        ((owners degree atLeastTwo).owner selected.1).box :=
      (owners degree atLeastTwo).pairwiseSeparated index selected.1 equal
    have inside (stage : Nat) : ((owners degree atLeastTwo).owner index).box.Contains
        (target.output.val.sample stage) := by
      have boxes : ((owners degree atLeastTwo).owner index).box = (frame.track index).val.initial.box :=
        (owners_owner_box degree atLeastTwo index).trans
          (congrArg (fun track => track.initial.box) (frame.track index).property).symm
      have sampled : target.output.val.sample stage = certificate.approximation.sample stage :=
        congrArg (fun value : GeometricApproximation => value.sample stage) target.output.property
      exact Eq.mpr (congrArg (fun box => box.Contains (target.output.val.sample stage)) boxes)
        (Eq.mpr (congrArg (fun point => (frame.track index).val.initial.box.Contains point) sampled)
          (certificate.sample_initial_inside stage))
    exact (Equivalent.not_of_separated inside (selected.factor_inside factor) separated equivalent).elim

end Identity

end Purelib.RootIsolation.Power.Unit
