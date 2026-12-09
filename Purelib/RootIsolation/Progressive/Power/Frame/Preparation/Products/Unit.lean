module

public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
public import Purelib.Data.Fin.Bijection.Cache
import Purelib.RootIsolation.Power.Localization.Product
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Data.Fin.Bijection.Search

/-!
# Original root products by a retained unit factor

Products can consume an already materialized original output bank. Their
stored selections induce a bijection on that same complete root frame;
two retained direction vectors realize the selected numerical action.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Prepared

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Vector (DependentVector)

variable {parameter : Canonical} {nonzero : parameter ≠ 0}
  {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

namespace ProductEntry

variable {frame : Prepared nonzero degree degreeTwo}
  {roots : CoherentRoot.Family frame.isolation.tracks}
  {localized : Residual.Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero degree degreeTwo)}
  {factor : GeometricApproximation} {index : Fin degree.value}

/-- The retained product realizes multiplication of its same saved root output and supplied factor.

The comparison uses the product's pointwise stored sample identity. Both
original programs are retained; no root output or multiplication is
prepared again to establish the operational readback.
-/
def named (entry : ProductEntry frame roots localized factor index) :
    NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.ofApproximation entry.output.val.toApproximation)
        (CoherentNamed.ofApproximation factor.toApproximation)).name
      (CoherentNamed.ofApproximation entry.product.val.toApproximation).name :=
  Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    entry.output.val.toApproximation factor.toApproximation entry.product.val.toApproximation
    (fun stage => (congrArg (fun value : GeometricApproximation => value.sample stage) entry.product.property).trans
      (GeometricApproximation.mul_sample entry.output.val factor stage))

end ProductEntry

namespace Products

/-- Select a product of one supplied saved output using its same original root certificate. -/
private def prepareOutputEntry (ambient : Geometry.Rational.Box)
    (track : RootIsolation.Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (certificate : CoherentRoot.CertifiedName track)
    (output : {value : GeometricApproximation // value = certificate.geometric})
    (localized : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :=
  let selected := Power.Localization.selectProduct nonzero degreeTwo localized certificate output factor unit
  (⟨output, selected⟩ :
    (saved : {value : GeometricApproximation // value = certificate.geometric}) ×
      (product : {value : GeometricApproximation // value = saved.val.mul factor}) ×
        Provenance.Power.PowerIdentity
          (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter ×
          localized.RootSelection product.val)

/-- Materialize products of the supplied original output bank without rebuilding those outputs.

The stored spine is consumed structurally. Each original output reaches
selectProduct as an actual value beside its same retained certificate.
The original frame localization and common factor are bound before the
entry callbacks; the result is the existing Products container.
-/
def ofOutputs (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (outputs : Outputs frame roots)
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) : Products frame roots factor :=
  let ambient := RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)
  let localized := frame.localization
  let entries := outputs.mapValues (target := fun index _ => ProductEntry frame roots localized factor index)
    (fun index output =>
      let track : RootIsolation.Track.Basic.WindingOneTrack
          (Power.Gaussian.rootPolynomial parameter degree) ambient := (frame.track index).val
      let certificate := frame.root roots index
      let entry := prepareOutputEntry ambient track certificate output localized factor unit
      ⟨entry.1, entry.2.1, entry.2.2.1, entry.2.2.2⟩)
  ⟨⟨localized, rfl⟩, entries⟩

variable {frame : Prepared nonzero degree degreeTwo}
  {roots : CoherentRoot.Family frame.isolation.tracks} {factor : GeometricApproximation}

/-- Supplied-output product preparation retains the same actual original output at every index. -/
theorem ofOutputs_output (outputs : Outputs frame roots) (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) (index : Fin degree.value) :
    ((ofOutputs frame roots outputs factor unit).get index).output.val = (outputs.get index).val := by
  unfold ofOutputs get
  rewrite [DependentVector.mapValues_get]
  rfl

/-- Read the original selected owner index of the same stored product. -/
@[expose] def owner (products : Products frame roots factor) (index : Fin degree.value) : Fin degree.value :=
  Power.Localization.ownerIndex (products.get index).selection

/-- Multiplication by a retained unit-period factor selects distinct original root owners.

Equal selected owners compare the actual products through the supplied
original output bank. The factor's positive unit power cancels that same
factor without an additional apartness preparation, and the original
family separation then identifies both input indices.
-/
theorem owner_injective (products : Products frame roots factor) (outputs : Outputs frame roots)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    Function.Injective products.owner := by
  intro first last equal
  if same : first = last then exact same else
    let firstEntry := products.get first
    let lastEntry := products.get last
    let firstValue := CoherentNamed.ofApproximation firstEntry.output.val.toApproximation
    let lastValue := CoherentNamed.ofApproximation lastEntry.output.val.toApproximation
    let multiplier := CoherentNamed.ofApproximation factor.toApproximation
    have firstSelected := frame.selected_output roots outputs products.1.val products.1.property
      firstEntry.product.val firstEntry.selection
    have lastSelected := frame.selected_output roots outputs products.1.val products.1.property
      lastEntry.product.val lastEntry.selection
    have targetNames : (outputs.get (products.owner first)).val.toApproximation.toNamed =
        (outputs.get (products.owner last)).val.toApproximation.toNamed :=
      congrArg (fun index : Fin degree.value => (outputs.get index).val.toApproximation.toNamed) equal
    have productValues := (firstSelected.transport rfl targetNames).trans lastSelected.symm
    have scaled : NamedEquivalent (CoherentNamed.mul multiplier firstValue).name
        (CoherentNamed.mul multiplier lastValue).name :=
      (Name.Coherent.Arithmetic.Product.Laws.coherentMul_comm multiplier firstValue).trans
        (firstEntry.named.trans (productValues.trans
          (lastEntry.named.symm.trans (Name.Coherent.Arithmetic.Product.Laws.coherentMul_comm lastValue multiplier))))
    have values := Division.Cancellation.coherentMul_cancel_left_of_power multiplier firstValue lastValue
      (CoherentNamed.Coherence.exact 1) (Name.Apart.Exact.exactApart 1 (by decide))
      degree.value degree.positive unit scaled
    exact (frame.outputs_distinct roots first last same firstEntry.output lastEntry.output values).elim

/-- Complete and materialize the actual product-selected owner permutation on its same original finite indices.

The original forward map reads saved selections. Bounded inverse search
is performed while the two original direction vectors are materialized;
Values.toBijection later consumes those same vectors without new selection
or on-demand inverse search. The raw original bijection remains retained.
-/
def prepareMatching (products : Products frame roots factor) (outputs : Outputs frame roots)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    (original : Fin.Bijection degree.value degree.value) ×
      {_values : Fin.Bijection.Values original // ∀ index, original.forward index = products.owner index} :=
  let injective := products.owner_injective outputs unit
  let original := Fin.Bijection.ofInjectiveEndomap products.owner injective
  ⟨original, ⟨Fin.Bijection.prepareValues original,
    Fin.Bijection.ofInjectiveEndomap_forward products.owner injective⟩⟩

end Products

end Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Prepared
