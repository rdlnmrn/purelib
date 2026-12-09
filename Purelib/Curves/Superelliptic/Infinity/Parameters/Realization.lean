module

public import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Localization
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Positive
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Original occurrence frames and input-power readings for infinity parameter roots

One existing parameter-root bank supplies its original localization view and
complete occurrence frame. The existing Frame.Realization retains that same
frame, separation and support. Each comparison entry keeps the actual
occurrence name and the operational comparison from the same paid parameter
tail through its saved output and root certificate. Saved component inputs
also realize their actual unit-power readings in the original paid leading
source boxes, retaining each position and independent output-request floor.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace OuterRadius.ParameterRoots

/-- Two retained endpoint banks for the same payment have the same original positive degree.

Only their existing scalar degree readbacks identify the two original
RootDegree values. Neither endpoint bank, frame nor numerical degree is
reconstructed by this equality.
-/
theorem degree_eq
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Rat.Fraction.Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    {lastPoint : Canonical}
    {lastOutside : payment.radius.val ^ 2 ≤ normSq lastPoint} {lastRequested : Nat}
    (first : payment.ParameterRoots point outside requested)
    (last : payment.ParameterRoots lastPoint lastOutside lastRequested) :
    first.degree.val = last.degree.val := by
  have record_eq (firstDegree lastDegree : Nat.Positive.RootDegree)
      (same : firstDegree.value = lastDegree.value) : firstDegree = lastDegree := by
    cases firstDegree
    cases lastDegree
    cases same
    rfl
  exact record_eq first.degree.val last.degree.val
    (first.degree.property.trans last.degree.property.symm)

namespace Inputs

/-- A paid reading of a retained input power lies in its original component box.

The supplied position reads the same original parameter and input output.
Its component's saved width and sample-box bound pay membership at the
original output-request index without any signed mesh comparison.
-/
theorem power_inside
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
    {powers : LeadingPowers charts} {additional : Option (List Rat.Fraction.Rational)}
    (movement : PowerPayments powers movementStart)
    (paidRadius : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    {point : Canonical} {outside : paidRadius.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : paidRadius.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (position : Position prepared.components.decomposition) (index : Nat)
    (later : PowerPayments.OutputPaid movement position.1 index) :
    LeadingPowers.Contains powers position.1
      ((inputs.get position.1 position.2).geometric.sample index ^ curve.infinityBasePower) :=
  PowerPayments.sample_inside (sheets := sheets) (curve := curve) (prepared := prepared)
    (charts := charts) (powers := powers) (requested := movementStart)
    movement position.1 paidRadius.inner.val paidRadius.inner.property.2.le
    (paidRadius.inner_le_extra (combinedWidths_movement (movement.width_member position.1)))
    (roots.parameter (roots.nativeIndex position.1 position.2))
    (inside := roots.input_inside (roots.nativeIndex position.1 position.2) position.1)
    (inputs.get position.1 position.2)
    (fun stage => roots.sample_box (roots.nativeIndex position.1 position.2) stage)
    (index := index) later

end Inputs

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Rat.Fraction.Rational)}

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

namespace Realization

/-- One actual original occurrence name and its comparison from the same saved paid parameter tail.

The exact tuple stores the original coherent value rather than a sampler
identity. The equality identifies its original occurrence; the comparison
keeps the actual paid source and target with independent finite requests.
-/
@[expose] def Entry (roots : payment.ParameterRoots point outside requested)
    (realized : Power.Frame.Realization point⁻¹ roots.degree.val) (index : Fin roots.degree.val.value) :=
  (value : {actual : CoherentNamed // actual = (realized.2.val.owners index).value realized.1}) ×
    NamedEquivalent (CoherentNamed.ofApproximation (roots.parameter index).toApproximation).name
      value.val.name

end Realization

/-- The original complete frame realization with actual names and comparisons at every original root index.

This is an exact dependent tuple using the existing Frame.Realization and
DependentVector owners. No second isolation, alternate bank or matching
certificate is introduced.
-/
@[expose] def Realization (roots : payment.ParameterRoots point outside requested) :=
  (realized : Power.Frame.Realization point⁻¹ roots.degree.val) ×
    DependentVector (Realization.Entry roots realized)

/-- Build one comparison entry using the actual retained track, certificate, output and paid tail.

Only the displayed occurrence equality is used for index transport. The
original numerical values feed both comparison links and the same original
occurrence-name constructor before the completed entry is retained.
-/
private def prepareEntry (parameter : Canonical) (degree : Nat.Positive.RootDegree)
    (nonzero : parameter ≠ 0) (ambient : Geometry.Rational.Box)
    (track : Power.Track parameter degree ambient) (certificate : CoherentRoot.CertifiedName track)
    (output : {value : GeometricApproximation // value = certificate.geometric})
    {target : Rat.Fraction.Rational} {floor : Nat}
    (tail : certificate.Resampling output target floor)
    (occurrence : Power.Occurrence parameter degree)
    (same : occurrence = ⟨ambient, track⟩) :
    (value : {actual : CoherentNamed // actual = occurrence.value nonzero}) ×
      NamedEquivalent (CoherentNamed.ofApproximation tail.samples.val.toApproximation).name
        value.val.name := by
  let original : Power.Occurrence parameter degree := ⟨ambient, track⟩
  let named := original.prepareValue nonzero certificate
  let sourceToCertificate := tail.equivalent.symm.trans
    (certificate.geometric_agreesWith output.val (fun index =>
      congrArg (fun actual : GeometricApproximation => actual.sample index) output.property)).symm
  have value_eq : named.1.val = occurrence.value nonzero :=
    named.1.property.trans (congrArg (fun actual : Power.Occurrence parameter degree =>
      actual.value nonzero) same.symm)
  exact ⟨⟨named.1.val, value_eq⟩, sourceToCertificate.trans named.2⟩

/-- Materialize an original occurrence-frame realization from the same retained parameter-root bank.

The saved localization is read once and the original Frame.ofPreparation is
called once. Every original certificate, geometric output and paid tail is
read at its existing index; the new finite comparison vector is materialized
before any independent comparison requests.
-/
def prepareRealization (roots : payment.ParameterRoots point outside requested) : Realization roots := by
  let parameter := point⁻¹
  let degree := roots.degree.val
  have nonzero : parameter ≠ 0 := Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1
  let original := roots.frame
  let localized := original.localization
  let framed := Power.Frame.ofPreparation localized
  let realized : Power.Frame.Realization parameter degree :=
    ⟨nonzero, framed, Power.Frame.ofPreparation_separated localized,
      Power.Frame.ofPreparation_supported localized⟩
  let ambient := Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
    (Polynomial.Power.Gaussian.rootPolynomial parameter degree)
  let family := roots.family
  let outputs := roots.outputs
  let entries := DependentVector.ofFn (fun index : Fin degree.value =>
    let track := original.track index
    let certificate := original.root family index
    let output := outputs.get index
    let tail := (roots.get index).1
    let occurrence := framed.owners index
    have occurrence_eq : occurrence = (⟨ambient, track.val⟩ : Power.Occurrence parameter degree) :=
      ((Power.Frame.ofPreparation_owner localized index).trans
        (Power.Frame.ownersOfPreparation_eq localized index)).trans
        (congrArg (fun actual : Power.Track parameter degree ambient =>
          (⟨ambient, actual⟩ : Power.Occurrence parameter degree)) track.property.symm)
    (prepareEntry parameter degree nonzero ambient track.val certificate output tail occurrence occurrence_eq :
      Realization.Entry roots realized index))
  exact ⟨realized, entries⟩

namespace Realization

/-- Read the exact original complete occurrence-frame realization retained by this view. -/
@[expose] def actual {roots : payment.ParameterRoots point outside requested} (saved : Realization roots) :
    Power.Frame.Realization point⁻¹ roots.degree.val := saved.1

/-- Read the same materialized occurrence-name comparison at its original parameter-root index. -/
@[expose] def get {roots : payment.ParameterRoots point outside requested} (saved : Realization roots)
    (index : Fin roots.degree.val.value) : Entry roots saved.actual index := saved.2.get index

/-- Read the actual retained original occurrence value without constructing another root name. -/
@[expose] def value {roots : payment.ParameterRoots point outside requested} (saved : Realization roots)
    (index : Fin roots.degree.val.value) : CoherentNamed := (saved.get index).1.val

/-- The retained name is the complete original occurrence's division-safe root value. -/
theorem value_eq {roots : payment.ParameterRoots point outside requested} (saved : Realization roots)
    (index : Fin roots.degree.val.value) :
    saved.value index = (saved.actual.2.val.owners index).value saved.actual.1 :=
  (saved.get index).1.property

/-- Compare the same paid parameter name to the actual retained original occurrence name.

The stored comparison retains both programs and their original finite
request procedure. Its independent starts may differ from the paid tail's
original floor; no equality between sample functions is asserted.
-/
@[expose] def equivalent {roots : payment.ParameterRoots point outside requested} (saved : Realization roots)
    (index : Fin roots.degree.val.value) :
    NamedEquivalent (CoherentNamed.ofApproximation (roots.parameter index).toApproximation).name
      (saved.value index).name := (saved.get index).2

/-- The stored operational comparison also has the original occurrence name as its exact target index. -/
def original_equivalent {roots : payment.ParameterRoots point outside requested} (saved : Realization roots)
    (index : Fin roots.degree.val.value) :
    NamedEquivalent (CoherentNamed.ofApproximation (roots.parameter index).toApproximation).name
      ((saved.actual.2.val.owners index).value saved.actual.1).name :=
  (saved.equivalent index).transport rfl
    (congrArg (fun actual : CoherentNamed => actual.name) (saved.value_eq index))

end Realization

/-- The constructed realization retains the complete original frame of the same cached localization.

The retained input, elimination and isolation are those of the supplied
parameter-root bank. The equality reads the producer's first component;
it does not inspect or reconstruct the materialized entry vector.
-/
theorem prepareRealization_actual (roots : payment.ParameterRoots point outside requested) :
    (prepareRealization roots).actual =
      let localized := roots.frame.localization
      (⟨Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1,
        Power.Frame.ofPreparation localized, Power.Frame.ofPreparation_separated localized,
        Power.Frame.ofPreparation_supported localized⟩ : Power.Frame.Realization point⁻¹ roots.degree.val) := (rfl)

end OuterRadius.ParameterRoots

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
