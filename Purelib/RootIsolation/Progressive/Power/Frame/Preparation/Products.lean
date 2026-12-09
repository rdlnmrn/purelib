module

public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Localization
public import Purelib.Riemann.RootContinuation.CoherentRoot.Family
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Provenance.Power
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
public import Purelib.RootIsolation.Power.Localization
public import Purelib.RootIsolation.Exact.Separation
import Purelib.RootIsolation.Power.Localization.Product
public import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.Exact.Basic

import Purelib.Riemann.RootContinuation.CoherentRoot.Comparison

open Purelib.RootIsolation.Residual

/-!
# Retained products of one original power-frame root family

The supplied original root family owns every certificate and its state cache.
One materialized dependent vector stores each actual geometric output and its
single original product selection. All entries share the same saved frame
localization and supplied unit-period factor.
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

/-- Read the actual root-family certificate at the original prepared track's degree index.

The original isolation's stored length equation transports the bounded index.
Lookup returns the retained certificate, approximation and state cache without
constructing another root track or coherent name.
-/
@[expose] def root (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (index : Fin degree.value) :
    CoherentRoot.CertifiedName (frame.track index).val :=
  roots.get (frame.isolation.trackIndex
    (Fin.cast (Power.Gaussian.rootPolynomial_degree parameter degree).symm index))

/-- Prepared family lookup is the same original stored-list lookup at its retained bounded index. -/
theorem root_eq_get (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (index : Fin degree.value) :
    frame.root roots index = roots.get (frame.isolation.trackIndex
      (Fin.cast (Power.Gaussian.rootPolynomial_degree parameter degree).symm index)) := rfl

/-- Actual geometric outputs cached at every original retained family occurrence. -/
abbrev Outputs (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) :=
  DependentVector (fun index : Fin degree.value =>
    {value : GeometricApproximation // value = (frame.root roots index).geometric})

/-- Materialize one original certificate's geometric view using the supplied actual ambient value. -/
private def prepareOutput (ambient : Geometry.Rational.Box)
    (track : RootIsolation.Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (certificate : CoherentRoot.CertifiedName track) :
    {value : GeometricApproximation // value = certificate.geometric} :=
  ⟨certificate.geometric, rfl⟩

/-- Materialize each actual original root-family geometric output once before lookup.

The original ambient is bound outside the entry callback. Each certificate
is read from the same supplied Family; no root refinement, product or new
owner selection is constructed.
-/
def prepareOutputs (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) : Outputs frame roots :=
  let ambient := RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)
  DependentVector.ofFn (fun index : Fin degree.value =>
    let track : RootIsolation.Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial parameter degree) ambient := (frame.track index).val
    let certificate : CoherentRoot.CertifiedName track := frame.root roots index
    prepareOutput ambient track certificate)

namespace Outputs

/-- Read the same materialized geometric output at its original bounded family index. -/
@[expose] def get {frame : Prepared nonzero degree degreeTwo}
    {roots : CoherentRoot.Family frame.isolation.tracks} (outputs : Outputs frame roots) (index : Fin degree.value) :
    {value : GeometricApproximation // value = (frame.root roots index).geometric} := DependentVector.get outputs index

end Outputs

/-- Transport a supplied original certificate's power equation through its actual saved geometric output. -/
private def outputEquation (ambient : Geometry.Rational.Box)
    (track : RootIsolation.Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (certificate : CoherentRoot.CertifiedName track)
    (output : {value : GeometricApproximation // value = certificate.geometric}) :
    Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation output.val.toApproximation) degree.value parameter :=
  certificate.power_identity.transport
    (certificate.geometric_agreesWith output.val (fun stage =>
      congrArg (fun samples : GeometricApproximation => samples.sample stage) output.property)).symm

/-- The same supplied original root output retains its original finite-power equation. -/
def output_equation (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (index : Fin degree.value)
    (output : {value : GeometricApproximation // value = (frame.root roots index).geometric}) :
    Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation output.val.toApproximation) degree.value parameter :=
  let ambient := RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)
  outputEquation ambient (frame.track index).val (frame.root roots index) output

/-- Materialize the original power comparisons of supplied cached family outputs once with one shared ambient. -/
def prepareOutputEquations (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (outputs : (index : Fin degree.value) →
      {value : GeometricApproximation // value = (frame.root roots index).geometric}) :
    DependentVector (fun index : Fin degree.value => Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation (outputs index).val.toApproximation) degree.value parameter) :=
  let ambient := RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)
  DependentVector.ofFn (fun index =>
    outputEquation ambient (frame.track index).val (frame.root roots index) (outputs index))

/-- Distinct supplied family outputs cannot agree across their original complete isolation's positive gap. -/
theorem outputs_distinct (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (first last : Fin degree.value) (different : first ≠ last)
    (firstOutput : {value : GeometricApproximation // value = (frame.root roots first).geometric})
    (lastOutput : {value : GeometricApproximation // value = (frame.root roots last).geometric}) :
    Equivalence.NamedEquivalent firstOutput.val.toApproximation.toNamed lastOutput.val.toApproximation.toNamed →
      False := by
  intro same
  let firstCertificate := frame.root roots first
  let lastCertificate := frame.root roots last
  have separated : (frame.track first).val.initial.box.Separated (frame.track last).val.initial.box :=
    frame.isolation.trackAt_pairwiseSeparated _ _ (fun equal => different (Fin.ext
      (congrArg (fun index : Fin (Power.Gaussian.rootPolynomial parameter degree).natDegree => index.val) equal)))
  have firstSame := firstCertificate.geometric_agreesWith firstOutput.val (fun stage =>
    congrArg (fun samples : GeometricApproximation => samples.sample stage) firstOutput.property)
  have lastSame := lastCertificate.geometric_agreesWith lastOutput.val (fun stage =>
    congrArg (fun samples : GeometricApproximation => samples.sample stage) lastOutput.property)
  exact firstCertificate.not_equivalent_of_separation lastCertificate
    (Geometry.Rational.Box.separationCertificate separated) (firstSame.trans (same.trans lastSame.symm))

/-- Compare a selected actual program with the same retained Family output at its original owner index.

The selection already stores the complete original approximation comparison.
Its target track identity transports that comparison to the supplied actual
CertifiedName approximation before conversion to names, preserving its cache
and avoiding a default root approximation in the executable comparison.
-/
def selection_output_equivalent (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (source : GeometricApproximation) (selected : frame.localization.RootSelection source)
    (output : {value : GeometricApproximation // value =
      (frame.root roots (Power.Localization.ownerIndex selected)).geometric}) :
    Equivalence.NamedEquivalent source.toApproximation.toNamed output.val.toApproximation.toNamed := by
  let index := Power.Localization.ownerIndex selected
  let certificate := frame.root roots index
  have trackReadback : frame.localization.ownerTrack selected.1.2.owner = (frame.track index).val :=
    (Power.Localization.ownerTrack_eq_isolatedTrack selected).trans (frame.track index).property.symm
  have approximationReadback : CoherentRoot.approximation
      (frame.localization.ownerTrack selected.1.2.owner) = certificate.approximation :=
    (congrArg CoherentRoot.approximation trackReadback).trans certificate.approximation_eq.symm
  let comparison : Equivalence.Equivalent source.toApproximation certificate.approximation :=
    Eq.mp (congrArg (fun target => Equivalence.Equivalent source.toApproximation target)
      approximationReadback) selected.2
  let original := comparison.toNamed
  let named := original.transport rfl (congrArg CoherentNamed.name certificate.value_approximation.symm)
  let actual := certificate.geometric_agreesWith output.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) output.property)
  exact named.trans actual

/-- Transport a selected actual program to the same supplied Family output of its retained original owner. -/
def selected_output (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (outputs : frame.Outputs roots)
    (localized : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (localized_eq : localized = frame.localization) (source : GeometricApproximation)
    (selected : localized.RootSelection source) :
    NamedEquivalent source.toApproximation.toNamed
      (outputs.get (Power.Localization.ownerIndex selected)).val.toApproximation.toNamed := by
  cases localized_eq
  exact frame.selection_output_equivalent roots source selected (outputs.get (Power.Localization.ownerIndex selected))

/-- One original family output, product, power equation and complete retained owner selection.

The actual supplied localization remains the parent of the selection. Both
sample programs retain their full original geometric identities, including
the same root certificate and the same supplied multiplier.
-/
structure ProductEntry (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (factor : GeometricApproximation) (index : Fin degree.value) where
  /-- The same stored original root output and its complete geometric identity. -/
  output : {value : GeometricApproximation // value = (frame.root roots index).geometric}
  /-- The actual stored multiplication output with its same original operands. -/
  product : {value : GeometricApproximation // value = output.val.mul factor}
  /-- The saved power equation of the same actual stored product. -/
  equation : Provenance.Power.PowerIdentity
    (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter
  /-- The original localization and operational agreement already computed for this product. -/
  selection : localized.RootSelection product.val

/-- Build one saved root output and product selection with the supplied original ambient value.

The original track and certificate remain actual inputs. Sharing the ambient
outside a family callback avoids rebuilding its coefficient-computed square
for each original root, while the product and selection construction is unchanged.
-/
private def prepareEntry (ambient : Geometry.Rational.Box)
    (track : RootIsolation.Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (certificate : CoherentRoot.CertifiedName track)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :=
  let output := certificate.geometric
  let retained : {value : GeometricApproximation // value = certificate.geometric} := ⟨output, rfl⟩
  let selected := Power.Localization.selectProduct nonzero degreeTwo localized certificate retained factor unit
  (⟨retained, selected⟩ :
    (output : {value : GeometricApproximation // value = certificate.geometric}) ×
      (product : {value : GeometricApproximation // value = output.val.mul factor}) ×
        Provenance.Power.PowerIdentity
          (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter ×
        localized.RootSelection product.val)

/-- Materialize one root-family output and one original root-by-factor product selection.

The certificate is read from the supplied Family once. Its geometric output
is bound before the original selectProduct call, whose product, equation and
selected original owner are retained together without another multiplication.
-/
def prepareProduct (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1)
    (index : Fin degree.value) : ProductEntry frame roots localized factor index :=
  let ambient := RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)
  let track := (frame.track index).val
  let certificate := frame.root roots index
  let entry := prepareEntry ambient track certificate localized factor unit
  ⟨entry.1, entry.2.1, entry.2.2.1, entry.2.2.2⟩

/-- One actual prepared-frame localization and the materialized products of its original root family.

The saved localization retains its complete original equality. Each vector
entry has its original power-degree index, actual root output and original
selection parent; no replacement root-bank type is introduced.
-/
abbrev Products (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (factor : GeometricApproximation) :=
  (localized : {value : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree degreeTwo) // value = frame.localization}) ×
    DependentVector (fun index : Fin degree.value => ProductEntry frame roots localized.val factor index)

/-- Materialize each original root product once with one saved localization and the supplied common factor.

DependentVector stores the complete original entries before lookup. The
supplied Family, factor and unit equation are passed as values to each entry
constructor, and no complete isolation or root-family producer is invoked.
-/
def prepareProducts (frame : Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) : Products frame roots factor :=
  let ambient := RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)
  let localized := frame.localization
  let entries := DependentVector.ofFn (fun index : Fin degree.value =>
    let track : RootIsolation.Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial parameter degree) ambient := (frame.track index).val
    let certificate : CoherentRoot.CertifiedName track := frame.root roots index
    let entry := prepareEntry ambient track certificate localized factor unit
    ⟨entry.1, entry.2.1, entry.2.2.1, entry.2.2.2⟩)
  ⟨⟨localized, rfl⟩, entries⟩

namespace Products

variable {frame : Prepared nonzero degree degreeTwo}
  {roots : CoherentRoot.Family frame.isolation.tracks} {factor : GeometricApproximation}

/-- Read the actual saved entry at the same original power-degree index. -/
@[expose] def get (products : Products frame roots factor) (index : Fin degree.value) :
    ProductEntry frame roots products.1.val factor index := products.2.get index

/-- Transport the same stored root selection to the original frame localization without recomputation.

Only the saved complete preparation equality changes its parent index. The
actual localized reading, selected owner and operational comparison remain
those already stored in the same product entry.
-/
@[expose] def selection (products : Products frame roots factor) (index : Fin degree.value) :
    frame.localization.RootSelection (ProductEntry.product (Products.get products index)).val :=
  Eq.mp (congrArg (fun localized : Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero degree degreeTwo) =>
      localized.RootSelection (ProductEntry.product (Products.get products index)).val) products.1.property)
    (ProductEntry.selection (Products.get products index))

/-- The saved localization's actual isolation is the same original frame isolation. -/
theorem localization_output (products : Products frame roots factor) : products.1.val.output = frame.isolation :=
  (congrArg (fun localized => localized.output) products.1.property).trans (Prepared.localization_output frame)

end Products

/-- Points in distinct prepared tracks share the original isolation's positive squared-distance floor.

The two bounded degree indices use the original stored length and power
degree casts. Their scalar values are unchanged, and the same retained
track boxes supply both membership premises and the common gap.
-/
theorem track_distance_lower (frame : Prepared nonzero degree degreeTwo)
    {first last : Fin degree.value} (different : first ≠ last)
    {firstPoint lastPoint : Canonical}
    (firstInside : (frame.track first).val.initial.box.Contains firstPoint)
    (lastInside : (frame.track last).val.initial.box.Contains lastPoint) :
    frame.isolation.separationGap ≤ Data.Gaussian.Norm.Basic.normSq (firstPoint - lastPoint) := by
  let degreeRead := Power.Gaussian.rootPolynomial_degree parameter degree
  let firstIndex : Fin frame.isolation.tracks.length :=
    frame.isolation.trackIndex (Fin.cast degreeRead.symm first)
  let lastIndex : Fin frame.isolation.tracks.length :=
    frame.isolation.trackIndex (Fin.cast degreeRead.symm last)
  have indicesDifferent : firstIndex ≠ lastIndex := by
    intro equal
    exact different (Fin.ext (congrArg (fun index => index.val) equal))
  have firstRead : (frame.isolation.tracks.get firstIndex).initial.box.Contains firstPoint := by
    change (frame.track first).val.initial.box.Contains firstPoint
    exact firstInside
  have lastRead : (frame.isolation.tracks.get lastIndex).initial.box.Contains lastPoint := by
    change (frame.track last).val.initial.box.Contains lastPoint
    exact lastInside
  exact frame.isolation.separationGap_lower firstIndex lastIndex indicesDifferent firstRead lastRead

end Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Prepared
