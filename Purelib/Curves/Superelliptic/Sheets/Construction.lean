module

public import Purelib.Curves.Superelliptic.Sheets.Basic
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
public import Purelib.Curves.Superelliptic.Branches
public import Purelib.RootIsolation.Power.Track.Value
public import Purelib.RootIsolation.Power.Frame
public import Purelib.RootIsolation.Power.Track.Comparison
public import Purelib.RootIsolation.Owner.Local.Track
public import Purelib.RootIsolation.Owner.Family.Transport
public import Purelib.RootIsolation.Track.Newton.Build
import Purelib.RootIsolation.FTA.Squarefree.Prepare
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation
import Purelib.Riemann.RootContinuation.CoherentRoot.Family

/-!
# Certified sheet coordinates from retained power-fibre owners

The original fibre frame supplies every isolated local owner. Its polynomial
and degree equalities transport those same owners and squarefree certificate.
All sheet tracks reuse one retained elimination certificate.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Equivalence

/-- Convert a retained original power-root occurrence to an apart coordinate of its same curve and exact base point.

The supplied degree equality identifies the original root index bound with
the curve's sheet count. The same stored track supplies its complete named
root, whole-ball apartness and operational equation; no isolation or new
occurrence is constructed.
-/
@[expose] def SheetValue.ofOccurrence {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (point : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval point ≠ 0)
    {degree : Nat.Positive.RootDegree} (same : degree.value = sheets) (sheet : Fin degree.value)
    (occurrence : Power.Occurrence (curve.polynomial.eval point) degree) : SheetValue curve point where
  value := occurrence.value nonzero
  apart := Power.Track.rootApart nonzero occurrence.2
  sheet := Fin.cast same sheet
  curveEquation := by
    have equation := Power.Track.root_power nonzero occurrence.2
    rewrite [same] at equation
    exact equation.trans (NamedEquivalent.symm (Horner.polynomialEval_exact curve.polynomial point))

/-- Convert an original power-fibre winding track to an apart curve sheet coordinate.

The supplied track keeps its original polynomial, degree and ambient box.
Its prepared name's power equation is compared with evaluation of the same
curve polynomial at the same exact point. -/
@[expose] def SheetValue.ofTrack {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) {ambient : Geometry.Rational.Box}
    (track : RootIsolation.Power.Track (curve.polynomial.eval point) curve.rootDegree ambient) :
    SheetValue curve point :=
  SheetValue.ofOccurrence curve point nonzero rfl sheet ⟨ambient, track⟩

/-- The curve sheet constructor retains exactly the prepared original track name. -/
theorem SheetValue.ofTrack_value {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) {ambient : Geometry.Rational.Box}
    (track : RootIsolation.Power.Track (curve.polynomial.eval point) curve.rootDegree ambient) :
    (ofTrack curve point nonzero sheet track).value = RootIsolation.Power.Track.root nonzero track := rfl

/-- The original bounded sheet label is retained by the track-to-curve constructor. -/
theorem SheetValue.ofTrack_sheet {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) {ambient : Geometry.Rational.Box}
    (track : RootIsolation.Power.Track (curve.polynomial.eval point) curve.rootDegree ambient) :
    (ofTrack curve point nonzero sheet track).sheet = sheet := rfl

/-- Strictly nested original fibre tracks construct operationally equal sheet coordinates.

Both coordinates retain the same curve, point and sheet label. The shared
finite winding argument compares their original division-safe root names,
without assuming equality of their track records or ambient boxes.
-/
@[expose] def SheetValue.ofTrack_equivalent_of_initial_strict {sheets : Nat} (curve : Curve sheets)
    (point : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets)
    {outerAmbient innerAmbient : Geometry.Rational.Box}
    (outer : RootIsolation.Power.Track (curve.polynomial.eval point) curve.rootDegree outerAmbient)
    (inner : RootIsolation.Power.Track (curve.polynomial.eval point) curve.rootDegree innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box) :
    NamedEquivalent (ofTrack curve point nonzero sheet outer).value.name
      (ofTrack curve point nonzero sheet inner).value.name :=
  RootIsolation.Power.Track.rootEquivalent_of_initial_strict nonzero curve.sheetsAtLeastTwo outer inner strict

/-- Construct every indexed sheet coordinate from the original complete fibre frame.

The complete owner family, squarefree certificate and prepared elimination
are retained outside the entry-producing function. Each entry refines its
same original owner and retains its original bounded sheet index. -/
@[expose] def Curve.sheetValues {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) : Fin sheets → SheetValue curve point :=
  let frame := curve.fibreFrame point nonzero
  let polynomialSame := curve.fibreFrame_polynomial point nonzero
  let countSame := curve.fibreFrame_degree point nonzero
  let owners := Owner.Family.Transport.castOwnerFamilyFull polynomialSame countSame frame.chamber.owners
  let squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate
      (Power.Gaussian.rootPolynomial (curve.polynomial.eval point) curve.rootDegree) :=
    polynomialSame ▸ frame.chamber.squarefree
  let degreeBound : 2 ≤
      (Power.Gaussian.rootPolynomial (curve.polynomial.eval point) curve.rootDegree).natDegree := by
    rw [Power.Gaussian.rootPolynomial_degree]
    exact curve.sheetsAtLeastTwo
  let input : FTA.Squarefree.Input
      (Power.Gaussian.rootPolynomial (curve.polynomial.eval point) curve.rootDegree) :=
    ⟨squarefree, degreeBound⟩
  let elimination := input.elimination
  fun sheet =>
    let owner := owners.owner sheet
    let track := RootIsolation.Track.Newton.Build.ofInitial degreeBound squarefree elimination owner.initialState
    SheetValue.ofTrack curve point nonzero sheet track

/-- Every constructed curve sheet retains the same original finite sheet index. -/
theorem Curve.sheetValues_sheet {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) :
    (curve.sheetValues point nonzero sheet).sheet = sheet := rfl

/-- An original curve sheet retains operational agreement with its same original complete-isolation track.

The chamber transports preserve the exact original owner box and finite
index. The constructed sheet refines that same winding owner. General
same-box root comparison identifies its prepared value with the original
isolation's complete root program, without replacing either track.
-/
def Curve.sheetValues_isolation_equivalent {sheets : Nat} (curve : Curve sheets)
    (point : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) :
    NamedEquivalent (curve.sheetValues point nonzero sheet).value.name
      (Purelib.Riemann.RootContinuation.CoherentRoot.named
        ((Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo).isolation.trackAt
          (Fin.cast (Power.Gaussian.rootPolynomial_degree (curve.polynomial.eval point)
            curve.rootDegree).symm sheet))).name := by
  let input := Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo
  let original := input.isolation.trackAt
    (Fin.cast (Power.Gaussian.rootPolynomial_degree
      (curve.polynomial.eval point) curve.rootDegree).symm sheet)
  have transported := Owner.Family.Transport.castOwnerFamilyFull_owner_box_target
    (curve.fibreFrame_polynomial point nonzero) (curve.fibreFrame_degree point nonzero)
    (curve.fibreFrame point nonzero).chamber.owners sheet
  have restored := RootIsolation.Progressive.Power.Frame.Basic.chamberFrame_owner_box
    nonzero curve.rootDegree curve.sheetsAtLeastTwo sheet
  have boxes : ((Owner.Family.Transport.castOwnerFamilyFull
      (curve.fibreFrame_polynomial point nonzero) (curve.fibreFrame_degree point nonzero)
      (curve.fibreFrame point nonzero).chamber.owners).owner sheet).box = original.initial.box :=
    transported.trans restored
  dsimp only [sheetValues, SheetValue.ofTrack]
  apply NamedEquivalent.trans (middle := (Power.Track.root nonzero original).name)
  · apply NamedEquivalent.symm
    apply Power.Track.rootEquivalent_of_initial_refines nonzero curve.sheetsAtLeastTwo original
    change ((Owner.Family.Transport.castOwnerFamilyFull
      (curve.fibreFrame_polynomial point nonzero) (curve.fibreFrame_degree point nonzero)
      (curve.fibreFrame point nonzero).chamber.owners).owner sheet).box.Refines original.initial.box
    exact boxes ▸ Geometry.Rational.Box.refines_refl original.initial.box
  · exact Power.Track.root_equivalent_named nonzero original

/-- Distinct original fibre indices construct operationally distinct sheet names.

The transported complete frame retains separated original owner boxes.
Each constructed root reading stays in its own original box, so the
retained positive box gap rules out equivalence of the prepared names. -/
theorem Curve.sheetValues_distinct {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (first second : Fin sheets) (different : first ≠ second) :
    NamedEquivalent (curve.sheetValues point nonzero first).value.name
      (curve.sheetValues point nonzero second).value.name → False := by
  unfold sheetValues SheetValue.ofTrack
  intro equivalent
  apply RootIsolation.Power.Track.root_not_equivalent_of_separated nonzero _ _ ?_ equivalent
  exact (Owner.Family.Transport.castOwnerFamilyFull (curve.fibreFrame_polynomial point nonzero)
    (curve.fibreFrame_degree point nonzero) (curve.fibreFrame point nonzero).chamber.owners).pairwiseSeparated
      first second different

section FibrePreparation

open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.RootContinuation

namespace Curve

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

namespace FibrePreparation

/-- The same exact affine radicand with its retained nonvanishing. -/
@[expose] def Radicand (curve : Curve sheets DegreeShape) (point : Canonical) :=
  {value : Canonical // value = curve.polynomial.eval point ∧ value ≠ 0}

/-- The original complete power preparation at that exact saved affine radicand. -/
@[expose] def Frame (curve : Curve sheets DegreeShape) [Curve.Bounds curve] {point : Canonical}
    (radicand : Radicand curve point) :=
  Preparation.Prepared radicand.property.2 curve.rootDegree curve.sheetsAtLeastTwo

end FibrePreparation

/-- An exact retained view of one original ordinary fibre and its complete saved root outputs.

The radicand, original Preparation, same CoherentRoot.Family and original
Outputs are actual data fields. This tuple introduces no replacement
curve, track owner, root selection or numerical isolation algorithm.
-/
@[expose] def FibrePreparation (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (point : Canonical) :=
  (radicand : FibrePreparation.Radicand curve point) ×
    (frame : FibrePreparation.Frame curve radicand) ×
      (roots : CoherentRoot.Family frame.isolation.tracks) × frame.Outputs roots

namespace FibrePreparation

variable {point : Canonical} [Curve.Bounds curve]

/-- Read the same exact saved radicand and its original nonzero index. -/
def radicand (fibre : FibrePreparation curve point) : Radicand curve point := fibre.1

/-- Read the same original input, elimination, frame and complete isolation caches. -/
def frame (fibre : FibrePreparation curve point) : Frame curve fibre.radicand := fibre.2.1

/-- Read the same materialized certificates over the frame's actual retained track list. -/
def family (fibre : FibrePreparation curve point) : CoherentRoot.Family fibre.frame.isolation.tracks := fibre.2.2.1

/-- Read the same materialized original geometric outputs at every ordinary sheet index. -/
def outputs (fibre : FibrePreparation curve point) : fibre.frame.Outputs fibre.family := fibre.2.2.2

end FibrePreparation

/-- Prepare the complete ordinary fibre of an actual supplied nonzero affine radicand.

The original curve, point and exact radicand remain value arguments.
Its sheet count is the power-root degree. The same original input and
complete isolation supply the Prepared frame, certificate Family and
geometric Outputs before any numerical lookup.
-/
def prepareFibre (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (point : Canonical)
    (radicand : FibrePreparation.Radicand curve point) : FibrePreparation curve point := by
  let value := radicand.val
  let nonzero := radicand.property.2
  let degree := curve.rootDegree
  let degreeTwo := curve.sheetsAtLeastTwo
  let polynomial := Power.Gaussian.rootPolynomial value degree
  let ambient := RootRadius.Box.largeSquareBox polynomial
  let input := Power.Isolation.isolationInput nonzero degree degreeTwo
  let localized := Residual.Global.Assignment.Preparation.ofInput input
  let frame := Preparation.fromCachedIsolation nonzero degree degreeTwo input rfl
    localized.elimination localized.elimination_eq localized.output localized.output_eq
  let roots : CoherentRoot.Family (polynomial := polynomial) (ambient := ambient) frame.isolation.tracks :=
    CoherentRoot.Family.ofTracks (polynomial := polynomial) (ambient := ambient)
      input.degreePositive frame.isolation.tracks
  let outputs := frame.prepareOutputs roots
  exact ⟨radicand, frame, roots, outputs⟩

end Curve

end FibrePreparation

end Purelib.Curves.Superelliptic
