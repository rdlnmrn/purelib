module

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

public import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
public import Purelib.Curves.Superelliptic.Charts.Infinity.Neighborhoods
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
public import Purelib.Curves.Superelliptic.Charts.Infinity.Jet
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Point
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood
public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Inverse.Domain
public import Purelib.Geometry.Rational.Box.Neighborhood.Reciprocal
import Purelib.Curves.Superelliptic.Charts.Infinity.Injectivity
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Progressive.Power.Frame.Basic
import Purelib.RootIsolation.Power.Isolation.Track
import Purelib.RootIsolation.Owner.Family.Transport
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.RootIsolation.Track.Transport
import Purelib.RootIsolation.Track.Transport.Named
import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Tactic.Ring

open Purelib.RootIsolation.Power.Track

open Purelib.RootIsolation.Power

/-!
# Original inverse coordinates at saved infinity-component roots

Each original component base selects its same leading-root owner through
the saved product matching. Its complete original track supplies a positive
polynomial neighborhood and one paid inverse bank. The exact-center output
is classified in the same saved leading isolation, retaining operational
agreement with the same original leading-root Family and product reading.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Calculus.Jet.Progressive.Quadratic (Trace)

namespace RootProducts.ComponentCoordinates

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

/-- The actual original loop-owner base retained by one complete infinity-action packet. -/
@[expose] def baseLabel (prepared : RootProducts curve) (component : Fin prepared.components.components.length) :
    Fin sheets := (prepared.components.component component).1

/-- The same saved packet base's matched original leading-coefficient root owner. -/
@[expose] def baseOwner (prepared : RootProducts curve) (component : Fin prepared.components.components.length) :
    Fin sheets := prepared.matching.forward (baseLabel prepared component)

/-- The same retained origin observation evaluates the divided-power infinity polynomial to its leading coefficient. -/
public theorem origin_value {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (site : {value : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) 0 //
      value = curve.infinityObservation}) :
    (curve.infinityPolynomial curve.infinityBasePower).eval site.val.center = curve.polynomial.leadingCoeff :=
  (congrArg (curve.infinityPolynomial curve.infinityBasePower).eval
    (congrArg ObservationNeighborhood.center site.property)).trans
      (curve.infinityPolynomial_origin curve.infinityBasePower curve.infinityBasePower_pos)

/-- Reindex a supplied original track using the actual retained ambient and origin-value identity. -/
private def source
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree} {originalAmbient : Box}
    (ambient : Box) (ambientSame : originalAmbient = ambient)
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (site : ObservationNeighborhood polynomial 0) (atOrigin : polynomial.eval site.center = parameter)
    (original : Power.Track parameter degree originalAmbient) :
    (ambient : Box) × Power.Track (polynomial.eval site.center) degree ambient :=
  ⟨ambient, Track.Transport.castWindingOneTrack
    (congrArg (fun value => Power.Gaussian.rootPolynomial value degree) atOrigin.symm) ambientSame original⟩

/-- Reindexing by the retained ambient and exact origin value preserves the same original initial box. -/
private theorem source_box
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree} {originalAmbient : Box}
    (ambient : Box) (ambientSame : originalAmbient = ambient)
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (site : ObservationNeighborhood polynomial 0) (atOrigin : polynomial.eval site.center = parameter)
    (original : Power.Track parameter degree originalAmbient) :
    (source ambient ambientSame site atOrigin original).2.initial.box = original.initial.box :=
  Track.Transport.castWindingOneTrack_initial_box _ _ _

/-- An actual exact-center inverse output satisfies the supplied original nonzero power equation. -/
private def originEquation
    (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (parameter : Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (site : ObservationNeighborhood polynomial 0) (atOrigin : polynomial.eval site.center = parameter)
    (realization : Track.Neighborhood.Realization polynomial degree site)
    (coordinates : Neighborhood.Coordinates realization.2.2)
    (origin : coordinates.Progressive (GeometricApproximation.exact site.center)
      (fun _ => coordinates.center_inside)) :
    Provenance.Power.PowerIdentity origin.value degree.value parameter := by
  have convention := Name.Coherent.Power.positivePower_equivalent_namedPower origin.value (degree.value - 1)
  have exponent : degree.value - 1 + 1 = degree.value :=
    Nat.sub_add_cancel (Nat.le_trans (show 1 ≤ 2 by decide) degreeTwo)
  have original := (Eq.mp (congrArg (fun count => NamedEquivalent
    (Name.Coherent.Power.positivePower origin.value (degree.value - 1)).name
    (Name.Coherent.Power.namedPower origin.value count).name) exponent) convention).symm
  have parameterComparison := (Geometric.exact_equivalent site.center).symm
  have evaluated := Horner.horner_respects
    (CoherentNamed.ofApproximation (GeometricApproximation.exact site.center).toApproximation)
    (CoherentNamed.Coherence.exact site.center) (CoherentNamed.Coherence.exact 0)
    (CoherentNamed.Coherence.exact 0) parameterComparison (NamedEquivalent.refl _) polynomial.coeffs
  exact original.trans (origin.power_equation.trans (evaluated.trans
    ((Horner.polynomialEval_exact polynomial site.center).transport
      rfl (congrArg (fun value => (CoherentNamed.Coherence.exact value).name) atOrigin))))

end RootProducts.ComponentCoordinates

/-- Original component inverse banks, exact-center outputs and their selections in the same saved leading isolation. -/
@[expose] def RootProducts.ComponentCoordinates {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape} [bounds : Curve.Bounds curve]
    (prepared : RootProducts curve) :=
  (site : {value : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) 0 //
    value = curve.infinityObservation}) ×
    DependentVector (fun component : Fin prepared.components.components.length =>
      (realization : {value : Track.Neighborhood.Realization
        (curve.infinityPolynomial curve.infinityBasePower) curve.rootDegree site.val //
          value.2.1.initial.box =
            (prepared.frame.track
              (@ComponentCoordinates.baseOwner sheets DegreeShape curve bounds prepared component)).val.initial.box}) ×
        (coordinates : Neighborhood.Coordinates realization.val.2.2) ×
          (origin : coordinates.Progressive (GeometricApproximation.exact site.val.center)
            (fun _ => coordinates.center_inside)) ×
              {selected : prepared.localization.val.RootSelection origin.geometric //
                Power.Localization.ownerIndex selected =
                  @ComponentCoordinates.baseOwner sheets DegreeShape curve bounds prepared component})

namespace RootProducts.ComponentCoordinates

section

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

/-- Read the same original balanced-polynomial observation retained before all component inverse entries. -/
@[expose] def site {prepared : RootProducts curve} (charts : ComponentCoordinates prepared) :
    {value : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) 0 //
      value = curve.infinityObservation} := charts.1

/-- Read the same actual original component realization and its saved initial-owner box identity. -/
@[expose] def realization {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) :
    {value : Track.Neighborhood.Realization
      (curve.infinityPolynomial curve.infinityBasePower) curve.rootDegree charts.site.val //
        value.2.1.initial.box =
          (prepared.frame.track
            (@ComponentCoordinates.baseOwner sheets DegreeShape curve _ prepared component)).val.initial.box} :=
  (charts.2.get component).1

/-- Read one same original paid inverse bank without repeating its refinement or preparation. -/
@[expose] def coordinates {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) :
    Neighborhood.Coordinates (charts.realization component).val.2.2 :=
  (charts.2.get component).2.1

/-- Read the same materialized exact-center inverse cache family at this retained component. -/
@[expose] def origin {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) :
    (charts.coordinates component).Progressive (GeometricApproximation.exact charts.site.val.center)
      (fun _ => (charts.coordinates component).center_inside) :=
  (charts.2.get component).2.2.1

/-- Read the same complete center-output selection and its original component-owner index. -/
@[expose] def selection {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) :
    {selected : prepared.localization.val.RootSelection (charts.origin component).geometric //
      Power.Localization.ownerIndex selected = baseOwner prepared component} :=
  (charts.2.get component).2.2.2

/-- The actual saved component-center output agrees with its same original leading-root product reading. -/
def origin_equivalent {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) :
    NamedEquivalent (charts.origin component).value.name (prepared.reading (baseLabel prepared component)).name :=
  ((prepared.frame.selected_output prepared.roots prepared.outputs prepared.localization.val
    prepared.localization.property (charts.origin component).geometric (charts.selection component).val).transport rfl
      (congrArg (fun owner => (prepared.outputs.get owner).val.toApproximation.toNamed)
        (charts.selection component).property)).trans (prepared.reading_equivalent (baseLabel prepared component)).symm

/-- Prepare original progressive inverse samples over an input contained in the same retained component bank. -/
def prepareInput {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    (inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)) :
    (charts.coordinates component).Progressive input inside :=
  Neighborhood.Coordinates.Progressive.ofInput (charts.coordinates component) input inside

/-- Every actual component inverse output satisfies the original divided-power infinity polynomial equation. -/
def unit_equation {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    (output : (charts.coordinates component).Progressive input inside) :
    NamedEquivalent (Name.Coherent.Power.positivePower output.value (sheets - 1)).name
      (Horner.polynomialEval (curve.infinityPolynomial curve.infinityBasePower)
        (CoherentNamed.ofApproximation input.toApproximation)).name :=
  output.power_equation

/-- Prepare one original inverse bank and classify its actual center output in the supplied saved localization. -/
private def prepareEntry
    (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (parameter : Gaussian.Basic.Canonical) (nonzero : parameter ≠ 0)
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (localized : Residual.Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (site : ObservationNeighborhood polynomial 0) (atOrigin : polynomial.eval site.center = parameter)
    (owner : Fin degree.value)
    (realization : {value : Track.Neighborhood.Realization polynomial degree site //
      value.2.1.initial.box = (Power.Isolation.Track.isolatedTrack nonzero degree degreeTwo owner).initial.box}) := by
  let coordinates := Neighborhood.Coordinates.ofNeighborhood realization.val.2.2
  let origin := Neighborhood.Coordinates.Progressive.ofInput coordinates
    (GeometricApproximation.exact site.center) (fun _ => coordinates.center_inside)
  let equation := originEquation polynomial parameter degree degreeTwo site atOrigin realization.val coordinates origin
  let selected := Power.Localization.selectRoot nonzero degree degreeTwo localized origin.geometric equation
  have same : Power.Localization.ownerIndex selected = owner :=
    Power.Localization.ownerIndex_eq_of_samples_inside selected owner (by
      intro stage
      have inside := origin.sample_inside_original stage
      exact Eq.mp (congrArg (fun box : Box => box.Contains (origin.geometric.sample stage))
        realization.property) inside)
  exact (⟨coordinates, origin, ⟨selected, same⟩⟩ :
    (coordinates : Neighborhood.Coordinates realization.val.2.2) ×
      (origin : coordinates.Progressive (GeometricApproximation.exact site.center)
        (fun _ => coordinates.center_inside)) ×
          {selected : localized.RootSelection origin.geometric // Power.Localization.ownerIndex selected = owner})

/-- Construct actual inverse coordinate banks on the same saved leading-root component representatives.

The original polynomial observation is retained once. Supplied-track
realization consumes the original frame tracks directly, and only the
original inverse refinement and exact-center selection are materialized
at each component. No original isolation, Family, packet decomposition,
matching or product is constructed again.
-/
def ofProducts (prepared : RootProducts curve) : ComponentCoordinates prepared :=
  let polynomial := curve.infinityPolynomial curve.infinityBasePower
  let parameter := curve.polynomial.leadingCoeff
  let ambient := prepared.leadingAmbient.val
  let ambientSame := prepared.leadingAmbient.property.symm
  let site : {value : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) 0 //
      value = curve.infinityObservation} :=
    ⟨ObservationNeighborhood.ofPoint polynomial 0 0
      (curve.infinityPolynomial_origin_ne_zero curve.infinityBasePower curve.infinityBasePower_pos), rfl⟩
  let atOrigin := origin_value curve site
  let sources := fun owner : Fin sheets => source ambient ambientSame site.val atOrigin (prepared.frame.track owner).val
  let neighborhoods := Track.Neighborhood.realizeTracks site.val curve.rootDegree sources curve.sheetsAtLeastTwo
  let entries := DependentVector.ofFn (fun component : Fin prepared.components.components.length =>
    let owner := baseOwner prepared component
    let realization := neighborhoods owner
    have boxes : realization.2.1.initial.box = (prepared.frame.track owner).val.initial.box :=
      source_box ambient ambientSame site.val atOrigin (prepared.frame.track owner).val
    let actual := (⟨realization, boxes⟩ : {value : Track.Neighborhood.Realization
      (curve.infinityPolynomial curve.infinityBasePower) curve.rootDegree site.val //
        value.2.1.initial.box = (prepared.frame.track owner).val.initial.box})
    let selectedSource := (⟨realization, boxes.trans
      (congrArg (fun track => track.initial.box) (prepared.frame.track owner).property)⟩ :
        {value : Track.Neighborhood.Realization polynomial curve.rootDegree site.val //
          value.2.1.initial.box = (Power.Isolation.Track.isolatedTrack
            (Dense.Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
            curve.rootDegree curve.sheetsAtLeastTwo owner).initial.box})
    ⟨actual, prepareEntry polynomial parameter (Dense.Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
      curve.rootDegree curve.sheetsAtLeastTwo prepared.localization.val site.val atOrigin owner selectedSource⟩)
  ⟨site, entries⟩

/-- Recover both affine channels from one same prepared parameter and actual retained component output. -/
@[expose] def image {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    (output : (charts.coordinates component).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed × CoherentNamed :=
  let parameter := input.prepared apart
  let parameterApart := input.preparedApart apart
  imageOfParameter curve parameter parameterApart output.value

/-- The actual paired component image satisfies the original curve equation using that same inverse output. -/
def image_equation {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    (output : (charts.coordinates component).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (Name.Coherent.Power.positivePower (charts.image component input output apart).2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (charts.image component input output apart).1).name :=
  (equation_of_unit_samples curve input apart output.geometric (fun index => output.sample_power_residual index)).trans
    (Horner.horner_respects (progressiveBase curve input apart)
      (baseOfParameter curve (input.prepared apart) (input.preparedApart apart)) (CoherentNamed.Coherence.exact 0)
      (CoherentNamed.Coherence.exact 0) (preparedBase_equivalent curve input apart).symm
      (NamedEquivalent.refl _) curve.polynomial.coeffs)

end

variable {sheets : Nat} {curve : Curve sheets}

/-- A saved component chart and its original infinity-sheet chart start in the same leading-root box.

The component chart reads its original base label through the retained
product matching. Both actual source tracks are compared through that same
original isolated leading-coefficient occurrence; the claim concerns their
initial boxes and does not identify the two coordinate preparations.
-/
theorem realization_infinity_source_box {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared) (component : Fin prepared.components.components.length) :
    (charts.realization component).val.2.1.initial.box =
      (curve.infinityNeighborhoods (baseOwner prepared component)).2.1.initial.box := by
  let owner := baseOwner prepared component
  let nonzero := Dense.Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero
  let original := Power.Isolation.Track.isolatedTrack nonzero curve.rootDegree curve.sheetsAtLeastTwo owner
  have componentBox : (charts.realization component).val.2.1.initial.box = original.initial.box :=
    (charts.realization component).property.trans
      (congrArg (fun track => track.initial.box) (prepared.frame.track owner).property)
  have transported := Owner.Family.Transport.castOwnerFamilyFull_owner_box_target
    curve.infinityFrame_polynomial curve.infinityFrame_degree curve.infinityFrame.chamber.owners owner
  have restored := RootIsolation.Progressive.Power.Frame.Basic.chamberFrame_owner_box
    nonzero curve.rootDegree curve.sheetsAtLeastTwo owner
  have infinityBox : (curve.infinityNeighborhoods owner).2.1.initial.box = original.initial.box := by
    change ((Owner.Family.Transport.castOwnerFamilyFull
      curve.infinityFrame_polynomial curve.infinityFrame_degree
      curve.infinityFrame.chamber.owners).owner owner).box = original.initial.box
    exact transported.trans restored
  exact componentBox.trans infinityBox.symm

/-- Compare the retained component origin with a supplied original infinity source root.

The supplied infinity realization is the exact original curve-sheet
realization. Its source track and ambient remain values, and the saved
leading ambient is the original large-square value. The shared leading
isolation owner and the frame's retained elimination compare those actual
root programs without re-preparing either parent or numerical box.
-/
def origin_infinity_source_equivalent {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared) (component : Fin prepared.components.components.length)
    (source : {value : curve.InfinityNeighborhood //
      value = curve.infinityNeighborhoods (baseOwner prepared component)}) :
    NamedEquivalent (charts.origin component).value.name
      (Riemann.RootContinuation.CoherentRoot.named source.val.2.1).name := by
  let owner := baseOwner prepared component
  let track := source.val.2.1
  let leadingAmbient := prepared.leadingAmbient
  let originalFrameTrack := (prepared.frame.track owner).val
  let frameTrack := Track.Transport.castWindingOneTrack rfl leadingAmbient.property.symm
    originalFrameTrack
  have originValue : (curve.infinityPolynomial curve.infinityBasePower).eval curve.infinityObservation.center =
      curve.polynomial.leadingCoeff :=
    curve.infinityPolynomial_origin curve.infinityBasePower curve.infinityBasePower_pos
  have polynomialEq := congrArg (fun radicand => Power.Gaussian.rootPolynomial radicand curve.rootDegree) originValue
  let moved := Track.Transport.castWindingOneTrack polynomialEq rfl track
  have sourceBox : track.initial.box = (charts.realization component).val.2.1.initial.box :=
    (congrArg (fun realization : curve.InfinityNeighborhood => realization.2.1.initial.box)
      source.property).trans (realization_infinity_source_box charts component).symm
  have frameBox : frameTrack.initial.box = originalFrameTrack.initial.box :=
    Track.Transport.castWindingOneTrack_initial_box rfl leadingAmbient.property.symm originalFrameTrack
  have movedBox : moved.initial.box = frameTrack.initial.box :=
    (Track.Transport.castWindingOneTrack_initial_box polynomialEq rfl track).trans
      (sourceBox.trans ((charts.realization component).property.trans frameBox.symm))
  have nested : moved.initial.box.Refines frameTrack.initial.box := by
    rewrite [← movedBox]
    exact Box.refines_refl moved.initial.box
  let compared := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines
    prepared.frame.input prepared.frame.elimination (.canonical prepared.frame.elimination) frameTrack moved nested
  have sourceName := Track.Transport.castWindingOneTrack_named polynomialEq rfl track
  have frameToSource : NamedEquivalent (Riemann.RootContinuation.CoherentRoot.named frameTrack).name
      (Riemann.RootContinuation.CoherentRoot.named track).name :=
    compared.transport rfl (congrArg CoherentNamed.name sourceName)
  let certificate := prepared.frame.root prepared.roots owner
  let output := prepared.outputs.get owner
  have certified := certificate.geometric_agreesWith output.val (fun stage =>
    congrArg (fun samples : GeometricApproximation => samples.sample stage) output.property)
  have frameName := Track.Transport.castWindingOneTrack_named rfl leadingAmbient.property.symm
    originalFrameTrack
  have outputToFrame : NamedEquivalent output.val.toApproximation.toNamed
      (Riemann.RootContinuation.CoherentRoot.named frameTrack).name :=
    certified.symm.transport rfl
      ((congrArg CoherentNamed.name certificate.value_eq).trans (congrArg CoherentNamed.name frameName).symm)
  have productToOutput := prepared.reading_equivalent (baseLabel prepared component)
  exact (charts.origin_equivalent component).trans
    (productToOutput.trans (outputToFrame.trans frameToSource))

/-- Equivalent paired images inside one actual saved component bank identify the original parameter programs. -/
def parameters_equivalent {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (first second : GeometricApproximation)
    {firstInside : ∀ index, (charts.coordinates component).box.Contains (first.sample index)}
    {secondInside : ∀ index, (charts.coordinates component).box.Contains (second.sample index)}
    (firstOutput : (charts.coordinates component).Progressive first firstInside)
    (secondOutput : (charts.coordinates component).Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (bases : NamedEquivalent (charts.image component first firstOutput firstApart).1.name
      (charts.image component second secondOutput secondApart).1.name)
    (values : NamedEquivalent (charts.image component first firstOutput firstApart).2.name
      (charts.image component second secondOutput secondApart).2.name) :
    Equivalence.Equivalent first.toApproximation second.toApproximation :=
  parameters_equivalent_of_values curve (charts.coordinates component) first second firstOutput secondOutput
    firstApart secondApart ((preparedBase_equivalent curve first firstApart).symm.trans
      (bases.trans (preparedBase_equivalent curve second secondApart))) values

/-- Prepare actual unit and ordinary caches at one nonzero parameter of the same retained component bank.

The original point operation constructs one unit Progressive family and
internally derives its affine power witness. Its returned original selection
view retains the actual source/base streams, ordinary bank and paid tail.
No default infinity bank, ordinary label or source containment is supplied.
-/
def prepareOrdinaryPoint {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (inside : (charts.coordinates component).box.Contains point) (nonzero : point ≠ 0) (start : Nat) :
    {pointPreparation : Overlap.AtPoint.PreparedCoordinates curve (charts.coordinates component) point inside nonzero //
      start ≤ pointPreparation.2.floor} :=
  Overlap.AtPoint.prepareCoordinates curve (charts.coordinates component) point inside nonzero start

/-- Prepare one actual ordinary point and its positive moving region on the same retained component bank.

The original component realization and unit bank remain actual values. One point
preparation selects and retains the ordinary owner, and its same cache
value constructs the region. The returned pair retains that point and
its stage bound alongside the fixed-owner incoming-stream procedure.
-/
def prepareOrdinaryRegion {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (inside : (charts.coordinates component).box.Contains point) (nonzero : point ≠ 0)
    (strictPoint : (charts.coordinates component).box.StrictContains point) (start : Nat) :
    (anchor : {value : Overlap.AtPoint.PreparedCoordinates curve (charts.coordinates component) point inside nonzero //
      start ≤ value.2.floor}) ×
      Overlap.Neighborhood.AtCoordinates curve (charts.coordinates component) anchor.val :=
  let realization := charts.realization component
  let coordinates := charts.coordinates component
  let anchor := charts.prepareOrdinaryPoint component point inside nonzero start
  ⟨anchor, Overlap.Neighborhood.ofCoordinates curve realization.val.2.2 coordinates anchor.val strictPoint⟩

/-- Prepare one saved component point, moving overlap and automatic primitive inverse with positive ordinary domain.

The original point selects its ordinary bank internally. Base power one
uses the genuine reciprocal branch; every larger power selects one
original ExactRoot at that same parameter. All returned stages share the
same saved component coordinates, point, region and inverse output.
-/
def prepareInverseDomain {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (inside : (charts.coordinates component).box.Contains point) (nonzero : point ≠ 0)
    (strictPoint : (charts.coordinates component).box.StrictContains point) (start : Nat) :
    (anchor : {value : Overlap.AtPoint.PreparedCoordinates curve (charts.coordinates component) point inside nonzero //
      start ≤ value.2.floor}) ×
      (region : Overlap.Neighborhood.AtCoordinates curve (charts.coordinates component) anchor.val) ×
        (inverse : Overlap.Neighborhood.AtCoordinates.Inverse region) ×
          Overlap.Neighborhood.AtCoordinates.Inverse.Domain inverse :=
  let saved := charts.prepareOrdinaryRegion component point inside nonzero strictPoint start
  let inverse := Overlap.Neighborhood.AtCoordinates.Inverse.ofRegion saved.2
  let domain := Overlap.Neighborhood.AtCoordinates.Inverse.Domain.ofInverse inverse
  ⟨saved.1, saved.2, inverse, domain⟩

/-- Recover the exact affine pair from one supplied point and its same original component Coordinate cache. -/
@[expose] def exactImage {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (inside : (charts.coordinates component).box.Contains point)
    (coordinate : (charts.coordinates component).Coordinate point inside) : CoherentNamed × CoherentNamed :=
  ⟨base curve point,
    CoherentNamed.mul (CoherentNamed.Coherence.exact (point ^ curve.infinityRootPower)⁻¹) coordinate.value⟩

/-- An actual exact-input Progressive output agrees in both channels with the same supplied exact Coordinate.

The original Progressive comparison retains both complete inverse cache
families. Its unit comparison is transported by the existing repeated-division
operation at the same prepared parameter and the original exact parameter name.
-/
def image_exact {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (inside : (charts.coordinates component).box.Contains point)
    (output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside))
    (coordinate : (charts.coordinates component).Coordinate point inside) (nonzero : point ≠ 0)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (GeometricApproximation.exact point).toApproximation).name.process) :
    NamedEquivalent (charts.image component (GeometricApproximation.exact point) output apart).1.name
      (charts.exactImage component point inside coordinate).1.name ×
    NamedEquivalent (charts.image component (GeometricApproximation.exact point) output apart).2.name
      (charts.exactImage component point inside coordinate).2.name := by
  have unit := Neighborhood.Coordinates.Progressive.exact_equivalent point inside output coordinate
  let input := GeometricApproximation.exact point
  have parameter : NamedEquivalent (input.prepared apart).name (CoherentNamed.Coherence.exact point).name :=
    (input.preparedEquivalent apart).symm.trans (Geometric.exact_equivalent point).symm
  exact ⟨(preparedBase_equivalent curve input apart).trans (progressiveBase_exact curve point apart),
    valueOfParameter_exact_of_equivalent curve point nonzero (input.prepared apart) (input.preparedApart apart)
      parameter output.value coordinate.value unit⟩

/-- Retain the two original Taylor coefficients, original unit Jet and final paired affine traces.

All entries belong to the same actual component bank and the two supplied
coordinate caches. The final trace identities use the displayed coefficient
values and this same retained unit Jet; no second jet representation is introduced.
-/
@[expose] def AffineTrace {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (charts.coordinates component).box.Contains firstPoint)
    (secondInside : (charts.coordinates component).box.Contains secondPoint)
    (first : (charts.coordinates component).Coordinate firstPoint firstInside)
    (second : (charts.coordinates component).Coordinate secondPoint secondInside)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :=
  (baseCoefficient : {value : Rat.Fraction.Rational // value =
    Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 (baseDegree curve)) (charts.coordinates component).box}) ×
  (scalingCoefficient : {value : Rat.Fraction.Rational // value =
    Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 (scalingDegree curve)) (charts.coordinates component).box}) ×
  (unitJet : Neighborhood.Coordinates.Jet (charts.coordinates component)
    firstPoint secondPoint firstInside secondInside first second) ×
  {traces : Trace (fun _ => firstPoint - secondPoint) × Trace (fun _ => firstPoint - secondPoint) //
    traces.1 = Power.Gaussian.reciprocalTrace (baseDegree curve) (charts.coordinates component).box
      baseCoefficient.val baseCoefficient.property firstPoint secondPoint firstInside secondInside
      firstNonzero secondNonzero ∧
    traces.2 = Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic.mulAutomatic
      (Power.Gaussian.reciprocalTrace (scalingDegree curve) (charts.coordinates component).box
        scalingCoefficient.val scalingCoefficient.property firstPoint secondPoint firstInside secondInside
        firstNonzero secondNonzero) unitJet.uniformTrace}

/-- Prepare the original affine traces once while retaining their actual coefficients and unit Jet.

The numerical computations occur in the original affineTrace order. The
paired result keeps both original Trace values and exact identities to the
same cached coefficients and unit Jet for operational readbacks.
-/
def prepareAffineTrace {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (charts.coordinates component).box.Contains firstPoint)
    (secondInside : (charts.coordinates component).box.Contains secondPoint)
    (first : (charts.coordinates component).Coordinate firstPoint firstInside)
    (second : (charts.coordinates component).Coordinate secondPoint secondInside)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    AffineTrace charts component firstPoint secondPoint firstInside secondInside first second
      firstNonzero secondNonzero :=
  let box := (charts.coordinates component).box
  let baseCoefficient := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 (baseDegree curve)) box
  let scalingCoefficient := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 (scalingDegree curve)) box
  let unitJet := Neighborhood.Coordinates.Jet.ofCoordinates (charts.coordinates component)
    firstPoint secondPoint firstInside secondInside first second
  let base := Power.Gaussian.reciprocalTrace (baseDegree curve) box baseCoefficient rfl
    firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero
  let scale := Power.Gaussian.reciprocalTrace (scalingDegree curve) box scalingCoefficient rfl
    firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero
  ⟨⟨baseCoefficient, rfl⟩, ⟨scalingCoefficient, rfl⟩, unitJet,
    ⟨⟨base, Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic.mulAutomatic scale unitJet.uniformTrace⟩,
      rfl, rfl⟩⟩

namespace AffineTrace

variable {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
  {component : Fin prepared.components.components.length} {firstPoint secondPoint : Gaussian.Basic.Canonical}
  {firstInside : (charts.coordinates component).box.Contains firstPoint}
  {secondInside : (charts.coordinates component).box.Contains secondPoint}
  {first : (charts.coordinates component).Coordinate firstPoint firstInside}
  {second : (charts.coordinates component).Coordinate secondPoint secondInside}
  {firstNonzero : firstPoint ≠ 0} {secondNonzero : secondPoint ≠ 0}

/-- Read the actual primitive-base Taylor coefficient retained before the trace producer. -/
@[expose] def baseCoefficient (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) := stage.1

/-- Read the actual primitive-root Taylor coefficient retained before the trace producer. -/
@[expose] def scalingCoefficient (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) := stage.2.1

/-- Read the same original unit Jet constructed from the two supplied Coordinate caches. -/
@[expose] def unitJet (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) := stage.2.2.1

/-- Read the actual final Trace pair retained in this preparation. -/
@[expose] def traces (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) :
    Trace (fun _ => firstPoint - secondPoint) × Trace (fun _ => firstPoint - secondPoint) := stage.2.2.2.val

/-- Every base-channel output sample is the original first inverse primitive power. -/
theorem base_output (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) (index : Nat) :
    (stage.traces.1.certificate index).output = (firstPoint ^ curve.infinityBasePower)⁻¹ :=
  congrArg (fun trace : Trace (fun _ => firstPoint - secondPoint) => (trace.certificate index).output)
    stage.2.2.2.property.1

/-- Every base-channel base sample is the original second inverse primitive power. -/
theorem base_base (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) (index : Nat) :
    (stage.traces.1.certificate index).base = (secondPoint ^ curve.infinityBasePower)⁻¹ :=
  congrArg (fun trace : Trace (fun _ => firstPoint - secondPoint) => (trace.certificate index).base)
    stage.2.2.2.property.1

/-- Every value-channel output sample uses the same first inverse scaling and saved unit Jet output. -/
theorem value_output (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) (index : Nat) :
    (stage.traces.2.certificate index).output = (firstPoint ^ curve.infinityRootPower)⁻¹ *
      (stage.unitJet.uniformTrace.certificate index).output :=
  congrArg (fun trace : Trace (fun _ => firstPoint - secondPoint) => (trace.certificate index).output)
    stage.2.2.2.property.2

/-- Every value-channel base sample uses the same second inverse scaling and saved unit Jet base. -/
theorem value_base (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) (index : Nat) :
    (stage.traces.2.certificate index).base = (secondPoint ^ curve.infinityRootPower)⁻¹ *
      (stage.unitJet.uniformTrace.certificate index).base :=
  congrArg (fun trace : Trace (fun _ => firstPoint - secondPoint) => (trace.certificate index).base)
    stage.2.2.2.property.2

/-- A constant sample sequence names the exact scalar shared by all of its samples. -/
private def constant_equivalent (samples : Sequence.ApproximationData) (value : Gaussian.Basic.Canonical)
    (same : ∀ index, samples.sample index = value) :
    NamedEquivalent samples.toNamed (CoherentNamed.Coherence.exact value).name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq samples
      (Sequence.Constant.constantApproximation value) same)).trans
    (Sequence.Name.Exact.exact_toConstantNamed value).symm

/-- Samples formed from a constant scale and a unit sequence name the corresponding coherent product. -/
private def scaled_equivalent (samples unit : Sequence.ApproximationData)
    (scale : Gaussian.Basic.Canonical) (original : CoherentNamed)
    (same : ∀ index, samples.sample index = scale * unit.sample index)
    (unitSame : NamedEquivalent unit.toNamed original.name) :
    NamedEquivalent samples.toNamed (CoherentNamed.mul (CoherentNamed.Coherence.exact scale) original).name :=
  let scaling := Sequence.Constant.constantApproximation scale
  let product := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise scaling unit samples same
  let values := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (CoherentNamed.ofApproximation scaling) (CoherentNamed.Coherence.exact scale)
    (CoherentNamed.ofApproximation unit) original
    (Sequence.Name.Exact.exact_toConstantNamed scale).symm unitSame
  product.symm.trans values

/-- Both output names of the saved traces agree with the same first original exact affine pair. -/
def output_equivalent (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) :
    NamedEquivalent stage.traces.1.outputApproximation.toNamed
      (charts.exactImage component firstPoint firstInside first).1.name ×
    NamedEquivalent stage.traces.2.outputApproximation.toNamed
      (charts.exactImage component firstPoint firstInside first).2.name :=
  ⟨constant_equivalent stage.traces.1.outputApproximation (firstPoint ^ curve.infinityBasePower)⁻¹ stage.base_output,
    scaled_equivalent stage.traces.2.outputApproximation stage.unitJet.uniformTrace.outputApproximation
      (firstPoint ^ curve.infinityRootPower)⁻¹ first.value stage.value_output
      stage.unitJet.uniformTrace_output_equivalent⟩

/-- Both base names of the saved traces agree with the same second original exact affine pair. -/
def base_equivalent (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) :
    NamedEquivalent stage.traces.1.baseApproximation.toNamed
      (charts.exactImage component secondPoint secondInside second).1.name ×
    NamedEquivalent stage.traces.2.baseApproximation.toNamed
      (charts.exactImage component secondPoint secondInside second).2.name :=
  ⟨constant_equivalent stage.traces.1.baseApproximation (secondPoint ^ curve.infinityBasePower)⁻¹ stage.base_base,
    scaled_equivalent stage.traces.2.baseApproximation stage.unitJet.uniformTrace.baseApproximation
      (secondPoint ^ curve.infinityRootPower)⁻¹ second.value stage.value_base
      stage.unitJet.uniformTrace_base_equivalent⟩

/-- The saved base trace's actual slope name is the exact original divided-power derivative factor.

This law reads the supplied final pair and the retained coefficient identity.
It does not call the paired trace producer or construct a new unit Jet.
-/
def base_slope_equivalent (stage : AffineTrace charts component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero) :
    NamedEquivalent stage.traces.1.slopeApproximation.toNamed
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        (secondPoint ^ (curve.infinityBasePower + 1))⁻¹)).name := by
  have scalar (index : Nat) : (stage.traces.1.certificate index).slope =
      -(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        (secondPoint ^ (curve.infinityBasePower + 1))⁻¹ := by
    have original := congrArg
      (fun value : Trace (fun _ => firstPoint - secondPoint) => (value.certificate index).slope)
        stage.2.2.2.property.1
    exact original.trans (Power.Gaussian.reciprocalJet_slope (baseDegree curve)
      (charts.coordinates component).box stage.baseCoefficient.val stage.baseCoefficient.property
      firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero)
  exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq stage.traces.1.slopeApproximation
      (Sequence.Constant.constantApproximation (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        (secondPoint ^ (curve.infinityBasePower + 1))⁻¹)) scalar)).trans
      (Sequence.Name.Exact.exact_toConstantNamed _).symm

end AffineTrace

/-- Construct the two original affine traces from one actual component unit jet and two retained Taylor coefficients.

The original public operation projects the final pair from the same complete
preparation. Production readbacks may retain that preparation to consume its
actual unit Jet and coefficient values without constructing them again.
-/
def affineTrace {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (charts.coordinates component).box.Contains firstPoint)
    (secondInside : (charts.coordinates component).box.Contains secondPoint)
    (first : (charts.coordinates component).Coordinate firstPoint firstInside)
    (second : (charts.coordinates component).Coordinate secondPoint secondInside)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    Trace (fun _ => firstPoint - secondPoint) × Trace (fun _ => firstPoint - secondPoint) :=
  (prepareAffineTrace charts component firstPoint secondPoint firstInside secondInside first second
    firstNonzero secondNonzero).traces

/-- The canonical preparation projects exactly the original public paired trace operation. -/
theorem prepareAffineTrace_traces {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (charts.coordinates component).box.Contains firstPoint)
    (secondInside : (charts.coordinates component).box.Contains secondPoint)
    (first : (charts.coordinates component).Coordinate firstPoint firstInside)
    (second : (charts.coordinates component).Coordinate secondPoint secondInside)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    (prepareAffineTrace charts component firstPoint secondPoint firstInside secondInside first second
      firstNonzero secondNonzero).traces =
        charts.affineTrace component firstPoint secondPoint firstInside secondInside first second
          firstNonzero secondNonzero := by rfl

/-- The first actual affine trace retains the original nonzero base-coordinate derivative. -/
theorem affineTrace_base_slope {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (charts.coordinates component).box.Contains firstPoint)
    (secondInside : (charts.coordinates component).box.Contains secondPoint)
    (first : (charts.coordinates component).Coordinate firstPoint firstInside)
    (second : (charts.coordinates component).Coordinate secondPoint secondInside)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    (((charts.affineTrace component firstPoint secondPoint firstInside secondInside first second
      firstNonzero secondNonzero).1).certificate index).slope =
        -(curve.infinityBasePower : Gaussian.Basic.Canonical) * (secondPoint ^ (curve.infinityBasePower + 1))⁻¹ := by
  exact Power.Gaussian.reciprocalJet_slope (baseDegree curve) (charts.coordinates component).box
    _ rfl firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero

/-- Both actual affine channels form a regular paired trace at every original retained stage. -/
theorem affineTrace_regular {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (charts.coordinates component).box.Contains firstPoint)
    (secondInside : (charts.coordinates component).box.Contains secondPoint)
    (first : (charts.coordinates component).Coordinate firstPoint firstInside)
    (second : (charts.coordinates component).Coordinate secondPoint secondInside)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    0 < Gaussian.Basic.Canonical.normSq (((charts.affineTrace component firstPoint secondPoint
      firstInside secondInside first second firstNonzero secondNonzero).1).certificate index).slope +
      Gaussian.Basic.Canonical.normSq (((charts.affineTrace component firstPoint secondPoint
        firstInside secondInside first second firstNonzero secondNonzero).2).certificate index).slope := by
  have slope := charts.affineTrace_base_slope component firstPoint secondPoint firstInside secondInside
    first second firstNonzero secondNonzero index
  have nonzero := fun equal => baseSlope_nonzero curve secondPoint secondNonzero (slope.symm.trans equal)
  have positive := (Gaussian.Norm.Basic.normSq_pos nonzero).trans_eq
    (Gaussian.Norm.Basic.normSq_eq_canonical _)
  exact positive.trans_le ((show Gaussian.Basic.Canonical.normSq
    (((charts.affineTrace component firstPoint secondPoint firstInside secondInside first second
      firstNonzero secondNonzero).1).certificate index).slope = _ + 0 by ring1).trans_le
        (Rat.Fraction.Order.Arithmetic.add_le_add_direct (Rat.Fraction.Order.Basic.le_refl _)
          (Gaussian.Basic.Canonical.normSq_nonneg _)))

/-- A reciprocal input program, its original candidate apartness and the same component's progressive inverse caches. -/
@[expose] def Reciprocal {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, (charts.coordinates component).box.Contains ((input.reciprocal apart).sample index)) :=
  (parameter : {value : GeometricApproximation // value = input.reciprocal apart}) ×
    (_parameterApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process) ×
      (charts.coordinates component).Progressive parameter.val (fun index => Eq.mp
        (congrArg (fun value : GeometricApproximation =>
          (charts.coordinates component).box.Contains (value.sample index))
          parameter.property).symm (inside index))

/-- Prepare one actual reciprocal stream, its retained positive floor and its original component inverse caches once. -/
def prepareReciprocal {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, (charts.coordinates component).box.Contains ((input.reciprocal apart).sample index)) :
    charts.Reciprocal component input apart inside :=
  let parameter : {value : GeometricApproximation // value = input.reciprocal apart} := ⟨input.reciprocal apart, rfl⟩
  let parameterApart := input.reciprocal_possibleApart_of_samples apart parameter.val (input.reciprocal_sample apart)
  let output := Neighborhood.Coordinates.Progressive.ofInput (charts.coordinates component)
    parameter.val inside
  ⟨parameter, parameterApart, output⟩

/-- Retain one positive ordinary domain and its actual reciprocal-input preparation operation.

The original strict nonzero parameter chooses a rational reciprocal
preimage region. Each incoming stream in that same saved region receives
its candidate floor and component containment internally before the same
reciprocal program and progressive inverse caches are constructed.
-/
def prepareReciprocalDomain {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (strict : (charts.coordinates component).box.StrictContains point) (nonzero : point ≠ 0) :
    (domain : Box.Neighborhood.ReciprocalRegion (charts.coordinates component).box point) ×
      ((input : GeometricApproximation) → (inside : ∀ index, domain.val.Contains (input.sample index)) →
        (apart : Process.Apart.Possible.PossibleApart
          (CoherentNamed.ofApproximation input.toApproximation).name.process) ×
            charts.Reciprocal component input apart (fun index =>
              Eq.mpr (congrArg (charts.coordinates component).box.Contains
                (input.reciprocal_sample_inv apart index)) (domain.inverse_inside (inside index)).contains)) :=
  let domain := Box.Neighborhood.reciprocalRegion (charts.coordinates component).box point strict nonzero
  let lower := Gaussian.Norm.Basic.normSq point⁻¹ / 4
  have lowerPositive : 0 < lower := Rat.Fraction.Order.Field.div_pos_direct
    (Gaussian.Norm.Basic.normSq_pos (Gaussian.Field.inv_ne_zero_direct nonzero)) (by decide)
  ⟨domain, fun input inside =>
    let apart := input.possibleApart lower lowerPositive (fun index => domain.lower (inside index))
    let contained := fun index => Eq.mpr (congrArg (charts.coordinates component).box.Contains
      (input.reciprocal_sample_inv apart index)) (domain.inverse_inside (inside index)).contains
    ⟨apart, charts.prepareReciprocal component input apart contained⟩⟩

namespace Reciprocal

variable {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
  {component : Fin prepared.components.components.length} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {inside : ∀ index, (charts.coordinates component).box.Contains ((input.reciprocal apart).sample index)}

/-- Read the actual reciprocal program retained before the component inverse output. -/
@[expose] def parameter (result : charts.Reciprocal component input apart inside) := result.1.val

/-- Read the candidate apartness belonging to that same actual reciprocal program. -/
@[expose] def parameterApart (result : charts.Reciprocal component input apart inside) := result.2.1

/-- Read the original component inverse caches over the same retained reciprocal program. -/
@[expose] def output (result : charts.Reciprocal component input apart inside) := result.2.2

/-- With divided base power one, forward affine reconstruction recovers the actual incoming ordinary base program. -/
def base_equivalent (result : charts.Reciprocal component input apart inside)
    (baseOne : curve.infinityBasePower = 1) :
    NamedEquivalent (charts.image component result.parameter result.output result.parameterApart).1.name
      (CoherentNamed.ofApproximation input.toApproximation).name :=
  (preparedBase_equivalent curve result.parameter result.parameterApart).trans
    (base_equivalent_of_reciprocal curve baseOne input result.parameter result.parameterApart (fun index =>
      (congrArg (fun value : GeometricApproximation => value.sample index) result.1.property).trans
        (input.reciprocal_sample apart index)))

end Reciprocal

end RootProducts.ComponentCoordinates

end Purelib.Curves.Superelliptic.Charts.Infinity
