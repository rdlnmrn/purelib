module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.Construction
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar.Mesh
public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Point
public import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Geometry.Rational.Affine
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# The component-owner anchor on its actual cap seam

The original positive-real anchor is the midpoint of the same retained cap
edge. Its original opposite annulus edge and both affine channels are
prepared using the established cap-seam operation.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Curves.Superelliptic.Charts.Infinity
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates (ReciprocalPreparation)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}

/-- The right side's midpoint is the original correspondence anchor.

The boundary uses the anchor's own positive real coordinate as its radius.
The same ordered cap edge and its actual stored corner coordinates are used;
no new anchor, radius, root or geometric input is constructed.
-/
theorem capEdgeInput_anchor (anchored : Anchored curve sheet)
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.point ∧
        value.radius = anchored.val.point.re ∧ value.box.StrictInterior value.bank.box})
    (collar : Infinity.Boundary.Collar boundary.val) :
    collar.capEdgeInput 1 (1 / 2) = GeometricApproximation.exact anchored.val.point := by
  apply congrArg GeometricApproximation.exact
  change Affine.line
      (⟨boundary.val.radius, -boundary.val.radius⟩ : Canonical)
      ((⟨boundary.val.radius, boundary.val.radius⟩ : Canonical) -
        ⟨boundary.val.radius, -boundary.val.radius⟩) (1 / 2) = anchored.val.point
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
  · calc
      _ = boundary.val.radius := by ring1
      _ = anchored.val.point.re := boundary.property.2.1
  · have halfTwice : (1 / 2 : Fraction.Rational) * 2 = 1 := by decide
    calc
      _ = ((1 / 2 : Fraction.Rational) * 2) * boundary.val.radius - boundary.val.radius := by ring1
      _ = 0 := by rewrite [halfTwice]; ring1
      _ = anchored.val.point.im := anchored.property.1.symm

/-- Prepare the actual cap and annulus affine contact at the saved component-owner anchor.

The supplied anchored correspondence is already tied to the original
component bank. Its boundary is prepared once, followed by the existing
collar and seam producer. Both actual affine channels are compared by the
seam, and each edge input is the same original anchor program.
-/
def prepareComponentAnchorSeam (components : Components curve.toCurve)
    (anchored : {value : Anchored curve sheet // value.val.loop = components.loop}) :
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.val.point ∧
        value.radius = anchored.val.val.point.re ∧ value.box.StrictInterior value.bank.box}) ×
    (collar : Infinity.Boundary.Collar boundary.val) ×
    {_seam : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide) //
      collar.capEdgeInput 1 (1 / 2) = GeometricApproximation.exact anchored.val.val.point ∧
      collar.edgeInput (Infinity.Boundary.Collar.capAnnulusFace 1) 1 (1 - 1 / 2) =
        GeometricApproximation.exact anchored.val.val.point} := by
  let boundary := anchored.val.boundary
  let collar := Infinity.Boundary.Collar.ofBoundary boundary.val boundary.property.2.2
  let seam := collar.prepareCapSeam 1 (1 / 2) (by constructor <;> decide)
  have capRead := capEdgeInput_anchor anchored.val boundary collar
  have annulusRead := (collar.cap_edge_inputs 1 (1 / 2)).symm.trans capRead
  exact ⟨boundary, collar, ⟨seam, capRead, annulusRead⟩⟩

/-- The actual cap seam's affine channels agree with the same original anchored correspondence.

The cap and correspondence use the same original inverse-coordinate bank
at the retained exact parameter. Their original progressive caches and
their independent apartness preparations are supplied to the existing
whole-program comparison. The reference y name belongs to the retained
phase-coordinate owner; the base is the original exact affine fibre base.
-/
def capCorrespondenceReadings (anchored : Anchored curve sheet)
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.point ∧
        value.radius = anchored.val.point.re ∧ value.box.StrictInterior value.bank.box})
    (collar : Infinity.Boundary.Collar boundary.val)
    (seam : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide)) :
    NamedEquivalent seam.1.base.name (Infinity.base curve.toCurve anchored.val.point).name ×
      NamedEquivalent seam.1.value.name
        (anchored.val.coordinates.referenceValue
          (GeometricApproximation.exactPossibleApart anchored.val.point anchored.val.nonzero)).name := by
  let actual := collar.capEdgeInput 1 (1 / 2)
  let point := anchored.val.point
  let expected := GeometricApproximation.exact point
  let apart := GeometricApproximation.exactPossibleApart point anchored.val.nonzero
  have inputRead : actual = expected := capEdgeInput_anchor anchored boundary collar
  have same : Equivalent actual.toApproximation expected.toApproximation :=
    Equivalent.of_constant_samples actual.toApproximation expected.toApproximation point
      (fun stage => congrArg (fun input : GeometricApproximation => input.sample stage) inputRead)
      (fun _ => rfl)
  have base := Infinity.progressiveBase_respects curve.toCurve actual expected seam.1.apart apart same
  have value := Infinity.progressiveValue_respects curve.toCurve sheet actual expected
    seam.1.coordinate anchored.val.coordinates.1.1 seam.1.apart apart same
  exact ⟨base.trans (Infinity.progressiveBase_exact curve.toCurve point anchored.val.nonzero apart), value⟩

/-- Both retained cap affine channels select the original identity-phase fibre owner.

The original component correspondence already retains the unit identity
and affine matching. Its same original zero phase identifies the selected
fibre root; no replacement fibre, root selection or comparison is supplied.
-/
def capOriginalOwnerReadings (anchored : Anchored curve sheet)
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.point ∧
        value.radius = anchored.val.point.re ∧ value.box.StrictInterior value.bank.box})
    (collar : Infinity.Boundary.Collar boundary.val)
    (seam : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide)) :
    let original := anchored.val
    let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
    NamedEquivalent seam.1.base.name (Infinity.base curve.toCurve original.point).name ×
      NamedEquivalent seam.1.value.name
        (curve.toCurve.sheetValues (original.point ^ curve.toCurve.infinityBasePower)⁻¹
          (original.coordinates.fibreNonzero original.nonzero)
          (original.matching.forward ((unitLabels original.phase).forward zero))).value.name := by
  let original := anchored.val
  let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
  let apart := GeometricApproximation.exactPossibleApart original.point original.nonzero
  let reference := original.coordinates.referenceValue apart
  have zeroLabel : (unitLabels original.phase).forward zero = original.phase.1.index := by
    have read := unitLabels_forward original.phase zero
    have count : curve.polynomial.natDegree * zero.val = 0 := Nat.mul_zero _
    have value : (Data.Fin.Bijection.power curve.toCurve.powerMonodromy.reverse
        (curve.polynomial.natDegree * zero.val)).forward original.phase.1.index = original.phase.1.index :=
      (congrArg (fun steps => (Data.Fin.Bijection.power curve.toCurve.powerMonodromy.reverse steps).forward
        original.phase.1.index) count).trans (Data.Fin.Bijection.identity_forward sheets original.phase.1.index)
    exact read.trans value
  have identity : NamedEquivalent
      (original.unitOwners.reading ((unitLabels original.phase).forward zero)).name
      (CoherentNamed.Coherence.exact 1).name :=
    (original.unitOwners.reading_identity original.phase).transport
      (congrArg (fun label => (original.unitOwners.reading label).name) zeroLabel).symm rfl
  have product := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    reference reference (original.unitOwners.reading ((unitLabels original.phase).forward zero))
    (CoherentNamed.Coherence.exact 1) (NamedEquivalent.refl _) identity
  have owner := (original.reading zero).trans
    (product.trans (Arithmetic.Mul.coherentMul_one_right reference))
  let channels := capCorrespondenceReadings anchored boundary collar seam
  exact ⟨channels.1, channels.2.trans owner.symm⟩

/-- Prepare the ordinary overlap using the correspondence's original anchor and unit cache.

The existing point-overlap producer selects its original ordinary owner and
pays the requested overlap floor. Its result retains the very same original
infinity progressive cache, with that equality and the floor bound.
-/
def prepareAnchorOrdinary (anchored : Anchored curve sheet) (start : Nat) :
    {ordinary : Overlap.AtPoint curve.toCurve sheet anchored.val.point
      (Deck.Orbit.input_inside anchored.val.phase.selected sheet anchored.val.inside)
      anchored.val.nonzero //
      start ≤ ordinary.overlap.floor ∧ ordinary.coordinate = anchored.val.coordinates.1.1} :=
  Overlap.AtPoint.prepare curve.toCurve sheet anchored.val.point
    (Deck.Orbit.input_inside anchored.val.phase.selected sheet anchored.val.inside)
    anchored.val.nonzero anchored.val.coordinates.1.1 start

/-- The actual cap channels agree with the supplied ordinary overlap's parameter and value.

The supplied overlap retains the original anchor coordinate and its paid
floor. The two comparisons use that same overlap and cap seam; neither
preparation is rerun by this operation.
-/
def capOrdinaryReadings (anchored : Anchored curve sheet)
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.point ∧
        value.radius = anchored.val.point.re ∧ value.box.StrictInterior value.bank.box})
    (collar : Infinity.Boundary.Collar boundary.val)
    (seam : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide)) (start : Nat)
    (prepared : {ordinary : Overlap.AtPoint curve.toCurve sheet anchored.val.point
      (Deck.Orbit.input_inside anchored.val.phase.selected sheet anchored.val.inside)
      anchored.val.nonzero //
      start ≤ ordinary.overlap.floor ∧ ordinary.coordinate = anchored.val.coordinates.1.1}) :
    NamedEquivalent seam.1.base.name prepared.val.overlap.baseSamples.toApproximation.toNamed ×
      NamedEquivalent seam.1.value.name prepared.val.overlap.ordinaryCoordinate.value.name := by
  let original := anchored.val
  let apart := GeometricApproximation.exactPossibleApart original.point original.nonzero
  let input := GeometricApproximation.exact original.point
  let inside := fun (_ : Nat) => Deck.Orbit.input_inside original.phase.selected sheet original.inside
  have names := congrArg
    (fun coordinate : (curve.toCurve.infinityInverseCoordinates sheet).Progressive input inside =>
      (Infinity.progressiveValue curve.toCurve sheet input inside coordinate apart).name)
    prepared.property.2
  have overlapValue := prepared.val.overlap.equivalent.transport names rfl
  have channels := capCorrespondenceReadings anchored boundary collar seam
  exact ⟨channels.1.trans ((Infinity.progressiveBase_exact curve.toCurve original.point
    original.nonzero apart).symm.trans prepared.val.overlap.base_equivalent),
    channels.2.trans overlapValue⟩

/-- The supplied ordinary overlap selects the correspondence's original identity-phase fibre label.

The overlap's retained ordinary inverse cache is compared at its exact
constant base with its own original centre source. The cap's existing
original-owner comparison and distinct original fibre owners then identify
the actual selected ordinary label.
-/
theorem anchorOrdinary_sheet (anchored : Anchored curve sheet)
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.point ∧
        value.radius = anchored.val.point.re ∧ value.box.StrictInterior value.bank.box})
    (collar : Infinity.Boundary.Collar boundary.val)
    (seam : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide)) (start : Nat)
    (prepared : {ordinary : Overlap.AtPoint curve.toCurve sheet anchored.val.point
      (Deck.Orbit.input_inside anchored.val.phase.selected sheet anchored.val.inside)
      anchored.val.nonzero //
      start ≤ ordinary.overlap.floor ∧ ordinary.coordinate = anchored.val.coordinates.1.1}) :
    let original := anchored.val
    let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
    prepared.val.ordinarySheet = original.matching.forward ((unitLabels original.phase).forward zero) := by
  let original := anchored.val
  let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
  let center := (original.point ^ curve.toCurve.infinityBasePower)⁻¹
  let nonzero := original.coordinates.fibreNonzero original.nonzero
  let pointOverlap := prepared.val
  let label := pointOverlap.ordinarySheet
  let selected := original.matching.forward ((unitLabels original.phase).forward zero)
  let inverse := curve.toCurve.sheetInverseCoordinates center nonzero label
  let coordinate := inverse.coordinate center inverse.center_inside
  have constant : ∀ stage, pointOverlap.overlap.baseSamples.sample stage = center := by
    intro stage
    let input := GeometricApproximation.exact original.point
    let apart := GeometricApproximation.exactPossibleApart original.point original.nonzero
    let base := Infinity.progressiveBaseSamples curve.toCurve input apart
    let floor := pointOverlap.overlap.floor
    change (base.tail floor).sample stage = center
    exact (GeometricApproximation.tail_sample base floor stage).trans
      ((Infinity.progressiveBaseSamples_sample curve.toCurve input apart (max floor stage)).trans
        (congrArg (fun value : Canonical => (value ^ curve.toCurve.infinityBasePower)⁻¹)
          (GeometricApproximation.exact_sample original.point (max floor stage))))
  have ordinaryToCoordinate := pointOverlap.overlap.ordinaryCoordinate.constant_equivalent
    center inverse.center_inside constant coordinate
  have ordinaryToSheet : NamedEquivalent pointOverlap.overlap.ordinaryCoordinate.value.name
      (curve.toCurve.sheetValues center nonzero label).value.name := by
    exact ordinaryToCoordinate.trans (inverse.center_equivalent coordinate).symm
  have values : NamedEquivalent (curve.toCurve.sheetValues center nonzero label).value.name
      (curve.toCurve.sheetValues center nonzero selected).value.name :=
    ordinaryToSheet.symm.trans ((capOrdinaryReadings anchored boundary collar seam start prepared).2.symm.trans
      (capOriginalOwnerReadings anchored boundary collar seam).2)
  by_cases same : label = selected
  · exact same
  · exact (curve.toCurve.sheetValues_distinct center nonzero label selected same values).elim

/-- Original cap-seam, ordinary overlap and their paid image comparisons at the same anchored component. -/
@[expose] def ComponentAnchorOrdinary (components : Components curve.toCurve)
    (anchored : {value : Anchored curve sheet // value.val.loop = components.loop}) (start : Nat) :=
    (boundary : {value : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary value.box anchored.val.val.point ∧
        value.radius = anchored.val.val.point.re ∧ value.box.StrictInterior value.bank.box}) ×
    (collar : Infinity.Boundary.Collar boundary.val) ×
    (seam : {_value : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide) //
      collar.capEdgeInput 1 (1 / 2) = GeometricApproximation.exact anchored.val.val.point ∧
      collar.edgeInput (Infinity.Boundary.Collar.capAnnulusFace 1) 1 (1 - 1 / 2) =
        GeometricApproximation.exact anchored.val.val.point}) ×
    (ordinary : {value : Overlap.AtPoint curve.toCurve sheet anchored.val.val.point
      (Deck.Orbit.input_inside anchored.val.val.phase.selected sheet anchored.val.val.inside)
      anchored.val.val.nonzero //
      start ≤ value.overlap.floor ∧ value.coordinate = anchored.val.val.coordinates.1.1}) ×
    {_readings : NamedEquivalent seam.val.1.base.name ordinary.val.overlap.baseSamples.toApproximation.toNamed ×
      NamedEquivalent seam.val.1.value.name ordinary.val.overlap.ordinaryCoordinate.value.name //
      let original := anchored.val.val
      let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
      ordinary.val.ordinarySheet = original.matching.forward ((unitLabels original.phase).forward zero)}


/-- Prepare the component anchor's cap seam and same-point ordinary overlap once.

The supplied correspondence retains the original component loop. The
boundary, collar and cap seam are the existing component-anchor preparation,
and the ordinary overlap uses the same anchor's saved unit coordinates.
The result retains both original outputs, both affine channel comparisons,
the selected original fibre label and the requested overlap floor.
-/
def prepareComponentAnchorOrdinary (components : Components curve.toCurve)
    (anchored : {value : Anchored curve sheet // value.val.loop = components.loop}) (start : Nat) :
    ComponentAnchorOrdinary components anchored start := by
  let contact := prepareComponentAnchorSeam components anchored
  let ordinary := prepareAnchorOrdinary anchored.val start
  let readings := capOrdinaryReadings anchored.val contact.1 contact.2.1 contact.2.2.val start ordinary
  have label := anchorOrdinary_sheet anchored.val contact.1 contact.2.1 contact.2.2.val start ordinary
  exact ⟨contact.1, contact.2.1, contact.2.2, ordinary, ⟨readings, label⟩⟩

/-- Read the collar midpoint radius from the original component-anchor contact. -/
theorem prepareComponentAnchorOrdinary_outerRadius (components : Components curve.toCurve)
    (anchored : {value : Anchored curve sheet // value.val.loop = components.loop}) (start : Nat) :
    let contact := prepareComponentAnchorOrdinary components anchored start
    contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2 := by
  let boundary := anchored.val.boundary
  exact Infinity.Boundary.Collar.ofBoundary_outerRadius boundary.val boundary.property.2.2

/-- Prepare the selected component's actual cap contact and compare its original source root with the saved chart.

The supplied product and chart preparations remain their actual values. Their
saved component chooses the matching original infinity sheet, from which the
same saved loop constructs one owner correspondence. Its original source
track and one cap/ordinary contact are retained together with the whole-program
comparison from the supplied component's actual origin output.
-/
def prepareComponentChartAnchor (prepared : RootProducts curve.toCurve)
    (charts : ComponentCoordinates prepared) (component : Fin prepared.components.components.length) (start : Nat) :
    let selected := ComponentCoordinates.baseOwner prepared component
    (anchored : {value : Anchored curve selected // value.val.loop = prepared.components.loop}) ×
      (_contact : ComponentAnchorOrdinary prepared.components anchored start) ×
        NamedEquivalent (charts.origin component).value.name
          (Riemann.RootContinuation.CoherentRoot.named anchored.val.val.source.val.2.1).name := by
  let selected := ComponentCoordinates.baseOwner prepared component
  let anchored := ofComponents curve selected prepared.components
  let contact := prepareComponentAnchorOrdinary prepared.components anchored start
  let origin := charts.origin_infinity_source_equivalent component anchored.val.val.source
  exact ⟨anchored, contact, origin⟩

/-- The original infinity source and an ordinary frame with a common phase-orbit width payment.

The retained source, inverse bank, polynomial, observation and phase factor
are the original selected values. The frame-fibre bank retains one outer
payment with the half-orbit width in its additional list; its inner parameter
width is bounded by that same retained value.
-/
@[expose] def OrbitFrame (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (prepared : RootProducts curve.toCurve) (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.toCurve.differentialDimension}
    (rows : curve.toCurve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start)
    (neighborhoods : Branches.Neighborhoods curve.toCurve)
    (higher : 1 < curve.toCurve.polynomial.natDegree) (movementStart requested : Nat) :=
  let phase := prepared.components.loop.phase.phase
  (_source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet}) ×
    (_bank : {value : Power.Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet}) ×
    (_polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower}) ×
    (_site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation}) ×
    (_factor : {value : GeometricApproximation // value = phase.selected.geometric}) ×
    (orbit : {value : Rat.Fraction.Rational // value = Deck.Orbit.radius phase.selected sheet}) ×
      {frame : (saved : BoundaryGrid retained neighborhoods higher movementStart) ×
          (fibres : saved.Fibres requested) × saved.Endpoints fibres //
        frame.1.radius.additional = some [orbit.val / 2] ∧
          frame.1.payment.inner.val ≤ orbit.val / 2}

universe u

/-- Choose the original paid orbit radius and retain the frame constructed at that same value.

The frame constructor receives the selected radius once. Its companion
stays indexed by the actual grid, fibre vector and endpoint tables. The
same original half-orbit bound is checked on the returned frame.
-/
def prepareOrbitFrameUsing (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (prepared : RootProducts curve.toCurve) (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.toCurve.differentialDimension}
    (rows : curve.toCurve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start)
    (neighborhoods : Branches.Neighborhoods curve.toCurve)
    (higher : 1 < curve.toCurve.polynomial.natDegree) (movementStart requested : Nat)
    {Companion : ((saved : BoundaryGrid retained neighborhoods higher movementStart) ×
        (fibres : saved.Fibres requested) × saved.Endpoints fibres) → Type u}
    (build : (radius : ParameterRadius retained movementStart) →
      (frame : {value : (saved : BoundaryGrid retained neighborhoods higher movementStart) ×
        (fibres : saved.Fibres requested) × saved.Endpoints fibres // value.1.radius = radius}) ×
        Companion frame.val) :
    (orbit : OrbitFrame curve sheet prepared charts rows start retained neighborhoods higher movementStart requested) ×
      Companion orbit.2.2.2.2.2.2.val := by
  let actual := prepared.components.loop
  let phase := actual.phase.phase
  let source := curve.toCurve.infinityNeighborhoodCoordinateEntry sheet
  let factor := actual.programs.values.factor
  let orbit := Deck.Orbit.radiusOfFactor phase.selected sheet source.2.1 factor
  have orbitPositive : 0 < orbit.val := Eq.mpr
    (congrArg (fun value : Rat.Fraction.Rational => 0 < value) orbit.property)
    (Deck.Orbit.radius_positive phase.selected sheet)
  let width := orbit.val / 2
  have widthPositive : 0 < width := Rat.Fraction.Order.Field.div_pos_direct orbitPositive (by decide)
  have widthsPositive : ∀ current ∈ [width], 0 < current := by
    intro current member
    have same : current = width := Data.List.Membership.mem_singleton.mp member
    cases same
    exact widthPositive
  let radius := prepareParameterRadiusWithWidths curve.toCurve prepared charts rows start retained movementStart
    (some [width]) widthsPositive
  let saved := build radius
  let frame := saved.1.val
  have extraRead : radius.additional = some [width] :=
    prepareParameterRadiusWithWidths_additional curve.toCurve prepared charts rows start retained movementStart
      (some [width]) widthsPositive
  have paid : radius.payment.inner.val ≤ width :=
    radius.inner_le_additional extraRead (List.Mem.head [])
  have radiusRead : frame.1.radius = radius := saved.1.property
  have frameAdditional : frame.1.radius.additional = some [orbit.val / 2] :=
    (congrArg (fun value : ParameterRadius retained movementStart => value.additional) radiusRead).trans extraRead
  have paymentRead : frame.1.payment.inner.val = frame.1.radius.payment.inner.val :=
    congrArg (fun payment : OuterRadius retained frame.1.radius.extraWidths => payment.inner.val) frame.1.payment_eq
  have innerRead : frame.1.payment.inner.val = radius.payment.inner.val :=
    paymentRead.trans (congrArg (fun value : ParameterRadius retained movementStart => value.payment.inner.val)
      radiusRead)
  have bounded : frame.1.payment.inner.val ≤ orbit.val / 2 := innerRead.trans_le paid
  exact ⟨⟨source.1, source.2.1, source.2.2.1, source.2.2.2, factor, orbit,
    ⟨frame, ⟨frameAdditional, bounded⟩⟩⟩, saved.2⟩

/-- Prepare the actual frame with a parameter width paid by the retained phase-orbit radius.

The original selected infinity coordinate entry and loop factor determine one
common orbit radius. Its positive half is included in the same parameter
payment used by the returned ordinary grid, fibres and endpoint tables.
-/
def prepareOrbitFrame (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (prepared : RootProducts curve.toCurve) (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.toCurve.differentialDimension}
    (rows : curve.toCurve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start)
    (neighborhoods : Branches.Neighborhoods curve.toCurve)
    (higher : 1 < curve.toCurve.polynomial.natDegree) (movementStart requested : Nat) :
    OrbitFrame curve sheet prepared charts rows start retained neighborhoods higher movementStart requested :=
  (prepareOrbitFrameUsing curve sheet prepared charts rows start retained neighborhoods higher movementStart requested
    (Companion := fun _ => Unit) fun radius =>
      let frame := prepareFrameFibresWithRadius curve.toCurve prepared charts rows start retained neighborhoods higher
        movementStart requested radius
      let radiusRead := prepareFrameFibresWithRadius_radius curve.toCurve prepared charts rows start retained
        neighborhoods higher movementStart requested radius
      ⟨⟨frame, radiusRead⟩, ()⟩).1

end Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence
