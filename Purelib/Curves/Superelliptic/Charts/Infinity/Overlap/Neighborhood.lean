module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Point
import Purelib.Curves.Superelliptic.Charts.Infinity.Variation
import Purelib.Geometry.Rational.Box.Interior
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Track.Comparison
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational

open Purelib.Approximation
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational.Box.Square
open Purelib.RootIsolation.Power

/-!
# Positive ordinary/infinity overlap regions from original point caches

An original nonzero point overlap supplies its ordinary sheet owner. A
retained center coordinate and one actual reference sample give a protected
interior margin in that owner's inverse source. Uniform affine variation
bounds compute a positive parameter square and one shared residual floor.
Every original parameter stream contained in that square constructs both
original inverse cache families and their actual overlap automatically.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
  {pointInside : (curve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}

namespace Neighborhood

/-- The retained original ordinary inverse bank selected by the anchor's chart overlap.

The bank keeps the original curve observation and sheet occurrence as its
indices. Its defining equality identifies that bank with the curve's
original preparation, while retaining the executable value for reuse.
-/
@[expose] def OrdinaryBank (anchor : AtPoint curve sheet point pointInside nonzero) : Type :=
  { retained : Track.Neighborhood.Coordinates
      (curve.sheetNeighborhoods (point ^ curve.infinityBasePower)⁻¹
        (Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero) anchor.ordinarySheet).2.2 //
    retained = curve.sheetInverseCoordinates (point ^ curve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero) anchor.ordinarySheet }

/-- Both original parameter preparations and their ordinary overlap on the same retained input stream.

The original infinity source, contained input and ordinary observation
remain indices. The dependent pair keeps the actual unit cache family,
that input's apartness preparation and the complete ordinary overlap.
-/
@[expose] def Prepared (anchor : AtPoint curve sheet point pointInside nonzero)
    (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index)) : Type 1 :=
  (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside) ×
  (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) ×
  Overlap curve sheet input inside coordinate apart (point ^ curve.infinityBasePower)⁻¹
    (Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero) anchor.ordinarySheet

end Neighborhood

set_option genInjectivity false in
/-- A positive centered parameter half-width whose centered square refines a source box. -/
structure RefinedRadius (point : Gaussian.Basic.Canonical) (source : Box) : Type where
  /-- The actual positive parameter half-width. -/
  radius : Fraction.Rational
  /-- The retained parameter half-width is strictly positive. -/
  radius_positive : 0 < radius
  /-- The centered parameter square refines the source box. -/
  refines_source :
    (Centered.BoxTransport.centeredBox point radius radius_positive.le).Refines source

/-- A positive parameter square whose actual streams construct overlaps with the original point's ordinary owner.

The retained radius and source refinement are certified finite geometry.
The preparation procedure captures the original coordinate banks, anchor
unit caches, reference sample, variation coefficients and common floor.
Every produced overlap keeps that same original ordinary sheet label.
-/
@[expose] def Neighborhood (anchor : AtPoint curve sheet point pointInside nonzero) : Type 1 :=
  Neighborhood.OrdinaryBank anchor ×
  (geom : RefinedRadius point (curve.infinityInverseCoordinates sheet).box) ×
  ((input : GeometricApproximation) →
    (inside : ∀ index, (Centered.BoxTransport.centeredBox point geom.radius geom.radius_positive.le).Contains
      (input.sample index)) →
    Neighborhood.Prepared anchor input (fun index => geom.refines_source.contains (inside index)))

namespace Neighborhood

variable {anchor : AtPoint curve sheet point pointInside nonzero}

namespace Prepared

variable {input : GeometricApproximation}
  {inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index)}

/-- The incoming stream's original infinity unit inverse cache family. -/
@[expose] def coordinate (prepared : Prepared anchor input inside) :
    (curve.infinityInverseCoordinates sheet).Progressive input inside := prepared.1

/-- The same incoming parameter program's retained positive apartness certificate. -/
@[expose] def apart (prepared : Prepared anchor input inside) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process :=
  prepared.2.1

/-- The actual ordinary overlap retaining the incoming stream's same unit caches and parameter preparation. -/
@[expose] def overlap (prepared : Prepared anchor input inside) :
    Overlap curve sheet input inside prepared.coordinate prepared.apart (point ^ curve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero) anchor.ordinarySheet := prepared.2.2

end Prepared

/-- The retained original ordinary inverse bank selected by the anchor's chart overlap. -/
@[expose] def ordinaryBank (neighborhood : Neighborhood anchor) : Neighborhood.OrdinaryBank anchor :=
  neighborhood.1

/-- The original positive half-width retained by the overlap region. -/
@[expose] def radius (neighborhood : Neighborhood anchor) : Fraction.Rational :=
  neighborhood.2.1.radius

/-- The retained overlap radius is strictly positive. -/
theorem radius_positive (neighborhood : Neighborhood anchor) : 0 < neighborhood.radius :=
  neighborhood.2.1.radius_positive

/-- The overlap's positive parameter square refines the same original infinity source box. -/
theorem refinesSource (neighborhood : Neighborhood anchor) :
    (Centered.BoxTransport.centeredBox point neighborhood.radius neighborhood.radius_positive.le).Refines
      (curve.infinityInverseCoordinates sheet).box :=
  neighborhood.2.1.refines_source

/-- Construct both original chart cache families and their overlap for a stream in the retained square. -/
@[expose] def prepareAt (neighborhood : Neighborhood anchor) (input : GeometricApproximation)
    (inside : ∀ index,
      (Centered.BoxTransport.centeredBox point neighborhood.radius neighborhood.radius_positive.le).Contains
        (input.sample index)) :
    Neighborhood.Prepared anchor input (fun index => neighborhood.refinesSource.contains (inside index)) :=
  neighborhood.2.2 input inside

/-- The actual ordinary inverse bank retained by the same original overlap region. -/
@[expose] def ordinary (neighborhood : Neighborhood anchor) :
    Track.Neighborhood.Coordinates
      (curve.sheetNeighborhoods (point ^ curve.infinityBasePower)⁻¹
        (Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero) anchor.ordinarySheet).2.2 :=
  neighborhood.ordinaryBank.val

/-- The retained ordinary bank is the same original preparation belonging to the curve observation and sheet. -/
theorem ordinary_eq (neighborhood : Neighborhood anchor) :
    neighborhood.ordinary = curve.sheetInverseCoordinates (point ^ curve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero) anchor.ordinarySheet :=
  neighborhood.ordinaryBank.property

/-- The actual rational parameter square of the retained overlap neighborhood. -/
@[expose] def box (neighborhood : Neighborhood anchor) : Box :=
  Centered.BoxTransport.centeredBox point neighborhood.radius neighborhood.radius_positive.le

/-- The overlap's positive parameter square refines the same original infinity source box. -/
theorem refines_source (neighborhood : Neighborhood anchor) :
    neighborhood.box.Refines (curve.infinityInverseCoordinates sheet).box := neighborhood.refinesSource

/-- The original anchor parameter lies in the retained positive overlap square. -/
theorem center_inside (neighborhood : Neighborhood anchor) : neighborhood.box.Contains point :=
  centeredBox_center point neighborhood.radius_positive.le

/-- The original anchor lies strictly inside every side of its positive overlap square. -/
theorem center_strict (neighborhood : Neighborhood anchor) : neighborhood.box.StrictContains point :=
  Box.Square.Centered.centeredBox_strict_center point neighborhood.radius_positive

/-- Construct both original chart cache families and their overlap for a stream contained in the retained region. -/
@[expose] def prepare (neighborhood : Neighborhood anchor) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.box.Contains (input.sample index)) :
    Prepared anchor input (fun index => neighborhood.refines_source.contains (inside index)) :=
  neighborhood.prepareAt input inside

/-- A positive centered radius paying the original source, denominator and two affine movement budgets. -/
private def Radius (source : Box) (point : Gaussian.Basic.Canonical)
    (ordinaryRadius xSlope ySlope tolerance : Fraction.Rational) : Type :=
  (radius : Fraction.Rational) × PSigma fun (positive : 0 < radius) =>
    (Centered.BoxTransport.centeredBox point radius positive.le).Refines source ∧
      8 * radius ^ 2 ≤ Gaussian.Norm.Basic.normSq point / 4 ∧
      xSlope * (8 * radius ^ 2) ≤ ordinaryRadius ^ 2 ∧
      ySlope * (8 * radius ^ 2) ≤ tolerance / 2

/-- Compute one positive radius from the original finite side gap and retained affine movement coefficients. -/
private def chooseRadius (source : Box) (point : Gaussian.Basic.Canonical)
    (strictPoint : source.StrictContains point) (nonzero : point ≠ 0)
    (ordinaryRadius : Fraction.Rational) (ordinaryPositive : 0 < ordinaryRadius)
    (xSlope ySlope tolerance : Fraction.Rational) (xNonnegative : 0 ≤ xSlope) (yNonnegative : 0 ≤ ySlope)
    (tolerancePositive : 0 < tolerance) : Radius source point ordinaryRadius xSlope ySlope tolerance := by
  let norm := Gaussian.Norm.Basic.normSq point
  have normPositive : 0 < norm := Gaussian.Norm.Basic.normSq_pos nonzero
  let sourceGap := Box.Interior.strictCoordinateGap source point
  have sourceGapPositive : 0 < sourceGap := Box.Interior.strictCoordinateGap_pos strictPoint
  let sourceRadius := sourceGap / 2
  let safeRadius := variationRadius norm 1
  let baseRadius := variationRadius (4 * ordinaryRadius ^ 2) xSlope
  let valueRadius := variationRadius (2 * tolerance) ySlope
  let radius := min sourceRadius (min safeRadius (min baseRadius valueRadius))
  have radiusPositive : 0 < radius := Fraction.Order.Basic.lt_min
    (Fraction.Order.Field.div_pos_direct sourceGapPositive (by decide))
    (Fraction.Order.Basic.lt_min (variationRadius_positive normPositive (by decide))
      (Fraction.Order.Basic.lt_min
        (variationRadius_positive (Order.Arithmetic.mul_pos_direct (by decide)
          (Order.Arithmetic.pow_pos_direct ordinaryPositive 2)) xNonnegative)
        (variationRadius_positive (Order.Arithmetic.mul_pos_direct (by decide) tolerancePositive)
          yNonnegative)))
  have sourceBound : radius ≤ sourceRadius := Fraction.Order.Basic.min_le_left _ _
  have safeBound : radius ≤ safeRadius :=
    (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
  have baseBound : radius ≤ baseRadius :=
    (Fraction.Order.Basic.min_le_right _ _).trans
      ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))
  have valueBound : radius ≤ valueRadius :=
    (Fraction.Order.Basic.min_le_right _ _).trans
      ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _))
  have sourceRadiusSmall : sourceRadius < sourceGap := by
    apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    calc
      sourceGap = sourceGap * 1 := (Fraction.Field.mul_one_direct sourceGap).symm
      _ < sourceGap * 2 := Order.Arithmetic.mul_lt_mul_of_pos_left_direct sourceGapPositive (by decide)
  let region := Centered.BoxTransport.centeredBox point radius radiusPositive.le
  have refines : region.Refines source :=
    Box.Refinement.StrictInterior.refines
      (Box.Interior.centeredBox_strictInterior radiusPositive.le (sourceBound.trans_lt sourceRadiusSmall))
  have safety : 8 * radius ^ 2 ≤ norm / 4 := by
    have bound := variation_error_le_quarter (show (0 : Fraction.Rational) ≤ 1 by decide) radiusPositive.le safeBound
    rw [Fraction.Field.one_mul] at bound
    exact bound
  have baseBudget : xSlope * (8 * radius ^ 2) ≤ ordinaryRadius ^ 2 := by
    have bound := variation_error_le_quarter xNonnegative radiusPositive.le baseBound
    have scalar : 4 * ordinaryRadius ^ 2 / 4 = ordinaryRadius ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have cancel : (4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹ = 1 := by decide
      calc
        _ = ordinaryRadius ^ 2 * (4 * (4 : Fraction.Rational)⁻¹) := by ring1
        _ = _ := by rw [cancel, Fraction.Field.mul_one_direct]
    exact bound.trans_eq scalar
  have valueBudget : ySlope * (8 * radius ^ 2) ≤ tolerance / 2 := by
    have bound := variation_error_le_quarter yNonnegative radiusPositive.le valueBound
    have scalar : 2 * tolerance / 4 = tolerance / 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      rw [show (2 : Fraction.Rational)⁻¹ = 2 * (4 : Fraction.Rational)⁻¹ by decide]
      ring1
    exact bound.trans_eq scalar
  exact ⟨radius, radiusPositive, refines, safety, baseBudget, valueBudget⟩

section Coordinates

variable (curve : Curve sheets) {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {sourceNeighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}

variable {ordinaryCount : Nat}
  {ordinarySite : ObservationNeighborhood curve.polynomial ordinaryCount}
  {ordinaryAmbient : Box}
  {ordinaryTrack : Power.Track (curve.polynomial.eval ordinarySite.center) curve.rootDegree ordinaryAmbient}
  {ordinaryNeighborhood : Track.Neighborhood curve.polynomial curve.rootDegree ordinarySite ordinaryTrack}

/-- The original tail/cache tuple over an actual supplied ordinary neighborhood. -/
private def SamplesAt (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (base value : GeometricApproximation) : Type 1 :=
  (floor : Nat) ×
    PSigma fun (inside : ∀ index, ordinary.box.Contains ((base.tail floor).sample index)) =>
      {_cache : ordinary.Progressive (base.tail floor) inside //
        ∀ index, ordinary.inverse.state.box.Contains ((value.tail floor).sample index)}

/-- Actual incoming caches on a fixed ordinary bank at its retained affine center. -/
private def Incoming (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (input : GeometricApproximation) (inside : ∀ index, coordinates.box.Contains (input.sample index)) : Type 1 :=
  (output : coordinates.Progressive input inside) ×
  (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) ×
  ((base : {value : GeometricApproximation // value = Infinity.progressiveBaseSamples curve input apart}) ×
    (value : {samples : GeometricApproximation //
      samples = Infinity.valueSamples curve input apart output.geometric}) ×
    SamplesAt curve ordinary base.val value.val)

/-- A radius and incoming procedure retaining an actual affine center and ordinary bank. -/
private def Region (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    (point : Gaussian.Basic.Canonical)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood) : Type 1 :=
  (geom : RefinedRadius point coordinates.box) ×
  ((input : GeometricApproximation) →
    (inside : ∀ index, (Centered.BoxTransport.centeredBox point geom.radius geom.radius_positive.le).Contains
      (input.sample index)) →
    Incoming curve coordinates ordinary input (fun index => geom.refines_source.contains (inside index)))

/-- One incoming stream's original unit output, actual affine streams and same anchor-selected ordinary cache.

The exact record retains the actual unit output and its original input,
computed parameter apartness, actual base and value streams, and the
original Samples tail on the already-retained ordinary bank and label.
No selection, comparison or containment certificate is supplied by a caller.
-/
@[expose] def PreparedCoordinates (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
    (anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero)
    (input : GeometricApproximation) (inside : ∀ index, coordinates.box.Contains (input.sample index)) : Type 1 :=
  (output : coordinates.Progressive input inside) ×
  (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) ×
  ((baseData : {value : GeometricApproximation // value = Infinity.progressiveBaseSamples curve input apart}) ×
    (valueData : {samples : GeometricApproximation //
      samples = Infinity.valueSamples curve input apart output.geometric}) ×
    Overlap.Samples curve (point ^ curve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero_of_unit curve point nonzero
        (coordinates.parameter_nonzero pointInside))
      anchor.2.label anchor.2.ordinary.val baseData.val valueData.val)

/-- A positive region whose streams use the same actual unit bank and anchor-selected ordinary bank.

The existing radius/refinement/callback layout is kept. The callback's
result retains its actual stream caches explicitly, and its ordinary
label and inverse bank are fixed by the supplied saved point preparation.
-/
@[expose] def AtCoordinates (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
    (anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero) : Type 1 :=
  (geom : RefinedRadius point coordinates.box) ×
  ((input : GeometricApproximation) →
    (inside : ∀ index, (Centered.BoxTransport.centeredBox point geom.radius geom.radius_positive.le).Contains
      (input.sample index)) →
    PreparedCoordinates curve coordinates anchor input (fun index => geom.refines_source.contains (inside index)))

/-- The original ordinary center cache and quarter-gap comparison on one actual anchor stream. -/
private def Reference (center : Gaussian.Basic.Canonical)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (centerInside : ordinary.box.Contains center)
    (anchorSamples : GeometricApproximation) (floor : Nat) : Type 1 :=
  (coordinate : ordinary.Coordinate center centerInside) ×
    let track := ordinary.powerTrack center centerInside coordinate
    Comparison anchorSamples.toApproximation (CoherentRoot.approximation track) floor 1
      ((Box.Interior.strictBoxGap (CoherentRoot.state track 1).box track.initial.box / 4) ^ 2)

/-- Compose fixed actual source comparisons with the same ordinary-to-center comparison.

The continuation preserves the original right-associated transitivity
schedule while retaining both supplied comparison values independently.
-/
private def Reference.Extension (center : Gaussian.Basic.Canonical)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (centerInside : ordinary.box.Contains center)
    (base anchorSamples : GeometricApproximation)
    (samples : SamplesAt curve ordinary base anchorSamples) : Type 1 :=
  (coordinate : ordinary.Coordinate center centerInside) →
    NamedEquivalent samples.2.2.val.value.name
      coordinate.value.name →
    NamedEquivalent (CoherentNamed.ofApproximation anchorSamples.toApproximation).name
      coordinate.value.name

/-- Compute the original center comparison using actual saved ordinary caches and anchor samples.

The original center coordinate, state-one gap and comparison request are
unchanged. Scalar constant-base identities and the supplied actual cache
comparison identify that same center track without selecting another owner.
-/
private def makeReference (center : Gaussian.Basic.Canonical)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (centerInside : ordinary.box.Contains center)
    (base anchorSamples : GeometricApproximation)
    (samples : SamplesAt curve ordinary base anchorSamples)
    (baseExact : ∀ index, base.sample index = center)
    (extend : Reference.Extension curve center ordinary centerInside base anchorSamples samples) :
    Reference curve center ordinary centerInside anchorSamples samples.1 := by
  let centerCoordinate := ordinary.coordinate center centerInside
  let centerTrack := ordinary.powerTrack center centerInside centerCoordinate
  let inner := CoherentRoot.state centerTrack 1
  have strictInner := Track.Comparison.state_strict_initial_of_pos centerTrack (show (0 : Nat) < 1 by decide)
  let gap := Box.Interior.strictBoxGap inner.box centerTrack.initial.box
  have gapPositive : 0 < gap := Box.Interior.strictBoxGap_pos strictInner
  let tolerance := (gap / 4) ^ 2
  have tolerancePositive : 0 < tolerance := Order.Arithmetic.pow_pos_direct
    (Fraction.Order.Field.div_pos_direct gapPositive (by decide)) 2
  have constantInput : ∀ index, (base.tail samples.1).sample index = center := by
    intro index
    rw [GeometricApproximation.tail_sample, baseExact]
  have centerSame := Track.Neighborhood.Coordinates.Progressive.constant_equivalent
    samples.2.2.val center centerInside constantInput centerCoordinate
  have rootSame : NamedEquivalent (CoherentNamed.ofApproximation anchorSamples.toApproximation).name
      (CoherentRoot.named centerTrack).name := by
    rw [ordinary.powerTrack_named center centerInside centerCoordinate]
    exact extend centerCoordinate centerSame
  have values : Equivalent anchorSamples.toApproximation (CoherentRoot.approximation centerTrack) :=
    Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling anchorSamples.toApproximation))
      (Equivalent.trans rootSame (Equivalent.toNamed_sampling (CoherentRoot.approximation centerTrack)))
  let comparison := values.compare samples.1 1 tolerance tolerancePositive
  exact ⟨centerCoordinate, comparison⟩

/-- A retained reference's paid root sample lies inside its same original state-one box. -/
private theorem Reference.sample_inside (center : Gaussian.Basic.Canonical)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (centerInside : ordinary.box.Contains center)
    (anchorSamples : GeometricApproximation) (floor : Nat)
    (reference : Reference curve center ordinary centerInside anchorSamples floor) :
    (CoherentRoot.state (ordinary.powerTrack center centerInside reference.1) 1).box.Contains
      ((CoherentRoot.approximation (ordinary.powerTrack center centerInside reference.1)).sample
        reference.2.rightIndex) := by
  rw [CoherentRoot.approximation_sample]
  exact (CoherentRoot.state_refines_of_le (ordinary.powerTrack center centerInside reference.1)
    reference.2.right_ge).contains
      (CoherentRoot.state (ordinary.powerTrack center centerInside reference.1)
        reference.2.rightIndex).box.contains_anchor

/-- Construct the original radius and stream caches from one actual saved reference.

The supplied center is the same retained affine parameter. Its scalar
identity is used only to transport the base movement bound; no reference
comparison or numerical center is reconstructed by this stage.
-/
private def finishRegion
    (sourceNeighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
      curve.rootDegree site track)
    (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    (point : Gaussian.Basic.Canonical) (pointInside : coordinates.box.Contains point) (nonzero : point ≠ 0)
    (pointCoordinate : coordinates.Progressive (GeometricApproximation.exact point) (fun _ => pointInside))
    (center : Gaussian.Basic.Canonical) (center_eq : center = (point ^ curve.infinityBasePower)⁻¹)
    (center_site_eq : center = ordinarySite.center)
    (base anchorSamples : GeometricApproximation)
    (anchorSamples_eq : anchorSamples = Infinity.valueSamples curve (GeometricApproximation.exact point)
      (GeometricApproximation.exactPossibleApart point nonzero) pointCoordinate.geometric)
    (ordinary : Track.Neighborhood.Coordinates ordinaryNeighborhood)
    (centerInside : ordinary.box.Contains center)
    (samples : SamplesAt curve ordinary base anchorSamples)
    (reference : Reference curve center ordinary centerInside anchorSamples samples.1)
    (strictPoint : coordinates.box.StrictContains point) :
    Region curve coordinates point ordinary := by
  let referenceFloor := samples.1
  let source := coordinates
  let centerCoordinate := reference.1
  let centerTrack := ordinary.powerTrack center centerInside centerCoordinate
  let inner := CoherentRoot.state centerTrack 1
  have strictInner := Track.Comparison.state_strict_initial_of_pos centerTrack (show (0 : Nat) < 1 by decide)
  let gap := Box.Interior.strictBoxGap inner.box centerTrack.initial.box
  have gapPositive : 0 < gap := Box.Interior.strictBoxGap_pos strictInner
  let tolerance := (gap / 4) ^ 2
  have tolerancePositive : 0 < tolerance := Order.Arithmetic.pow_pos_direct
    (Fraction.Order.Field.div_pos_direct gapPositive (by decide)) 2
  let comparison := reference.2
  have referenceInside :
      inner.box.Contains ((CoherentRoot.approximation centerTrack).sample comparison.rightIndex) :=
    Reference.sample_inside curve center ordinary centerInside anchorSamples referenceFloor reference
  let norm := Gaussian.Norm.Basic.normSq point
  let lower := norm / 4
  have normPositive : 0 < norm := Gaussian.Norm.Basic.normSq_pos nonzero
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct normPositive (by decide)
  have pointLower : lower ≤ norm := by
    apply (Fraction.Order.Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
    calc
      norm = norm * 1 := (Fraction.Field.mul_one_direct norm).symm
      _ ≤ norm * 4 := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) normPositive.le
  let separation := sourceNeighborhood.sourceSeparation
  let margin := separation.margin
  let xSlope := Infinity.Variation.baseSlopeAt curve source lower
  let ySlope := Infinity.Variation.valueSlopeAt curve source margin lower point
  let residualScale := Infinity.Variation.valueResidualAt curve margin point
  have xNonnegative := Infinity.Variation.baseSlopeAt_nonnegative curve source lowerPositive
  have yNonnegative := Infinity.Variation.valueSlopeAt_nonnegative curve source separation.margin_pos
    lowerPositive point
  have residualNonnegative := Infinity.Variation.valueResidualAt_nonnegative curve separation.margin_pos point
  let radii := chooseRadius source.box point strictPoint nonzero ordinary.radius ordinary.radius_positive
    xSlope ySlope tolerance xNonnegative yNonnegative tolerancePositive
  let radius := radii.1
  have radiusPositive : 0 < radius := radii.2.1
  let region := Centered.BoxTransport.centeredBox point radius radiusPositive.le
  have refines : region.Refines source.box := radii.2.2.1
  have safety : 8 * radius ^ 2 ≤ norm / 4 := radii.2.2.2.1
  have baseBudget : xSlope * (8 * radius ^ 2) ≤ ordinary.radius ^ 2 := radii.2.2.2.2.1
  have valueBudget : ySlope * (8 * radius ^ 2) ≤ tolerance / 2 := radii.2.2.2.2.2
  let floor := Rational.Geometric.Search.firstQuarterBelow
    residualScale comparison.leftIndex (tolerance / 2)
  have floorOrder := Rational.Geometric.Search.firstQuarterBelow_ge
    residualScale comparison.leftIndex (tolerance / 2)
  have paid := Rational.Geometric.Search.firstQuarterBelow_accurate residualScale residualNonnegative
    comparison.leftIndex (tolerance / 2) (Fraction.Order.Field.div_pos_direct tolerancePositive (by decide))
  refine ⟨⟨radius, radiusPositive, refines⟩, ?_⟩
  intro input inside
  have sourceInside : ∀ index, source.box.Contains (input.sample index) := fun index => refines.contains (inside index)
  have displacement : ∀ index, Gaussian.Norm.Basic.normSq (input.sample index - point) ≤ 8 * radius ^ 2 := by
    intro index
    have bound := region.normSq_sub_le_diagonalSq (inside index) (centeredBox_center point radiusPositive.le)
    rw [Centered.BoxTransport.centeredBox_diagonalSq] at bound
    exact bound
  have inputLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample index) := by
    intro index
    have normBound := Gaussian.Norm.Bounds.half_normSq_sub_le_normSq_sub point (point - input.sample index)
    have small := (displacement index).trans safety
    have reverse : Gaussian.Norm.Basic.normSq (point - input.sample index) ≤ norm / 4 :=
      (Gaussian.Norm.Bounds.normSq_sub_symm point (input.sample index)).trans_le small
    have translated := Order.Arithmetic.sub_le_sub_left_direct reverse (norm / 2)
    have scalar : norm / 2 - norm / 4 = lower := half_sub_quarter norm
    have restore : point - (point - input.sample index) = input.sample index := by ring1
    rw [restore] at normBound
    exact scalar.symm.trans_le (translated.trans normBound)
  let apart := input.possibleApart lower lowerPositive inputLower
  let coordinate := Track.Neighborhood.Coordinates.Progressive.ofInput source input sourceInside
  let baseSamples := Infinity.progressiveBaseSamples curve input apart
  let valueSamples := Infinity.valueSamples curve input apart coordinate.geometric
  have baseInside : ∀ index, ordinary.box.Contains ((baseSamples.tail floor).sample index) := by
    intro index
    have actual := Infinity.Variation.base_bound_at curve source point pointInside input sourceInside apart
      lowerPositive
      pointLower inputLower (max floor index)
    have bounded := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (displacement (max floor index)) xNonnegative
    have centered : Gaussian.Norm.Basic.normSq (baseSamples.sample (max floor index) - center) ≤
        xSlope * Gaussian.Norm.Basic.normSq (input.sample (max floor index) - point) :=
      (congrArg (fun value : Gaussian.Basic.Canonical =>
        Gaussian.Norm.Basic.normSq (baseSamples.sample (max floor index) - value)) center_eq).trans_le actual
    have siteCentered : Gaussian.Norm.Basic.normSq
        (baseSamples.sample (max floor index) - ordinarySite.center) ≤ ordinary.radius ^ 2 :=
      (congrArg (fun value : Gaussian.Basic.Canonical =>
        Gaussian.Norm.Basic.normSq (baseSamples.sample (max floor index) - value)) center_site_eq).symm.trans_le
        (centered.trans (bounded.trans baseBudget))
    exact Box.Square.Centered.centeredBox_contains_of_normSq_sub_le ordinary.radius_positive.le siteCentered
  have valueInside : ∀ index, ordinary.inverse.state.box.Contains ((valueSamples.tail floor).sample index) := by
    intro index
    let later := max floor index
    have laterOrder : floor ≤ later := by
      change floor ≤ max floor index
      exact (Data.Nat.Order.max_eq_natMax floor index).symm ▸ Data.Nat.Order.le_max_left floor index
    have anchorClose := comparison.close (floorOrder.trans laterOrder) (Nat.le_refl comparison.rightIndex)
    have actualRaw := Infinity.Variation.value_bound_at curve source margin rfl point pointInside nonzero
      pointCoordinate input sourceInside coordinate apart lowerPositive pointLower inputLower later
    have actual : Gaussian.Norm.Basic.normSq (valueSamples.sample later - anchorSamples.sample later) ≤
        ySlope * Gaussian.Norm.Basic.normSq (input.sample later - point) +
          residualScale * quarterRadius 1 later :=
      (congrArg (fun stream : GeometricApproximation =>
        Gaussian.Norm.Basic.normSq (valueSamples.sample later - stream.sample later)) anchorSamples_eq).trans_le
        actualRaw
    have parameterPaid := (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (displacement later) yNonnegative).trans valueBudget
    have residualPaid :
        residualScale * quarterRadius 1 later ≤ tolerance / 2 := by
      have tail :=
        (quarterRadius_antitone residualNonnegative laterOrder).trans_lt paid
      have scalar : residualScale * quarterRadius 1 later =
          quarterRadius residualScale later := by
        rw [quarterRadius_eq_mul_pow,
          quarterRadius_eq_mul_pow]
        ring1
      exact scalar.trans_le tail.le
    have variation :
        Gaussian.Norm.Basic.normSq (valueSamples.sample later - anchorSamples.sample later) ≤ tolerance := by
      have budget := Order.Arithmetic.add_le_add_direct parameterPaid residualPaid
      have scalar : tolerance / 2 + tolerance / 2 = tolerance := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have cancel : (2 : Fraction.Rational) * (2 : Fraction.Rational)⁻¹ = 1 := by decide
        calc
          _ = tolerance * (2 * (2 : Fraction.Rational)⁻¹) := by ring1
          _ = _ := by rw [cancel, Fraction.Field.mul_one_direct]
      exact actual.trans (budget.trans_eq scalar)
    have distance := Gaussian.Norm.Bounds.normSq_sub_le_via (valueSamples.sample later) (anchorSamples.sample later)
      ((CoherentRoot.approximation centerTrack).sample comparison.rightIndex)
    have budget := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct variation anchorClose.le)
      (show (0 : Fraction.Rational) ≤ 2 by decide)
    have scalar : 2 * (tolerance + tolerance) = (gap / 2) ^ 2 := by
      unfold tolerance
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, pow_two, pow_two]
      rw [show (2 : Fraction.Rational)⁻¹ = 2 * (4 : Fraction.Rational)⁻¹ by decide]
      ring1
    have contained := Box.Interior.contains_of_normSq_sub_le_halfGap strictInner referenceInside
      (distance.trans (budget.trans_eq scalar))
    rw [ordinary.powerTrack_initial_eq center centerInside centerCoordinate] at contained
    exact contained
  let ordinaryCache := Track.Neighborhood.Coordinates.Progressive.ofInput ordinary
    (baseSamples.tail floor) baseInside
  exact ⟨coordinate, apart, ⟨⟨baseSamples, rfl⟩, ⟨valueSamples, rfl⟩,
    ⟨floor, baseInside, ordinaryCache, valueInside⟩⟩⟩

/-- Construct the original paid region from actual unit, anchor and ordinary cache values.

One original reference comparison pays the same radius and common residual
floor. Incoming streams keep this fixed ordinary owner and obtain their
own actual unit output, affine streams and original ordinary Progressive.
-/
private def prepareRegion
    (sourceNeighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
      curve.rootDegree site track)
    (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
    (anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero)
    (extend : Reference.Extension curve (point ^ curve.infinityBasePower)⁻¹
      anchor.2.ordinary.val anchor.2.ordinary.val.center_inside
      anchor.2.base.val anchor.2.source.val anchor.2.overlap)
    (strictPoint : coordinates.box.StrictContains point) : AtCoordinates curve coordinates anchor := by
  let base := anchor.2.base.val
  let anchorSamples := anchor.2.source.val
  have fibreNonzero : curve.polynomial.eval (point ^ curve.infinityBasePower)⁻¹ ≠ 0 :=
    Infinity.affine_parameter_nonzero_of_unit curve point nonzero (coordinates.parameter_nonzero pointInside)
  let label := anchor.2.label
  let center := (point ^ curve.infinityBasePower)⁻¹
  let ordinarySite := ObservationNeighborhood.ofPoint curve.polynomial 0 center fibreNonzero
  let ordinaryParent := curve.sheetNeighborhoods center fibreNonzero label
  let ordinary := anchor.2.ordinary.val
  let samples := anchor.2.overlap
  have baseExact : ∀ index, base.sample index = (point ^ curve.infinityBasePower)⁻¹ := by
    intro index
    have same := congrArg (fun stream : GeometricApproximation => stream.sample index) anchor.2.base.property
    exact same.trans (by rw [Infinity.progressiveBaseSamples_sample, GeometricApproximation.exact_sample])
  let referenceFloor := samples.1
  let reference : Reference curve (ordinarySite := ordinarySite)
      (ordinaryAmbient := ordinaryParent.1) (ordinaryTrack := ordinaryParent.2.1)
      (ordinaryNeighborhood := ordinaryParent.2.2) center ordinary ordinary.center_inside
      anchorSamples referenceFloor :=
    makeReference curve (ordinarySite := ordinarySite) (ordinaryAmbient := ordinaryParent.1)
      (ordinaryTrack := ordinaryParent.2.1) (ordinaryNeighborhood := ordinaryParent.2.2)
      center ordinary ordinary.center_inside base anchorSamples samples baseExact extend
  let built := finishRegion curve (ordinarySite := ordinarySite) (ordinaryAmbient := ordinaryParent.1)
    (ordinaryTrack := ordinaryParent.2.1) (ordinaryNeighborhood := ordinaryParent.2.2)
    sourceNeighborhood coordinates point pointInside nonzero anchor.1 center rfl rfl
    base anchorSamples anchor.2.source.property ordinary ordinary.center_inside samples reference strictPoint
  exact ⟨built.1, built.2⟩

/-- Compute a positive ordinary overlap region from the same actual saved unit-point preparation.

The actual neighborhood supplies its original derivative margin once at
this production boundary. The saved point contributes its exact streams,
ordinary bank and label; every incoming stream derives containment in
that same bank through the original paid reference and variation laws.
-/
def ofCoordinates
    (sourceNeighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
      curve.rootDegree site track)
    (coordinates : Track.Neighborhood.Coordinates sourceNeighborhood)
    {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
    (anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero)
    (strictPoint : coordinates.box.StrictContains point) : AtCoordinates curve coordinates anchor := by
  let input := GeometricApproximation.exact point
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  have originalValue := (Infinity.valueSamples_equivalent curve input apart anchor.1.geometric).transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) anchor.2.source.property).symm
  have first := originalValue.symm
  have second := AtPoint.PreparedCoordinates.value_equivalent curve anchor
  exact prepareRegion curve sourceNeighborhood coordinates anchor
    (fun _ centerSame => first.trans (second.trans centerSame)) strictPoint

namespace PreparedCoordinates

variable {coordinates : Track.Neighborhood.Coordinates sourceNeighborhood}
  {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero}
  {input : GeometricApproximation} {inside : ∀ index, coordinates.box.Contains (input.sample index)}

/-- Read the actual incoming unit output family. -/
@[expose] def output (prepared : PreparedCoordinates curve coordinates anchor input inside) := prepared.1

/-- Read the internally computed positive parameter apartness. -/
@[expose] def apart (prepared : PreparedCoordinates curve coordinates anchor input inside) := prepared.2.1

/-- Read the same actual affine base stream retained by the incoming preparation. -/
@[expose] def baseSamples (prepared : PreparedCoordinates curve coordinates anchor input inside) :=
  prepared.2.2.1.val

/-- Read the same actual affine value stream retained by the incoming preparation. -/
@[expose] def valueSamples (prepared : PreparedCoordinates curve coordinates anchor input inside) :=
  prepared.2.2.2.1.val

/-- Read the original ordinary tail and cache on the fixed anchor bank and label. -/
@[expose] def overlap (prepared : PreparedCoordinates curve coordinates anchor input inside) :=
  prepared.2.2.2.2

/-- The retained base stream is the incoming parameter's original reciprocal-power sample program. -/
theorem baseSamples_eq (prepared : PreparedCoordinates curve coordinates anchor input inside) :
    prepared.baseSamples = Infinity.progressiveBaseSamples curve input prepared.apart :=
  prepared.2.2.1.property

/-- The retained value stream is the same incoming unit output scaled by its own parameter program. -/
theorem valueSamples_eq (prepared : PreparedCoordinates curve coordinates anchor input inside) :
    prepared.valueSamples = Infinity.valueSamples curve input prepared.apart prepared.output.geometric :=
  prepared.2.2.2.1.property

/-- Compare the same actual affine y through a supplied retained ordinary tail-comparison operation.

The original stream-name transports and unit residual equation are shared
with the default comparison. The continuation returns both actual
comparisons before the final transitive request is formed.
-/
def value_equivalent_with (prepared : PreparedCoordinates curve coordinates anchor input inside)
    (finish : (tailEquation : NamedEquivalent
      (Name.Coherent.Power.positivePower
        (CoherentNamed.ofApproximation (prepared.valueSamples.tail prepared.overlap.1).toApproximation)
        (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial
        (CoherentNamed.ofApproximation (prepared.baseSamples.tail prepared.overlap.1).toApproximation)).name) →
      (actualValue : NamedEquivalent
        (Infinity.valueOfParameter curve (input.prepared prepared.apart) (input.preparedApart prepared.apart)
          prepared.output.value).name
        (CoherentNamed.ofApproximation (prepared.valueSamples.tail prepared.overlap.1).toApproximation).name) →
      NamedEquivalent
        (Infinity.valueOfParameter curve (input.prepared prepared.apart) (input.preparedApart prepared.apart)
          prepared.output.value).name
        (CoherentNamed.ofApproximation (prepared.valueSamples.tail prepared.overlap.1).toApproximation).name ×
      NamedEquivalent
        (CoherentNamed.ofApproximation (prepared.valueSamples.tail prepared.overlap.1).toApproximation).name
        prepared.overlap.2.2.val.value.name) :
    NamedEquivalent
      (Infinity.valueOfParameter curve (input.prepared prepared.apart) (input.preparedApart prepared.apart)
        prepared.output.value).name prepared.overlap.2.2.val.value.name := by
  have baseSame := (Infinity.progressiveBase_equivalent curve input prepared.apart).transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) prepared.baseSamples_eq).symm
  have valueSame :=
    (Infinity.valueSamples_equivalent curve input prepared.apart prepared.output.geometric).transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) prepared.valueSamples_eq).symm
  exact Overlap.Samples.equivalent_of_values_with prepared.baseSamples prepared.valueSamples prepared.overlap
    (Infinity.progressiveBase curve input prepared.apart)
    (Infinity.valueOfParameter curve (input.prepared prepared.apart) (input.preparedApart prepared.apart)
      prepared.output.value)
    baseSame valueSame (Infinity.equation_of_unit_samples curve input prepared.apart prepared.output.geometric
      (fun index => prepared.output.sample_power_residual index))
    finish

/-- The incoming actual affine y agrees with the same saved original ordinary inverse output.

The retained streams' scalar name identities feed the original affine
equation and Samples comparison. The original unit output supplies its
own finite residual witnesses; no new root selection or y containment
certificate is accepted.
-/
def value_equivalent (prepared : PreparedCoordinates curve coordinates anchor input inside) :
    NamedEquivalent
      (Infinity.valueOfParameter curve (input.prepared prepared.apart) (input.preparedApart prepared.apart)
        prepared.output.value).name prepared.overlap.2.2.val.value.name :=
  value_equivalent_with curve prepared (fun tailEquation actualValue =>
    ⟨actualValue, Overlap.Samples.equivalent prepared.baseSamples prepared.valueSamples
      prepared.overlap tailEquation⟩)

end PreparedCoordinates

namespace AtCoordinates

variable {coordinates : Track.Neighborhood.Coordinates sourceNeighborhood}
  {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero}

/-- Read the actual positive parameter half-width of the saved overlap region. -/
@[expose] def radius (region : AtCoordinates curve coordinates anchor) : Fraction.Rational := region.1.radius

/-- The saved actual-bank region has positive parameter half-width. -/
theorem radius_positive (region : AtCoordinates curve coordinates anchor) : 0 < region.radius :=
  region.1.radius_positive

/-- The actual parameter square of the saved component overlap region. -/
@[expose] def box (region : AtCoordinates curve coordinates anchor) : Box :=
  Centered.BoxTransport.centeredBox point region.radius region.radius_positive.le

/-- Every actual region parameter remains in the same saved unit bank's source box. -/
theorem refines_source (region : AtCoordinates curve coordinates anchor) : region.box.Refines coordinates.box :=
  region.1.refines_source

/-- The original nonzero parameter belongs to the actual overlap region. -/
theorem center_inside (region : AtCoordinates curve coordinates anchor) : region.box.Contains point :=
  centeredBox_center point region.radius_positive.le

/-- The saved anchor lies strictly inside its same actual positive overlap square. -/
theorem center_strict (region : AtCoordinates curve coordinates anchor) : region.box.StrictContains point :=
  Box.Square.Centered.centeredBox_strict_center point region.radius_positive

/-- Prepare the actual unit and ordinary caches on an incoming stream contained in the saved region. -/
@[expose] def prepare (region : AtCoordinates curve coordinates anchor) (input : GeometricApproximation)
    (inside : ∀ index, region.box.Contains (input.sample index)) :
    PreparedCoordinates curve coordinates anchor input (fun index => region.refines_source.contains (inside index)) :=
  region.2 input inside

end AtCoordinates

end Coordinates

set_option cleanup.letToHave false in
/-- Compute a positive shared parameter region from an original point overlap strictly inside its infinity source.

One retained ordinary center coordinate supplies a protected reference in
the original inverse box. The original anchor samples pay a quarter-gap
comparison, and cached variation coefficients choose the radius and common
residual floor. The captured original coordinate banks construct every
incoming stream's caches directly, without a supplied sheet, apartness,
containment in the ordinary source or numerical reading comparison.
-/
def ofPoint (anchor : AtPoint curve sheet point pointInside nonzero)
    (strictPoint : (curve.infinityInverseCoordinates sheet).box.StrictContains point) : Neighborhood anchor := by
  let source := curve.infinityInverseCoordinates sheet
  let center := (point ^ curve.infinityBasePower)⁻¹
  have fibreNonzero : curve.polynomial.eval center ≠ 0 :=
    Infinity.affine_parameter_nonzero curve sheet point pointInside nonzero
  let ordinary := curve.sheetInverseCoordinates center fibreNonzero anchor.ordinarySheet
  let base := Infinity.progressiveBaseSamples curve (GeometricApproximation.exact point)
    (GeometricApproximation.exactPossibleApart point nonzero)
  let value := Infinity.progressiveValueSamples curve sheet (GeometricApproximation.exact point)
    (fun _ => pointInside) anchor.coordinate (GeometricApproximation.exactPossibleApart point nonzero)
  have first := (Infinity.progressiveValue_equivalent curve sheet (GeometricApproximation.exact point)
    (fun _ => pointInside) anchor.coordinate (GeometricApproximation.exactPossibleApart point nonzero)).symm
  have second := anchor.overlap.equivalent
  let actual : AtPoint.PreparedCoordinates curve source point pointInside nonzero :=
    ⟨anchor.coordinate, ⟨⟨⟨value, rfl⟩, ⟨base, rfl⟩⟩, anchor.ordinarySheet, ⟨⟨ordinary, rfl⟩, anchor.overlap⟩⟩⟩
  let region := prepareRegion curve (curve.infinityNeighborhoods sheet).2.2 source actual
    (fun _ centerSame => first.trans (second.trans centerSame)) strictPoint
  refine ⟨⟨ordinary, rfl⟩, region.1, ?_⟩
  intro input inside
  let prepared := region.2 input inside
  exact ⟨prepared.output, prepared.apart,
    Overlap.Samples.reindex rfl prepared.baseSamples_eq prepared.valueSamples_eq prepared.overlap⟩

end Neighborhood

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap
