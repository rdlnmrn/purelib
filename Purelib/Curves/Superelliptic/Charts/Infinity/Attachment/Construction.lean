module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Attachment
public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary
public import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Constructed original owner correspondences at infinity

The curve's original circuit supplies its identity, phase and complete
unit-owner bank. Its positive phase-coordinate square supplies an exact
nonzero anchor. The same retained infinity coordinate bank constructs
all actual phase readings and their original affine owners at that anchor.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Attachment

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.RootIsolation
open Purelib.RootIsolation.Power
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rational
open Purelib.Data.Fin
open Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

/-- Two original root-owner banks joined by the retained phase-coordinate family at one nonzero infinity anchor.

The curve and infinity sheet remain indices. The fields retain
the actual prepared positive loop, same phase-power samples and unit owners, exact anchor,
all phase-coordinate caches and their actual original affine-fibre owners.
-/
@[expose] def OwnerCorrespondence {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets) : Type 2 :=
  (loop : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) ×
  PhaseOwners.Preparation loop.phase.phase.selected ×
  ((pointData : {point : Gaussian.Basic.Canonical //
      (Deck.Orbit.box loop.phase.phase.selected sheet).Contains point ∧ point ≠ 0}) ×
    (coordinates : Coordinates.AtPoint loop.phase.phase.selected sheet pointData.val pointData.property.1) ×
    coordinates.FibreOwners pointData.property.2 ×
    {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet} ×
    {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet} ×
    {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower} ×
    {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})

namespace OwnerCorrespondence

variable {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}

/-- The original automatically prepared loop with its saved roots, products, phase and actions. -/
@[expose] def loop (correspondence : OwnerCorrespondence curve sheet) :
    Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo := correspondence.1

/-- The same saved power samplers and selections used by the original unit-owner bank. -/
@[expose] def unitPreparation (correspondence : OwnerCorrespondence curve sheet) :
    PhaseOwners.Preparation correspondence.loop.phase.phase.selected := correspondence.2.1

/-- The exact nonzero parameter anchoring the same original infinity chart and affine fibre. -/
@[expose] def point (correspondence : OwnerCorrespondence curve sheet) : Gaussian.Basic.Canonical :=
  correspondence.2.2.1.val

/-- The retained anchor lies in the original common phase-coordinate square. -/
theorem inside (correspondence : OwnerCorrespondence curve sheet) :
    (Deck.Orbit.box correspondence.loop.phase.phase.selected sheet).Contains correspondence.point :=
  correspondence.2.2.1.property.1

/-- The retained anchor has nonzero local infinity parameter. -/
theorem nonzero (correspondence : OwnerCorrespondence curve sheet) : correspondence.point ≠ 0 :=
  correspondence.2.2.1.property.2

/-- The same materialized original cache family for every retained parameter phase. -/
@[expose] def coordinates (correspondence : OwnerCorrespondence curve sheet) :
    Coordinates.AtPoint correspondence.loop.phase.phase.selected sheet correspondence.point correspondence.inside :=
  correspondence.2.2.2.1

/-- The original complete affine-owner selections belonging to those same actual phase readings. -/
@[expose] def affineOwners (correspondence : OwnerCorrespondence curve sheet) :
    correspondence.coordinates.FibreOwners correspondence.nonzero := correspondence.2.2.2.2.1

/-- The same original infinity realization used by this correspondence. -/
@[expose] def source (correspondence : OwnerCorrespondence curve sheet) :
    {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet} :=
  correspondence.2.2.2.2.2.1

/-- The same original inverse bank used by this correspondence. -/
@[expose] def inverseBank (correspondence : OwnerCorrespondence curve sheet) :
    {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet} := correspondence.2.2.2.2.2.2.1

/-- The same original balanced polynomial used by the coordinate bank. -/
@[expose] def polynomial (correspondence : OwnerCorrespondence curve sheet) :
    {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower} := correspondence.2.2.2.2.2.2.2.1

/-- The same original observation used by the coordinate bank. -/
@[expose] def observation (correspondence : OwnerCorrespondence curve sheet) :
    {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation} := correspondence.2.2.2.2.2.2.2.2

/-- The same retained positive circuit and its original identity and successor phase. -/
@[expose] def phase (correspondence : OwnerCorrespondence curve sheet) :
    Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo := correspondence.loop.phase.phase

/-- The original complete unit-owner bank retained before affine readings are constructed. -/
@[expose] def unitOwners (correspondence : OwnerCorrespondence curve sheet) :
    PhaseOwners correspondence.phase.selected :=
  correspondence.unitPreparation.2

/-- The retained matching between the original unit labels and original affine-fibre owner labels. -/
def matching (correspondence : OwnerCorrespondence curve sheet) : Bijection sheets sheets :=
  ownerMatching_of_loop correspondence.loop correspondence.unitOwners correspondence.coordinates
    correspondence.nonzero correspondence.affineOwners

/-- The matching retains the actual original root programs with their same unrotated affine y factor. -/
def reading (correspondence : OwnerCorrespondence curve sheet) (index : Fin sheets) :
    NamedEquivalent
      (curve.toCurve.sheetValues (correspondence.point ^ curve.toCurve.infinityBasePower)⁻¹
        (correspondence.coordinates.fibreNonzero correspondence.nonzero)
        (correspondence.matching.forward ((unitLabels correspondence.phase).forward index))).value.name
      (CoherentNamed.mul (correspondence.coordinates.referenceValue
        (GeometricApproximation.exactPossibleApart correspondence.point correspondence.nonzero))
        (correspondence.unitOwners.reading ((unitLabels correspondence.phase).forward index))).name :=
  ownerMatching_reading_of_loop correspondence.loop correspondence.unitOwners correspondence.coordinates
    correspondence.nonzero correspondence.affineOwners index

/-- One original infinity-link turn transports the same matched affine owner to its actual next parameter phase. -/
theorem link (correspondence : OwnerCorrespondence curve sheet) (index : Fin sheets) :
    correspondence.matching.forward
      (curve.infinityLink.forward ((unitLabels correspondence.phase).forward index)) =
    (correspondence.coordinates.phasePermutation_of_loop correspondence.loop correspondence.unitOwners
      correspondence.nonzero correspondence.affineOwners).forward
      (correspondence.matching.forward ((unitLabels correspondence.phase).forward index)) :=
  ownerMatching_of_loop_link correspondence.loop correspondence.unitOwners correspondence.coordinates
    correspondence.nonzero correspondence.affineOwners index

/-- The retained correspondence with a positive real-axis anchor strictly inside its original common phase square. -/
@[expose] def Anchored (curve : CoprimeCurve sheets) (sheet : Fin sheets) : Type 2 :=
  { correspondence : OwnerCorrespondence curve sheet // correspondence.point.im = 0 ∧
    0 < correspondence.point.re ∧
      correspondence.point.re < Deck.Orbit.radius correspondence.phase.selected sheet }

/-- Construct the original correspondence at a supplied positive point of its retained orbit square.

The original circuit's phase, prepared unit owners, infinity source and bank,
polynomial, observation and phase factor are supplied as values. The exact
positive position is strictly below the same retained common orbit radius.
-/
def ofLoopAt (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood //
      value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    Anchored curve sheet := by
  let phase := actual.phase.phase
  have orbitPositive : 0 < orbit.val := Eq.mpr
    (congrArg (fun value : Fraction.Rational => 0 < value) orbit.property)
    (Deck.Orbit.radius_positive phase.selected sheet)
  let point : Gaussian.Basic.Canonical := ⟨position, 0⟩
  have pointNonzero : point ≠ 0 := by
    intro zero
    have coordinate := congrArg Gaussian.Basic.Canonical.re zero
    exact positive.ne' coordinate
  have scalarInside :
      (Box.Square.Centered.BoxTransport.centeredBox 0 orbit.val orbitPositive.le).Contains point := by
    apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le orbitPositive.le
    have quadrance : Gaussian.Norm.Basic.normSq (point - 0) = position ^ 2 := by
      rw [Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_eq_canonical]
      change position * position + 0 * 0 = position ^ 2
      ring1
    rw [quadrance]
    exact Fraction.Order.Arithmetic.pow_le_pow_direct positive.le small.le 2
  have pointInside : (Deck.Orbit.box phase.selected sheet).Contains point := by
    have transport (original : Fraction.Rational) (same : orbit.val = original) (valid : 0 < original) :
        (Box.Square.Centered.BoxTransport.centeredBox 0 original valid.le).Contains point := by
      cases same
      exact scalarInside
    exact transport _ orbit.property (Deck.Orbit.radius_positive phase.selected sheet)
  let input := GeometricApproximation.exact point
  let coordinates : Coordinates.AtPoint phase.selected sheet point pointInside :=
    Coordinates.ofSamples phase.selected sheet input (fun _ => pointInside) source bank polynomial site factor
      (fun index => (unitPreparation.1 index).1)
  let affineOwners := coordinates.fibreOwners pointNonzero
  exact ⟨⟨actual, unitPreparation, ⟨⟨point, pointInside, pointNonzero⟩, coordinates, affineOwners,
    source, bank, polynomial, site⟩⟩, rfl, positive, small.trans_eq orbit.property⟩

/-- The selected correspondence retains the supplied original loop. -/
theorem ofLoopAt_loop (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.loop = actual := (rfl)

/-- The selected correspondence retains the supplied infinity source. -/
theorem ofLoopAt_source (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.source = source := (rfl)

/-- The selected correspondence retains the supplied inverse-coordinate bank. -/
theorem ofLoopAt_inverseBank (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.inverseBank = bank := (rfl)

/-- The selected correspondence retains the supplied infinity polynomial. -/
theorem ofLoopAt_polynomial (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.polynomial = polynomial := (rfl)

/-- The selected correspondence retains the supplied observation. -/
theorem ofLoopAt_observation (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.observation = site := (rfl)

/-- The selected correspondence retains the supplied unit-owner preparation. -/
theorem ofLoopAt_unitPreparation (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    HEq (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.unitPreparation unitPreparation := (HEq.rfl)

/-- The selected correspondence's real anchor is the supplied original position. -/
theorem ofLoopAt_point_re (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected)
    (source : {value : curve.toCurve.InfinityNeighborhood // value = curve.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      value = curve.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      value = curve.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Fraction.Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (position : Fraction.Rational) (positive : 0 < position) (small : position < orbit.val) :
    (ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor orbit position
      positive small).val.point.re = position := (rfl)

/-- Construct the original unit/affine correspondence from a supplied retained loop.

The actual loop supplies its unit phase and factor. Its saved phase-power
samplers and unit owners determine the nonzero anchor, phase-coordinate
bank and actual affine-fibre owners; no loop is prepared again.
-/
def ofLoop (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) : Anchored curve sheet := by
  let phase := actual.phase.phase
  let unitPreparation := PhaseOwners.prepareOfLoop actual
  let factor := actual.programs.values.factor
  let retained := curve.toCurve.infinityNeighborhoodCoordinateEntry sheet
  let source := retained.1
  let bank := retained.2.1
  let polynomial := retained.2.2.1
  let site := retained.2.2.2
  let savedRadius := Deck.Orbit.radiusOfFactor phase.selected sheet bank factor
  let radius := savedRadius.val
  have radiusPositive : 0 < radius := Eq.mpr
    (congrArg (fun value : Fraction.Rational => 0 < value) savedRadius.property)
    (Deck.Orbit.radius_positive phase.selected sheet)
  let half := radius / 2
  have halfPositive : 0 < half := Fraction.Order.Field.div_pos_direct radiusPositive (by decide)
  have halfSmall : half < radius := by
    apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    calc
      radius = radius * 1 := (Fraction.Field.mul_one_direct radius).symm
      _ < radius * 2 := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct radiusPositive (by decide)
  exact ofLoopAt curve sheet actual unitPreparation source bank polynomial site factor savedRadius
    half halfPositive halfSmall

/-- The supplied loop is the original retained loop of the constructed correspondence. -/
theorem ofLoop_loop (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) :
    (ofLoop curve sheet actual).val.loop = actual := (rfl)

/-- Construct the original unit/affine correspondence from the curve and its infinity sheet. -/
def ofCurve (curve : CoprimeCurve sheets) (sheet : Fin sheets) : Anchored curve sheet :=
  ofLoop curve sheet (Loop.prepare curve.rootDegree curve.sheetsAtLeastTwo)

/-- Construct the original anchored owner correspondence from the supplied component bank.

The exact loop value is read from the supplied bank. The returned proof
records that same loop in the actual geometric correspondence, while the
component bank itself remains the caller's original value.
-/
def ofComponents (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (components : Components curve.toCurve) :
    {anchored : Anchored curve sheet // anchored.val.loop = components.loop} :=
  let anchored := ofLoop curve sheet components.loop
  ⟨anchored, ofLoop_loop curve sheet components.loop⟩

/-- The retained component action advances the same geometric affine owner as its original phase action.

The correspondence and component bank must retain the same loop. The
component's stored reverse-degree action and the actual affine-fibre phase
permutation are compared at every original bounded circuit-owner label.
-/
private theorem component_link_of_same (correspondence : OwnerCorrespondence curve sheet)
    (components : Components curve.toCurve) (_sameLoop : correspondence.loop = components.loop)
    (index : Fin sheets) :
    correspondence.matching.forward
      (components.action.forward ((unitLabels correspondence.phase).forward index)) =
    (correspondence.coordinates.phasePermutation_of_loop correspondence.loop correspondence.unitOwners
      correspondence.nonzero correspondence.affineOwners).forward
      (correspondence.matching.forward ((unitLabels correspondence.phase).forward index)) := by
  let owner := (unitLabels correspondence.phase).forward index
  have sameAction : components.action.forward owner = curve.infinityLink.forward owner :=
    (components.action_forward owner).trans (curve.infinityLink_forward owner).symm
  exact (congrArg correspondence.matching.forward sameAction).trans (correspondence.link index)

/-- The internally constructed owner correspondence intertwines the same retained component and affine actions.

The anchored value carries its internally derived identity with the
supplied component bank. Its stored affine owners and matching are the
ones consumed by the original geometric phase action.
-/
theorem ofComponents_link (components : Components curve.toCurve)
    (anchored : {value : Anchored curve sheet // value.val.loop = components.loop})
    (index : Fin sheets) :
    anchored.val.val.matching.forward
      (components.action.forward ((unitLabels anchored.val.val.phase).forward index)) =
    (anchored.val.val.coordinates.phasePermutation_of_loop anchored.val.val.loop anchored.val.val.unitOwners
      anchored.val.val.nonzero anchored.val.val.affineOwners).forward
      (anchored.val.val.matching.forward ((unitLabels anchored.val.val.phase).forward index)) :=
  component_link_of_same anchored.val.val components anchored.property index

/-- Construct a finite infinity boundary through the same retained positive real-axis owner anchor.

The common-region containment pays the original infinity inverse bank's
radius. That bank and all original owner data remain unchanged. The result
retains actual boundary membership, the anchor-defined half-width and strict
containment of the whole boundary square in that same original source.
-/
def Anchored.boundary (anchored : Anchored curve sheet) :
    { boundary : Infinity.Boundary curve.toCurve sheet //
      Box.Boundary.OnBoxBoundary boundary.box anchored.val.point ∧
        boundary.radius = anchored.val.point.re ∧ boundary.box.StrictInterior boundary.bank.box } := by
  let correspondence := anchored.val
  let savedBank := correspondence.inverseBank
  let bank := savedBank.val
  let radius := correspondence.point.re
  have radiusPositive : 0 < radius := anchored.property.2.1
  have radiusSmall : radius < bank.radius :=
    Eq.mpr (congrArg (fun actual : Track.Neighborhood.Coordinates
      (curve.toCurve.infinityNeighborhoods sheet).2.2 => radius < actual.radius) savedBank.property)
      (anchored.property.2.2.trans_le
        ((Fraction.Order.Basic.min_le_left _ _).trans (Deck.radius_le_original correspondence.phase.selected sheet)))
  have radiusBound : radius ≤ bank.radius := radiusSmall.le
  let boundary := Infinity.Boundary.ofBank bank savedBank.property radius radiusPositive radiusBound
  have negative : -radius ≤ 0 := by
    have reversed := Fraction.Order.Arithmetic.neg_le_neg_direct radiusPositive.le
    change -radius ≤ 0 at reversed
    exact reversed
  have inside : boundary.box.Contains correspondence.point := by
    change -radius ≤ radius ∧ radius ≤ radius ∧
      -radius ≤ correspondence.point.im ∧ correspondence.point.im ≤ radius
    rw [anchored.property.1]
    exact ⟨negative.trans radiusPositive.le, Fraction.Order.Basic.le_refl _, negative, radiusPositive.le⟩
  exact ⟨boundary, ⟨inside, Or.inr (Or.inl rfl)⟩, rfl, boundary.strict_bank radiusSmall⟩

end OwnerCorrespondence

end Purelib.Curves.Superelliptic.Charts.Infinity.Attachment
