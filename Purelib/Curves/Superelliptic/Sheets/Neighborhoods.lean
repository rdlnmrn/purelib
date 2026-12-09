module

public import Purelib.Curves.Superelliptic.Sheets.Construction
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
public import Purelib.Data.Vector.Dependent

open Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib.RootIsolation.Power

/-!
# Unramified neighborhoods of the original power-curve sheets

Each original fibre track carries a positive coordinate neighborhood where
finite Rouché continuation retains its same root occurrence. The complete
family reuses one polynomial observation and one initial elimination cache;
continued sheet readings use the original curve and original sheet labels.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

namespace Sheets

/-- An original fibre track and its certified positive coordinate neighborhood.

The dependent pair retains that track's actual ambient box. Its local
neighborhood is indexed by the same track and the original curve observation,
so neither root ownership nor the defining coordinate equation is replaced.
-/
abbrev Neighborhood {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) :=
  Track.Neighborhood.Realization curve.polynomial curve.rootDegree
    (ObservationNeighborhood.ofPoint curve.polynomial 0 point nonzero)

namespace Neighborhood

variable {sheets : Nat} {curve : Curve sheets} {point : Gaussian.Basic.Canonical}
  {nonzero : curve.polynomial.eval point ≠ 0}

/-- Read the original source sheet value from the retained fibre track and displayed label. -/
@[expose] def sourceValue (neighborhood : Neighborhood curve point nonzero) (sheet : Fin sheets) :
    SheetValue curve point := SheetValue.ofTrack curve point nonzero sheet neighborhood.2.1

/-- Read the actual positive coordinate box of the retained sheet neighborhood. -/
@[expose] def box (neighborhood : Neighborhood curve point nonzero) : Geometry.Rational.Box :=
  neighborhood.2.2.box

/-- The original curve observation point lies inside its sheet neighborhood. -/
theorem center_inside (neighborhood : Neighborhood curve point nonzero) : neighborhood.box.Contains point :=
  neighborhood.2.2.center_inside

/-- Continue the same labelled curve sheet to an actual coordinate in its retained neighborhood.

The target winding track is retained once before the sheet constructor uses
it. Its parameter nonzeroness, division certificate and power equation come
from the same local neighborhood and actual target coordinate.
-/
@[expose] def value (neighborhood : Neighborhood curve point nonzero) (sheet : Fin sheets)
    (target : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains target) : SheetValue curve target :=
  let region := neighborhood.2.2
  let targetTrack := region.targetTrack target inside
  SheetValue.ofTrack curve target (region.parameter_nonzero inside) sheet targetTrack

/-- Every continued neighborhood reading retains the displayed original sheet label. -/
theorem value_sheet (neighborhood : Neighborhood curve point nonzero) (sheet : Fin sheets)
    (target : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains target) :
    (neighborhood.value sheet target inside).sheet = sheet := rfl

/-- At the original observation point, continuation agrees with the same retained source sheet name. -/
@[expose] def center_equivalent (neighborhood : Neighborhood curve point nonzero) (sheet : Fin sheets) :
    NamedEquivalent (neighborhood.sourceValue sheet).value.name
      (neighborhood.value sheet point neighborhood.center_inside).value.name :=
  neighborhood.2.2.center_equivalent

end Neighborhood

end Sheets

/-- Construct a positive continuation neighborhood for every original curve-fibre owner.

The complete frame, transported original owner family, polynomial observation
and initial elimination are retained outside the entry-producing function.
Each entry keeps its actual original owner box and winding track.
-/
@[expose] def Curve.sheetNeighborhoods {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) : Fin sheets → Sheets.Neighborhood curve point nonzero :=
  let site := ObservationNeighborhood.ofPoint curve.polynomial 0 point nonzero
  let frame := curve.fibreFrame point nonzero
  Track.Neighborhood.realizeFrame site curve.rootDegree frame
    (curve.fibreFrame_polynomial point nonzero) (curve.fibreFrame_degree point nonzero)

/-- Retain paid inverse-coordinate preparations for every original curve-fibre owner.

The original complete neighborhood family is captured once. A materialized
dependent bank retains each owner's small inverse source and positive
parameter box, so repeated coordinate production consumes those same data.
-/
@[expose] def Curve.sheetInverseCoordinates {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) :
    (sheet : Fin sheets) → Track.Neighborhood.Coordinates
      (curve.sheetNeighborhoods point nonzero sheet).2.2 :=
  let neighborhoods := curve.sheetNeighborhoods point nonzero
  let entries := Data.Vector.DependentVector.ofFn fun (sheet : Fin sheets) =>
    Track.Neighborhood.Coordinates.ofNeighborhood (neighborhoods sheet).2.2
  fun sheet => entries.get sheet

/-- The original curve observation lies inside every retained inverse-coordinate parameter box. -/
theorem Curve.sheetInverseCoordinates_center_inside {sheets : Nat} (curve : Curve sheets)
    (point : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) :
    (curve.sheetInverseCoordinates point nonzero sheet).box.Contains point :=
  (curve.sheetInverseCoordinates point nonzero sheet).center_inside

/-- Every paid inverse source refines the exact original curve-fibre track's initial occurrence. -/
theorem Curve.sheetInverseCoordinates_retains_source {sheets : Nat} (curve : Curve sheets)
    (point : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) :
    (curve.sheetInverseCoordinates point nonzero sheet).inverse.state.box.Refines
      (curve.sheetNeighborhoods point nonzero sheet).2.1.initial.box :=
  (curve.sheetInverseCoordinates point nonzero sheet).inverse.refinesInitial

/-- Construct original sheet coordinates over a finite-request parameter stream on its original paid region. -/
@[expose] def Curve.sheetProgressiveCoordinates {sheets : Nat}
    (curve : Curve sheets) (center : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval center ≠ 0) (sheet : Fin sheets) (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.sheetInverseCoordinates center nonzero sheet).box.Contains (input.sample index)) :
    (curve.sheetInverseCoordinates center nonzero sheet).Progressive input inside :=
  Coordinates.Progressive.ofInput
    (curve.sheetInverseCoordinates center nonzero sheet) input inside

/-- Actual progressive sheet coordinates satisfy the original curve equation at the same retained parameter name. -/
@[expose] def Curve.sheetProgressiveCoordinates_equation {sheets : Nat} (curve : Curve sheets)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.sheetInverseCoordinates center nonzero sheet).box.Contains (input.sample index))
    (samples : (curve.sheetInverseCoordinates center nonzero sheet).Progressive input inside) :
    NamedEquivalent
      (Name.Coherent.Power.positivePower
        (Coordinates.Progressive.value samples) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial
        (CoherentNamed.ofApproximation input.toApproximation)).name :=
  Coordinates.Progressive.power_equation samples

/-- Original fibre labels remain operationally distinct over a common retained progressive parameter stream. -/
theorem Curve.sheetProgressiveCoordinates_distinct {sheets : Nat} (curve : Curve sheets)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0)
    (first second : Fin sheets) (different : first ≠ second) (input : Geometric.GeometricApproximation)
    (firstInside : ∀ index, (curve.sheetInverseCoordinates center nonzero first).box.Contains (input.sample index))
    (secondInside : ∀ index, (curve.sheetInverseCoordinates center nonzero second).box.Contains (input.sample index))
    (firstSamples : (curve.sheetInverseCoordinates center nonzero first).Progressive input firstInside)
    (secondSamples : (curve.sheetInverseCoordinates center nonzero second).Progressive input secondInside) :
    NamedEquivalent (Coordinates.Progressive.value firstSamples).name
      (Coordinates.Progressive.value secondSamples).name → False :=
  Coordinates.Progressive.values_not_equivalent_of_source_separated
    firstSamples secondSamples
    ((Owner.Family.Transport.castOwnerFamilyFull (curve.fibreFrame_polynomial center nonzero)
      (curve.fibreFrame_degree center nonzero) (curve.fibreFrame center nonzero).chamber.owners).pairwiseSeparated
      first second different)

/-- Equivalent progressive readings retain the same original fibre label across independent parameter streams.

Both readings belong to the original fibre family at the same observation.
Their input streams and inverse caches may differ. Distinct original owners
have separated source boxes, so their actual progressive programs cannot
be operationally equivalent.
-/
theorem Curve.sheetProgressiveCoordinates_index_eq {sheets : Nat} (curve : Curve sheets)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0)
    (first second : Fin sheets) (firstInput secondInput : Geometric.GeometricApproximation)
    (firstInside : ∀ index,
      (curve.sheetInverseCoordinates center nonzero first).box.Contains (firstInput.sample index))
    (secondInside : ∀ index,
      (curve.sheetInverseCoordinates center nonzero second).box.Contains (secondInput.sample index))
    (firstSamples : (curve.sheetInverseCoordinates center nonzero first).Progressive firstInput firstInside)
    (secondSamples : (curve.sheetInverseCoordinates center nonzero second).Progressive secondInput secondInside)
    (equivalent : NamedEquivalent
      (Coordinates.Progressive.value firstSamples).name
      (Coordinates.Progressive.value secondSamples).name) : first = second := by
  by_cases equal : first = second
  · exact equal
  · exact (Coordinates.Progressive.values_not_equivalent_of_source_separated
      firstSamples secondSamples
      ((Owner.Family.Transport.castOwnerFamilyFull (curve.fibreFrame_polynomial center nonzero)
        (curve.fibreFrame_degree center nonzero) (curve.fibreFrame center nonzero).chamber.owners).pairwiseSeparated
        first second equal) equivalent).elim

/-- The neighborhood family retains exactly the original automatic fibre sheet values. -/
theorem Curve.sheetNeighborhoods_sourceValue {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (sheet : Fin sheets) :
    (curve.sheetNeighborhoods point nonzero sheet).sourceValue sheet = curve.sheetValues point nonzero sheet := rfl

/-- Original fibre labels remain operationally distinct throughout a common retained neighborhood region.

Both actual continued names remain inside their original separated source
boxes. The complete original fibre family supplies the separation witness.
-/
theorem Curve.sheetNeighborhoods_distinct {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (first second : Fin sheets) (different : first ≠ second)
    (target : Gaussian.Basic.Canonical)
    (firstInside : (curve.sheetNeighborhoods point nonzero first).box.Contains target)
    (secondInside : (curve.sheetNeighborhoods point nonzero second).box.Contains target) :
    NamedEquivalent ((curve.sheetNeighborhoods point nonzero first).value first target firstInside).value.name
      ((curve.sheetNeighborhoods point nonzero second).value second target secondInside).value.name → False := by
  apply Track.Neighborhood.values_not_equivalent_of_source_separated
    (curve.sheetNeighborhoods point nonzero first).2.2 (curve.sheetNeighborhoods point nonzero second).2.2 ?_
      target firstInside secondInside
  exact (Owner.Family.Transport.castOwnerFamilyFull (curve.fibreFrame_polynomial point nonzero)
    (curve.fibreFrame_degree point nonzero) (curve.fibreFrame point nonzero).chamber.owners).pairwiseSeparated
      first second different

end Purelib.Curves.Superelliptic
