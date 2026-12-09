module

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

public import Purelib.Curves.Superelliptic.Charts.Infinity
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
public import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

open Purelib.RootIsolation.Power.Track

open Purelib.RootIsolation.Power

/-!
# Unit-root neighborhoods of the original infinity coordinate equation

The original infinity frame supplies complete unit-root owners at the
origin. The shared polynomial-neighborhood constructor continues each
owner on a computed positive coordinate box. The coordinate polynomial
itself needs no global squarefreeness certificate.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

/-- The original observation of the balanced infinity coordinate polynomial at its nonzero origin value. -/
@[expose] def Curve.infinityObservation {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) 0 :=
  ObservationNeighborhood.ofPoint (curve.infinityPolynomial curve.infinityBasePower) 0 0
    (curve.infinityPolynomial_origin_ne_zero curve.infinityBasePower curve.infinityBasePower_pos)

/-- An original infinity unit-root track with its actual positive coordinate neighborhood. -/
abbrev Curve.InfinityNeighborhood {sheets : Nat} (curve : Curve sheets) :=
  Track.Neighborhood.Realization (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree curve.infinityObservation

/-- Construct local unit-root neighborhoods from every original infinity-frame owner.

The original leading-coefficient frame, polynomial observation and initial
elimination are retained before producing entries. The shared construction
uses the actual balanced infinity polynomial and its nonzero origin value.
-/
@[expose] def Curve.infinityNeighborhoods {sheets : Nat} (curve : Curve sheets) :
    Fin sheets → curve.InfinityNeighborhood :=
  let frame := curve.infinityFrame
  let site := curve.infinityObservation
  Track.Neighborhood.realizeFrame site curve.rootDegree frame
    curve.infinityFrame_polynomial curve.infinityFrame_degree

/-- Retain paid inverse-coordinate preparations for every original infinity unit-root owner.

The original leading-coefficient neighborhood family is captured once.
A materialized dependent bank retains its small inverse sources and positive
parameter boxes, sharing the same constructor as ordinary curve sheets.
-/
@[expose] def Curve.infinityInverseCoordinates {sheets : Nat} (curve : Curve sheets) :
    (sheet : Fin sheets) → Neighborhood.Coordinates
      (curve.infinityNeighborhoods sheet).2.2 :=
  let neighborhoods := curve.infinityNeighborhoods
  let entries := Data.Vector.DependentVector.ofFn fun (sheet : Fin sheets) =>
    Neighborhood.Coordinates.ofNeighborhood (neighborhoods sheet).2.2
  fun sheet => entries.get sheet

/-- Retain one original infinity neighborhood with its inverse-coordinate entry.

The selected realization and its inverse coordinates share the same actual
polynomial observation and frame. Their values are the original neighborhood
and original function-valued inverse-coordinate bank at this sheet. The same
balanced polynomial and observation are retained as values.
-/
@[expose] def Curve.infinityNeighborhoodCoordinateEntry {sheets : Nat}
    (curve : Curve sheets) (sheet : Fin sheets) :
    { source : curve.InfinityNeighborhood // source = curve.infinityNeighborhoods sheet } ×
    { bank : Neighborhood.Coordinates (curve.infinityNeighborhoods sheet).2.2 //
      bank = curve.infinityInverseCoordinates sheet } ×
    { polynomial : CoefficientPolynomial // polynomial = curve.infinityPolynomial curve.infinityBasePower } ×
    { site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) 0 //
      site = curve.infinityObservation } := by
  let polynomial := curve.infinityPolynomial curve.infinityBasePower
  let site : ObservationNeighborhood polynomial 0 :=
    ObservationNeighborhood.ofPoint polynomial 0 0
      (curve.infinityPolynomial_origin_ne_zero curve.infinityBasePower curve.infinityBasePower_pos)
  let frame := curve.infinityFrame
  let source := Track.Neighborhood.realizeFrame
    (polynomial := polynomial) site curve.rootDegree frame
    curve.infinityFrame_polynomial curve.infinityFrame_degree sheet
  let bank := Neighborhood.Coordinates.ofNeighborhood
    (polynomial := polynomial) (site := site) source.2.2
  refine ⟨⟨source, rfl⟩, ⟨bank, ?_⟩, ⟨polynomial, rfl⟩, ⟨site, rfl⟩⟩
  change Neighborhood.Coordinates.ofNeighborhood
      (curve.infinityNeighborhoods sheet).2.2 =
    (Data.Vector.DependentVector.ofFn fun (position : Fin sheets) =>
      Neighborhood.Coordinates.ofNeighborhood
        (curve.infinityNeighborhoods position).2.2).get sheet
  exact (Data.Vector.DependentVector.ofFn_get
    (fun position : Fin sheets => Neighborhood.Coordinates.ofNeighborhood
      (curve.infinityNeighborhoods position).2.2) sheet).symm

/-- The original infinity origin lies inside every retained inverse-coordinate parameter box. -/
theorem Curve.infinityInverseCoordinates_origin_inside {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets) :
    (curve.infinityInverseCoordinates sheet).box.Contains 0 := (curve.infinityInverseCoordinates sheet).center_inside

/-- Every paid infinity inverse source refines its exact original leading-coefficient root occurrence. -/
theorem Curve.infinityInverseCoordinates_retains_source {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets) :
    (curve.infinityInverseCoordinates sheet).inverse.state.box.Refines
      (curve.infinityNeighborhoods sheet).2.1.initial.box :=
  (curve.infinityInverseCoordinates sheet).inverse.refinesInitial

/-- Construct original infinity unit-root coordinates over the same retained finite-request parameter stream. -/
@[expose] def Curve.infinityProgressiveCoordinates {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index)) :
    (curve.infinityInverseCoordinates sheet).Progressive input inside :=
  Neighborhood.Coordinates.Progressive.ofInput
    (curve.infinityInverseCoordinates sheet) input inside

/-- Actual progressive infinity unit coordinates satisfy the original balanced polynomial at the same parameter name. -/
@[expose] def Curve.infinityProgressiveCoordinates_equation {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (samples : (curve.infinityInverseCoordinates sheet).Progressive input inside) :
    NamedEquivalent
      (Name.Coherent.Power.positivePower
        (Neighborhood.Coordinates.Progressive.value samples) (sheets - 1)).name
      (Horner.polynomialEval (curve.infinityPolynomial curve.infinityBasePower)
        (CoherentNamed.ofApproximation input.toApproximation)).name :=
  Neighborhood.Coordinates.Progressive.power_equation samples

/-- The original infinity origin lies inside every constructed unit-root neighborhood. -/
theorem Curve.infinityNeighborhoods_origin_inside {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets) :
    (curve.infinityNeighborhoods sheet).2.2.box.Contains 0 :=
  (curve.infinityNeighborhoods sheet).2.2.center_inside

/-- The continued original infinity unit root satisfies the actual balanced coordinate polynomial equation.

The named polynomial is evaluated at the same exact coordinate used to
continue the retained unit-root track. The operational comparison retains
that track's original positive-power construction and division certificate.
-/
@[expose] def Curve.infinityNeighborhoods_equation {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (point : Gaussian.Basic.Canonical) (inside : (curve.infinityNeighborhoods sheet).2.2.box.Contains point) :
    let neighborhood := (curve.infinityNeighborhoods sheet).2.2
    NamedEquivalent
      (Name.Coherent.Power.positivePower (neighborhood.value point inside) (sheets - 1)).name
      (Horner.polynomialEval
        (curve.infinityPolynomial curve.infinityBasePower)
        (CoherentNamed.Coherence.exact point)).name := by
  intro neighborhood
  exact (neighborhood.equation point inside).trans
    (NamedEquivalent.symm
      (Horner.polynomialEval_exact
        (curve.infinityPolynomial curve.infinityBasePower) point))

end Purelib.Curves.Superelliptic
