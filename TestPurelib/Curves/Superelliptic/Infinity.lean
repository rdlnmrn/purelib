module

import TestPurelib.Curves.Superelliptic.Charts
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity
import Purelib.Curves.Superelliptic.Charts.Infinity.Attachment
import Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.Construction
import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary
import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Cap
import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar.Mesh
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Fibres
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
import Purelib.Curves.Superelliptic.Charts.Infinity.Injectivity
import Purelib.Curves.Superelliptic.Charts.Infinity.Jet
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Charts.Infinity.Neighborhoods
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Inverse
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Inverse.Domain
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Point
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Transition
import Purelib.Curves.Superelliptic.Monodromy
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Sheets.Basic
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Curves.Superelliptic.Sheets.Neighborhoods
import Purelib.Curves.Superelliptic.Sheets.Owners
import Purelib.Curves.Superelliptic.Topology.Cells
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.Geometry.Rational.Box.Square.Collar.Mesh
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.RationalFunctions.Winding.Box.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.RootIsolation.Power.Track.Neighborhood.Exact
import Purelib.RootIsolation.Power.Unit.Circuit.Phase
import Purelib.RootIsolation.Power.Unit.Circuit.Vertex
import Purelib.RootIsolation.Power.Unit.Identity
import Purelib.RootIsolation.Power.Unit.Nonidentity
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex
import Purelib.RootIsolation.Residual.Global.Comparison
import Purelib.RootIsolation.Residual.Global.Stability
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Inverse
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Charts
open Purelib.Curves.Superelliptic.Charts.Infinity

/-! # Superelliptic infinity constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

section

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric

/-- The affine sheet name reads the single reciprocal-parameter power and the selected unit at the same stage. -/
example {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ i, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample i))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    progressiveValue curve sheet input inside coordinate apart = CoherentNamed.ofApproximation
      (((input.reciprocal apart).samplePower curve.infinityRootPower).mul coordinate.geometric).toApproximation := rfl

/-- The quartic residue retains both actual affine comparisons through its original cache pair and input floor. -/
private def quartic_affine_deck_agreement (sheet : Fin 3)
    (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quarticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Charts.Infinity.Deck.Coordinates.AffineAgreement coordinates apart :=
  coordinates.affineAgreement apart

/-- The quintic residue retains the same original primitive-power affine transition. -/
private def quintic_affine_deck_agreement (sheet : Fin 3)
    (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Charts.Infinity.Deck.Coordinates.AffineAgreement coordinates apart :=
  coordinates.affineAgreement apart

/-- Degree two uses the shared coherent affine transition and its same original curve owner. -/
private def quadratic_affine_deck_agreement (sheet : Fin 3)
    (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quadraticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Charts.Infinity.Deck.Coordinates.AffineAgreement coordinates apart :=
  coordinates.affineAgreement apart

/-- Genus zero retains both actual affine comparisons on the same prepared punctured parameter stream. -/
private def linear_affine_deck_agreement (sheet : Fin 3)
    (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Charts.Infinity.Deck.Coordinates.AffineAgreement coordinates apart :=
  coordinates.affineAgreement apart

/-- A constant-stream affine y name retains the original linear infinity coordinate and exact primitive scaling. -/
private def linear_infinity_progressive_exact (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (linearCurve.toCurve.infinityInverseCoordinates sheet).box.Contains point)
    (samples : (linearCurve.toCurve.infinityInverseCoordinates sheet).Progressive
      (GeometricApproximation.exact point) (fun _ => inside))
    (coordinate : (linearCurve.toCurve.infinityInverseCoordinates sheet).Coordinate point inside) (nonzero : point ≠ 0)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation
        (GeometricApproximation.exact point).toApproximation).name.process) :
    NamedEquivalent
      (Charts.Infinity.progressiveValue linearCurve.toCurve sheet
        (GeometricApproximation.exact point)
        (fun _ => inside) samples apart).name
      (Charts.Infinity.value linearCurve.toCurve sheet point inside coordinate).name :=
  Charts.Infinity.progressiveValue_exact linearCurve.toCurve sheet point inside samples coordinate nonzero apart

/-- The varying affine base is the channel of the geometric samples. Its sampler powers one source
reading even when the ramification degree is supplied by the caller. -/
private theorem progressive_base_reading (curve : Curve sheets) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (i : Nat) :
    let samples := Charts.Infinity.progressiveBaseSamples curve input apart
    Charts.Infinity.progressiveBase curve input apart = CoherentNamed.ofApproximation samples.toApproximation ∧
      samples.sample i = (1 / input.sample i) ^ curve.infinityBasePower :=
  ⟨rfl, rfl⟩

/-- The quartic affine programs satisfy the original curve equation on the same retained varying parameter stream. -/
private def quartic_progressive_affine_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (quarticInfinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (quarticInfinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Power.positivePower (Charts.Infinity.progressiveValue quarticCurve.toCurve sheet input inside coordinate apart)
        2).name
      (Horner.polynomialEval quarticCurve.polynomial
        (Charts.Infinity.progressiveBase quarticCurve.toCurve input apart)).name :=
  Charts.Infinity.progressiveEquation quarticCurve.toCurve sheet input inside coordinate apart

/-- The quintic residue uses its original polynomial and retained unit caches in the actual affine power equation. -/
private def quintic_progressive_affine_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (quinticInfinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (quinticInfinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Power.positivePower (Charts.Infinity.progressiveValue quinticCurve.toCurve sheet input inside coordinate apart)
        2).name
      (Horner.polynomialEval quinticCurve.polynomial
        (Charts.Infinity.progressiveBase quinticCurve.toCurve input apart)).name :=
  Charts.Infinity.progressiveEquation quinticCurve.toCurve sheet input inside coordinate apart

/-- Degree two satisfies the actual affine curve equation over the same shared geometric parameter interface. -/
private def quadratic_progressive_affine_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (quadraticCurve.toCurve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (quadraticCurve.toCurve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Power.positivePower (Charts.Infinity.progressiveValue quadraticCurve.toCurve sheet input inside coordinate apart)
        2).name
      (Horner.polynomialEval quadraticCurve.polynomial
        (Charts.Infinity.progressiveBase quadraticCurve.toCurve input apart)).name :=
  Charts.Infinity.progressiveEquation quadraticCurve.toCurve sheet input inside coordinate apart

/-- Genus zero retains the same complete affine equation and actual parameter division preparation. -/
private def linear_progressive_affine_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (linearCurve.toCurve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (linearCurve.toCurve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Power.positivePower (Charts.Infinity.progressiveValue linearCurve.toCurve sheet input inside coordinate apart)
        2).name
      (Horner.polynomialEval linearCurve.polynomial
        (Charts.Infinity.progressiveBase linearCurve.toCurve input apart)).name :=
  Charts.Infinity.progressiveEquation linearCurve.toCurve sheet input inside coordinate apart

/-- The rotated genus-zero cache satisfies the original affine equation at its same prepared rotated parameter. -/
private def linear_rotated_affine_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process) :=
  Charts.Infinity.progressiveEquation linearCurve.toCurve sheet
    (Charts.Infinity.Deck.parameter (Charts.Infinity.Deck.phase linearCurve) input)
    (fun index => Charts.Infinity.Deck.parameter_inside (Charts.Infinity.Deck.phase linearCurve) sheet input index
      (inside index)) coordinates.2
    (Charts.Infinity.Deck.parameterPossibleApart (Charts.Infinity.Deck.phase linearCurve) input apart)

section

open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive

/-- The original quintic unit-cache preparation satisfies the same balanced polynomial equation. -/
private def quintic_progressive_unit_prepared_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (quinticInfinityInverseCoordinates sheet).box.Contains (input.sample index))
    (samples : (quinticInfinityInverseCoordinates sheet).Progressive input inside) :
    let preparation := ValuePreparation.ofCoordinates
      (quinticInfinityInverseCoordinates sheet)
    NamedEquivalent (Power.positivePower (preparation.value samples) 2).name
      (Horner.polynomialEval (quinticCurve.toCurve.infinityPolynomial quinticCurve.toCurve.infinityBasePower)
        (CoherentNamed.ofApproximation input.toApproximation)).name :=
  ValuePreparation.equation _ _

/-- The retained unit-cache preparation reads the exact original quintic sample at its stored maximum index. -/
private theorem quintic_progressive_unit_cache_retained (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (quinticInfinityInverseCoordinates sheet).box.Contains (input.sample index))
    (samples : (quinticInfinityInverseCoordinates sheet).Progressive input inside) (index : Nat) :
    let preparation := ValuePreparation.ofCoordinates
      (quinticInfinityInverseCoordinates sheet)
    (preparation.retained samples).sample index = samples.geometric.sample (max preparation.val index) := rfl

/-- The quartic phase-orbit readings are distinct using a preparation computed from their original coordinate region. -/
private theorem quartic_phase_orbit_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quarticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.phaseValue apart first).name (coordinates.phaseValue apart second).name → False :=
  coordinates.phaseValue_distinct rfl apart
    (ValuePreparation.ofCoordinates
      (quarticInfinityInverseCoordinates sheet)) first second different

/-- The quintic residue retains three distinct actual phase-orbit values from the same original inverse source. -/
private theorem quintic_phase_orbit_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.phaseValue apart first).name (coordinates.phaseValue apart second).name → False :=
  coordinates.phaseValue_distinct rfl apart
    (ValuePreparation.ofCoordinates
      (quinticInfinityInverseCoordinates sheet)) first second different

/-- Degree two retains the same three-value distinction with no extra supplied nontriviality certificate. -/
private theorem quadratic_phase_orbit_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quadraticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.phaseValue apart first).name (coordinates.phaseValue apart second).name → False :=
  coordinates.phaseValue_distinct rfl apart
    (ValuePreparation.ofCoordinates
      (quadraticCurve.toCurve.infinityInverseCoordinates sheet)) first second different

/-- Genus zero retains three distinct phase-orbit readings from the same original unit-root cache family. -/
private theorem linear_phase_orbit_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.phaseValue apart first).name (coordinates.phaseValue apart second).name → False :=
  coordinates.phaseValue_distinct rfl apart
    (ValuePreparation.ofCoordinates
      (linearCurve.toCurve.infinityInverseCoordinates sheet)) first second different

/-- Every quintic phase-orbit reading satisfies the original affine equation at the same retained x program. -/
private def quintic_phase_orbit_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin 3) :
    NamedEquivalent (Power.positivePower (coordinates.phaseValue apart index) 2).name
      (Horner.polynomialEval quinticCurve.polynomial
        (Charts.Infinity.progressiveBase quinticCurve.toCurve input apart)).name :=
  coordinates.phaseValue_equation apart index

/-- The quartic curve constructs original inverse caches for every phase-power parameter on one common square. -/
private def quartic_phase_power_cache_bank (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
      (input.sample position)) :
    Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase quarticCurve) sheet input inside :=
  Deck.Orbit.Coordinates.ofInput _ _ _ _

/-- Every actual quintic phase-power cache reconstructs its original curve equation at the same affine x program. -/
private def quintic_phase_power_bank_equation (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains
      (input.sample position))
    (coordinates : Deck.Orbit.Coordinates
      (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin 3) :
    NamedEquivalent (Power.positivePower (coordinates.value apart index) 2).name
      (Horner.polynomialEval quinticCurve.polynomial
        (Charts.Infinity.progressiveBase quinticCurve.toCurve input apart)).name :=
  coordinates.equation apart index

/-- The actual reconstructed quartic phase-power values are distinct on their shared original parameter square. -/
private theorem quartic_phase_power_bank_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
      (input.sample position))
    (coordinates : Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase quarticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.value apart first).name (coordinates.value apart second).name → False :=
  coordinates.values_distinct rfl apart first second different

/-- Degree two's actual reconstructed phase-power values retain the same finite fibre distinction. -/
private theorem quadratic_phase_power_bank_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains
      (input.sample position))
    (coordinates : Deck.Orbit.Coordinates
      (Charts.Infinity.Deck.phase quadraticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.value apart first).name (coordinates.value apart second).name → False :=
  coordinates.values_distinct rfl apart first second different

/-- Genus zero constructs the same complete phase-power cache bank on its original infinity source. -/
private def linear_phase_power_cache_bank (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample position)) :
    Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside :=
  Deck.Orbit.Coordinates.ofInput _ _ _ _

/-- Genus zero's three reconstructed phase-power values remain distinct through their original retained caches. -/
private theorem linear_phase_power_bank_distinct (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample position))
    (coordinates : Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (coordinates.value apart first).name (coordinates.value apart second).name → False :=
  coordinates.values_distinct rfl apart first second different

/-- The actual quintic second phase-power cache agrees with the same retained algebraic orbit reading. -/
private def quintic_second_phase_power_readback (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ position, (Deck.Orbit.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains
      (input.sample position))
    (coordinates : Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (coordinates.value apart ⟨2, by decide⟩).name
      (coordinates.1.phaseValue apart ⟨2, by decide⟩).name :=
  coordinates.value_equivalent apart _

/-- Both directions of every quartic phase pair have a positive gap on the actual prepared-name samples. -/
private theorem quartic_prepared_phase_gap (first second : Fin 3) (different : first ≠ second) (index : Nat) :
    let retained := Deck.Orbit.phaseDifferenceTail
      (Charts.Infinity.Deck.phase quarticCurve) rfl first second different
    0 < Gaussian.Norm.Basic.normSq
      ((Deck.Orbit.phaseDifferenceSamples (Charts.Infinity.Deck.phase quarticCurve)
        first second).sample (max retained.1 index)) := by
  let retained := Deck.Orbit.phaseDifferenceTail
    (Charts.Infinity.Deck.phase quarticCurve) rfl first second different
  exact retained.2.positive.trans_le (retained.samples.sample_lower retained.2 index)

/-- Quintic phase-gap preparation retains the actual pair readings and their original maximum index. -/
private theorem quintic_prepared_phase_samples_retained
    (first second : Fin 3) (different : first ≠ second) (index : Nat) :
    let selected := Charts.Infinity.Deck.phase quinticCurve
    let retained := Deck.Orbit.phaseDifferenceTail selected rfl first second different
    retained.samples.sample index =
      (GeometricApproximation.ofNamed (Deck.Orbit.phaseValue selected first.val).name).sample
          (max retained.1 index) -
        (GeometricApproximation.ofNamed (Deck.Orbit.phaseValue selected second.val).name).sample
          (max retained.1 index) := by
  exact GeometricApproximation.sub_sample _ _ _

/-- Degree two constructs whole-ball apartness for its same prepared phase-difference program. -/
private def quadratic_prepared_phase_difference_apart (first second : Fin 3) (different : first ≠ second) :
    let retained := Deck.Orbit.phaseDifferenceTail
      (Charts.Infinity.Deck.phase quadraticCurve) rfl first second different
    Named.Apart retained.value.name :=
  (Deck.Orbit.phaseDifferenceTail
    (Charts.Infinity.Deck.phase quadraticCurve) rfl first second different).apart

/-- Genus zero's prepared phase-difference value agrees with the original actual difference sample program. -/
private def linear_prepared_phase_difference_readback (first second : Fin 3) (different : first ≠ second) :
    let selected := Charts.Infinity.Deck.phase linearCurve
    let retained := Deck.Orbit.phaseDifferenceTail selected rfl first second different
    NamedEquivalent (Deck.Orbit.phaseDifferenceSamples selected first second).toApproximation.toNamed
      retained.value.name :=
  (Deck.Orbit.phaseDifferenceTail
    (Charts.Infinity.Deck.phase linearCurve) rfl first second different).equivalent

/-- A phase power beyond one complete cubic period retains a positive gap for its actual original power samples. -/
private def quintic_fifth_phase_power_gap :
    GeometricApproximation.ApartTail
      (((Charts.Infinity.Deck.phase quinticCurve).geometric.power 5).sub (GeometricApproximation.exact 1)) :=
  (Charts.Infinity.Deck.phase quinticCurve).powerDifferenceTail rfl 5 (by decide)

/-- Degree four automatically localizes every actual prepared phase reading with one retained original isolation. -/
private def quartic_phase_localizations (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    Deck.Orbit.PhaseLocalizations (Charts.Infinity.Deck.phase quarticCurve) start epsilon :=
  Deck.Orbit.PhaseLocalizations.ofPhase _ start positive

/-- Every quintic phase localization retains the requested floor on its original prepared-name sample index. -/
private theorem quintic_phase_localization_floor (start : Nat) {epsilon : Fraction.Rational}
    (bank : Deck.Orbit.PhaseLocalizations (Charts.Infinity.Deck.phase quinticCurve) start epsilon)
    (index : Fin 3) : start ≤ (bank.2 index).1.val := (bank.2 index).1.property

/-- Degree two's localized phase reading has a quantitative finite comparison to its original retained owner. -/
private def quadratic_phase_localization_owner_distance (start : Nat) {epsilon : Fraction.Rational}
    (positive : 0 < epsilon)
    (bank : Deck.Orbit.PhaseLocalizations (Charts.Infinity.Deck.phase quadraticCurve) start epsilon)
    (index : Fin 3) : (bank.2 index).2.NearOwner bank.1 :=
  (bank.2 index).2.nearOwner bank.1 positive

/-- Genus zero constructs the same original-owner phase-localization bank without further geometric input. -/
private def linear_phase_localizations (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    Deck.Orbit.PhaseLocalizations (Charts.Infinity.Deck.phase linearCurve) start epsilon :=
  Deck.Orbit.PhaseLocalizations.ofPhase _ start positive

/-- Degree four automatically selects fixed original owners with complete phase-program comparisons. -/
private def quartic_phase_owners : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase quarticCurve) :=
  Deck.Orbit.PhaseOwners.ofPhase _

/-- Every quintic prepared phase name agrees with the complete root program of its same fixed original owner. -/
private def quintic_phase_owner_agreement
    (bank : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase quinticCurve)) (index : Fin 3) :
    NamedEquivalent (Deck.Orbit.phaseValue (Charts.Infinity.Deck.phase quinticCurve) index.val).name
      (Purelib.Riemann.RootContinuation.CoherentRoot.named (bank.ownerTrack index)).name := bank.equivalent index

/-- Degree two's fixed original phase owners retain the original gap-paid anchor sample floor. -/
private theorem quadratic_phase_owner_anchor_floor
    (bank : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase quadraticCurve)) (index : Fin 3) :
    bank.1.ownerFloor
        (GeometricApproximation.ofNamed
          (Deck.Orbit.phaseValue (Charts.Infinity.Deck.phase quadraticCurve) index.val).name) ≤
      (bank.2 index).1.1.val := (bank.2 index).1.1.property

/-- Genus zero automatically retains the same fixed-owner phase comparisons with no supplied ownership budget. -/
private def linear_phase_owners : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase linearCurve) :=
  Deck.Orbit.PhaseOwners.ofPhase _

/-- The quartic phase programs cover the complete original unit-root isolation through their fixed-owner bijection. -/
private def quartic_phase_owner_matching
    (bank : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase quarticCurve)) :
    Purelib.Data.Fin.Bijection 3 3 := bank.matching rfl

/-- Every original quintic unit-root owner is reached by the retained phase matching and its bounded inverse search. -/
private theorem quintic_phase_owner_coverage
    (bank : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase quinticCurve)) (owner : Fin 3) :
    (bank.matching rfl).forward ((bank.matching rfl).backward owner) = owner :=
  (bank.matching rfl).forward_backward owner

/-- Degree two's actual phase programs keep distinct original owner indices after count transport. -/
private theorem quadratic_phase_owner_indices_distinct
    (bank : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase quadraticCurve))
    (first second : Fin 3) (different : first ≠ second) : bank.index first ≠ bank.index second :=
  fun same => different (bank.index_injective rfl same)

/-- Genus zero retains both directions of the same fixed-original-owner phase matching. -/
private theorem linear_phase_owner_matching_round_trip
    (bank : Deck.Orbit.PhaseOwners (Charts.Infinity.Deck.phase linearCurve)) (phaseIndex : Fin 3) :
    (bank.matching rfl).backward ((bank.matching rfl).forward phaseIndex) = phaseIndex :=
  (bank.matching rfl).backward_forward phaseIndex

/-- Degree four's infinity readings cover their original exact affine fibre without supplied ownership evidence. -/
private def quartic_infinity_fibre_matching (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase quarticCurve) sheet point inside) :
    Purelib.Data.Fin.Bijection 3 3 := coordinates.fibreMatching rfl nonzero

/-- Every original quintic affine sheet is reached by the same retained infinity-cache matching. -/
private theorem quintic_infinity_fibre_coverage (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase quinticCurve) sheet point inside) (originalSheet : Fin 3) :
    (coordinates.fibreMatching rfl nonzero).forward
        ((coordinates.fibreMatching rfl nonzero).backward originalSheet) = originalSheet :=
  (coordinates.fibreMatching rfl nonzero).forward_backward originalSheet

/-- Degree two's reconstructed values agree with the original constructed curve-sheet programs. -/
private def quadratic_infinity_original_sheet_agreement (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase quadraticCurve) sheet point inside) (index : Fin 3) :
    let owners := coordinates.fibreOwners nonzero
    NamedEquivalent (coordinates.value (GeometricApproximation.exactPossibleApart point nonzero) index).name
      (quadraticCurve.toCurve.sheetValues (point ^ quadraticCurve.toCurve.infinityBasePower)⁻¹
        (coordinates.fibreNonzero nonzero) (owners.index index)).value.name :=
  (coordinates.fibreOwners nonzero).sheetEquivalent index

/-- Genus zero constructs the same exact-parameter phase cache bank and original affine-fibre matching. -/
private def linear_infinity_exact_coordinates (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains point) :
    Deck.Orbit.Coordinates.AtPoint (Charts.Infinity.Deck.phase linearCurve) sheet point inside :=
  Deck.Orbit.Coordinates.AtPoint.ofParameter _ _ _ inside

/-- The same original genus-zero infinity bank retains both directions of its original affine-fibre matching. -/
private theorem linear_infinity_fibre_round_trip (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase linearCurve) sheet point inside) (index : Fin 3) :
    (coordinates.fibreMatching rfl nonzero).backward ((coordinates.fibreMatching rfl nonzero).forward index) = index :=
  (coordinates.fibreMatching rfl nonzero).backward_forward index

/-- Independent quartic parameter refinements compare all actual infinity readings at arbitrary requested floors. -/
private def quartic_infinity_refinement_request (sheet : Fin 3) (firstInput secondInput : GeometricApproximation)
    (firstInside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
        (firstInput.sample stage))
    (secondInside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
        (secondInput.sample stage))
    (first : Deck.Orbit.Coordinates
      (Charts.Infinity.Deck.phase quarticCurve) sheet firstInput firstInside)
    (second : Deck.Orbit.Coordinates
      (Charts.Infinity.Deck.phase quarticCurve) sheet secondInput secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation secondInput.toApproximation).name.process)
    (parameters : Equivalent firstInput.toApproximation secondInput.toApproximation) (index : Fin 3)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (first.value_respects second firstApart secondApart parameters index).compare leftStart rightStart target positive

/-- The quintic coherent refinement constructs complete original affine-fibre coverage without supplied owners. -/
private def quintic_infinity_refined_fibre_matching (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains (input.sample stage))
    (coordinates : Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (point : Gaussian.Basic.Canonical)
    (pointInside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (parameters : Equivalent input.toApproximation (GeometricApproximation.exact point).toApproximation) :
    Purelib.Data.Fin.Bijection 3 3 := coordinates.fibreMatchingAtPoint rfl apart point pointInside nonzero parameters

/-- Degree two's independently retained coherent refinements select identical original affine sheet indices. -/
private theorem quadratic_infinity_refined_sheet_stable (sheet : Fin 3)
    (firstInput secondInput : GeometricApproximation)
    (firstInside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains
        (firstInput.sample stage))
    (secondInside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains
        (secondInput.sample stage))
    (first : Deck.Orbit.Coordinates
      (Charts.Infinity.Deck.phase quadraticCurve) sheet firstInput firstInside)
    (second : Deck.Orbit.Coordinates
      (Charts.Infinity.Deck.phase quadraticCurve) sheet secondInput secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation secondInput.toApproximation).name.process)
    (point : Gaussian.Basic.Canonical)
    (pointInside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (firstParameters : Equivalent firstInput.toApproximation (GeometricApproximation.exact point).toApproximation)
    (secondParameters : Equivalent secondInput.toApproximation (GeometricApproximation.exact point).toApproximation)
    (index : Fin 3) :
    (first.fibreOwnersAtPoint firstApart point pointInside nonzero firstParameters).index index =
      (second.fibreOwnersAtPoint secondApart point pointInside nonzero secondParameters).index index :=
  first.fibreOwnersAtPoint_index_eq second firstApart secondApart point pointInside nonzero
    firstParameters secondParameters index

/-- Genus-zero original and cofinal-tail cache banks preserve every actual infinity reading. -/
private def linear_infinity_tail_agreement (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains (input.sample stage))
    (retained : GeometricApproximation.ApartTail input)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin 3) :=
  let original := Deck.Orbit.Coordinates.ofInput
    (Charts.Infinity.Deck.phase linearCurve) sheet input inside
  let tailInside := fun stage => show
    (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      ((input.tail retained.1).sample stage) from inside (max retained.1 stage)
  let tail := Deck.Orbit.Coordinates.ofInput
    (Charts.Infinity.Deck.phase linearCurve) sheet (input.tail retained.1) tailInside
  tail.value_respects original retained.2 apart (Equivalent.symm (input.tail_equivalent retained.1)) index

/-- The quartic original owner bank supplies the same actual finite phase action without another isolation. -/
private def quartic_infinity_phase_permutation (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase quarticCurve) sheet point inside) : Purelib.Data.Fin.Bijection 3 3 :=
  let owners := coordinates.fibreOwners nonzero
  coordinates.phasePermutation rfl nonzero owners

/-- The quintic final bank entry wraps to the first actual reading through the retained phase quotient. -/
private def quintic_infinity_phase_wrap_request (sheet : Fin 3) (input : GeometricApproximation)
    (inside : ∀ stage,
      (Deck.Orbit.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains (input.sample stage))
    (coordinates : Deck.Orbit.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (coordinates.value_successor apart (Fin.last 2)).compare leftStart rightStart target positive

/-- Degree two's transported original affine sheet reads the same actual next phase quotient at arbitrary floors. -/
private def quadratic_infinity_transported_sheet_request (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase quadraticCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase quadraticCurve) sheet point inside)
    (owners : coordinates.FibreOwners nonzero) (index : Fin 3)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (coordinates.phasePermutation_reading rfl nonzero owners index).compare leftStart rightStart target positive

/-- Genus zero's actual phase action is one complete cycle on the original three affine sheets. -/
private theorem linear_infinity_phase_permutation_cycle (sheet : Fin 3) (point : Gaussian.Basic.Canonical)
    (inside : (Deck.Orbit.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains point)
    (nonzero : point ≠ 0)
    (coordinates : Deck.Orbit.Coordinates.AtPoint
      (Charts.Infinity.Deck.phase linearCurve) sheet point inside)
    (owners : coordinates.FibreOwners nonzero) :
    Purelib.Data.Fin.Bijection.IsSingleCycle (coordinates.phasePermutation rfl nonzero owners) :=
  coordinates.phasePermutation_isSingleCycle rfl nonzero owners

/-- Degree four constructs its identity owner and actual positive-circuit successor without supplied indices. -/
private def quartic_infinity_circuit_phase :
    Purelib.RootIsolation.Power.Unit.Circuit.Phase quarticCurve.rootDegree quarticCurve.sheetsAtLeastTwo :=
  Charts.Infinity.Deck.circuitPhase quarticCurve

/-- Degree five's prepared phase bank retains the circuit identity's exact original owner index. -/
private theorem quintic_infinity_circuit_identity_index
    (prepared : Purelib.RootIsolation.Power.Unit.Circuit.Phase quinticCurve.rootDegree quinticCurve.sheetsAtLeastTwo)
    (bank : Deck.Orbit.PhaseOwners prepared.selected) :
    bank.index ⟨0, by decide⟩ = prepared.1.index := bank.index_zero_circuit prepared

/-- Degree two's actual unit phase-power action agrees on every original label with the positive power circuit. -/
private theorem quadratic_infinity_circuit_phase_agreement
    (prepared : Purelib.RootIsolation.Power.Unit.Circuit.Phase
      quadraticCurve.rootDegree quadraticCurve.sheetsAtLeastTwo)
    (bank : Deck.Orbit.PhaseOwners prepared.selected) :
    Purelib.Data.Fin.Bijection.Same (bank.successorPermutation rfl) quadraticCurve.toCurve.powerMonodromy :=
  bank.successorPermutation_same_circuit rfl prepared

/-- Genus zero constructs the complete actual phase-owner bank using its same retained identity preparation. -/
private def linear_infinity_circuit_phase_owners
    (prepared : Purelib.RootIsolation.Power.Unit.Circuit.Phase linearCurve.rootDegree linearCurve.sheetsAtLeastTwo) :
    Deck.Orbit.PhaseOwners prepared.selected :=
  Deck.Orbit.PhaseOwners.ofCircuit prepared

section

open Purelib.RootIsolation

/-- Degree four's circuit phase compares to its original robust returned-root program at arbitrary requested floors. -/
private def quartic_infinity_returned_phase_request
    (prepared : Power.Unit.Circuit.Phase quarticCurve.rootDegree quarticCurve.sheetsAtLeastTwo)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  prepared.returnedTrack_equivalent.compare leftStart rightStart target positive

/-- Degree five's retained phase root starts in the actual original circuit loop's reached owner box. -/
private theorem quintic_infinity_returned_owner_box
    (prepared : Power.Unit.Circuit.Phase quinticCurve.rootDegree quinticCurve.sheetsAtLeastTwo) :
    prepared.returnedTrack.initial.box =
      (((Power.Unit.Circuit.Vertex.unitCircuitVertex
        .first quinticCurve.rootDegree quinticCurve.sheetsAtLeastTwo 0).frame
          quinticCurve.rootDegree quinticCurve.sheetsAtLeastTwo).owner
        ((Progressive.Power.Unit.Circuit.Loop.unitCircuitLoop
          quinticCurve.rootDegree quinticCurve.sheetsAtLeastTwo).monodromy.forward
            (Fin.cast (Progressive.Power.Unit.Circuit.Monodromy.frame_degree
              quinticCurve.rootDegree quinticCurve.sheetsAtLeastTwo).symm prepared.1.index))).box :=
  prepared.returnedTrack_loop_owner_box

/-- Degree two preserves the same complete canonical owner program behind the actual returned phase track. -/
private def quadratic_infinity_returned_phase_agreement
    (prepared : Power.Unit.Circuit.Phase
      quadraticCurve.rootDegree quadraticCurve.sheetsAtLeastTwo) :
    NamedEquivalent prepared.selected.value.name
      (Purelib.Riemann.RootContinuation.CoherentRoot.named prepared.returnedTrack).name :=
  prepared.returnedTrack_equivalent

/-- Genus zero retains the actual returned root and its original phase comparison without extra geometry evidence. -/
private def linear_infinity_returned_phase_agreement
    (prepared : Power.Unit.Circuit.Phase linearCurve.rootDegree linearCurve.sheetsAtLeastTwo) :=
  prepared.returnedTrack_equivalent

/-- Equal actual infinity-map samples recover original parameter comparisons at arbitrary requested floors.

Both parameter programs retain their own division preparations and original
inverse cache families. The request consumes only the two actual affine
sample comparisons, without a supplied parameter equivalence.
-/
private def infinity_parameter_request {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, (curve.toCurve.infinityInverseCoordinates sheet).box.Contains (first.sample index)}
    {secondInside : ∀ index, (curve.toCurve.infinityInverseCoordinates sheet).box.Contains (second.sample index)}
    (firstCoordinate : (curve.toCurve.infinityInverseCoordinates sheet).Progressive first firstInside)
    (secondCoordinate : (curve.toCurve.infinityInverseCoordinates sheet).Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (bases : Equivalent (Charts.Infinity.progressiveBaseSamples curve.toCurve first firstApart).toApproximation
      (Charts.Infinity.progressiveBaseSamples curve.toCurve second secondApart).toApproximation)
    (values : Equivalent
      (Charts.Infinity.progressiveValueSamples
        curve.toCurve sheet first firstInside firstCoordinate firstApart).toApproximation
      (Charts.Infinity.progressiveValueSamples
        curve.toCurve sheet second secondInside secondCoordinate secondApart).toApproximation)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (Charts.Infinity.parameters_equivalent_of_samples curve.toCurve sheet first second
    firstCoordinate secondCoordinate firstApart secondApart bases values).compare
      leftStart rightStart target positive

/-- The genus-zero curve recovers coherent parameters from its actual infinity-map readings. -/
private def linear_infinity_parameter_request := infinity_parameter_request linearCurve

/-- Degree two's original chart recovers coherent parameters across independent division preparations. -/
private def quadratic_infinity_parameter_request := infinity_parameter_request quadraticCurve

/-- Degree four's original chart recovers coherent parameters from both actual affine sample streams. -/
private def quartic_infinity_parameter_request := infinity_parameter_request quarticCurve

/-- Degree five's original chart recovers coherent parameters with the other coprime degree residue. -/
private def quintic_infinity_parameter_request := infinity_parameter_request quinticCurve

/-- Shared source containments construct the original ordinary cache and compare its actual infinity readings.

The incoming stream and unit caches remain the original infinity data.
The request supplies only geometric containments, constructs the ordinary
inverse family internally and compares both actual sample programs at the
requested independent floors.
-/
private def infinity_ordinary_overlap_request {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0) (ordinarySheet : Fin sheets)
    (floor : Nat)
    (baseInside : ∀ index, (curve.sheetInverseCoordinates center nonzero ordinarySheet).box.Contains
      (((Charts.Infinity.progressiveBaseSamples curve input apart).tail floor).sample index))
    (valueInside : ∀ index, (curve.sheetInverseCoordinates center nonzero ordinarySheet).inverse.state.box.Contains
      (((Charts.Infinity.progressiveValueSamples curve sheet input inside coordinate apart).tail floor).sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let overlap := Charts.Infinity.Overlap.ofContainment curve sheet input inside coordinate apart
    center nonzero ordinarySheet floor baseInside valueInside
  overlap.sample_equivalent.compare leftStart rightStart target positive

/-- Genus zero compares actual infinity samples to its original ordinary inverse using only source containments. -/
private def linear_infinity_ordinary_overlap_request := infinity_ordinary_overlap_request linearCurve.toCurve

/-- Degree two compares both original chart programs on their shared source region. -/
private def quadratic_infinity_ordinary_overlap_request := infinity_ordinary_overlap_request quadraticCurve.toCurve

/-- Degree four retains its actual ordinary owner and original infinity cache in the overlap request. -/
private def quartic_infinity_ordinary_overlap_request := infinity_ordinary_overlap_request quarticCurve.toCurve

/-- Degree five's other coprime residue uses the same shared-source chart comparison. -/
private def quintic_infinity_ordinary_overlap_request := infinity_ordinary_overlap_request quinticCurve.toCurve

/-- Independently retained infinity refinements cannot select different ordinary labels at the same observation. -/
private theorem infinity_ordinary_overlap_label {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (first second : GeometricApproximation)
    (firstInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (first.sample index))
    (secondInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (second.sample index))
    (firstCoordinate : (curve.infinityInverseCoordinates sheet).Progressive first firstInside)
    (secondCoordinate : (curve.infinityInverseCoordinates sheet).Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0)
    (firstSheet secondSheet : Fin sheets)
    (firstOverlap : Charts.Infinity.Overlap
      curve sheet first firstInside firstCoordinate firstApart center nonzero firstSheet)
    (secondOverlap : Charts.Infinity.Overlap
      curve sheet second secondInside secondCoordinate secondApart center nonzero secondSheet)
    (parameters : Equivalent first.toApproximation second.toApproximation) : firstSheet = secondSheet :=
  firstOverlap.ordinarySheet_eq secondOverlap parameters

/-- A certified nonzero infinity parameter constructs both chart caches, its ordinary label and overlap floor. -/
private def infinity_point_overlap {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (point : Gaussian.Basic.Canonical) (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (nonzero : point ≠ 0) : Overlap.AtPoint curve sheet point inside nonzero :=
  Overlap.AtPoint.ofParameter curve sheet point inside nonzero

/-- Genus zero constructs its ordinary overlap without a supplied ordinary label or source containment. -/
private def linear_infinity_point_overlap := infinity_point_overlap linearCurve.toCurve

/-- Degree two computes its original ordinary owner and paid overlap floor. -/
private def quadratic_infinity_point_overlap := infinity_point_overlap quadraticCurve.toCurve

/-- Degree four constructs both retained original chart cache families at its nonzero parameter. -/
private def quartic_infinity_point_overlap := infinity_point_overlap quarticCurve.toCurve

/-- Degree five uses the same automatic ordinary overlap constructor for the other coprime residue. -/
private def quintic_infinity_point_overlap := infinity_point_overlap quinticCurve.toCurve

/-- An automatic point overlap compares the actual original affine y samples to its constructed ordinary cache. -/
private def infinity_point_overlap_request {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical} {inside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {nonzero : point ≠ 0} (prepared : Overlap.AtPoint curve sheet point inside nonzero)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  prepared.overlap.sample_equivalent.compare leftStart rightStart target positive

/-- Automatic overlap preparation pays the supplied floor and retains the exact original infinity cache family. -/
private theorem infinity_point_overlap_retained {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (point : Gaussian.Basic.Canonical) (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (nonzero : point ≠ 0)
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive
      (GeometricApproximation.exact point) (fun _ => inside)) (start : Nat) :
    start ≤ (Overlap.AtPoint.prepare
      curve sheet point inside nonzero coordinate start).val.overlap.floor ∧
      (Overlap.AtPoint.prepare curve sheet point inside nonzero coordinate start).val.coordinate =
        coordinate :=
  ⟨(Overlap.AtPoint.prepare curve sheet point inside nonzero coordinate start).property.1,
    Overlap.AtPoint.prepare_coordinate curve sheet point inside nonzero coordinate start⟩

/-- Independent cache and floor choices at one original infinity parameter cannot change its ordinary label. -/
private theorem infinity_point_overlap_label {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical} {inside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {nonzero : point ≠ 0} (first second : Overlap.AtPoint curve sheet point inside nonzero) :
    first.ordinarySheet = second.ordinarySheet := first.ordinarySheet_eq second

/-- An original nonzero interior parameter constructs a positive ordinary/infinity overlap region automatically. -/
private def infinity_overlap_neighborhood {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (point : Gaussian.Basic.Canonical) (strict : (curve.infinityInverseCoordinates sheet).box.StrictContains point)
    (nonzero : point ≠ 0) :=
  let anchor := Overlap.AtPoint.ofParameter curve sheet point strict.contains nonzero
  Overlap.Neighborhood.ofPoint anchor strict

/-- The genus-zero curve constructs a positive shared chart region around its original nonzero parameter. -/
private def linear_infinity_overlap_neighborhood := infinity_overlap_neighborhood linearCurve.toCurve

/-- Degree two constructs the same positive overlap region through its original ordinary owner. -/
private def quadratic_infinity_overlap_neighborhood := infinity_overlap_neighborhood quadraticCurve.toCurve

/-- Degree four constructs its shared source region from retained point caches and computed affine budgets. -/
private def quartic_infinity_overlap_neighborhood := infinity_overlap_neighborhood quarticCurve.toCurve

/-- Degree five's other coprime residue uses the same automatic positive-region constructor. -/
private def quintic_infinity_overlap_neighborhood := infinity_overlap_neighborhood quinticCurve.toCurve

/-- Any actual stream contained in the computed region constructs and compares both original chart cache families. -/
private def infinity_overlap_neighborhood_request {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical} {pointInside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {nonzero : point ≠ 0} {anchor : Overlap.AtPoint curve sheet point pointInside nonzero}
    (neighborhood : Overlap.Neighborhood anchor) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.box.Contains (input.sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let prepared := neighborhood.prepare input inside
  prepared.overlap.sample_equivalent.compare leftStart rightStart target positive

/-- The computed chart region is positive, contains its original anchor and refines the original infinity source. -/
private theorem infinity_overlap_neighborhood_geometry {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical} {pointInside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {nonzero : point ≠ 0} {anchor : Overlap.AtPoint curve sheet point pointInside nonzero}
    (neighborhood : Overlap.Neighborhood anchor) :
    0 < neighborhood.radius ∧ neighborhood.box.Contains point ∧
      neighborhood.box.Refines (curve.infinityInverseCoordinates sheet).box :=
  ⟨neighborhood.radius_positive, neighborhood.center_inside, neighborhood.refines_source⟩

/-- Equal actual ordinary x programs recover the original coherent infinity parameters at arbitrary requested floors. -/
private def infinity_transition_parameter_request {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    {point : Gaussian.Basic.Canonical}
    {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
    {anchor : Overlap.AtPoint curve.toCurve sheet point pointInside nonzero}
    (neighborhood : Overlap.Neighborhood anchor) (first second : GeometricApproximation)
    (firstInside : ∀ index, neighborhood.box.Contains (first.sample index))
    (secondInside : ∀ index, neighborhood.box.Contains (second.sample index))
    (firstPrepared : Overlap.Neighborhood.Prepared anchor first
      (fun index => neighborhood.refines_source.contains (firstInside index)))
    (secondPrepared : Overlap.Neighborhood.Prepared anchor second
      (fun index => neighborhood.refines_source.contains (secondInside index)))
    (bases : NamedEquivalent (Charts.Infinity.progressiveBase curve.toCurve first firstPrepared.apart).name
      (Charts.Infinity.progressiveBase curve.toCurve second secondPrepared.apart).name)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (Overlap.Neighborhood.parameters_equivalent_of_base curve sheet neighborhood first second
    (firstInside := firstInside) (secondInside := secondInside)
    firstPrepared secondPrepared bases).compare leftStart rightStart target positive

/-- Genus zero recovers its original infinity parameters using only equality of actual ordinary x programs. -/
private def linear_infinity_transition_request := infinity_transition_parameter_request linearCurve

/-- Degree two's original ordinary chart determines its infinity parameter across independent cache families. -/
private def quadratic_infinity_transition_request := infinity_transition_parameter_request quadraticCurve

/-- Degree four's original chart transition retains both parameter programs and their actual ordinary readings. -/
private def quartic_infinity_transition_request := infinity_transition_parameter_request quarticCurve

/-- Degree five's other coprime residue has the same actual ordinary-chart injectivity. -/
private def quintic_infinity_transition_request := infinity_transition_parameter_request quinticCurve

/-- Every actual punctured infinity x-jet carries a strictly positive signed rational planar determinant. -/
private def InfinityTransitionOrientation {sheets : Nat} (curve : Curve sheets) : Prop :=
  ∀ (sheet : Fin sheets) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint)
    (first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside)
    (second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside)
    (jet : Charts.Infinity.Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat),
      0 < Purelib.LinearAlgebra.Coordinates2.Matrix.determinant
        (jet.baseTrace_matrix firstNonzero secondNonzero index)

/-- The original punctured x-jet's retained nonzero slope supplies the full positive planar orientation claim. -/
private theorem infinity_transition_orientation {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint)
    (first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside)
    (second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside)
    (jet : Charts.Infinity.Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    0 < Purelib.LinearAlgebra.Coordinates2.Matrix.determinant
      (jet.baseTrace_matrix firstNonzero secondNonzero index) :=
  jet.baseTrace_matrix_determinant_positive firstNonzero secondNonzero index

/-- Genus zero's actual transition has the same positive planar orientation as the higher-degree charts. -/
private theorem linear_infinity_transition_orientation : InfinityTransitionOrientation linearCurve.toCurve :=
  infinity_transition_orientation linearCurve.toCurve

/-- Degree two retains the actual positive transition determinant at every finite jet stage. -/
private theorem quadratic_infinity_transition_orientation : InfinityTransitionOrientation quadraticCurve.toCurve :=
  infinity_transition_orientation quadraticCurve.toCurve

/-- Degree four's paired original inverse caches give a positive ordinary transition orientation. -/
private theorem quartic_infinity_transition_orientation : InfinityTransitionOrientation quarticCurve.toCurve :=
  infinity_transition_orientation quarticCurve.toCurve

/-- Degree five's other coprime residue preserves the same original tangent orientation. -/
private theorem quintic_infinity_transition_orientation : InfinityTransitionOrientation quinticCurve.toCurve :=
  infinity_transition_orientation quinticCurve.toCurve

/-- An original nonzero interior anchor constructs a retained inverse root bank and positive ordinary domain. -/
private def infinity_inverse_domain {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (point : Gaussian.Basic.Canonical)
    (strict : (curve.toCurve.infinityInverseCoordinates sheet).box.StrictContains point) (nonzero : point ≠ 0) :=
  let neighborhood := infinity_overlap_neighborhood curve.toCurve sheet point strict nonzero
  Overlap.Neighborhood.Inverse.withDomain (curve := curve) neighborhood

/-- Genus zero constructs the same retained inverse and positive ordinary parameter domain. -/
private def linear_infinity_inverse_domain := infinity_inverse_domain linearCurve

/-- Degree two retains the inverse root selected by its original infinity anchor. -/
private def quadratic_infinity_inverse_domain := infinity_inverse_domain quadraticCurve

/-- Degree four computes a positive x domain paying the original inverse root's reciprocal parameter region. -/
private def quartic_infinity_inverse_domain := infinity_inverse_domain quarticCurve

/-- Degree five's other coprime residue shares the same retained inverse construction. -/
private def quintic_infinity_inverse_domain := infinity_inverse_domain quinticCurve

/-- A contained ordinary input constructs the inverse parameter and compares its actual forward x reconstruction. -/
private def infinity_inverse_base_request {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical}
    {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
    {anchor : Overlap.AtPoint curve.toCurve sheet point pointInside nonzero}
    {neighborhood : Overlap.Neighborhood anchor}
    {inverse : Overlap.Neighborhood.Inverse neighborhood}
    (domain : Overlap.Neighborhood.Inverse.Domain inverse)
    (input : GeometricApproximation) (inside : ∀ index, domain.box.Contains (input.sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (domain.prepare input inside).base_equivalent.compare leftStart rightStart target positive

/-- The inverse request recovers an original parameter through the same actual ordinary x program and chart owner. -/
private def infinity_inverse_parameter_request {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical}
    {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
    {anchor : Overlap.AtPoint curve.toCurve sheet point pointInside nonzero}
    {neighborhood : Overlap.Neighborhood anchor}
    {inverse : Overlap.Neighborhood.Inverse neighborhood}
    (domain : Overlap.Neighborhood.Inverse.Domain inverse)
    (input : GeometricApproximation) (inside : ∀ index, domain.box.Contains (input.sample index))
    (original : GeometricApproximation) (originalInside : ∀ index, neighborhood.box.Contains (original.sample index))
    (originalCharts : Overlap.Neighborhood.Prepared anchor original
      (fun index => neighborhood.refines_source.contains (originalInside index)))
    (base : NamedEquivalent (Charts.Infinity.progressiveBase curve.toCurve original originalCharts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  ((domain.prepare input inside).parameter_equivalent original originalInside originalCharts base).compare
    leftStart rightStart target positive

/-- The computed inverse domain has positive radius, contains its original x observation and retains the anchor root. -/
private theorem infinity_transition_inverse_geometry {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical}
    {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
    {anchor : Overlap.AtPoint curve.toCurve sheet point pointInside nonzero}
    {neighborhood : Overlap.Neighborhood anchor}
    {inverse : Overlap.Neighborhood.Inverse neighborhood}
    (domain : Overlap.Neighborhood.Inverse.Domain inverse) :
    0 < domain.radius ∧ domain.box.Contains inverse.center ∧
      inverse.coordinates.inverse.state.box.StrictContains point :=
  ⟨domain.radius_positive, domain.center_inside, inverse.point_inside⟩

/-- The inverse's reconstructed y stream compares to the original ordinary cache on the same actual incoming x input. -/
private def infinity_inverse_value_request {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
    {point : Gaussian.Basic.Canonical}
    {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
    {anchor : Overlap.AtPoint curve.toCurve sheet point pointInside nonzero}
    {neighborhood : Overlap.Neighborhood anchor}
    {inverse : Overlap.Neighborhood.Inverse neighborhood}
    (domain : Overlap.Neighborhood.Inverse.Domain inverse)
    (input : GeometricApproximation) (inside : ∀ index, domain.box.Contains (input.sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (domain.prepare input inside).value_equivalent.compare leftStart rightStart target positive

/-- The finite actual affine boundary has the negative primitive-power winding for every original infinity owner. -/
private def InfinityBoundaryWinding {sheets : Nat} (curve : Curve sheets) : Prop :=
  ∀ (sheet : Fin sheets) (boundary : Charts.Infinity.Boundary curve sheet),
    Purelib.RationalFunctions.Winding.Box.Basic.rationalQuadrupledWinding
      (Dense.Gaussian.Constants.gaussianConstant 1) boundary.denominator boundary.box =
        -4 * (curve.infinityBasePower : Int)

/-- Original nonlinear reciprocal boundary edges carry the same checked winding at every sheet count. -/
private theorem infinity_boundary_winding {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (boundary : Charts.Infinity.Boundary curve sheet) :
    Purelib.RationalFunctions.Winding.Box.Basic.rationalQuadrupledWinding
      (Dense.Gaussian.Constants.gaussianConstant 1) boundary.denominator boundary.box =
        -4 * (curve.infinityBasePower : Int) := boundary.base_quadrupledWinding

/-- Genus zero retains the actual reciprocal cubic boundary and its signed winding. -/
private theorem linear_infinity_boundary_winding : InfinityBoundaryWinding linearCurve.toCurve :=
  infinity_boundary_winding linearCurve.toCurve

/-- Degree two's original infinity source has the same nonlinear boundary winding. -/
private theorem quadratic_infinity_boundary_winding : InfinityBoundaryWinding quadraticCurve.toCurve :=
  infinity_boundary_winding quadraticCurve.toCurve

/-- Degree four's actual reciprocal-power boundary retains its negative winding. -/
private theorem quartic_infinity_boundary_winding : InfinityBoundaryWinding quarticCurve.toCurve :=
  infinity_boundary_winding quarticCurve.toCurve

/-- Degree five's other coprime residue has the same oriented boundary claim. -/
private theorem quintic_infinity_boundary_winding : InfinityBoundaryWinding quinticCurve.toCurve :=
  infinity_boundary_winding quinticCurve.toCurve

/-- A boundary parameter constructs its original chart overlap with retained unit caches and radial clearance. -/
private def infinity_boundary_overlap_request {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    (boundary : Charts.Infinity.Boundary curve sheet) (point : Gaussian.Basic.Canonical)
    (onBoundary : Purelib.Geometry.Rational.Box.Boundary.OnBoxBoundary boundary.box point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (boundary.atPoint point onBoundary).overlap.sample_equivalent.compare leftStart rightStart target positive

/-- The curve and original infinity sheet construct both retained owner banks and their nonzero shared anchor. -/
private def infinity_owner_correspondence {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets) :=
  (Infinity.Attachment.OwnerCorrespondence.ofCurve curve sheet).val

/-- Genus zero constructs its original infinity-link owner correspondence without supplied matching certificates. -/
private def linear_infinity_owner_correspondence := infinity_owner_correspondence linearCurve

/-- Degree two constructs its original unit and affine owners on the retained common chart square. -/
private def quadratic_infinity_owner_correspondence := infinity_owner_correspondence quadraticCurve

/-- Degree four retains both actual root-program families and their original owner indices. -/
private def quartic_infinity_owner_correspondence := infinity_owner_correspondence quarticCurve

/-- Degree five constructs the same original infinity-owner correspondence for the other coprime residue. -/
private def quintic_infinity_owner_correspondence := infinity_owner_correspondence quinticCurve

/-- The retained matching compares actual original affine root programs to their original unit readings and y factor. -/
private def infinity_owner_reading_request {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (correspondence : Infinity.Attachment.OwnerCorrespondence curve sheet) (index : Fin sheets)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (correspondence.reading index).compare leftStart rightStart target positive

/-- The actual owner correspondence intertwines the original infinity vertex link and affine phase action. -/
private def InfinityOwnerLink {sheets : Nat} (curve : CoprimeCurve sheets) : Prop :=
  ∀ (sheet : Fin sheets) (correspondence : Infinity.Attachment.OwnerCorrespondence curve sheet)
    (index : Fin sheets),
    correspondence.matching.forward
      (curve.infinityLink.forward ((Infinity.Attachment.unitLabels correspondence.phase).forward index)) =
    (correspondence.coordinates.phasePermutation_of_loop correspondence.loop correspondence.unitOwners
      correspondence.nonzero correspondence.affineOwners).forward
      (correspondence.matching.forward
        ((Infinity.Attachment.unitLabels correspondence.phase).forward index))

/-- Each actual infinity-owner correspondence retains the original polygon link and complete affine root action. -/
private theorem infinity_owner_link {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (correspondence : Infinity.Attachment.OwnerCorrespondence curve sheet) (index : Fin sheets) :
    correspondence.matching.forward
      (curve.infinityLink.forward ((Infinity.Attachment.unitLabels correspondence.phase).forward index)) =
    (correspondence.coordinates.phasePermutation_of_loop correspondence.loop correspondence.unitOwners
      correspondence.nonzero correspondence.affineOwners).forward
      (correspondence.matching.forward
        ((Infinity.Attachment.unitLabels correspondence.phase).forward index)) := correspondence.link index

/-- Genus zero connects its actual affine owner action to the original infinity link. -/
private theorem linear_infinity_owner_link : InfinityOwnerLink linearCurve := infinity_owner_link linearCurve

/-- Degree two retains the original reverse-degree infinity link under its actual sheet correspondence. -/
private theorem quadratic_infinity_owner_link : InfinityOwnerLink quadraticCurve := infinity_owner_link quadraticCurve

/-- Degree four's original owner correspondence carries the same certified closing vertex link. -/
private theorem quartic_infinity_owner_link : InfinityOwnerLink quarticCurve := infinity_owner_link quarticCurve

/-- Degree five's other coprime residue connects the same actual root programs and original infinity vertex link. -/
private theorem quintic_infinity_owner_link : InfinityOwnerLink quinticCurve := infinity_owner_link quinticCurve

/-- The constructed owner anchor lies on its own retained positive parameter boundary. -/
private def infinity_anchored_boundary (curve : CoprimeCurve 3) (sheet : Fin 3) :=
  (Infinity.Attachment.OwnerCorrespondence.ofCurve curve sheet).boundary

/-- Genus zero places the computed original owner anchor on its actual parameter boundary. -/
private def linear_infinity_anchored_boundary := infinity_anchored_boundary linearCurve

/-- Degree two's same actual owner anchor determines its retained parameter boundary. -/
private def quadratic_infinity_anchored_boundary := infinity_anchored_boundary quadraticCurve

/-- Degree four retains the original inverse bank while choosing its owner-anchor boundary. -/
private def quartic_infinity_anchored_boundary := infinity_anchored_boundary quarticCurve

/-- Degree five's other coprime residue uses the same certified owner-anchor boundary constructor. -/
private def quintic_infinity_anchored_boundary := infinity_anchored_boundary quinticCurve

/-- The actual two-triangle parameter cap retains four ordered exterior edges and its one original seam. -/
private theorem infinity_cap_incidence {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    (boundary : Charts.Infinity.Boundary curve sheet) :
    boundary.cap.boundary = boundary.quadrilateral.boundary ∧
      boundary.cap.seams = [boundary.quadrilateral.diagonal] ∧
        boundary.cap.faceIndices = [(0 : Fin 2), (1 : Fin 2)] :=
  ⟨boundary.cap_boundary, boundary.cap_seams, boundary.cap_faces⟩

/-- Each actual cap face has strictly positive parameter orientation and every retained corner is on the boundary. -/
private theorem infinity_cap_geometry {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    (boundary : Charts.Infinity.Boundary curve sheet) (face : Fin 2) (vertex : Fin 4) :
    0 < boundary.faceArea face ∧
      Purelib.Geometry.Rational.Box.Boundary.OnBoxBoundary boundary.box (boundary.vertex vertex) :=
  ⟨boundary.faceArea_positive face, boundary.vertex_onBoundary vertex⟩

/-- The cap's original unit inverse caches certify their actual infinity equation at each retained vertex. -/
private def infinity_cap_vertex_request {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    (boundary : Charts.Infinity.Boundary curve sheet) (vertex : Fin 4)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (boundary.vertex_equation vertex).compare leftStart rightStart target positive

/-- The same constructed infinity cap supplies a positive original ordinary overlap at every retained corner. -/
private def infinity_cap_corner_collar (curve : CoprimeCurve 3) (sheet : Fin 3) (vertex : Fin 4) :=
  let retained := (Infinity.Attachment.OwnerCorrespondence.ofCurve curve sheet).boundary
  retained.val.collar retained.property.2.2 (retained.val.vertex vertex) (retained.val.vertex_onBoundary vertex)

/-- Genus zero constructs positive collars on the actual retained cap boundary. -/
private def linear_infinity_cap_corner_collar := infinity_cap_corner_collar linearCurve

/-- Degree two constructs its original ordinary owner on each actual infinity cap corner. -/
private def quadratic_infinity_cap_corner_collar := infinity_cap_corner_collar quadraticCurve

/-- Degree four retains both original coordinate banks in each positive cap overlap. -/
private def quartic_infinity_cap_corner_collar := infinity_cap_corner_collar quarticCurve

/-- Degree five's other coprime residue constructs the same positive cap overlaps. -/
private def quintic_infinity_cap_corner_collar := infinity_cap_corner_collar quinticCurve

/-- The curve constructs a finite collar of its original owner-anchor boundary without supplied geometric data. -/
private def infinity_boundary_collar (curve : CoprimeCurve 3) (sheet : Fin 3) :
    (boundary : Charts.Infinity.Boundary curve.toCurve sheet) × boundary.Collar :=
  let retained := (Infinity.Attachment.OwnerCorrespondence.ofCurve curve sheet).boundary
  ⟨retained.val, Charts.Infinity.Boundary.Collar.ofBoundary retained.val retained.property.2.2⟩

/-- Genus zero constructs the same finite whole-boundary collar. -/
private def linear_infinity_boundary_collar := infinity_boundary_collar linearCurve

/-- Degree two covers its actual infinity attachment with four retained positive-width strips. -/
private def quadratic_infinity_boundary_collar := infinity_boundary_collar quadraticCurve

/-- Degree four retains the original unit bank throughout its finite boundary collar. -/
private def quartic_infinity_boundary_collar := infinity_boundary_collar quarticCurve

/-- Degree five's other coprime residue constructs the same finite whole-boundary collar. -/
private def quintic_infinity_boundary_collar := infinity_boundary_collar quinticCurve

/-- Every actual boundary point has a computably selected interior strip, including corners. -/
private def infinity_boundary_collar_location {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {boundary : Charts.Infinity.Boundary curve sheet} (collar : boundary.Collar)
    (point : Gaussian.Basic.Canonical)
    (onBoundary : Purelib.Geometry.Rational.Box.Boundary.OnBoxBoundary boundary.box point) :
    { index : Fin 4 // (collar.box index).StrictContains point } := collar.locate point onBoundary

/-- Whole strips retain proper geometry, strict source containment and one uniform positive parameter floor. -/
private theorem infinity_boundary_collar_geometry {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {boundary : Charts.Infinity.Boundary curve sheet} (collar : boundary.Collar) (index : Fin 4)
    {point : Gaussian.Basic.Canonical} (inside : (collar.box index).Contains point) :
    (collar.box index).Proper ∧ (curve.infinityInverseCoordinates sheet).box.StrictContains point ∧
      collar.geometry.neck ^ 2 ≤ Gaussian.Norm.Basic.normSq point ∧ point ≠ 0 :=
  ⟨collar.box_proper index, collar.source_strict index inside,
    collar.parameter_lower index inside, collar.parameter_nonzero index inside⟩

/-- Every contained collar stream constructs both actual affine channels and their curve-equation request. -/
private def infinity_boundary_collar_equation_request {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {boundary : Charts.Infinity.Boundary curve sheet} (collar : boundary.Collar) (index : Fin 4)
    (input : Purelib.Approximation.Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ position, (collar.box index).Contains (input.sample position))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let prepared := collar.prepare index input inside
  prepared.equation.compare leftStart rightStart target positive

/-- All actual annular faces are positive and retain the complete annulus and filled-cap seam counts. -/
private theorem infinity_collar_mesh_geometry {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {boundary : Charts.Infinity.Boundary curve sheet} (collar : boundary.Collar) (face : Fin 8) :
    0 < collar.geometry.faceArea face ∧ collar.mesh.internalEdges.length = 8 ∧
      collar.filledMesh.internalEdges.length = 13 :=
  ⟨collar.geometry.faceArea_positive face, collar.geometry.mesh_internalCount,
    collar.geometry.filledMesh_internalCount⟩

/-- Both original cap faces and their original corner bank remain reachable in the filled infinity mesh. -/
private theorem infinity_collar_mesh_cap {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
    {boundary : Charts.Infinity.Boundary curve sheet} (collar : boundary.Collar) (face : Fin 2) :
    collar.filledMesh.faces (Charts.Infinity.Boundary.Collar.capFaceIndex face) =
      VertexSewing.OrientedTriangle.map
        Rational.Box.Square.Collar.innerIndex (boundary.face face) := collar.filledMesh_cap face

/-- Construct every annular seam and original cap attachment from the actual curve at any retained side parameter. -/
private def infinity_collar_sewing (curve : CoprimeCurve 3) (sheet : Fin 3) (seam : Fin 8) (capEdge : Fin 4)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :=
  let retained := infinity_boundary_collar curve sheet
  (retained.2.prepareSeam seam parameter inside, retained.2.prepareCapSeam capEdge parameter inside)

/-- Genus zero constructs the actual cap attachments and whole annular seam comparisons. -/
private def linear_infinity_collar_sewing := infinity_collar_sewing linearCurve

/-- Degree two constructs the same actual infinity sewing for every retained seam and side parameter. -/
private def quadratic_infinity_collar_sewing := infinity_collar_sewing quadraticCurve

/-- Degree four's same original unit bank supplies its complete cap and annulus seam programs. -/
private def quartic_infinity_collar_sewing := infinity_collar_sewing quarticCurve

/-- Degree five's other coprime residue constructs the same actual cap and annulus sewing. -/
private def quintic_infinity_collar_sewing := infinity_collar_sewing quinticCurve

end

end

end

end TestPurelib.Curves.Superelliptic.Inputs
