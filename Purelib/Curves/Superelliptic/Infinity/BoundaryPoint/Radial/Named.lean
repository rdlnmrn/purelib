module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Approximation.Gaussian.Geometric.PositivePowerRoot
import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching

/-! # Positive named radial clocks on the original signed infinity parameter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation PositivePowerRoot)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- The positive root clock of the selected component's original base power.

The root's real samples stay at most one. Its original named power
equation relates the clock to the exact supplied affine ray factor.
-/
@[expose] public def RadialClock
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (factor : Rational) : Type :=
  {clock : PositivePowerRoot factor entry.roots.degree.val // ∀ stage, (clock.geometric.sample stage).re ≤ 1}

/-- Prepare the original positive root once for the exact rational affine ray factor. -/
public def prepareRadialClock
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (factor : Rational) (positive : 0 < factor) (bounded : factor ≤ 1) : entry.RadialClock factor :=
  let clock := PositivePowerRoot.prepare factor positive entry.roots.degree.val
  ⟨clock, PositivePowerRoot.prepare_sample_le_one factor positive bounded entry.roots.degree.val⟩

/-- The positive root's geometric sample is precisely the real embedding of its actual clock reading. -/
private theorem clockSample_real {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) (stage : Nat) :
    clock.val.geometric.sample stage = RationalEmbedding.realPoint (clock.val.geometric.sample stage).re := by
  apply Canonical.ext
  · rfl
  · exact clock.val.sample_real stage

/-- Scale the exact original rim parameter program by the supplied named radial clock.

The selected rim and its positive real clock are existing geometric
programs. One multiplication retains their original sample callbacks.
-/
public def namedRadialParameter {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) : GeometricApproximation :=
  clock.val.geometric.mul entry.boundaryParameter

/-- The named radial program reads the exact product of its original clock and rim samples. -/
public theorem namedRadialParameter_mul_sample {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) (stage : Nat) :
    (entry.namedRadialParameter clock).sample stage =
      clock.val.geometric.sample stage * entry.boundaryParameter.sample stage :=
  GeometricApproximation.mul_sample _ _ stage

/-- Each named parameter sample reads the original rational radial parameter at the same clock sample. -/
public theorem namedRadialParameter_sample {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) (stage : Nat) :
    (entry.namedRadialParameter clock).sample stage =
      (entry.radialParameter (clock.val.geometric.sample stage).re).sample stage := by
  exact (entry.namedRadialParameter_mul_sample clock stage).trans
    ((congrArg (· * entry.boundaryParameter.sample stage) (clockSample_real entry clock stage)).trans
      ((Scale.scalar_mul_eq_scale _ _).trans (entry.radialParameter_scale_sample _ stage).symm))

/-- The entire named radial parameter stays in the original inverse chart's box. -/
public theorem namedRadialParameter_inside {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) (stage : Nat) :
    (charts.coordinates entry.component).box.Contains ((entry.namedRadialParameter clock).sample stage) := by
  let t := (clock.val.geometric.sample stage).re
  have inside : 0 ≤ t ∧ t ≤ 1 := ⟨clock.val.lower_pos.le.trans (clock.val.sample_lower stage), clock.property stage⟩
  exact Eq.mpr (congrArg (charts.coordinates entry.component).box.Contains
    (entry.namedRadialParameter_sample clock stage)) (entry.radialParameter_inside t inside stage)

/-- The same named parameter has positive candidate quadrance from its clock and original rim.

The supplied stream is retained. The two original sample floors are
multiplied, allowing the same stream to enter the existing apartification.
-/
public def namedRadialParameter_apart {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor)
    (parameter : {value : GeometricApproximation // value = entry.namedRadialParameter clock}) :
    PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process := by
  let position := Matching.position entry.matched entry.label
  let index := Roots.nativeIndex entry.roots position.1 position.2
  let rimApart := Inputs.apart entry.inputs index
  let threshold := clock.val.lower ^ 2 * rimApart.lowerSq
  have positive : 0 < threshold :=
    Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct clock.val.lower_pos 2) rimApart.positive
  refine parameter.val.possibleApart threshold positive (fun stage => ?_)
  have same := congrArg (fun value : GeometricApproximation => value.sample stage) parameter.property
  have reading := entry.namedRadialParameter_mul_sample clock stage
  have clockBound : clock.val.lower ^ 2 ≤ Norm.Basic.normSq (clock.val.geometric.sample stage) :=
    (Arithmetic.pow_le_pow_direct clock.val.lower_pos.le (clock.val.sample_lower stage) 2).trans_eq
      ((congrArg Norm.Basic.normSq (clockSample_real entry clock stage)).trans
        (RationalEmbedding.normSq_realPoint _)).symm
  have rimBound : rimApart.lowerSq ≤ Norm.Basic.normSq (entry.boundaryParameter.sample stage) :=
    entry.boundaryParameter.sample_lower rimApart stage
  exact (Arithmetic.mul_le_mul_direct clockBound rimBound rimApart.positive.le
    (Norm.Basic.normSq_nonneg _)).trans_eq
      ((Norm.Basic.normSq_mul _ _).symm.trans (congrArg Norm.Basic.normSq (same.trans reading).symm))

/-- Prepare the original component inverse input using the supplied positive named radial clock.

The interpolated stream is materialized once. Its original sample box
and apartness are retained independently, and the same stream enters
the exact component's inverse preparation.
-/
public def prepareNamedRadialInterior {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) :
    (parameter : {value : GeometricApproximation // value = entry.namedRadialParameter clock}) ×
      PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process ×
      Coordinates.Progressive.InputPreparation (charts.coordinates entry.component) parameter.val (fun stage =>
        Eq.mpr (congrArg (fun value : GeometricApproximation =>
          (charts.coordinates entry.component).box.Contains (value.sample stage)) parameter.property)
          (entry.namedRadialParameter_inside clock stage)) :=
  let parameter := entry.namedRadialParameter clock
  let component := entry.component
  let actual := charts.realization component
  let polynomial := retained.polynomial
  let samples := Coordinates.Progressive.prepareInput polynomial.val polynomial.property curve.rootDegree
    charts.site.val actual.val.1 (charts.coordinates component) parameter (entry.namedRadialParameter_inside clock)
  ⟨⟨parameter, rfl⟩, entry.namedRadialParameter_apart clock ⟨parameter, rfl⟩, samples⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
