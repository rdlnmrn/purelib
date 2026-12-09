module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Radius
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # A common primitive ceiling before choosing the native infinity rim -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}

/-- The maximum of the original component primitive ceilings at the chosen model stage.

This finite bound uses the same reciprocal seed boxes and full mixed
primitive models. Its inputs precede the outer-radius choice, projected
rim subdivision, and native observation clock.
-/
public def stagePrimitiveCeiling (retained : ReciprocalPreparation charts rows start) (modelStage : Nat) : Rational :=
  maximum fun chart => denseLipschitzBound (retained.prepareMixed chart modelStage).primitive.value
    (retained.seed chart).domain

/-- The common primitive ceiling includes zero. -/
public theorem stagePrimitiveCeiling_nonnegative
    (retained : ReciprocalPreparation charts rows start) (modelStage : Nat) :
    0 ≤ retained.stagePrimitiveCeiling modelStage :=
  maximum_nonnegative _

/-- Any nonnegative upper bound on every component's mixed primitive Lipschitz bound bounds `stagePrimitiveCeiling`. -/
public theorem stagePrimitiveCeiling_le (retained : ReciprocalPreparation charts rows start)
    (modelStage : Nat) {bound : Rational} (nonneg : 0 ≤ bound)
    (pointwise : ∀ chart, denseLipschitzBound (retained.prepareMixed chart modelStage).primitive.value
      (retained.seed chart).domain ≤ bound) :
    retained.stagePrimitiveCeiling modelStage ≤ bound :=
  Purelib.Algebra.FiniteSum.Fin.Rational.maximum_le _ nonneg pointwise

namespace DiskRimPreparation

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

set_option cleanup.letToHave false in
/-- The held disk model has the pre-mesh ceiling at its actual model stage. -/
public theorem primitiveLipschitzBound_le_stageCeiling
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    saved.primitiveLipschitzBound ≤ retained.stagePrimitiveCeiling modelStage := by
  let bound (model : retained.Mixed chart modelStage) : Rational :=
    denseLipschitzBound model.primitive.value (retained.seed chart).domain
  exact (congrArg bound saved.2.2.1.1.property).trans_le (le_maximum _ chart)

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
