module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
public import Purelib.Curves.Superelliptic.Infinity.Sampling
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Normalization comparisons at retained point requests

The two programs use the original raw and moving-output requests.
Their independently selected stages retain the same isolation gap.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)

namespace ComponentPoint

/-- One retained Point's normalization comparison at its actual sampling and moving-output requests.

The same saved numerator and unit-power programs retain the sampling stage,
the component's original output request, and the original squared gap target.
The view adds no data, preparation or payment.
-/
@[expose] def NormalizationComparison
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (movement : PowerPayments powers movementStart)
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) : Type :=
  Comparison entry.program.toApproximation entry.unitPower.toApproximation sampling.stage
    (movement.outputRequest entry.component).stage (sampling.gap.val / 64)

namespace NormalizationComparison

/-- Read the identical original selected raw index with an explicit scalar result type. -/
@[expose] def leftIndex
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {movement : PowerPayments powers movementStart}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
    (comparison : NormalizationComparison sampling movement entry) : Nat :=
  Equivalence.Comparison.leftIndex comparison

/-- Read the identical original selected unit index with an explicit scalar result type. -/
@[expose] def rightIndex
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {movement : PowerPayments powers movementStart}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
    (comparison : NormalizationComparison sampling movement entry) : Nat :=
  Equivalence.Comparison.rightIndex comparison

/-- The same selected raw index pays the original sampling floor. -/
theorem left_ge
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {movement : PowerPayments powers movementStart}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
    (comparison : NormalizationComparison sampling movement entry) :
    sampling.stage ≤ leftIndex comparison :=
  Equivalence.Comparison.left_ge comparison

/-- The same selected unit index pays the retained component's original output request. -/
theorem outputPaid
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {movement : PowerPayments powers movementStart}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
    (comparison : NormalizationComparison sampling movement entry) :
    PowerPayments.OutputPaid movement entry.component (rightIndex comparison) :=
  Equivalence.Comparison.right_ge comparison

/-- The retained comparison bounds the same Point's two geometric readings at independent later indices.

The original ordinary comparison keeps its two computed indices and all-later
certificate. Scalar sample readbacks transport only the displayed readings;
neither approximation program nor its numerical cache is reconstructed.
-/
theorem close
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {movement : PowerPayments powers movementStart}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
    (comparison : NormalizationComparison sampling movement entry)
    {rawIndex unitIndex : Nat}
    (rawLater : leftIndex comparison ≤ rawIndex) (unitLater : rightIndex comparison ≤ unitIndex) :
    normSq (entry.program.sample rawIndex - entry.unitPower.sample unitIndex) < sampling.gap.val / 64 := by
  have rawRead := GeometricApproximation.toApproximation_sample entry.program rawIndex
  have unitRead := GeometricApproximation.toApproximation_sample entry.unitPower unitIndex
  have displacementRead := congrArg normSq
    (congrArg₂ (fun raw unit : Canonical => raw - unit) rawRead unitRead)
  exact Eq.mp (congrArg (fun value : Rational => value < sampling.gap.val / 64) displacementRead)
    (Equivalence.Comparison.close (leftLater := rawIndex) (rightLater := unitIndex)
      comparison rawLater unitLater)

end NormalizationComparison

end ComponentPoint

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
