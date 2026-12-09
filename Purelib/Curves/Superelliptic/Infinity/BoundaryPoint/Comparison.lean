module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations.SourceComparison
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Signed image comparison at the selected boundary point

The original signed comparison identifies a selected label and its typed component/native
position. The value program compares its physical reading with the same stored affine image.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace Compared

/-- Read the selected original component occurrence of the actual signed comparison.

The reciprocal case retains its selected component and original singleton
local position. The higher case reads the original complete matching's
selected component/native position. Neither case infers continuation.
-/
@[expose] def position {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    Position prepared.components.decomposition :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        Compared (point := point) roots inputs matched readings → Position prepared.components.decomposition) roots
    (fun linear _inputs _matched compared =>
      reciprocalPosition (prepared := prepared) linear.1
        (FibreMatchingAt.SignedComparison.choice compared).index)
    (fun _original _inputs _matched compared => SourceComparison.position compared)
    inputs matched compared

/-- Read the actual signed comparison's component key from its retained position. -/
@[expose] def component {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    Fin prepared.components.components.length := (position compared).1

/-- Read the actual retained source label of the signed matching branch. -/
@[expose] def label {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) : Matching.Label roots :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        Compared (point := point) roots inputs matched readings → Matching.Label roots) roots
    (fun _linear _inputs _matched compared =>
      (FibreMatchingAt.SignedComparison.choice compared).index)
    (fun _original _inputs _matched compared =>
      (ParameterRoots.FibreMatchingAt.SignedComparison.choice compared).index)
    inputs matched compared

/-- The original signed choice selects that same retained branch position. -/
theorem position_selected {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    Matching.position matched (label compared) = position compared :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        (compared : Compared (point := point) roots inputs matched readings) →
          Matching.position matched (label compared) = position compared) roots
    (fun _linear _inputs _matched _compared => rfl)
    (fun _original _inputs _matched compared => (SourceComparison.position_selected compared).symm)
    inputs matched compared

/-- Read the original image-to-physical y comparison at the same selected branch label. -/
def value {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    NamedEquivalent (Matching.get matched (label compared)).image.val.2.name
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
        readings).toApproximation.toNamed :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        (compared : Compared (point := point) roots inputs matched readings) →
          NamedEquivalent (Matching.get matched (label compared)).image.val.2.name
            (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
              readings).toApproximation.toNamed) roots
    (fun _linear _inputs _matched compared =>
      FibreMatchingAt.SignedComparison.value compared)
    (fun _original _inputs _matched compared =>
      ParameterRoots.FibreMatchingAt.SignedComparison.value compared)
    inputs matched compared

end Compared

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
