module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Gaussian.Geometric.Zero
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Original inverse-power samples of a retained signed rim point -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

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

/-- Read the geometric error scale of the original paired affine base samples. -/
@[expose] public def boundaryBaseErrorScale
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) : Rational :=
  let position := Matching.position entry.matched entry.label
  let index := Roots.nativeIndex entry.roots position.1 position.2
  let original := Inputs.parameter entry.inputs index
  (progressiveBaseSamples curve original (Inputs.apart entry.inputs index)).errorScale

set_option cleanup.letToHave false in
/-- The native rim parameter has its original lower floor and a base error at every original stage.

The same signed matching lookup supplies the parameter, its apartness and
its affine base name. The original ambient box supplies the common floor.
The base name agrees with the exact ordinary point at the retained clock.
The geometric quarter tail pays the difference between an early
observation and its later comparison.
-/
public theorem boundaryParameter_base_error
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    let lower := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    0 < lower ∧ lower ≤ normSq (entry.boundaryParameter.sample stage) ∧
      normSq (((entry.boundaryParameter.sample stage) ^ curve.infinityBasePower)⁻¹ - entry.point.val) ≤
        quarterRadius (2 * (entry.boundaryBaseErrorScale + 1)) stage := by
  intro lower
  let position := Matching.position entry.matched entry.label
  let index := Roots.nativeIndex entry.roots position.1 position.2
  let original := Inputs.parameter entry.inputs index
  let apart := Inputs.apart entry.inputs index
  let base := progressiveBaseSamples curve original apart
  let actual := Matching.get entry.matched entry.label
  have imageRead : actual.image.val.1.name =
      (baseOfParameter curve (original.prepared apart) (original.preparedApart apart)).name :=
    congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) actual.image.property
  let same := (preparedBase_equivalent curve original apart).symm.trans
    (actual.baseEquivalent.transport imageRead rfl)
  have bound := base.geometric_exact_bound entry.point.val same stage
  have read : base.sample stage = ((entry.boundaryParameter.sample stage) ^ curve.infinityBasePower)⁻¹ :=
    progressiveBaseSamples_sample curve original apart stage
  have upper := saved.occurrences.upper_positive source endpoint
  have positive := Purelib.Data.Rat.Fraction.Order.Field.inv_pos_direct upper
  have lowerPositive : 0 < lower :=
    Purelib.Data.Rat.Fraction.Order.Basic.lt_min (by decide)
      (Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct positive (by decide))
  have reciprocalLower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq entry.point.val⁻¹ :=
    (congrArg (fun value : Canonical => saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq value⁻¹)
      entry.point.property.1).mpr (saved.occurrences.reciprocal_lower source endpoint.inside)
  have paid := Inputs.sample_lower_of_parameter_floor entry.inputs _ reciprocalLower index stage
  exact ⟨lowerPositive, paid,
    (congrArg (fun value : Canonical => normSq (value - entry.point.val)) read).symm.trans_le bound⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
