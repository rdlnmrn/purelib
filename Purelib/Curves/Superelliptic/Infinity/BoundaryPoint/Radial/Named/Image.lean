module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Scale
import Purelib.Tactic.Ring

/-! # Affine base name on the exact original infinity ray -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation PositivePowerRoot)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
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

/-- The affine query is nonzero whenever a nonzero rim point lies on its scaled ray. -/
private theorem ray_query_nonzero (rim query : Canonical) (factor : Rational) (nonzero : rim ≠ 0)
    (ray : rim = Scale.scale factor query) : query ≠ 0 := by
  intro zero
  have read : rim = RationalEmbedding.realPoint factor * query :=
    ray.trans (Scale.scalar_mul_eq_scale factor query).symm
  exact nonzero (read.trans ((congrArg (fun point : Canonical => RationalEmbedding.realPoint factor * point)
    zero).trans (Basic.mul_zero _)))

/-- The original ray factor carries the rim reciprocal to the affine query reciprocal. -/
private theorem ray_inverse (rim query : Canonical) (factor : Rational) (nonzero : rim ≠ 0)
    (ray : rim = Scale.scale factor query) :
    RationalEmbedding.realPoint factor * rim⁻¹ = query⁻¹ := by
  have queryNonzero := ray_query_nonzero rim query factor nonzero ray
  have read : RationalEmbedding.realPoint factor * query = rim :=
    (Scale.scalar_mul_eq_scale factor query).trans ray.symm
  apply Field.mul_right_cancel_of_ne queryNonzero
  calc
    (RationalEmbedding.realPoint factor * rim⁻¹) * query =
        rim⁻¹ * (RationalEmbedding.realPoint factor * query) := by ring1
    _ = rim⁻¹ * rim := congrArg (rim⁻¹ * ·) read
    _ = 1 := Canonical.inv_mul_cancel rim nonzero
    _ = query⁻¹ * query := (Canonical.inv_mul_cancel query queryNonzero).symm

/-- The existing repeated quotient reads an exact affine coordinate from the actual parameter power.

Both names cancel through the original prepared parameter, using its own
whole-ball apartness. The exact coefficient comparison supplies the
clearing identity at the unchanged finite exponent.
-/
private def inversePower_eq (parameter : CoherentNamed) (apart : Named.Apart parameter.name)
    (degree : Nat) (query : Canonical) (nonzero : query ≠ 0)
    (power : Provenance.Power.PowerIdentity parameter degree query⁻¹) :
    NamedEquivalent (CoherentNamed.divPower (CoherentNamed.Coherence.exact 1) parameter apart degree).name
      (CoherentNamed.Coherence.exact query).name := by
  let original := CoherentNamed.Coherence.exact query
  let one := CoherentNamed.Coherence.exact 1
  let inverse := CoherentNamed.divPower one parameter apart degree
  let namedPower := Name.Coherent.Power.namedPower parameter degree
  have cleared := (Congruence.coherentMul_respects original original namedPower
    (CoherentNamed.Coherence.exact query⁻¹) (NamedEquivalent.refl _) power).trans
      (Name.Coherent.Exact.Arithmetic.exact_mul query query⁻¹)
  have scalar : NamedEquivalent (CoherentNamed.mul original namedPower).name one.name :=
    cleared.transport rfl (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
      (Canonical.mul_inv_cancel query nonzero))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right parameter inverse original apart degree
    ((CoherentNamed.divPower.mul_cancel one parameter apart degree).trans scalar.symm)

/-- The named radial parameter has the exact affine inverse-power image on the same original ray.

The supplied rim point fixes the original component and parameter owner.
Its saved root equation and the positive clock's exact ray-factor power
pay the named product. The affine name uses the same prepared stream
and original divided base exponent.
-/
public def namedRadialBase_equivalent {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor)
    (parameter : {value : GeometricApproximation // value = entry.namedRadialParameter clock})
    (apart : PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process)
    (query : Canonical)
    (ray : (saved.occurrences.get source).point endpoint.parameter = Scale.scale factor query) :
    NamedEquivalent (progressiveBase curve parameter.val apart).name (CoherentNamed.Coherence.exact query).name := by
  let clockName := CoherentNamed.ofApproximation clock.val.geometric.toApproximation
  let rimName := CoherentNamed.ofApproximation entry.boundaryParameter.toApproximation
  let original := parameter.val.prepared apart
  let product := CoherentNamed.mul clockName rimName
  have productRead : NamedEquivalent product.name parameter.val.toApproximation.toNamed :=
    Geometric.Coherent.Comparison.mul_agreesWith clockName rimName clock.val.geometric entry.boundaryParameter
      parameter.val (NamedEquivalent.refl _) (NamedEquivalent.refl _) (fun stage =>
        (congrArg (fun value : GeometricApproximation => value.sample stage) parameter.property).trans
          (entry.namedRadialParameter_mul_sample clock stage))
  have parameterRead : NamedEquivalent original.name product.name :=
    (parameter.val.preparedEquivalent apart).symm.trans productRead.symm
  let position := Matching.position entry.matched entry.label
  let index := Roots.nativeIndex entry.roots position.1 position.2
  have rimRead : entry.cacheHeader.parameter index = entry.boundaryParameter :=
    entry.cacheHeader.parameter_eq_input index
  have rimEquation : Provenance.Power.PowerIdentity rimName entry.roots.degree.val.value entry.point.val⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun value : GeometricApproximation =>
        (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation value.toApproximation)
          entry.roots.degree.val.value).name) rimRead)
      rfl (entry.cacheHeader.parameter_equation index)
  have productEquation := Provenance.Power.PowerIdentity.mul_of_value
    (⟨product, rfl⟩ : {value : CoherentNamed // value = CoherentNamed.mul clockName rimName})
    clock.val.equation rimEquation
  have sourceRay := entry.point.property.1.trans ray
  have rimNonzero := (payment.reciprocal_bound entry.point.property.2).1
  have queryNonzero := ray_query_nonzero entry.point.val query factor rimNonzero sourceRay
  have sourceRead := ray_inverse entry.point.val query factor rimNonzero sourceRay
  have preparedEquation := (Name.Coherent.Power.namedPower_respects original product parameterRead
    entry.roots.degree.val.value).trans productEquation
  have finalEquation : Provenance.Power.PowerIdentity original curve.infinityBasePower query⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun degree : Nat => (Name.Coherent.Power.namedPower original degree).name)
        entry.roots.degree.property)
      (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name) sourceRead)
      preparedEquation
  exact (preparedBase_equivalent curve parameter.val apart).symm.trans
    (inversePower_eq original (parameter.val.preparedApart apart) curve.infinityBasePower query
      queryNonzero finalEquation)

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
