module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.InfinityRadial
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Exact affine base images of native radial points inside the infinity disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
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

/-- Pay the affine base of a retained native radial point and certify its exact exterior value.

The clock lies strictly inside the radius, and the supplied parameter is the
actual interpolated program. The original selected parameter's lower floor
pays apartness. The same original paired rim sample supplies the exact base
value on the ordinary frame before scaling it by the reciprocal clock power.
-/
public def radialBaseImage
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : Rational) (inside : 0 < clock ∧ clock < 1)
    (parameter : {value : GeometricApproximation // value = entry.radialParameter clock}) :
    (point : {value : Canonical // value = Scale.scale (clock ^ curve.infinityBasePower)⁻¹ entry.point.val ∧
      ¬ saved.framed.bank.ambient.Contains value}) ×
      (apart : PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process) ×
        NamedEquivalent (progressiveBase curve parameter.val apart).name
          (CoherentNamed.Coherence.exact point.val).name := by
  let label := entry.label
  let position := Matching.position entry.matched label
  let index := Roots.nativeIndex entry.roots position.1 position.2
  let original := Inputs.parameter entry.inputs index
  let originalApart := Inputs.apart entry.inputs index
  let actual := Matching.get entry.matched label
  let scale := clock ^ curve.infinityBasePower
  let coefficient : Canonical := ⟨scale⁻¹, 0⟩
  let exactCoefficient := GeometricApproximation.exact coefficient
  let point := Scale.scale scale⁻¹ entry.point.val
  have pointRead := saved.occurrences.point_boundary source endpoint.inside
  have rim : Box.Boundary.OnBoxBoundary saved.framed.bank.ambient entry.point.val :=
    Eq.mpr (congrArg (Box.Boundary.OnBoxBoundary saved.framed.bank.ambient) entry.point.property.1) pointRead
  have scaleBounds := BranchGrid.radialPower_inside curve clock inside
  have exterior : ¬ saved.framed.bank.ambient.Contains point :=
    saved.framed.bank.scaledBase_outside entry.point.val rim scale scaleBounds.1 scaleBounds.2
  have scaled (stage : Nat) : parameter.val.sample stage = Scale.scale clock (original.sample stage) :=
    (congrArg (fun value : GeometricApproximation => value.sample stage) parameter.property).trans
      (entry.radialParameter_scale_sample clock stage)
  let floor := clock ^ 2 * originalApart.lowerSq
  have floorPositive : 0 < floor := mul_pos_direct (pow_pos_direct inside.1 2) originalApart.positive
  have lower (stage : Nat) : floor ≤ Data.Gaussian.Norm.Basic.normSq (parameter.val.sample stage) := by
    rw [scaled stage, Scale.normSq_scale]
    exact mul_le_mul_of_nonneg_left_direct (original.sample_lower originalApart stage)
      (pow_nonneg_direct inside.1.le 2)
  let apart := parameter.val.possibleApart floor floorPositive lower
  let originalBase := progressiveBaseSamples curve original originalApart
  let radialBase := progressiveBaseSamples curve parameter.val apart
  have read (stage : Nat) : radialBase.sample stage = (exactCoefficient.sample stage) * originalBase.sample stage :=
    (progressiveBaseSamples_sample curve parameter.val apart stage).trans
      ((congrArg (fun value : Canonical => (value ^ curve.infinityBasePower)⁻¹) (scaled stage)).trans
        ((BranchGrid.radialInversePower curve (original.sample stage)
          (original.sample_nonzero originalApart stage) clock inside.1).trans
          ((Scale.scalar_mul_eq_scale scale⁻¹ _).symm.trans
            (congrArg (fun value => coefficient * value) (progressiveBaseSamples_sample curve original
              originalApart stage).symm))))
  let namedProduct := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    exactCoefficient.toApproximation originalBase.toApproximation radialBase.toApproximation read
  have imageRead : actual.image.val.1.name = (progressiveBase curve original originalApart).name :=
    congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) actual.image.property
  let originalRead := (progressiveBase_equivalent curve original originalApart).symm.trans
    (actual.baseEquivalent.transport imageRead rfl)
  let x := CoherentNamed.ofApproximation originalBase.toApproximation
  let c := CoherentNamed.ofApproximation exactCoefficient.toApproximation
  let productRead := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    c (CoherentNamed.Coherence.exact coefficient) x (CoherentNamed.Coherence.exact entry.point.val)
    (Geometric.Coherent.Comparison.exact_agreesWith coefficient exactCoefficient (fun _ => rfl)).symm originalRead
  let exactRead := Name.Coherent.Exact.Arithmetic.exact_mul coefficient entry.point.val
  let exactPoint := exactRead.transport rfl
    (congrArg (fun value => (CoherentNamed.Coherence.exact value).name) (Scale.scalar_mul_eq_scale scale⁻¹ _))
  let compared := (progressiveBase_equivalent curve parameter.val apart).trans
    (namedProduct.symm.trans (productRead.trans exactPoint))
  exact ⟨⟨point, ⟨rfl, exterior⟩⟩, apart, compared⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
