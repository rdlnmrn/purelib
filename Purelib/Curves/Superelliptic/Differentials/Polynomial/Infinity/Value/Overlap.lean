module

import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Value.Affine
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Value
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-! # Mixed coefficients at the retained ordinary infinity overlap -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows.Value

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed sumNamed_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric (exact_equivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)
open Charts.Infinity

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : RootProducts.ComponentCoordinates products}
  {component : Fin products.components.components.length}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {weighted : rows.InfinityRows}
  {point : Canonical} {inside : (charts.coordinates component).box.Contains point}
  {nonzero : point ≠ 0}

/-- The saved infinity coefficient agrees with the original ordinary overlap coefficient times its base derivative.

The two coefficient names consume the retained coordinate programs of the
same nonzero infinity point. Both denominator floors act directly on
their original caches, and the ordinary base uses the cache's own input tail.
-/
public def equivalent_overlap
    (prepared : Overlap.AtPoint.PreparedCoordinates curve (charts.coordinates component) point inside nonzero)
    (unitFloor : ValuePreparation (charts.coordinates component))
    (ordinaryFloor : ValuePreparation prepared.2.ordinary.val)
    (value : weighted.Value point (unitFloor.value prepared.1) (unitFloor.apart prepared.1)) :
    let baseName := CoherentNamed.ofApproximation (prepared.2.base.val.tail prepared.2.floor).toApproximation
    let root := ordinaryFloor.value prepared.2.overlap.2.2.val
    let apart := ordinaryFloor.apart prepared.2.overlap.2.2.val
    let derivative := Coherence.exact (-(curve.infinityBasePower : Canonical) *
      (point ^ (curve.infinityBasePower + 1))⁻¹)
    NamedEquivalent value.name.name (CoherentNamed.mul
      (curve.coefficientCombination (fun index => Coherence.exact (coefficients index))
        baseName root apart) derivative).name := by
  intros baseName root apart derivative
  let weights (index : Fin curve.differentialDimension) := Coherence.exact (coefficients index)
  let affineBase := base curve point
  let scalar := (point ^ curve.infinityRootPower)⁻¹
  let scalarNonzero := rootScalar_nonzero curve point nonzero
  let unit := unitFloor.value prepared.1
  let unitApart := unitFloor.apart prepared.1
  let lifted := unit.scalePrepared unitApart scalar scalarNonzero
  let liftedApart := unit.scalePreparedApart unitApart scalar scalarNonzero
  let input := GeometricApproximation.exact point
  let parameterApart := GeometricApproximation.exactPossibleApart point nonzero
  have parameterRead : NamedEquivalent (input.prepared parameterApart).name (Coherence.exact point).name :=
    (input.preparedEquivalent parameterApart).symm.trans (exact_equivalent point).symm
  have baseRead := (NamedEquivalent.refl (progressiveBase curve input parameterApart).name).transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) prepared.2.base.property).symm
  have points : NamedEquivalent affineBase.name baseName.name :=
    (progressiveBase_exact curve point parameterApart).symm.trans (baseRead.trans
      (approximationEquivalent_toNamed (prepared.2.base.val.tail_equivalent prepared.2.floor)))
  have scaled := valueOfParameter_exact_of_equivalent curve point nonzero (input.prepared parameterApart)
    (input.preparedApart parameterApart) parameterRead prepared.1.value unit (unitFloor.equivalent prepared.1)
  have scaledRead := scaled.trans (unit.scalePreparedEquivalent unitApart scalar scalarNonzero)
  have sheetRead : NamedEquivalent lifted.name root.name :=
    scaledRead.symm.trans ((prepared.value_equivalent curve).trans
      (ordinaryFloor.equivalent prepared.2.overlap.2.2.val))
  let terms (x y : CoherentNamed) (yApart : Named.Apart y.name)
      (index : Fin curve.differentialDimension) :=
    CoherentNamed.mul (weights index) ((Differential.ofIndex curve index).coefficient x y yApart)
  have common := sumNamed_respects (terms affineBase lifted liftedApart) (terms baseName root apart) (by
    intro index
    let differential := Differential.ofIndex curve index
    exact Congruence.coherentMul_respects (weights index) (weights index) _ _
      (NamedEquivalent.refl _)
      (differential.coefficient_respects_coordinates affineBase baseName lifted root liftedApart apart
        points sheetRead))
  have affineRead := curve.coefficientCombination_eq_sum weights affineBase lifted liftedApart
  have ordinaryRead := curve.coefficientCombination_eq_sum weights baseName root apart
  have same := common.transport
    (congrArg (fun combination : CoherentNamed => combination.name) affineRead.symm)
    (congrArg (fun combination : CoherentNamed => combination.name) ordinaryRead.symm)
  exact (value.equivalent_affine nonzero).trans (Congruence.coherentMul_respects _ _ derivative derivative
    same (NamedEquivalent.refl _))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows.Value
