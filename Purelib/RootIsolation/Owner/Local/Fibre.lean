module

public import Purelib.RootIsolation.Owner.Bridge.Rouche
public import Purelib.RootIsolation.Newton.Extraction.Separated.Build
public import Purelib.RootIsolation.Track.Newton.Build
public import Purelib.RootIsolation.Owner.Local.Track
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.Fibre
public import Purelib.Polynomial.Elimination.Axis.Separated
public import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Derivative

/-!
# Local owners of constant-value polynomial fibres

A target value below an original owner's boundary clearance retains that
same occurrence by finite Rouché transport. Local derivative separation
then supplies strictly nested finite Newton extraction for the actual fibre.
-/

public section

namespace Purelib.RootIsolation.Owner.Local.Fibre

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}

/-- The finite Rouché comparison from an original owner to its small constant-value fibre.

The same original box, boundary clearance and target value determine the
constant perturbation and its strictly positive dominance margin.
-/
@[expose] def connection (source : Basic.LocalOwner polynomial) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound) :
    Winding.Box.Rouche.Connection.OrientedRouche polynomial
      (Dense.Gaussian.Fibre.polynomial polynomial target) source.box where
  perturbation := Basic.DensePolynomial.constant (-target)
  target_eq_add := by
    apply Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (Basic.DensePolynomial.normalize_sub _ _) (Basic.DensePolynomial.normalize_add _ _)
    intro point
    change (Dense.Gaussian.Fibre.polynomial polynomial target).eval point =
      (polynomial + Basic.DensePolynomial.constant (-target)).eval point
    rw [Dense.Gaussian.Fibre.eval, Basic.DensePolynomial.eval_add,
      Basic.DensePolynomial.eval_constant]
    exact sub_eq_add_neg _ _
  dominance :=
    { margin := source.clearance.bound - Gaussian.Norm.Basic.normSq target
      positive := Fraction.Order.Arithmetic.sub_pos_direct small
      lower := by
        intro point boundary
        rw [Basic.DensePolynomial.eval_constant]
        rw [← Gaussian.Norm.Basic.normSq_eq_canonical (polynomial.eval point),
          ← Gaussian.Norm.Basic.normSq_eq_canonical (-target), Gaussian.Norm.Basic.normSq_neg]
        have lower := source.clearance.lower point boundary
        rw [← Gaussian.Norm.Basic.normSq_eq_canonical] at lower
        exact Fraction.Order.Arithmetic.sub_le_sub_right_direct lower (Gaussian.Norm.Basic.normSq target) }

/-- Retain both original polynomial owners and their finite constant-fibre connection on the same source box. -/
@[expose] def bridge (source : Basic.LocalOwner polynomial) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound) :
    Bridge.Basic.OwnerBridge polynomial (Dense.Gaussian.Fibre.polynomial polynomial target) :=
  Bridge.Basic.OwnerBridge.ofForward source (connection source target small)

/-- The transported local owner belongs to the actual constant fibre and retains the original box. -/
@[expose] def owner (source : Basic.LocalOwner polynomial) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound) :
    Basic.LocalOwner (Dense.Gaussian.Fibre.polynomial polynomial target) :=
  (bridge source target small).rightOwner

/-- The actual constant-fibre owner retains the original source occurrence's exact box. -/
theorem owner_box (source : Basic.LocalOwner polynomial) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound) :
    (owner source target small).box = source.box := rfl

/-- Read the transported constant-fibre owner as a raw state in its original source box. -/
@[expose] def rawState (source : Basic.LocalOwner polynomial) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound) :
    State.Raw.RawWindingState (Dense.Gaussian.Fibre.polynomial polynomial target) source.box :=
  let retained := owner source target small
  { box := retained.box
    refinesAmbient := Box.refines_refl source.box
    proper := retained.proper
    clearance := retained.clearance
    rawWinding_ne := by rw [retained.rawWindingFour]; decide }

/-- Extract a strictly nested Newton occurrence of a small constant-value fibre.

The retained source box and derivative certificate govern the actual
translated polynomial. The supplied fibre elimination is consumed directly;
no squarefreeness certificate for that translated polynomial is required.
-/
@[expose] def extraction {degreeBound : Nat}
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Dense.Gaussian.Fibre.polynomial polynomial target) degreeBound)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) :=
  have degreePositive : 0 < polynomial.natDegree := (show (0 : Nat) < 2 by decide).trans_le degreeAtLeastTwo
  have targetDegree : 2 ≤ (Dense.Gaussian.Fibre.polynomial polynomial target).natDegree := by
    rw [Dense.Gaussian.Fibre.degree nonzero degreePositive]
    exact degreeAtLeastTwo
  Newton.Extraction.Separated.Build.extractSeparated targetDegree (rawState source target small)
    (Dense.Gaussian.Fibre.separation separation target derivativeSmall) elimination positive

/-- Compute the actual fibre elimination and extract a strictly nested occurrence at the supplied positive accuracy.

The original polynomial degree and local derivative certificate justify
the finite construction. Elimination is computed once for the actual target
polynomial; the target requires no global squarefreeness certificate.
-/
@[expose] def canonicalExtraction
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) :=
  let fibre := Dense.Gaussian.Fibre.polynomial polynomial target
  have degreePositive : 0 < polynomial.natDegree := (show (0 : Nat) < 2 by decide).trans_le degreeAtLeastTwo
  have fibrePositive : 0 < fibre.natDegree := by
    rw [Dense.Gaussian.Fibre.degree nonzero degreePositive]
    exact degreePositive
  let elimination := Elimination.Axis.Separated.separatedAxisEliminationCertificate fibre
    (Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos fibrePositive) fibrePositive
  extraction source nonzero degreeAtLeastTwo separation target small derivativeSmall elimination positive

/-- Read the exact extracted winding-four box as the local owner of the same target fibre. -/
@[expose] def extractedOwner
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    Basic.LocalOwner (Dense.Gaussian.Fibre.polynomial polynomial target) :=
  let output := canonicalExtraction source nonzero degreeAtLeastTwo separation target small derivativeSmall positive
  { box := output.box
    proper := output.proper
    clearance := output.clearance
    rawWindingFour := output.rawWindingFour }

/-- The extracted constant-fibre owner lies strictly inside the original source occurrence. -/
theorem extractedOwner_strict
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    (extractedOwner source nonzero degreeAtLeastTwo separation target small derivativeSmall positive).box.StrictInterior
      source.box :=
  (canonicalExtraction source nonzero degreeAtLeastTwo separation target small derivativeSmall positive).strictCurrent

/-- Construct a persistent shrinking track for the actual small constant-value fibre.

The initial occurrence is the finite Rouché transport of the same original
source owner. The original local derivative separation is transported once,
and one computed target elimination supplies every later Newton-band request.
No global squarefreeness certificate for the target fibre is required.
-/
@[expose] def track
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4) :
    Track.Basic.WindingOneTrack (Dense.Gaussian.Fibre.polynomial polynomial target) source.box :=
  let fibre := Dense.Gaussian.Fibre.polynomial polynomial target
  have degreePositive : 0 < polynomial.natDegree := (show (0 : Nat) < 2 by decide).trans_le degreeAtLeastTwo
  have fibreDegree : 2 ≤ fibre.natDegree := by
    rw [Dense.Gaussian.Fibre.degree nonzero degreePositive]
    exact degreeAtLeastTwo
  have fibrePositive : 0 < fibre.natDegree := (show (0 : Nat) < 2 by decide).trans_le fibreDegree
  let elimination := Elimination.Axis.Separated.separatedAxisEliminationCertificate fibre
    (Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos fibrePositive) fibrePositive
  Track.Newton.Build.ofSeparated fibreDegree (Dense.Gaussian.Fibre.separation separation target derivativeSmall)
    elimination (owner source target small).initialState

/-- The persistent constant-fibre track begins on the exact original source occurrence's box. -/
theorem track_initial_box
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4) :
    (track source nonzero degreeAtLeastTwo separation target small derivativeSmall).initial.box = source.box := rfl

/-- Every original sample of the persistent fibre track satisfies a geometrically shrinking residual for the source
polynomial's actual target value. -/
theorem track_sample_residual
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4) (index : Nat) :
    let retained := track source nonzero degreeAtLeastTwo separation target small derivativeSmall
    Gaussian.Norm.Basic.normSq
        (polynomial.eval ((CoherentRoot.approximation retained).sample index) - target) ≤
      quarterRadius
        (CoherentRoot.residualScale _ source.box retained) index := by
  intro retained
  have degreePositive : 0 < polynomial.natDegree := (show (0 : Nat) < 2 by decide).trans_le degreeAtLeastTwo
  have fibrePositive : 0 < (Dense.Gaussian.Fibre.polynomial polynomial target).natDegree := by
    rw [Dense.Gaussian.Fibre.degree nonzero degreePositive]
    exact degreePositive
  have residual := CoherentRoot.sample_residual_le retained fibrePositive index
  rw [Dense.Gaussian.Fibre.eval] at residual
  exact residual

/-- The coherent local inverse coordinate is the original cached name of its retained constant-fibre track. -/
@[expose] def value
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4) :
    Name.Coherent.CoherentNamed :=
  CoherentRoot.named (track source nonzero degreeAtLeastTwo separation target small derivativeSmall)

/-- Every possible local inverse coordinate reading stays inside the same original source occurrence. -/
theorem value_possible_inside
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4)
    (state : (value source nonzero degreeAtLeastTwo separation target small derivativeSmall).name.process.State)
    {point : Gaussian.Basic.Canonical}
    (possible : (value source nonzero degreeAtLeastTwo separation target small derivativeSmall).name.process.Possible
      state point) : source.box.Contains point :=
  CoherentRoot.named_possible_inside (track source nonzero degreeAtLeastTwo separation target small derivativeSmall)
    state possible

/-- Stateful Horner evaluation of the original polynomial at the retained inverse coordinate is the exact target.

The actual source polynomial is evaluated on the original cached fibre
track name. Its pointwise residual and synchronized Horner comparison
answer every finite equality request without assuming target squarefreeness.
-/
@[expose] def value_equation
    (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial source.box)
    (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < source.clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ separation.threshold / 4) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval polynomial
        (value source nonzero degreeAtLeastTwo separation target small derivativeSmall)).name
      (Name.Basic.Named.exact target) :=
  let retained := track source nonzero degreeAtLeastTwo separation target small derivativeSmall
  Geometric.polynomialEval_equivalent_exact polynomial (CoherentRoot.named retained) (CoherentRoot.geometric retained)
    (CoherentRoot.named_equivalent_geometric retained) target (CoherentRoot.residualScale _ source.box retained)
    (CoherentRoot.residualScale_nonneg _ source.box retained) (by
      intro index
      rw [CoherentRoot.geometric_sample]
      exact track_sample_residual source nonzero degreeAtLeastTwo separation target small derivativeSmall index)

end Purelib.RootIsolation.Owner.Local.Fibre
