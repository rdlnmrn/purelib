module

public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Product
public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation

import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track.Bounds
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation.Comparison

open Purelib.RootIsolation.Progressive.Power.Unit.Rebase

/-!
# Actual root and product stages of a retained unit edge

The numerical edge already retains each transported track and complete target
selection. Its factor-independent root stage stores each original CertifiedName,
output and Assignment into the same saved target Family. A later product stage
consumes those actual roots and one supplied common factor and unit equation.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation.Prepared

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation (selected)

variable {source target : Canonical} {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo}}
    {targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}
    {targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo}}

/-- The actual root certificates, outputs and Assignments of the same numerical edge occurrences. -/
@[expose] def Roots
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust)
    (family : CoherentRoot.Family targetFrame.isolation.tracks) :=
  Vector.DependentVector (fun index : Fin degree.value =>
    Matching.Preparation.Transported.Root (prepared.get index) family)

/-- Materialize each actual edge root and target-Family Assignment once from its saved numerical selection.

The target frame, Family, degree and retained edge are actual value arguments.
The original root builder shares its polynomial and ambient outside the
callback; no new numerical edge, isolation or selection is constructed.
-/
def prepareRoots (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    {source target : Canonical} {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo}}
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    {targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo}}
    (family : CoherentRoot.Family targetFrame.isolation.tracks)
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust) :
    Roots prepared family :=
  Matching.Preparation.prepareRoots degree degreeTwo targetFrame family prepared.1

namespace Roots

variable {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    {family : CoherentRoot.Family targetFrame.isolation.tracks}

/-- Read the same stored edge root at its original source degree occurrence. -/
@[expose] def get (roots : Roots prepared family) (index : Fin degree.value) :
    Matching.Preparation.Transported.Root (prepared.get index) family := Vector.DependentVector.get roots index

/-- Compare the actual robust outputs at the endpoints of one saved unit edge.

The earlier robust root, transported root and target assignment are the
supplied edge caches. The target canonical output is a supplied saved view.
One independent-clock movement comparison and one target-output comparison
retain both original endpoints and their explicit finite tolerance.
-/
def outputComparison {firstVertex lastVertex : UnitVertex}
    {stepSmall : UnitMoveSmall firstVertex.unit lastVertex.unit degree degreeTwo}
    (first : UnitVertex.Prepared firstVertex degree degreeTwo)
    (last : UnitVertex.Prepared lastVertex degree degreeTwo)
    (edge : Prepared firstVertex.unit lastVertex.unit degree degreeTwo stepSmall first.frame last.canonical last.frame)
    (roots : Roots edge last.roots) (index : Fin degree.value)
    (canonical : {value : GeometricApproximation // value = (last.canonical.root last.roots
      (Fin.cast (reference_degree lastVertex.value degree) (selected (edge.get index).selection))).geometric})
    (targetStart sourceStart : Nat) {epsilon : Data.Rat.Fraction.Rational} (positive : 0 < epsilon) :
    Equivalence.Comparison
      (last.robustRoots.get (Fin.cast (reference_degree lastVertex.value degree)
        (selected (edge.get index).selection))).output.val.toApproximation
      (first.robustRoots.get index).output.val.toApproximation targetStart sourceStart
      (2 * (epsilon + (128 * normSq (lastVertex.value - firstVertex.value) + epsilon))) := by
  let entry := edge.get index
  let moved := roots.get index
  let source := first.robustRoots.get index
  let targetIndex := Fin.cast (reference_degree lastVertex.value degree) (selected entry.selection)
  have sourceIndex : Move.Track.unitMoveSourceDegreeIndex firstVertex.unit lastVertex.unit degree degreeTwo
      (Fin.cast (reference_degree lastVertex.value degree).symm index) = index := by
    apply Fin.ext
    rfl
  let targetTrack : {value : RootIsolation.Track.Basic.WindingOneTrack
      (Polynomial.Power.Gaussian.rootPolynomial lastVertex.value degree)
      (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
        (Polynomial.Power.Gaussian.rootPolynomial lastVertex.value degree)) //
      value = Move.Track.unitTransportedIsolatedTrack firstVertex.unit lastVertex.unit degree degreeTwo
        stepSmall index} :=
    ⟨entry.track.val, entry.track.property.trans
      (congrArg (Move.Track.unitTransportedIsolatedTrack firstVertex.unit lastVertex.unit degree degreeTwo stepSmall)
        sourceIndex)⟩
  let movement := Move.Track.cached_samples_displacement_comparison firstVertex.unit lastVertex.unit degree
    degreeTwo stepSmall index source.owned.2.val source.owned.initial_box_original source.program
    targetTrack moved.program 0 sourceStart positive
  let movementOutputs := movement.withSamples moved.output.val.toApproximation source.output.val.toApproximation
    (fun stage => congrArg (fun value : GeometricApproximation => value.sample stage) moved.output.property)
    (fun stage => congrArg (fun value : GeometricApproximation => value.sample stage) source.output.property)
  let targetRead := (last.output_equivalent last targetIndex canonical).trans (moved.outputs_equivalent canonical)
  let targetComparison := (GeometricApproximation.equivalent_of_named
    (last.robustRoots.get targetIndex).output.val moved.output.val targetRead).compare targetStart 0 epsilon positive
  exact targetComparison.trans movementOutputs

/-- Compare the original named samplers of both saved unit-edge endpoint outputs.

The same edge comparison controls the robust root programs. Independent
positive sampling requests connect their actual named samplers to those
programs, retaining both requested starts and the explicit combined bound.
-/
def outputNamedComparison {firstVertex lastVertex : UnitVertex}
    {stepSmall : UnitMoveSmall firstVertex.unit lastVertex.unit degree degreeTwo}
    (first : UnitVertex.Prepared firstVertex degree degreeTwo)
    (last : UnitVertex.Prepared lastVertex degree degreeTwo)
    (edge : Prepared firstVertex.unit lastVertex.unit degree degreeTwo stepSmall first.frame last.canonical last.frame)
    (roots : Roots edge last.roots) (index : Fin degree.value)
    (canonical : {value : GeometricApproximation // value = (last.canonical.root last.roots
      (Fin.cast (reference_degree lastVertex.value degree) (selected (edge.get index).selection))).geometric})
    (targetStart sourceStart : Nat) {movementAllowance samplingAllowance : Data.Rat.Fraction.Rational}
    (movementPositive : 0 < movementAllowance) (samplingPositive : 0 < samplingAllowance) :
    let bound := 2 * (movementAllowance + (128 * normSq (lastVertex.value - firstVertex.value) + movementAllowance))
    Equivalence.Comparison
      (Name.Sampling.approximation (CoherentNamed.ofApproximation
        (last.robustRoots.get (Fin.cast (reference_degree lastVertex.value degree)
          (selected (edge.get index).selection))).output.val.toApproximation).name)
      (Name.Sampling.approximation
        (CoherentNamed.ofApproximation (first.robustRoots.get index).output.val.toApproximation).name)
      targetStart sourceStart (2 * (samplingAllowance + 2 * (bound + samplingAllowance))) := by
  let targetIndex := Fin.cast (reference_degree lastVertex.value degree) (selected (edge.get index).selection)
  let target := (last.robustRoots.get targetIndex).output.val.toApproximation
  let source := (first.robustRoots.get index).output.val.toApproximation
  let firstComparison := (Equivalence.Equivalent.toNamed_sampling target).compare
    targetStart 0 samplingAllowance samplingPositive
  let middleComparison := outputComparison first last edge roots index canonical 0 0 movementPositive
  let lastComparison := (Equivalence.Equivalent.toNamed_sampling source).symm.compare
    0 sourceStart samplingAllowance samplingPositive
  exact firstComparison.trans (middleComparison.trans lastComparison)

/-- Actual products of the same saved edge roots with one common retained factor. -/
@[expose] def Products (roots : Roots prepared family) (factor : GeometricApproximation) :=
  Vector.DependentVector (fun index : Fin degree.value =>
    Matching.Preparation.Transported.Root.Product (roots.get index) factor)

/-- Materialize one product per saved edge root without repeating its root or Assignment construction. -/
def prepareProducts (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    {source target : Canonical} {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo}}
    {targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}
    {targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo}}
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    {family : CoherentRoot.Family targetFrame.isolation.tracks}
    (roots : Roots prepared family) (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    Products roots factor :=
  Matching.Preparation.prepareProducts degree degreeTwo roots factor unit

namespace Products

variable {roots : Roots prepared family} {factor : GeometricApproximation}

/-- Read the same saved product and power equation at its original edge occurrence. -/
@[expose] def get (products : Products roots factor) (index : Fin degree.value) :
    Matching.Preparation.Transported.Root.Product (roots.get index) factor :=
  Vector.DependentVector.get products index

end Products

end Roots

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation.Prepared
