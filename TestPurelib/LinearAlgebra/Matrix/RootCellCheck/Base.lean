module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Synthetic
import Purelib.System.IO
import Purelib.RootIsolation.Newton.Extraction.Source
public import Purelib.RootIsolation.Newton.Extraction.Source.Replay
import Purelib.RootIsolation.Newton.Extraction.Geometry
import Purelib.RootIsolation.Newton.Band.Build
import Purelib.RootIsolation.Newton.Band.Replay
public import Purelib.RootIsolation.Newton.Band.State
import Purelib.RootIsolation.Newton.Band.State.Replay
import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.RootIsolation.FTA.Positive.Build
import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.RootIsolation.Track.Newton.Build

/-! Bounded execution of classified interior cell preparations. -/

public section

namespace TestPurelib.LinearAlgebra.Matrix.RootCellCheck

open Purelib.Geometry
open Purelib.LinearAlgebra renaming Matrix → MatrixOwner
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open Purelib.RootIsolation
open Purelib.RootIsolation.Newton.Extraction.Source
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance
open Dense.Gaussian.Squarefree
open Purelib.RootIsolation.FTA.Positive
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_pos)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (pow_pos_direct)
open Dense.Gaussian.Bounds.Box.Exclusion

universe u

/-- The finite-node reflection consumes an actual exact zero evaluation. -/
def reflectionRegression : Equivalence.Zero.ZeroIdentity (Reading.exact 0).channel := by
  let zero := Reading.exact 0
  have zeroIdentity : Equivalence.Zero.ZeroIdentity zero.channel := Equivalence.NamedEquivalent.refl _
  have evaluated : Equivalence.Zero.ZeroIdentity (CoherentSynthetic.evaluate zero [zero]).channel := by
    exact (Arithmetic.Add.addRightZero (zero.mul zero).channel zero.channel zeroIdentity).trans
      (Arithmetic.Mul.coherentMul_zero_left zero.channel)
  apply CoherentSynthetic.coefficientZerosFromNodes [0] [zero] rfl (by decide) ?_ ⟨0, by decide⟩
  intro ⟨position, bound⟩
  cases position with
  | zero => exact evaluated
  | succ position => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ bound))

/-- Two distinct exact nodes recover an original nonconstant coefficient comparison. -/
def reflectionComparisonRegression : Equivalence.NamedEquivalent
    (Reading.exact 1).channel.name (Reading.exact 1).channel.name := by
  let polynomial : List Reading := [Reading.exact 1, Reading.exact 0]
  exact CoherentSynthetic.coefficientsEqualFromNodes [0, 1] polynomial polynomial rfl rfl (by decide)
    (fun _ => Equivalence.NamedEquivalent.refl _) ⟨0, by decide⟩

/-- Mark the completed construction of an observed value before using it again. -/
@[noinline] def markObservation {α : Type} (message : String) (value : α) : IO α := do
  Purelib.System.IO.println message
  pure value

/-- Mark a completed inspection before reading its finite outcome branch. -/
@[noinline] def markInspection {α : Type u} (value : α) (read : α → Bool) : IO Bool := do
  Purelib.System.IO.println "stage: observation returned"
  pure (read value)

/-- An originally constructed higher factor retains its Newton track and elimination owner. -/
theorem originalHigherTrackOrigin (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (original : boxed = FTA.Multiplicity.Build.isolateBoxFactor boxed.entry)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (branch : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    Track.Newton.Build.Origin degree boxed.entry.part.squarefree
      (boxes.elimination boxed.entry.degreePositive) (boxes.isolation.trackAt index) := by
  let property : FTA.Multiplicity.Basic.BoxFactor → Prop := fun factor =>
    ∀ (result : FTA.Squarefree.BoxResult factor.entry.part.polynomial)
      (bound : 2 ≤ factor.entry.part.polynomial.natDegree),
      factor.result = .higher result bound →
      ∀ index : Fin factor.entry.part.polynomial.natDegree,
        Track.Newton.Build.Origin bound factor.entry.part.squarefree
          (result.elimination factor.entry.degreePositive) (result.isolation.trackAt index)
  have constructed : property (FTA.Multiplicity.Build.isolateBoxFactor boxed.entry) := by
    intro result bound selected index
    let input : FTA.Positive.Input.PositiveInput boxed.entry.part.polynomial :=
      ⟨boxed.entry.part.squarefree, boxed.entry.degreePositive⟩
    have built : FTA.Positive.Build.provePositive input = .higher result bound := selected
    have same : result = FTA.Squarefree.Build.BoxFTA.prove ⟨input.squarefree, bound⟩ :=
      FTA.Positive.Basic.PositiveResult.higher.inj
        (built.symm.trans (FTA.Positive.Build.provePositive_eq_higher input bound))
    cases same
    exact FTA.Squarefree.Build.BoxFTA.prove_trackAt_origin ⟨input.squarefree, bound⟩ none index
  have retained : property boxed := Eq.mpr (congrArg property original) constructed
  exact retained boxes degree branch index

/-- A replayed subdivision yields the selected original Newton-track refinement.

The supplied subdivision is indexed by the original factor, retained elimination,
current state and accuracy request. -/
theorem originalHigherTrackReplay (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (original : boxed = FTA.Multiplicity.Build.isolateBoxFactor boxed.entry)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (branch : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree)
    (current : State.WindingOne.Basic.WindingOneState boxed.entry.part.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox boxed.entry.part.polynomial))
    (epsilon : Rational) (positive : 0 < epsilon)
    (refined : Replay.Refined boxed.entry.part.squarefree
      (boxes.elimination boxed.entry.degreePositive) current.raw epsilon) :
    let source := Replay.source boxed.entry.part.squarefree
      (boxes.elimination boxed.entry.degreePositive) current.raw epsilon positive refined
    let geometry := Newton.Extraction.Geometry.fromSource degree boxed.entry.part.squarefree current.raw positive source
    let band := Newton.Band.Prepare.fromGeometry degree boxed.entry.part.squarefree
      (boxes.elimination boxed.entry.degreePositive) current.raw geometry
    Newton.Band.State.state boxed.entry.part.squarefree current epsilon band =
      (boxes.isolation.trackAt index).refine current epsilon positive := by
  let squarefree := boxed.entry.part.squarefree
  let elimination := boxes.elimination boxed.entry.degreePositive
  let source := Replay.source squarefree elimination current.raw epsilon positive refined
  have sourceEq : source = Newton.Extraction.Source.selectSource squarefree elimination current.raw positive :=
    Replay.source_eq squarefree elimination current.raw epsilon positive refined
  let geometry := Newton.Extraction.Geometry.fromSource degree squarefree current.raw positive source
  let band := Newton.Band.Prepare.fromGeometry degree squarefree elimination current.raw geometry
  have bandEq : band = Newton.Band.Build.extract degree squarefree elimination current.raw positive :=
    Newton.Band.Replay.fromSource_eq degree squarefree elimination current.raw positive source sourceEq
  exact (Newton.Band.State.Replay.state_eq degree squarefree elimination current epsilon positive band bandEq).trans
    ((originalHigherTrackOrigin boxed original boxes degree branch index).refine current epsilon positive).symm

end TestPurelib.LinearAlgebra.Matrix.RootCellCheck
