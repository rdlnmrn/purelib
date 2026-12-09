module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
public import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient.Family
import Purelib.Riemann.RootContinuation.CoherentRoot.Reality

/-! Coherent root readbacks of the original spectral box classifications. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Riemann.RootContinuation
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition

/-- Read the exact point box or cached shrinking box of the same factor root. -/
@[expose] def factorOwnerBox {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed) :
    FactorRoot boxed → Nat → Box
  | .linear exactRoot _ _, _ => Box.Point.pointBox exactRoot.point
  | .higher boxes degree observed index, stage =>
      ((readback.higherRoot boxes degree observed index).stateAt stage).box

/-- Read the original exact point box or cached shrinking owner box at a stage. -/
@[expose] def resultOwnerBox {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) (stage : Nat) : Box := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive preprocessing factors nonempty pairwise =>
      exact factorOwnerBox (readbacks.get index.factor) index.factorRoot stage

/-- The exact box and optional named readback use the same original deterministic state. -/
theorem ownerBoxes_eq_resultOwnerBox {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (readbacks : ResultReadbacks piece t spectrum.result)
    (index : ResultIndex spectrum.result) (stage : Nat) :
    spectrum.ownerBoxes index stage = resultOwnerBox spectrum.result readbacks index stage := by
  rcases spectrum with ⟨result, resultEq, states, statesEq⟩
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive _ _ _ _ =>
    change (states.get index.factor).ownerBox index.factorRoot stage =
      factorOwnerBox (readbacks.get index.factor) index.factorRoot stage
    cases index.factorRoot with
    | linear _ _ _ => rfl
    | higher boxes degree branch owner =>
      change ((states.get index.factor).stateAt boxes degree branch owner stage).box =
        (((readbacks.get index.factor).higherRoot boxes degree branch owner).stateAt stage).box
      rw [FactorStates.stateAt_eq, CoherentRoot.CertifiedName.stateAt_eq]

/-- Read the original numerical program at an index of the retained isolation. -/
def resultOwnerApproximation {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) : Sequence.ApproximationData := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive preprocessing factors nonempty pairwise => exact index.approximation readbacks

/-- Every later sample of the same original owner lies in its retained stage box. -/
theorem resultOwnerBox_contains_sample {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) (stage later : Nat)
    (order : stage ≤ later) :
    (resultOwnerBox result readbacks index stage).Contains
      ((resultOwnerApproximation result readbacks index).sample later) := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive preprocessing factors nonempty pairwise =>
      change (factorOwnerBox (readbacks.get index.factor) index.factorRoot stage).Contains
        ((index.factorRoot.approximation (readbacks.get index.factor)).sample later)
      cases root : index.factorRoot with
      | linear exactRoot degree observed =>
          exact Box.Point.pointBox_contains exactRoot.point
      | higher boxes degree observed rootIndex =>
          exact ((readbacks.get index.factor).higherRoot boxes degree observed rootIndex).sample_state_inside
            stage later order

/-- A strictly fitted owner box places all later original samples inside the target. -/
theorem resultOwnerBox_inside_samples {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) (target : Box) (stage later : Nat)
    (inside : (resultOwnerBox result readbacks index stage).StrictInterior target) (order : stage ≤ later) :
    target.StrictContains ((resultOwnerApproximation result readbacks index).sample later) := by
  have sample := resultOwnerBox_contains_sample result readbacks index stage later order
  exact ⟨inside.left.trans_le sample.1, sample.2.1.trans_lt inside.right,
    inside.bottom.trans_le sample.2.2.1, sample.2.2.2.trans_lt inside.top⟩

/-- A separated owner box excludes all later original samples from the target. -/
theorem resultOwnerBox_outside_samples {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) (target : Box) (stage later : Nat)
    (outside : (resultOwnerBox result readbacks index stage).Separated target) (order : stage ≤ later) :
    ¬ target.Contains ((resultOwnerApproximation result readbacks index).sample later) := by
  intro inside
  exact outside.points_ne (resultOwnerBox_contains_sample result readbacks index stage later order) inside rfl

/-- The result-indexed rectangle box is the same retained higher-factor cache read.

The result equation transports the original factor and degree index without
rerunning isolation or replacing the stored factor readback.
-/
theorem resultOwnerBox_higher {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length) (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree) (stage : Nat) :
    resultOwnerBox result readbacks (observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)) stage =
      ((((readbacks.positiveFactors preprocessing factors nonempty pairwise observed).get factor).higherRoot
        boxes degree branch index).stateAt stage).box := by
  cases observed
  change factorOwnerBox (readbacks.get factor) (FactorRoot.ofFin (factors.get factor) index) stage = _
  have selected : FactorRoot.ofFin (factors.get factor) index = .higher boxes degree branch index :=
    FactorRoot.ofFin_toFin (.higher boxes degree branch index)
  rw [selected]
  rfl

/-- Assign the same higher-factor root after its retained box is inside the local support.

The inside evidence concerns the original factor readback and stage used by
rectangle classification. The existing cross-ambient builder retains the
same root and computes the local partition owner.
-/
@[expose] def assignHigherInside {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) {target : Box} {count : Nat}
    (output : Exact.Basic.Output boxed.entry.part.polynomial target count)
    (cache : CoherentRoot.Family output.tracks)
    (stage : Nat)
    (inside : (factorOwnerBox readback (.higher boxes degree observed index) stage).StrictInterior output.support)
    {epsilon : Rational} (positive : 0 < epsilon) :
    CoherentRoot.Reambient.RefinedAssignment
      ⟨boxed.entry.part.squarefree, degree⟩ (readback.higherRoot boxes degree observed index)
      ((boxes.isolation.trackAt index).refine ((readback.higherRoot boxes degree observed index).stateAt stage)
        epsilon positive) output cache positive :=
  CoherentRoot.Reambient.assignInside ⟨boxed.entry.part.squarefree, degree⟩
    (readback.higherRoot boxes degree observed index) output cache stage inside positive

/-- An outside higher-factor stage excludes the original owner from any supported local track.

The separation certificate uses the original cached stage and the local
root's retained initial state. It rules out an equivalence of those exact
root channels, including when their ambient rectangles differ.
-/
theorem higherOutside_not_equivalent {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) (target : Box) (stage : Nat)
    (outside : (factorOwnerBox readback (.higher boxes degree observed index) stage).Separated target)
    {ambient : Box} {track : CoherentRoot.WindingOneTrack boxed.entry.part.polynomial ambient}
    (localRoot : CoherentRoot.CertifiedName track)
    (supported : track.initial.box.Refines target) :
    Equivalence.NamedEquivalent (readback.higherRoot boxes degree observed index).value.name
      localRoot.value.name → False := by
  let root := readback.higherRoot boxes degree observed index
  have localFits : (localRoot.stateAt 0).box.Refines target := by
    rw [localRoot.stateAt_eq]
    exact supported
  have separated : (root.stateAt stage).box.Separated (localRoot.stateAt 0).box :=
    outside.of_refines (Box.refines_refl _) localFits
  exact (CoherentRoot.PairSeparation.ofStates root localRoot stage 0
    (root.stateAt stage) (localRoot.stateAt 0) rfl rfl separated).rejects

end Purelib.LinearAlgebra.SpectralFlow.Clusters
