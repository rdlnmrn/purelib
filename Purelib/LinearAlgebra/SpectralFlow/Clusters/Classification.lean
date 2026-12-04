module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
-- Reduction identifies each inspected box with the original cached approximation program.
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient.Family
import Purelib.Riemann.RootContinuation.CoherentRoot.PairSeparation
import Purelib.Geometry.Rational.Box.Point
import Purelib.Riemann.RootContinuation.CoherentRoot.Reality
import Purelib.Data.List.Map
import Purelib.Data.Nat.Multiplication
meta import Purelib.Elab.ConstructiveInjectivity

/-! Bounded rectangle classification of the original spectral-root owners. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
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

set_option genInjectivity false in
/-- A bounded scan of the same original root's cached boxes against one rectangle.

Every failed stage retains both failed tests and the actual cached box. Budget
exhaustion leaves the owner unresolved and asserts no geometric exclusion. -/
inductive RectangleAttempt {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (index : ResultIndex spectrum.result) (target : Box) :
    Nat → Nat → Type where
  /-- The bounded scan has no stages remaining. -/
  | exhausted {start} : RectangleAttempt spectrum index target start 0
  /-- The actual retained owner box lies strictly inside the target rectangle. -/
  | inside {start budget} (current : Box)
      (current_eq : current = resultOwnerBox spectrum.result spectrum.readbacks index start)
      (inside : current.StrictInterior target) : RectangleAttempt spectrum index target start (budget + 1)
  /-- The actual retained owner box is separated from the target rectangle. -/
  | outside {start budget} (current : Box)
      (current_eq : current = resultOwnerBox spectrum.result spectrum.readbacks index start)
      (outside : current.Separated target) : RectangleAttempt spectrum index target start (budget + 1)
  /-- This actual stage proves neither classification; retain both failures and continue. -/
  | next {start budget} (current : Box)
      (current_eq : current = resultOwnerBox spectrum.result spectrum.readbacks index start)
      (notInside : ¬ current.StrictInterior target) (notOutside : ¬ current.Separated target)
      (rest : RectangleAttempt spectrum index target (start + 1) budget) :
      RectangleAttempt spectrum index target start (budget + 1)

constructive_injectivity RectangleAttempt

/-- Inspect at most the requested number of cached boxes of the same original root. -/
@[expose] def attemptRectangle {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (index : ResultIndex spectrum.result) (target : Box) :
    (start budget : Nat) → RectangleAttempt spectrum index target start budget
  | _, 0 => .exhausted
  | start, budget + 1 =>
      let current := resultOwnerBox spectrum.result spectrum.readbacks index start
      if inside : current.StrictInterior target then .inside current rfl inside
      else if outside : current.Separated target then .outside current rfl outside
      else .next current rfl inside outside (attemptRectangle spectrum index target (start + 1) budget)

/-- The number of cached boxes actually inspected by an owner attempt. -/
@[expose] def RectangleAttempt.spent {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {index : ResultIndex spectrum.result} {target : Box} :
    {start budget : Nat} → RectangleAttempt spectrum index target start budget → Nat
  | _, _, .exhausted => 0
  | _, _, .inside _ _ _ => 1
  | _, _, .outside _ _ _ => 1
  | _, _, .next _ _ _ _ rest => rest.spent + 1

/-- An owner attempt never inspects more stages than its request. -/
theorem RectangleAttempt.spent_le {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {index : ResultIndex spectrum.result} {target : Box}
    {start budget : Nat} (attempt : RectangleAttempt spectrum index target start budget) :
    attempt.spent ≤ budget := by
  induction attempt with
  | exhausted => exact Nat.le_refl 0
  | inside => exact Nat.succ_le_succ (Nat.zero_le _)
  | outside => exact Nat.succ_le_succ (Nat.zero_le _)
  | next _ _ _ _ _ previous => exact Nat.succ_le_succ previous

/-- The finite geometric result of an owner scan. -/
inductive RectangleStatus where
  /-- A cached box is strictly inside the target. -/
  | inside
  /-- A cached box is strictly separated from the target. -/
  | outside
  /-- The supplied budget ended before either test succeeded. -/
  | unresolved
  deriving DecidableEq, BEq

/-- Read the terminal classification without discarding the retained attempt. -/
@[expose] def RectangleAttempt.status {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {index : ResultIndex spectrum.result} {target : Box} :
    {start budget : Nat} → RectangleAttempt spectrum index target start budget → RectangleStatus
  | _, _, .exhausted => .unresolved
  | _, _, .inside _ _ _ => .inside
  | _, _, .outside _ _ _ => .outside
  | _, _, .next _ _ _ _ rest => rest.status

/-- Read the original cached stage and its strict interior proof when the scan found one. -/
@[expose] def RectangleAttempt.insideStage {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {index : ResultIndex spectrum.result} {target : Box} :
    {start budget : Nat} → RectangleAttempt spectrum index target start budget →
      Option {stage : Nat // (resultOwnerBox spectrum.result spectrum.readbacks index stage).StrictInterior target}
  | _, _, .exhausted => none
  | start, _, .inside _ currentEq interiorProof => some ⟨start, by rw [← currentEq]; exact interiorProof⟩
  | _, _, .outside _ _ _ => none
  | _, _, .next _ _ _ _ rest => rest.insideStage

/-- Read the original cached stage and its separation proof when the scan found one. -/
@[expose] def RectangleAttempt.outsideStage {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {index : ResultIndex spectrum.result} {target : Box} :
    {start budget : Nat} → RectangleAttempt spectrum index target start budget →
      Option {stage : Nat // (resultOwnerBox spectrum.result spectrum.readbacks index stage).Separated target}
  | _, _, .exhausted => none
  | _, _, .inside _ _ _ => none
  | start, _, .outside _ currentEq separationProof => some ⟨start, by rw [← currentEq]; exact separationProof⟩
  | _, _, .next _ _ _ _ rest => rest.outsideStage

/-- An original owner paired with its own bounded rectangle attempt. -/
abbrev IndexedRectangleAttempt {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat) :=
  (index : ResultIndex spectrum.result) × RectangleAttempt spectrum index target 0 budget

/-- Classify each original enumerated spectral owner without filtering unresolved attempts. -/
@[expose] def rectangleInventory {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat) :
    List (IndexedRectangleAttempt spectrum target budget) :=
  spectrum.indices.map fun index => ⟨index, attemptRectangle spectrum index target 0 budget⟩

/-- Every original isolation index occurs in the actual rectangle inventory. -/
theorem rectangleInventory_covers {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat) (index : ResultIndex spectrum.result) :
    ∃ entry ∈ rectangleInventory spectrum target budget, entry.1 = index := by
  refine ⟨⟨index, attemptRectangle spectrum index target 0 budget⟩, ?_, rfl⟩
  exact Data.List.Map.mem_map.mpr ⟨index, spectrum.mem_indices index, rfl⟩

/-- Reading the inventory indices recovers the original ordered owner enumeration. -/
theorem rectangleInventory_indices {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat) :
    (rectangleInventory spectrum target budget).map Sigma.fst = spectrum.indices := by
  unfold rectangleInventory
  rw [Data.List.Map.map_map]
  exact Data.List.Map.map_id _

/-- Sum the actual cached-box inspections retained by an indexed inventory. -/
@[expose] def rectangleInventorySpent {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {target : Box} {budget : Nat}
    (entries : List (IndexedRectangleAttempt spectrum target budget)) : Nat :=
  entries.foldr (fun entry total => entry.2.spent + total) 0

/-- The total work of any inventory is bounded by its original index count times the per-owner budget. -/
theorem rectangleInventorySpent_le {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : RationalSpectrum piece t} {target : Box} {budget : Nat}
    (entries : List (IndexedRectangleAttempt spectrum target budget)) :
    rectangleInventorySpent entries ≤ entries.length * budget := by
  induction entries with
  | nil =>
      change 0 ≤ 0 * budget
      exact Nat.zero_le _
  | cons head tail previous =>
      change head.2.spent + rectangleInventorySpent tail ≤ (tail.length + 1) * budget
      rw [Data.Nat.Multiplication.right_distrib, Nat.one_mul]
      exact (Nat.add_le_add head.2.spent_le previous).trans_eq (Nat.add_comm _ _)

/-- The actual inventory preserves the original number of owner indices. -/
theorem rectangleInventory_length {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat) :
    (rectangleInventory spectrum target budget).length = spectrum.indices.length :=
  Data.List.Map.length_map _ _

/-- The actual inventory's total inspections obey its displayed per-owner budget. -/
theorem rectangleInventory_spent_le {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat) :
    rectangleInventorySpent (rectangleInventory spectrum target budget) ≤ spectrum.indices.length * budget := by
  rw [← rectangleInventory_length spectrum target budget]
  exact rectangleInventorySpent_le _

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
