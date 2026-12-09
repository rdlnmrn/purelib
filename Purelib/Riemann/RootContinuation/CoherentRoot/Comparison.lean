module

public import Purelib.Riemann.RootContinuation.CoherentRoot
public import Purelib.Riemann.RootContinuation.CoherentRoot.Refinement
public import Purelib.RootIsolation.FTA.Squarefree.Prepare
import Purelib.RootIsolation.Track.Approximation.Sampling
import Purelib.RootIsolation.Track.Approximation.Process
public import Purelib.RootIsolation.Track.Approximation.Coherence
import Purelib.RootIsolation.State.WindingOne.Comparison
public import Purelib.Approximation.Gaussian.Sequence.Equivalence.Boxes
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Comparison of original squarefree root tracks in one ambient box

Strictly nested winding-one owners select the same root of the original
polynomial. Finite winding counts exclude separated later states; a rational
overlap point then gives computed all-input comparisons at the original caches.
-/

public section

namespace Purelib.Riemann.RootContinuation.CoherentRoot

open Purelib.Data.Rat.Fraction
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Nat

/-- View the cached winding state as an actual state of the original refining process.

The thunk supplies the stored state. Its authenticated index proves containment in the initial box.
-/
@[expose] def StateCache.Entry.refiningState {p : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack p ambient} (entry : StateCache.Entry track) :
    (Track.Approximation.Process.toRefiningProcess track).State :=
  ⟨entry.value.get, by
    intro z inside
    have nested : entry.value.get.box.Refines track.initial.box := by
      rw [entry.value_eq]
      exact state_refines_of_le track (Nat.zero_le entry.index)
    exact nested.contains inside⟩

/-- States of two tracks nested by closed containment overlap even at their initial indices. -/
theorem states_not_separated {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    (outer inner : WindingOneTrack polynomial ambient)
    (nested : inner.initial.box.Refines outer.initial.box) (outerIndex innerIndex : Nat) :
    ¬ (state outer outerIndex).box.Separated (state inner innerIndex).box :=
  State.WindingOne.Comparison.not_separated_inside_winding_one input outer.initial _ _
    (state_refines_of_le outer (Nat.zero_le outerIndex))
    ((state_refines_of_le inner (Nat.zero_le innerIndex)).trans nested)

namespace CertifiedName

/-- The actual cached box enclosing each original root sample, with the cache's own refinement schedule. -/
@[expose] def sampleBoxes {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) :
    Sequence.SampleBoxes root.approximation where
  box i := (root.stateAt i).box
  inside i := root.sample_stateAt i ▸ (root.stateAt i).box.contains_anchor
  request start target positive :=
    ⟨root.approximation.refineIndex start target positive, root.approximation.refineIndex_ge ..,
      fun _ order => root.stateAt_diagonal_lt_of_refineIndex_le start target positive order⟩

open Purelib.RootIsolation.Track.Approximation.Sampling (diagonal_lt sample_eq_anchor) in
open Purelib.RootIsolation.Track.Approximation.Process (refiningStateAt refiningStateAt_source refines_initial) in
/-- Compare the original box-process samples with the actual cached geometric root samples.

Both finite programs refine the same original winding-one owner. Positive
source-region counting excludes separated boxes; an explicit overlap point
and both original diagonal budgets bound each pair of retained samples.
Independent starting indices and every later pair remain in the certificate.
-/
def initial_sampling_equivalent {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track)
    (input : FTA.Squarefree.Input polynomial) :
    Equivalence.Equivalent (Name.Sampling.approximation (Track.Approximation.Name.initialNamed track))
      root.approximation := by
  let actual := refiningStateAt track
  let original : Sequence.SampleBoxes (Name.Sampling.approximation (Track.Approximation.Name.initialNamed track)) :=
    { box := fun i => (actual i).source.box
      inside := fun i => by
        rw [sample_eq_anchor, ← refiningStateAt_source track i]
        exact (actual i).source.box.contains_anchor
      request := fun start target positive =>
        ⟨Geometric.Search.firstQuarterBelow 1 start target, Geometric.Search.firstQuarterBelow_ge .., fun i hi => by
          change (refiningStateAt track i).source.box.diagonalSq < target
          rw [refiningStateAt_source]
          exact (diagonal_lt track i).trans_le
            ((quarterRadius_antitone (by decide : (0 : Fraction.Rational) ≤ 1) hi).trans_lt
              (Geometric.Search.firstQuarterBelow_accurate 1 (by decide) start target positive)).le⟩ }
  apply original.equivalent root.sampleBoxes
  intro i j
  apply State.WindingOne.Comparison.not_separated_inside_winding_one input track.initial
    (actual i).source (root.stateAt j) (refines_initial track (actual i))
  rw [root.stateAt_eq]
  exact state_refines_of_le track (Nat.zero_le j)

/-- The original productive box-process name agrees with its retained cached coherent root channel.

The source name keeps its process, parser origin and prefix history. Its actual
sampling program is compared to the retained root cache, then composed with
that same cache's ordinary CCL sampling comparison.
-/
def initial_named_equivalent {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track)
    (input : FTA.Squarefree.Input polynomial) :
    Equivalence.NamedEquivalent (Track.Approximation.Name.initialNamed track) root.value.name := by
  rewrite [root.value_approximation]
  exact (root.initial_sampling_equivalent input).trans
    (Equivalence.Equivalent.toNamed_sampling root.approximation).symm

/-- The coherent process on the original winding boxes selects the same root as the cached anchor sequence. -/
def refiningName_equivalent {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track)
    (input : FTA.Squarefree.Input polynomial) :
    Equivalence.NamedEquivalent (Track.Approximation.Process.refiningName track input).name root.value.name :=
  (Track.Approximation.Process.refiningName_equivalent_initial track input).trans (root.initial_named_equivalent input)


/-- Compare two actual cached root approximations at closed nested original owners.

The original source refiners pay one quarter of each requested tolerance.
Every permitted pair of later original boxes overlaps, and the two retained
diagonal bounds control their actual sample distance through an explicit point.
-/
def compare_nested {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.Refines outer.initial.box) :
    Equivalence.Equivalent first.approximation second.approximation :=
  first.sampleBoxes.equivalent second.sampleBoxes fun i j => by
    change ¬ (first.stateAt i).box.Separated (second.stateAt j).box
    rw [first.stateAt_eq, second.stateAt_eq]
    exact states_not_separated input outer inner nested i j

/-- Paid boxes at two nested original roots give their actual later-sample comparison below the same target.

Both retained squared targets equal one quarter of the displayed tolerance.
Every later pair overlaps inside the
original winding-one owner and the retained diagonals bound its distance.
-/
theorem prepared_close {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box) (target : Coordinate)
    {firstStart secondStart : Nat} (firstPaid : Refinement first firstStart)
    (secondPaid : Refinement second secondStart)
    (firstTarget : firstPaid.targetSq = target / 4) (secondTarget : secondPaid.targetSq = target / 4) :
    ∀ {firstLater secondLater : Nat}, firstPaid.index ≤ firstLater → secondPaid.index ≤ secondLater →
      normSq (first.approximation.sample firstLater - second.approximation.sample secondLater) < target := by
  intro i j hi hj
  have overlap := states_not_separated input outer inner (Box.Refinement.StrictInterior.refines nested) i j
  rw [first.sample_stateAt, second.sample_stateAt, first.stateAt_eq, second.stateAt_eq]
  exact Box.normSq_sub_lt_of_paid_overlap overlap (state outer i).box.contains_anchor
    (state inner j).box.contains_anchor ((firstPaid.later_diagonal_lt hi).trans_eq firstTarget)
    ((secondPaid.later_diagonal_lt hj).trans_eq secondTarget)

/-- Compare original nested-root programs through retained compatible cache requests or their original refiners.

The optional pair retains both actual original paid states. Each requested
floor is promoted to the same retained index; a compatible strict diagonal
check consumes that complete state through `atRequest`. Other requests use
the original bounded cache refinement. The default keeps the whole original
request procedure and comparison indices.
-/
@[expose] def compare_nested_prepared {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (cached : Option (Refinement.Pair first second) := none) :
    Equivalence.Equivalent first.approximation second.approximation where
  compare firstStart secondStart target targetPositive := by
    let quarter := target / 4
    have quarterPositive : 0 < quarter := Fraction.Order.Field.div_pos_direct targetPositive (by decide)
    let firstFloor := match cached with
      | none => firstStart
      | some retained => max firstStart retained.firstRefinement.index
    let secondFloor := match cached with
      | none => secondStart
      | some retained => max secondStart retained.secondRefinement.index
    let firstPaid : Refinement first (max firstFloor 1) := match cached with
      | none => Refinement.ofTarget first (max firstFloor 1) quarter quarterPositive
      | some retained => retained.firstRefinement.atRequest (max firstFloor 1) quarter quarterPositive
    let secondPaid : Refinement second secondFloor := match cached with
      | none => Refinement.ofTarget second secondFloor quarter quarterPositive
      | some retained => retained.secondRefinement.atRequest secondFloor quarter quarterPositive
    have firstFloorGe : firstStart ≤ firstFloor := by
      cases cached with
      | none => exact Nat.le_refl _
      | some retained =>
          change firstStart ≤ max firstStart retained.firstRefinement.index
          rewrite [Order.max_eq_natMax]
          exact Order.le_max_left _ _
    have secondFloorGe : secondStart ≤ secondFloor := by
      cases cached with
      | none => exact Nat.le_refl _
      | some retained =>
          change secondStart ≤ max secondStart retained.secondRefinement.index
          rewrite [Order.max_eq_natMax]
          exact Order.le_max_left _ _
    have firstStartMax : firstStart ≤ max firstFloor 1 := by
      have floorMax : firstFloor ≤ max firstFloor 1 := by
        rewrite [Order.max_eq_natMax]
        exact Order.le_max_left _ _
      exact firstFloorGe.trans floorMax
    have firstTarget : firstPaid.targetSq = quarter := by
      cases cached with
      | none => exact Refinement.ofTarget_targetSq first _ quarter quarterPositive
      | some retained => exact retained.firstRefinement.atRequest_targetSq _ quarter quarterPositive
    have secondTarget : secondPaid.targetSq = quarter := by
      cases cached with
      | none => exact Refinement.ofTarget_targetSq second _ quarter quarterPositive
      | some retained => exact retained.secondRefinement.atRequest_targetSq _ quarter quarterPositive
    exact
      { leftIndex := firstPaid.index
        rightIndex := secondPaid.index
        left_ge := firstStartMax.trans firstPaid.index_ge
        right_ge := secondFloorGe.trans secondPaid.index_ge
        close := prepared_close input first second nested target firstPaid secondPaid
          firstTarget secondTarget }

/-- The complete default comparison retains both original bounded-refinement indices and all its certificates. -/
theorem compare_nested_prepared_none {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial) {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Coordinate) (positive : 0 < target) :
    let original := (first.compare_nested_prepared input second nested none).compare
      firstStart secondStart target positive
    original =
      { leftIndex := (Refinement.ofTarget first (max firstStart 1) (target / 4)
          (Fraction.Order.Field.div_pos_direct positive (by decide))).index
        rightIndex := (Refinement.ofTarget second secondStart (target / 4)
          (Fraction.Order.Field.div_pos_direct positive (by decide))).index
        left_ge := original.left_ge
        right_ge := original.right_ge
        close := original.close } := rfl

/-- Read both original prepared-comparison indices from their unchanged bounded payments. -/
private theorem prepared_indices {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    ((first.compare_nested_prepared input second nested).compare
      firstStart secondStart target positive).leftIndex =
        (CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
          (Fraction.Order.Field.div_pos_direct positive (by decide))).index ∧
    ((first.compare_nested_prepared input second nested).compare
      firstStart secondStart target positive).rightIndex =
        (CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
          (Fraction.Order.Field.div_pos_direct positive (by decide))).index := ⟨rfl, rfl⟩

/-- Both original prepared-comparison indices are those of the same original paid searches. -/
theorem compare_nested_prepared_indices {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    ((first.compare_nested_prepared input second nested).compare
      firstStart secondStart target positive).leftIndex =
        (CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
          (Fraction.Order.Field.div_pos_direct positive (by decide))).index ∧
    ((first.compare_nested_prepared input second nested).compare
      firstStart secondStart target positive).rightIndex =
        (CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
          (Fraction.Order.Field.div_pos_direct positive (by decide))).index :=
  prepared_indices input first second nested firstStart secondStart target positive

/-- Consume the complete original paid refinements for one nested-root comparison.

Both retained payments are authenticated against the unchanged bounded searches.
The result reads their actual indices; the original comparison supplies its same
all-later bound without executing either search again.
-/
def compareNestedFromPaid {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (firstPaid : CoherentRoot.Refinement first (max firstStart 1))
    (firstSame : firstPaid = CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide)))
    (secondPaid : CoherentRoot.Refinement second secondStart)
    (secondSame : secondPaid = CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide))) :
    Equivalence.Comparison first.approximation second.approximation firstStart secondStart target where
  leftIndex := firstPaid.index
  rightIndex := secondPaid.index
  left_ge := by
    have starts : firstStart ≤ max firstStart 1 := by
      rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_left _ _
    exact starts.trans firstPaid.index_ge
  right_ge := secondPaid.index_ge
  close := by
    intro firstLater secondLater firstOrder secondOrder
    let original := (first.compare_nested_prepared input second nested).compare
      firstStart secondStart target positive
    have firstIndex : firstPaid.index = original.leftIndex := by
      rewrite [firstSame]
      rfl
    have secondIndex : secondPaid.index = original.rightIndex := by
      rewrite [secondSame]
      rfl
    exact original.close (firstIndex ▸ firstOrder) (secondIndex ▸ secondOrder)

/-- Supplied original payments preserve the complete original comparison record. -/
private theorem compareNestedFromPaid_readback {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (firstPaid : CoherentRoot.Refinement first (max firstStart 1))
    (firstSame : firstPaid = CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide)))
    (secondPaid : CoherentRoot.Refinement second secondStart)
    (secondSame : secondPaid = CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide))) :
    first.compareNestedFromPaid input second nested firstStart secondStart target positive
      firstPaid firstSame secondPaid secondSame =
        (first.compare_nested_prepared input second nested).compare firstStart secondStart target positive ∧
      (first.compareNestedFromPaid input second nested firstStart secondStart target positive
        firstPaid firstSame secondPaid secondSame).leftIndex = firstPaid.index ∧
      (first.compareNestedFromPaid input second nested firstStart secondStart target positive
        firstPaid firstSame secondPaid secondSame).rightIndex = secondPaid.index := by
  constructor
  · cases firstSame
    cases secondSame
    rfl
  · exact ⟨rfl, rfl⟩

/-- Supplied original payments preserve the complete original comparison record. -/
theorem compareNestedFromPaid_eq {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (firstPaid : CoherentRoot.Refinement first (max firstStart 1))
    (firstSame : firstPaid = CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide)))
    (secondPaid : CoherentRoot.Refinement second secondStart)
    (secondSame : secondPaid = CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide))) :
    first.compareNestedFromPaid input second nested firstStart secondStart target positive
      firstPaid firstSame secondPaid secondSame =
        (first.compare_nested_prepared input second nested).compare firstStart secondStart target positive :=
  (compareNestedFromPaid_readback input first second nested firstStart secondStart target positive
    firstPaid firstSame secondPaid secondSame).1

/-- The left comparison index is read from the actual supplied original payment. -/
theorem compareNestedFromPaid_leftIndex {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (firstPaid : CoherentRoot.Refinement first (max firstStart 1))
    (firstSame : firstPaid = CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide)))
    (secondPaid : CoherentRoot.Refinement second secondStart)
    (secondSame : secondPaid = CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide))) :
    (first.compareNestedFromPaid input second nested firstStart secondStart target positive
      firstPaid firstSame secondPaid secondSame).leftIndex = firstPaid.index :=
  (compareNestedFromPaid_readback input first second nested firstStart secondStart target positive
    firstPaid firstSame secondPaid secondSame).2.1

/-- The right comparison index is read from the actual supplied original payment. -/
theorem compareNestedFromPaid_rightIndex {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (firstPaid : CoherentRoot.Refinement first (max firstStart 1))
    (firstSame : firstPaid = CoherentRoot.Refinement.ofTarget first (max firstStart 1) (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide)))
    (secondPaid : CoherentRoot.Refinement second secondStart)
    (secondSame : secondPaid = CoherentRoot.Refinement.ofTarget second secondStart (target / 4)
      (Fraction.Order.Field.div_pos_direct positive (by decide))) :
    (first.compareNestedFromPaid input second nested firstStart secondStart target positive
      firstPaid firstSame secondPaid secondSame).rightIndex = secondPaid.index :=
  (compareNestedFromPaid_readback input first second nested firstStart secondStart target positive
    firstPaid firstSame secondPaid secondSame).2.2

/-- The two original coherent channels agree through their actual cached nested-root comparison. -/
def equivalent_nested {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (nested : inner.initial.box.StrictInterior outer.initial.box) :
    Equivalence.NamedEquivalent first.value.name second.value.name := by
  rewrite [first.value_approximation, second.value_approximation]
  exact (first.compare_nested input second (Box.Refinement.StrictInterior.refines nested)).toNamed

/-- Compare two retained root programs whose original initial boxes coincide.

Each original cache supplies its own refinement at the requested tolerance. Equality of the
initial boxes gives the closed containment needed to compare their samples directly.
-/
def compare_initial {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (same : outer.initial.box = inner.initial.box) :
    Equivalence.Equivalent first.approximation second.approximation :=
  first.compare_nested input second (Box.Refines.of_eq same.symm)

/-- Equal original initial boxes identify the two retained coherent root channels.

The comparison consumes the same two root owners and pays only the second
track's initial refinement through the computed common-cache construction.
Neither original owner is replaced by that intermediate root.
-/
def equivalent_initial {polynomial : GaussianPolynomial} {ambient : Box}
    (input : FTA.Squarefree.Input polynomial)
    {outer inner : WindingOneTrack polynomial ambient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (same : outer.initial.box = inner.initial.box) :
    Equivalence.NamedEquivalent first.value.name second.value.name := by
  rewrite [first.value_approximation, second.value_approximation]
  exact (first.compare_initial input second same).toNamed

/-- Transport the original nested cached-root comparison through equal polynomial and ambient indices.

The two original root certificates remain the comparison's inputs. The
supplied equalities identify their mathematical indices; the unchanged
nested comparison pays requests through their same retained sample caches.
An actual retained pair selects the same prepared comparator; absence keeps
the complete original unprepared comparison.
-/
@[expose] def compare_nested_of_eq {firstPolynomial secondPolynomial : GaussianPolynomial}
    {firstAmbient secondAmbient : Box} (input : FTA.Squarefree.Input firstPolynomial)
    {outer : WindingOneTrack firstPolynomial firstAmbient} {inner : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (polynomialEq : secondPolynomial = firstPolynomial) (ambientEq : secondAmbient = firstAmbient)
    (nested : inner.initial.box.StrictInterior outer.initial.box)
    (cached : Option (Refinement.Pair first second) := none) :
    Equivalence.Equivalent first.approximation second.approximation := by
  cases polynomialEq
  cases ambientEq
  exact match cached with
    | none => first.compare_nested input second (Box.Refinement.StrictInterior.refines nested)
    | some retained => first.compare_nested_prepared input second nested (some retained)

/-- An absent retained pair preserves the complete original index-transported nested comparison. -/
theorem compare_nested_of_eq_none {firstPolynomial secondPolynomial : GaussianPolynomial}
    {firstAmbient secondAmbient : Box} (input : FTA.Squarefree.Input firstPolynomial)
    {outer : WindingOneTrack firstPolynomial firstAmbient} {inner : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (polynomialEq : secondPolynomial = firstPolynomial) (ambientEq : secondAmbient = firstAmbient)
    (nested : inner.initial.box.StrictInterior outer.initial.box) :
    first.compare_nested_of_eq input second polynomialEq ambientEq nested none = (by
      cases polynomialEq
      cases ambientEq
      exact first.compare_nested input second (Box.Refinement.StrictInterior.refines nested)) := by
  cases polynomialEq
  cases ambientEq
  rfl

/-- Equal mathematical indices and original strict nesting identify the same two unchanged numerical root channels. -/
def equivalent_nested_of_eq {firstPolynomial secondPolynomial : GaussianPolynomial}
    {firstAmbient secondAmbient : Box} (input : FTA.Squarefree.Input firstPolynomial)
    {outer : WindingOneTrack firstPolynomial firstAmbient} {inner : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName outer) (second : CertifiedName inner)
    (polynomialEq : secondPolynomial = firstPolynomial) (ambientEq : secondAmbient = firstAmbient)
    (nested : inner.initial.box.StrictInterior outer.initial.box) :
    Equivalence.NamedEquivalent first.value.name second.value.name := by
  cases polynomialEq
  cases ambientEq
  exact first.equivalent_nested input second nested

/-- Present one retained original approximation comparison at the same two original coherent root names. -/
def named_equivalent
    {firstPolynomial secondPolynomial : GaussianPolynomial} {firstAmbient secondAmbient : Box}
    {firstTrack : WindingOneTrack firstPolynomial firstAmbient}
    {secondTrack : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName firstTrack) (second : CertifiedName secondTrack)
    (comparison : Equivalence.Equivalent first.approximation second.approximation) :
    Equivalence.NamedEquivalent first.value.name second.value.name := by
  rewrite [first.value_approximation, second.value_approximation]
  exact comparison.toNamed true

/-- Recover the actual cached approximation comparison from an original-channel root comparison.

Each root name consumes its retained approximation by its defining equation.
The existing sampler bridges compose with the supplied original name relation;
neither root is reconstructed or replaced by a common owner. A supplied
certified original approximation view is returned literally; its complete
Named conversion must be the same supplied relation.
-/
@[expose] def approximation_equivalent
    {firstPolynomial secondPolynomial : GaussianPolynomial} {firstAmbient secondAmbient : Box}
    {firstTrack : WindingOneTrack firstPolynomial firstAmbient}
    {secondTrack : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName firstTrack) (second : CertifiedName secondTrack)
    (equivalent : Equivalence.NamedEquivalent first.value.name second.value.name)
    (retained : Option {comparison : Equivalence.Equivalent first.approximation second.approximation //
      first.named_equivalent second comparison = equivalent} := none) :
    Equivalence.Equivalent first.approximation second.approximation :=
  match retained with
  | some comparison => comparison.val
  | none => by
      rewrite [first.value_approximation, second.value_approximation] at equivalent
      exact Equivalence.Equivalent.trans
        (Equivalence.Equivalent.symm (Equivalence.Equivalent.toNamed_sampling first.approximation))
        (Equivalence.Equivalent.trans equivalent (Equivalence.Equivalent.toNamed_sampling second.approximation))

/-- The complete default conversion remains the original two sampler bridges around the supplied name relation. -/
theorem approximation_equivalent_none
    {firstPolynomial secondPolynomial : GaussianPolynomial} {firstAmbient secondAmbient : Box}
    {firstTrack : WindingOneTrack firstPolynomial firstAmbient}
    {secondTrack : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName firstTrack) (second : CertifiedName secondTrack)
    (equivalent : Equivalence.NamedEquivalent first.value.name second.value.name) :
    first.approximation_equivalent second equivalent none = (by
      rewrite [first.value_approximation, second.value_approximation] at equivalent
      exact Equivalence.Equivalent.trans
        (Equivalence.Equivalent.symm (Equivalence.Equivalent.toNamed_sampling first.approximation))
        (Equivalence.Equivalent.trans equivalent (Equivalence.Equivalent.toNamed_sampling second.approximation))) := rfl

/-- A certified retained approximation view is returned literally, with no sampler round trip. -/
theorem approximation_equivalent_retained
    {firstPolynomial secondPolynomial : GaussianPolynomial} {firstAmbient secondAmbient : Box}
    {firstTrack : WindingOneTrack firstPolynomial firstAmbient}
    {secondTrack : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName firstTrack) (second : CertifiedName secondTrack)
    (comparison : Equivalence.Equivalent first.approximation second.approximation) :
    first.approximation_equivalent second (first.named_equivalent second comparison)
      (some ⟨comparison, rfl⟩) = comparison := rfl

/-- Every pair of original samples retains the supplied initial-box separation bound.

Both tracks may have different defining polynomials and ambient boxes. Their
own refinement witnesses keep all later samples inside their original initial
boxes, so the actual retained coordinate certificate bounds their distance.
-/
theorem separation_lower
    {firstPolynomial secondPolynomial : GaussianPolynomial} {firstAmbient secondAmbient : Box}
    {firstTrack : WindingOneTrack firstPolynomial firstAmbient}
    {secondTrack : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName firstTrack) (second : CertifiedName secondTrack)
    (separation : Geometry.Rational.Box.SeparationCertificate firstTrack.initial.box secondTrack.initial.box)
    (firstIndex secondIndex : Nat) :
    separation.gap ^ 2 ≤ normSq (first.approximation.sample firstIndex - second.approximation.sample secondIndex) := by
  have firstInside : firstTrack.initial.box.Contains (first.approximation.sample firstIndex) := by
    rewrite [first.approximation_eq, approximation_sample]
    exact (state_refines_of_le firstTrack (Nat.zero_le firstIndex)).contains
      (state firstTrack firstIndex).box.contains_anchor
  have secondInside : secondTrack.initial.box.Contains (second.approximation.sample secondIndex) := by
    rewrite [second.approximation_eq, approximation_sample]
    exact (state_refines_of_le secondTrack (Nat.zero_le secondIndex)).contains
      (state secondTrack secondIndex).box.contains_anchor
  exact separation.lower firstInside secondInside

/-- A positive initial-box gap certifies that the two original coherent root channels are not equivalent.

The squared retained gap is a positive comparison request. A claimed original
name equivalence would compute actual sample indices below that same gap,
contradicting its quantitative lower bound at those original samples.
-/
theorem not_equivalent_of_separation
    {firstPolynomial secondPolynomial : GaussianPolynomial} {firstAmbient secondAmbient : Box}
    {firstTrack : WindingOneTrack firstPolynomial firstAmbient}
    {secondTrack : WindingOneTrack secondPolynomial secondAmbient}
    (first : CertifiedName firstTrack) (second : CertifiedName secondTrack)
    (separation : Geometry.Rational.Box.SeparationCertificate firstTrack.initial.box secondTrack.initial.box) :
    (Equivalence.NamedEquivalent first.value.name second.value.name → False) := by
  intro equivalent
  let comparison := (first.approximation_equivalent second equivalent).compare 0 0 (separation.gap ^ 2)
    (Order.Arithmetic.pow_pos_direct separation.positive 2)
  have lower := first.separation_lower second separation comparison.leftIndex comparison.rightIndex
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  exact (not_lt_of_ge lower) close

end CertifiedName

end Purelib.Riemann.RootContinuation.CoherentRoot

end
