module

public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.Append

import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Arithmetic.Exact
import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent.Request

/-!
# Ordered source sums with retained observations

Actual productive heads and their canonical finite sampling views remain
supplied banks. The two displayed ordered folds are retained objects;
permutation acts only on their scalar samples, never as executable data.
-/

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Sum

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric.Coherent
open Purelib.Data.Gaussian.Norm.Sum
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction (Rational)

set_option genInjectivity false in
/-- One independently refined cached ball endpoint of a centre payment.

The original state and cached ball remain indices. The retained refinement and
witness come from the common channel request and stay possible in both the
original and refined states while paying the requested semantic allowance.
-/
structure CenterRefinement (original : CoherentNamed)
    (state : original.name.process.State) (ball : Enclosure.Ball)
    (target : Rational) (positive : 0 < target) where
  /-- The cached ball belongs to the original retained state. -/
  ballOriginal : ball = original.name.process.ball state
  /-- The actual refinement of the retained state. -/
  refined : original.name.process.State
  /-- The refinement starts from the retained state. -/
  refined_eq : refined = original.name.process.refine state
    (Name.Coherent.Request.channelTarget original target) (Name.Coherent.Request.channelTarget_pos original positive)
  /-- A possible reading at the refined state. -/
  value : Purelib.Data.Gaussian.Basic.Canonical
  /-- The reading is the witness produced at that same refined state. -/
  value_eq : value = (original.name.process.witness refined).val
  /-- The reading is possible at its original retained state. -/
  possible : original.name.process.Possible state value
  /-- The reading is possible at its actual refined state. -/
  refinedPossible : original.name.process.Possible refined value
  /-- The semantic allowance pays the selected target. -/
  paid : original.coherent.allowance refined < target

set_option genInjectivity false in
/-- A finite payment comparing two cached balls of the same coherent process.

The original states and balls remain indices. Both witnesses come from actual
independent refinements and remain possible in the original states; their
semantic allowances and the squared centre discrepancy are explicitly paid.
-/
structure CenterPayment (original : CoherentNamed)
    (first last : original.name.process.State) (firstBall lastBall : Enclosure.Ball)
    (target : Rational) (positive : 0 < target) where
  /-- The independently refined first cached-ball endpoint and its witness. -/
  firstSide : CenterRefinement original first firstBall target positive
  /-- The independently refined second cached-ball endpoint and its witness. -/
  lastSide : CenterRefinement original last lastBall target positive
  /-- The retained centre residual. -/
  residual : Purelib.Data.Gaussian.Basic.Canonical
  /-- The residual is computed from the supplied original cached centres. -/
  residual_eq : residual = firstBall.center - lastBall.center
  /-- The explicit squared-error payment. -/
  bound : Rational
  /-- The bound uses both original cached radii and the semantic target. -/
  bound_eq : bound = 2 * (firstBall.radiusSq + 2 * (8 * target + lastBall.radiusSq))
  /-- The retained residual obeys the displayed bound. -/
  paid : Norm.Basic.normSq residual ≤ bound

/-- Compare two cached original balls through genuine coherent refinements.

The two original states are refined separately at the same positive semantic
target. Persistence places the two resulting witnesses in the original balls;
coherence compares the refined witnesses without identifying either state.
-/
def centerPayment (original : CoherentNamed) (first last : original.name.process.State)
    (firstBall lastBall : Enclosure.Ball)
    (firstOriginal : firstBall = original.name.process.ball first)
    (lastOriginal : lastBall = original.name.process.ball last)
    (target : Rational) (positive : 0 < target) :
    CenterPayment original first last firstBall lastBall target positive := by
  let tolerance := Name.Coherent.Request.channelTarget original target
  have tolerancePositive := Name.Coherent.Request.channelTarget_pos original positive
  let firstRefined := original.name.process.refine first tolerance tolerancePositive
  let lastRefined := original.name.process.refine last tolerance tolerancePositive
  let firstWitness := original.name.process.witness firstRefined
  let lastWitness := original.name.process.witness lastRefined
  have firstPossible := original.name.process.refine_persists first tolerance tolerancePositive firstWitness.property
  have lastPossible := original.name.process.refine_persists last tolerance tolerancePositive lastWitness.property
  have firstPaid : original.coherent.allowance firstRefined < target :=
    original.coherent.refine_accurate first target positive tolerance tolerancePositive
      (Name.Coherent.Request.channelTarget_lt_allowanceRequest original positive)
  have lastPaid : original.coherent.allowance lastRefined < target :=
    original.coherent.refine_accurate last target positive tolerance tolerancePositive
      (Name.Coherent.Request.channelTarget_lt_allowanceRequest original positive)
  have firstInside := original.name.process.possible_inside firstPossible
  have lastInside := original.name.process.possible_inside lastPossible
  rewrite [← firstOriginal] at firstInside
  rewrite [← lastOriginal] at lastInside
  have firstDistance : Norm.Basic.normSq (firstBall.center - firstWitness.val) ≤ firstBall.radiusSq := by
    rewrite [Norm.Bounds.normSq_sub_symm]
    exact firstInside
  have lastDistance : Norm.Basic.normSq (lastWitness.val - lastBall.center) ≤ lastBall.radiusSq := lastInside
  have close := original.coherent.possible_close firstWitness.property lastWitness.property
  have closePaid : Norm.Basic.normSq (firstWitness.val - lastWitness.val) ≤ 8 * target := by
    calc
      _ ≤ 4 * (original.coherent.allowance firstRefined + original.coherent.allowance lastRefined) := close
      _ ≤ 4 * (target + target) := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct firstPaid.le lastPaid.le) (by decide)
      _ = 8 * target := by ring1
  have inner := (Norm.Bounds.normSq_sub_le_via firstWitness.val lastWitness.val lastBall.center).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct closePaid lastDistance) (by decide))
  have outer := (Norm.Bounds.normSq_sub_le_via firstBall.center firstWitness.val lastBall.center).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct firstDistance inner) (by decide))
  exact ⟨⟨firstOriginal, firstRefined, rfl, firstWitness.val, rfl, firstPossible, firstWitness.property, firstPaid⟩,
    ⟨lastOriginal, lastRefined, rfl, lastWitness.val, rfl, lastPossible, lastWitness.property, lastPaid⟩,
    _, rfl, _, rfl, outer⟩

/-- The original state at every position of an ordered sum, including its empty tail.

Each occurrence retains its own process state even when two entries are the
same coherent name. The final state belongs to the actual exact-zero tail.
-/
@[expose] def StateSpine : List CoherentNamed → Type
  | [] => (CoherentNamed.Coherence.exact 0).name.process.State
  | head :: tail => head.name.process.State × StateSpine tail

/-- Decompose an actual ordered-sum state into its original positional states. -/
@[expose] def splitState : (values : List CoherentNamed) →
    (sumList values).name.process.State → StateSpine values
  | [], state => state
  | _ :: tail, state => (state.1, splitState tail state.2)

/-- Assemble an ordered-sum state from the retained positional states and empty tail. -/
@[expose] def joinState : (values : List CoherentNamed) →
    StateSpine values → (sumList values).name.process.State
  | [], state => state
  | _ :: tail, state => (state.1, joinState tail state.2)

/-- Read one state by its position in the original list, retaining repeated entries separately. -/
@[expose] def StateSpine.get : (values : List CoherentNamed) → StateSpine values →
    (index : Fin values.length) → (values[index.val]'index.isLt).name.process.State
  | [], _, index => Fin.elim0 index
  | _ :: _, state, ⟨0, _⟩ => state.1
  | _ :: tail, state, ⟨index + 1, bound⟩ =>
      StateSpine.get tail state.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Adopt a saved whole state through its original ordered-sum equation.

The state belongs to the supplied whole; transport uses its literal identity
with the sum and retains each original state rather than refining the process.
-/
@[expose] def splitStateOfOriginal (values : List CoherentNamed) (whole : CoherentNamed)
    (original : whole = sumList values) (state : whole.name.process.State) : StateSpine values :=
  splitState values (original ▸ state)

/-- Decomposing and assembling preserves the complete original sum state. -/
theorem joinState_splitState : (values : List CoherentNamed) →
    (state : (sumList values).name.process.State) →
    joinState values (splitState values state) = state
  | [], _ => rfl
  | _ :: tail, state => by
      change (state.1, joinState tail (splitState tail state.2)) = state
      rewrite [joinState_splitState tail state.2]
      cases state
      rfl

/-- Assembling and decomposing retains every positional state and the empty tail. -/
theorem splitState_joinState : (values : List CoherentNamed) →
    (state : StateSpine values) → splitState values (joinState values state) = state
  | [], _ => rfl
  | _ :: tail, state => by
      change (state.1, splitState tail (joinState tail state.2)) = state
      rewrite [splitState_joinState tail state.2]
      cases state
      rfl

/-- Ordered occurrence states with their original cached balls and exact zero tail.

Every occurrence stores its own state and the ball already read at that state.
The empty tail retains its own state, even though its process is exact zero.
-/
@[expose] def BallSpine : List CoherentNamed → Type
  | [] => (CoherentNamed.Coherence.exact 0).name.process.State
  | head :: tail => (state : head.name.process.State) ×
      {ball : Enclosure.Ball // ball = head.name.process.ball state} × BallSpine tail

/-- Store cached observations indexed by positions in an original word of source labels. -/
@[expose] def BallSpine.ofWord {Index : Type} (heads : Index → CoherentNamed) :
    (word : List Index) → ((index : Fin word.length) →
      (state : (heads (word[index.val]'index.isLt)).name.process.State) ×
        {ball : Enclosure.Ball // ball = (heads (word[index.val]'index.isLt)).name.process.ball state}) →
    BallSpine (word.map heads)
  | [], _ => ()
  | _ :: tail, entries =>
      let first := entries 0
      ⟨first.1, first.2, BallSpine.ofWord heads tail (fun index => entries index.succ)⟩

/-- Recover the original position-indexed state spine from the cached observations. -/
@[expose] def BallSpine.states : (values : List CoherentNamed) → BallSpine values → StateSpine values
  | [], state => state
  | _ :: tail, row => (row.1, BallSpine.states tail row.2.2)

/-- Assemble the whole ball from the retained occurrence balls without invoking their callbacks. -/
@[expose] def BallSpine.ball : (values : List CoherentNamed) → BallSpine values → Enclosure.Ball
  | [], state => (CoherentNamed.Coherence.exact 0).name.process.ball state
  | _ :: tail, row => row.2.1.val.add (BallSpine.ball tail row.2.2)

/-- The assembled cached ball is the original sum process ball at the assembled state. -/
theorem BallSpine.ball_original : (values : List CoherentNamed) → (rows : BallSpine values) →
    BallSpine.ball values rows = (sumList values).name.process.ball (joinState values (rows.states values))
  | [], _ => rfl
  | head :: tail, rows => by
      change rows.2.1.val.add (BallSpine.ball tail rows.2.2) =
        (head.name.process.ball rows.1).add
          ((sumList tail).name.process.ball (joinState tail (rows.2.2.states tail)))
      rewrite [rows.2.1.property, BallSpine.ball_original tail rows.2.2]
      rfl

/-- Read the cached centres in the same occurrence order. -/
@[expose] def BallSpine.centers : (values : List CoherentNamed) → BallSpine values →
    List Purelib.Data.Gaussian.Basic.Canonical
  | [], _ => []
  | _ :: tail, rows => rows.2.1.val.center :: BallSpine.centers tail rows.2.2

/-- The assembled ball centre is the ordered finite sum of the cached occurrence centres. -/
theorem BallSpine.ball_center : (values : List CoherentNamed) → (rows : BallSpine values) →
    (BallSpine.ball values rows).center = Basic.gaussianSum (rows.centers values)
  | [], _ => rfl
  | _ :: tail, rows => by
      change rows.2.1.val.center + (BallSpine.ball tail rows.2.2).center =
        rows.2.1.val.center + Basic.gaussianSum (rows.2.2.centers tail)
      exact congrArg (fun value => rows.2.1.val.center + value) (BallSpine.ball_center tail rows.2.2)

/-- The cached centre word retains every original label occurrence in position order. -/
theorem BallSpine.ofWord_centers {Index : Type} (heads : Index → CoherentNamed) :
    (word : List Index) → (entries : (index : Fin word.length) →
      (state : (heads (word[index.val]'index.isLt)).name.process.State) ×
        {ball : Enclosure.Ball // ball = (heads (word[index.val]'index.isLt)).name.process.ball state}) →
    (BallSpine.ofWord heads word entries).centers (word.map heads) =
      List.ofFn (fun index => (entries index).2.val.center)
  | [], _ => List.ofFn_zero.symm
  | _ :: tail, entries => by
      change (entries 0).2.val.center ::
        (BallSpine.ofWord heads tail (fun index => entries index.succ)).centers (tail.map heads) = _
      rewrite [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      exact congrArg (List.cons (entries 0).2.val.center)
        (BallSpine.ofWord_centers heads tail (fun index => entries index.succ))

/-- Transport the assembled independent occurrence states to the actual saved whole. -/
@[expose] def BallSpine.wholeState (values : List CoherentNamed) (rows : BallSpine values)
    (whole : CoherentNamed) (original : whole = sumList values) : whole.name.process.State :=
  original.symm ▸ joinState values (rows.states values)

/-- The saved whole reads the assembled ball made from the original cached occurrence balls. -/
theorem BallSpine.whole_ball_original (values : List CoherentNamed) (rows : BallSpine values)
    (whole : CoherentNamed) (original : whole = sumList values) :
    rows.ball values = whole.name.process.ball (rows.wholeState values whole original) := by
  cases original
  exact rows.ball_original values

/-- Pay the saved whole's original ball against independently cached occurrence centres.

The chronological state and its ball are supplied from the original whole.
The second state is assembled from every separately supplied occurrence state,
while its ball is assembled from those same cached balls. The two states are
then refined independently and compared using the whole's coherence.
-/
def BallSpine.compareWhole (values : List CoherentNamed) (rows : BallSpine values)
    (whole : CoherentNamed) (original : whole = sumList values)
    (state : whole.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = whole.name.process.ball state)
    (target : Rational) (positive : 0 < target) :
    CenterPayment whole state (rows.wholeState values whole original) ball (rows.ball values) target positive :=
  centerPayment whole state (rows.wholeState values whole original) ball (rows.ball values)
    ballOriginal (rows.whole_ball_original values whole original) target positive

/-- Fold the supplied finite sampling views in their exact original list order. -/
def geometricList : List GeometricApproximation → GeometricApproximation
  | [] => GeometricApproximation.exact 0
  | head :: tail => head.add (geometricList tail)

/-- Every sample of the actual ordered geometric fold is its original finite Gaussian sum. -/
theorem geometricList_sample (values : List GeometricApproximation) (stage : Nat) :
    (geometricList values).sample stage = Basic.gaussianSum (values.map fun value => value.sample stage) := by
  induction values with
  | nil => rfl
  | cons head tail retained =>
      exact congrArg (fun value => head.sample stage + value) retained

/-- The supplied view is the canonical finite sampler of the same retained productive head. -/
def headEquivalent (head : CoherentNamed) (view : GeometricApproximation)
    (original : view = GeometricApproximation.ofNamed head.name) :
    NamedEquivalent head.name view.toApproximation.toNamed := by
  let retained := (Equivalence.Equivalent.toNamed_sampling view.toApproximation).symm
  have same : view.toApproximation = Name.Sampling.approximation head.name :=
    congrArg (fun value : GeometricApproximation => value.toApproximation) original
  exact Eq.ndrec (motive := fun source => Equivalence.Equivalent source
    (Name.Sampling.approximation view.toApproximation.toNamed)) retained same

set_option genInjectivity false in
/-- An actual ordered tail retains both folds, their comparison and exact original-list identities. -/
structure ObservedFold {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation) (word : List Index) where
  /-- The retained ordered coherent sum of the original head bank. -/
  value : CoherentNamed
  /-- The retained ordered geometric fold of the supplied finite sampling views. -/
  geometric : GeometricApproximation
  /-- The operational comparison between the coherent and geometric folds. -/
  relation : NamedEquivalent value.name geometric.toApproximation.toNamed
  /-- The coherent value is the exact ordered sum of the mapped heads. -/
  value_eq : value = sumList (word.map heads)
  /-- The geometric stream is the exact ordered fold of the mapped views. -/
  geometric_eq : geometric = geometricList (word.map views)

/-- Materialize each proper tail once, reading the supplied original heads and finite sampling views. -/
def observedFold {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed) :
    (word : List Index) → ObservedFold heads views word
  | [] => ⟨CoherentNamed.Coherence.exact 0, GeometricApproximation.exact 0,
      Comparison.geometricZero_equivalent_exact.symm, rfl, rfl⟩
  | index :: word =>
      let tail := observedFold heads views compare word
      let head := heads index
      let view := views index
      let relation := Comparison.coherentAdd_equivalent_geometricAdd head tail.value view tail.geometric
        (compare index) tail.relation
      ⟨CoherentNamed.add head tail.value, view.add tail.geometric, relation,
        congrArg (fun value => CoherentNamed.add head value) tail.value_eq,
        congrArg (fun value => view.add value) tail.geometric_eq⟩

/-- Adopt a retained complete observed fold or construct only the missing fold.

The cached branch returns the original head, geometric stream, comparison
and ordered-word identities unchanged. The missing branch consumes the
supplied original heads, views and controllers once.
-/
@[noinline] def ObservedFold.prepare {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed)
    (word : List Index) (cached : Option (ObservedFold heads views word)) : ObservedFold heads views word :=
  match cached with
  | some retained => retained
  | none => observedFold heads views compare word

/-- A complete supplied observed fold is retained without constructing any tail. -/
theorem ObservedFold.prepare_saved {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed)
    (word : List Index) (retained : ObservedFold heads views word) :
    ObservedFold.prepare heads views compare word (some retained) = retained := by rfl

/-- The missing branch uses the original observed-fold constructor. -/
theorem ObservedFold.prepare_new {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed)
    (word : List Index) : ObservedFold.prepare heads views compare word none = observedFold heads views compare word :=
  by rfl

/-- Adopt actual whole folds using genuine comparisons of their supplied productive and geometric heads.

Genuine per-head operational comparisons relate the same supplied productive
heads and geometric views. No canonical sampling-view identity is assumed.
Structural recursion constructs only proper tails. Literal
fold equations transport choosing and readback to the two supplied whole
objects; no source program or observation is constructed or replayed.
-/
def equivalent_geometric_ofHeadComparisons {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed)
    (word : List Index) (value : CoherentNamed) (geometric : GeometricApproximation)
    (valueOriginal : value = sumList (word.map heads))
    (geometricOriginal : geometric = geometricList (word.map views)) :
    NamedEquivalent value.name geometric.toApproximation.toNamed :=
  match word with
  | [] =>
      let before := Eq.ndrec (motive := fun name => NamedEquivalent value.name name)
        (NamedEquivalent.refl value.name)
        (congrArg (fun selected : CoherentNamed => selected.name) valueOriginal)
      let after := Eq.ndrec (motive := fun name => NamedEquivalent geometric.toApproximation.toNamed name)
        (NamedEquivalent.refl geometric.toApproximation.toNamed)
        (congrArg (fun selected : GeometricApproximation => selected.toApproximation.toNamed) geometricOriginal)
      before.trans (Comparison.geometricZero_equivalent_exact.symm.trans after.symm)
  | index :: word =>
      let tail := observedFold heads views compare word
      let head := heads index
      let view := views index
      have first : value = CoherentNamed.add head tail.value :=
        valueOriginal.trans (congrArg (fun rest => CoherentNamed.add head rest) tail.value_eq).symm
      have last : geometric = view.add tail.geometric :=
        geometricOriginal.trans (congrArg (fun rest => view.add rest) tail.geometric_eq).symm
      let before := Eq.ndrec (motive := fun name => NamedEquivalent value.name name)
        (NamedEquivalent.refl value.name) (congrArg (fun selected : CoherentNamed => selected.name) first)
      let after := Eq.ndrec (motive := fun name => NamedEquivalent geometric.toApproximation.toNamed name)
        (NamedEquivalent.refl geometric.toApproximation.toNamed)
        (congrArg (fun selected : GeometricApproximation => selected.toApproximation.toNamed) last)
      let middle := Comparison.coherentAdd_equivalent_geometricAdd head tail.value view tail.geometric
        (compare index) tail.relation
      before.trans (middle.trans after.symm)

/-- Compare actual supplied whole source and geometric folds without rebuilding either whole object.

The retained head bank and its original canonical sampling views determine
both folds. Structural recursion constructs only proper tails. Literal
fold equations transport choosing and readback to the two supplied whole
objects; no source program or observation is constructed or replayed.
-/
def equivalent_geometric_ofObservations {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (original : ∀ index, views index = GeometricApproximation.ofNamed (heads index).name)
    (word : List Index) (value : CoherentNamed) (geometric : GeometricApproximation)
    (valueOriginal : value = sumList (word.map heads))
    (geometricOriginal : geometric = geometricList (word.map views)) :
    NamedEquivalent value.name geometric.toApproximation.toNamed :=
  equivalent_geometric_ofHeadComparisons heads views
    (fun index => headEquivalent (heads index) (views index) (original index))
    word value geometric valueOriginal geometricOriginal

/-- Actual supplied ordered source folds are operationally equivalent under the same occurrence permutation.

Both original whole productive folds and geometric folds remain supplied
objects. The permutation proves equality only of finite Gaussian sample
sums; the original geometric comparison derives the operational relation.
Canonical head views, repeated occurrences and every original head owner
are retained, without a desired sum or source-equivalence premise.
-/
def reordering_ofObservations {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (original : ∀ index, views index = GeometricApproximation.ofNamed (heads index).name)
    {left right : List Index} (order : List.Perm left right)
    (first last : CoherentNamed) (firstGeometric lastGeometric : GeometricApproximation)
    (firstOriginal : first = sumList (left.map heads))
    (lastOriginal : last = sumList (right.map heads))
    (firstGeometricOriginal : firstGeometric = geometricList (left.map views))
    (lastGeometricOriginal : lastGeometric = geometricList (right.map views)) :
    NamedEquivalent first.name last.name := by
  let before := equivalent_geometric_ofObservations heads views original left first firstGeometric
    firstOriginal firstGeometricOriginal
  let after := equivalent_geometric_ofObservations heads views original right last lastGeometric
    lastOriginal lastGeometricOriginal
  have sample (stage : Nat) : firstGeometric.sample stage = lastGeometric.sample stage := by
    rewrite [firstGeometricOriginal, lastGeometricOriginal, geometricList_sample, geometricList_sample]
    have firstMap := Purelib.Data.List.Map.map_map (fun value : GeometricApproximation => value.sample stage)
      views left
    have lastMap := Purelib.Data.List.Map.map_map (fun value : GeometricApproximation => value.sample stage)
      views right
    rewrite [firstMap, lastMap]
    exact Basic.gaussianSum_map_perm (fun index => (views index).sample stage) order
  let middle := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      firstGeometric.toApproximation lastGeometric.toApproximation sample)
  exact before.trans (middle.trans after.symm)

/-- Reorder two retained original folds through their same genuine saved geometric comparisons.

The same head/view bank, ordered occurrence permutation and complete
fold equations remain inputs. The original finite sample-permutation
proof consumes both supplied comparison factors directly, preserving
their controller order. No head, sampler, observation or factor factory
runs, and views need not be rebuilt as canonical head samplers.
-/
def reordering_ofComparisons {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    {left right : List Index} (order : List.Perm left right)
    (first last : CoherentNamed) (firstGeometric lastGeometric : GeometricApproximation)
    (_firstOriginal : first = sumList (left.map heads))
    (_lastOriginal : last = sumList (right.map heads))
    (firstGeometricOriginal : firstGeometric = geometricList (left.map views))
    (lastGeometricOriginal : lastGeometric = geometricList (right.map views))
    (before : NamedEquivalent first.name firstGeometric.toApproximation.toNamed)
    (after : NamedEquivalent last.name lastGeometric.toApproximation.toNamed) :
    NamedEquivalent first.name last.name := by
  have sample (stage : Nat) : firstGeometric.sample stage = lastGeometric.sample stage := by
    rewrite [firstGeometricOriginal, lastGeometricOriginal, geometricList_sample, geometricList_sample]
    have firstMap := Purelib.Data.List.Map.map_map (fun value : GeometricApproximation => value.sample stage)
      views left
    have lastMap := Purelib.Data.List.Map.map_map (fun value : GeometricApproximation => value.sample stage)
      views right
    rewrite [firstMap, lastMap]
    exact Basic.gaussianSum_map_perm (fun index => (views index).sample stage) order
  let middle := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      firstGeometric.toApproximation lastGeometric.toApproximation sample)
  exact before.trans (middle.trans after.symm)

/-- The original missing-factor builder agrees completely with adoption of its exact original two factors.

The active original builder remains unchanged, retaining its generated
finite-proof owner. The supplied-factor branch is for already completed
comparisons and the original branch constructs those missing factors.
-/
theorem reordering_ofObservations_eq_ofComparisons {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (original : ∀ index, views index = GeometricApproximation.ofNamed (heads index).name)
    {left right : List Index} (order : List.Perm left right)
    (first last : CoherentNamed) (firstGeometric lastGeometric : GeometricApproximation)
    (firstOriginal : first = sumList (left.map heads))
    (lastOriginal : last = sumList (right.map heads))
    (firstGeometricOriginal : firstGeometric = geometricList (left.map views))
    (lastGeometricOriginal : lastGeometric = geometricList (right.map views)) :
    reordering_ofObservations heads views original order first last firstGeometric lastGeometric
      firstOriginal lastOriginal firstGeometricOriginal lastGeometricOriginal =
    reordering_ofComparisons heads views order first last firstGeometric lastGeometric
      firstOriginal lastOriginal firstGeometricOriginal lastGeometricOriginal
      (equivalent_geometric_ofObservations heads views original left first firstGeometric
        firstOriginal firstGeometricOriginal)
      (equivalent_geometric_ofObservations heads views original right last lastGeometric
        lastOriginal lastGeometricOriginal) := by rfl

section

open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

set_option genInjectivity false in
/-- A paired original tail retains both actual folds, their scalar comparison and literal ordered identities. -/
private structure ScaledFold {Index : Type} (source target : Index → CoherentNamed) (factor : CoherentNamed)
    (word : List Index) where
  /-- The retained ordered sum of the source head bank. -/
  first : CoherentNamed
  /-- The retained ordered sum of the target head bank. -/
  last : CoherentNamed
  /-- The operational comparison between the scaled source fold and the target fold. -/
  relation : NamedEquivalent last.name (CoherentNamed.mul factor first).name
  /-- The first fold is the exact ordered sum of the mapped sources. -/
  first_eq : first = sumList (word.map source)
  /-- The last fold is the exact ordered sum of the mapped targets. -/
  last_eq : last = sumList (word.map target)

/-- Construct both actual proper tails once from the same retained head banks and per-occurrence comparisons. -/
private def scaledFold {Index : Type} (source target : Index → CoherentNamed) (factor : CoherentNamed)
    (compare : ∀ index, NamedEquivalent (target index).name (CoherentNamed.mul factor (source index)).name) :
    (word : List Index) → ScaledFold source target factor word
  | [] =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, zero, (Mul.coherentMul_zero_right factor).symm, rfl, rfl⟩
  | index :: word =>
      let tail := scaledFold source target factor compare word
      let first := source index
      let last := target index
      let relation := (Congruence.coherentAdd_respects last (CoherentNamed.mul factor first)
        tail.last (CoherentNamed.mul factor tail.first) (compare index) tail.relation).trans
          (Distributive.coherentMul_add_left factor first tail.first).symm
      ⟨CoherentNamed.add first tail.first, CoherentNamed.add last tail.last, relation,
        congrArg (fun value => CoherentNamed.add first value) tail.first_eq,
        congrArg (fun value => CoherentNamed.add last value) tail.last_eq⟩

/-- Genuine per-occurrence scalar comparisons derive the relation of two supplied original ordered source folds.

Both head banks, the same actual factor and both independently retained
whole folds remain operands. Structural recursion constructs each paired
proper tail once; the original finite distributivity law gives the whole
comparison. Literal fold provenance supplies ownership, without a desired
whole-source relation or any program, observation or whole-fold replay.
-/
def scaled_ofObservations {Index : Type} (source target : Index → CoherentNamed) (factor : CoherentNamed)
    (compare : ∀ index, NamedEquivalent (target index).name (CoherentNamed.mul factor (source index)).name)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = sumList (word.map source))
    (lastOriginal : last = sumList (word.map target)) :
    NamedEquivalent last.name (CoherentNamed.mul factor first).name :=
  match word with
  | [] =>
      let before := Eq.ndrec (motive := fun name => NamedEquivalent last.name name)
        (NamedEquivalent.refl last.name) (congrArg (fun value : CoherentNamed => value.name) lastOriginal)
      let after := Eq.ndrec (motive := fun name => NamedEquivalent (CoherentNamed.mul factor first).name name)
        (NamedEquivalent.refl (CoherentNamed.mul factor first).name)
        (congrArg (fun value => (CoherentNamed.mul factor value).name) firstOriginal)
      before.trans ((Mul.coherentMul_zero_right factor).symm.trans after.symm)
  | index :: word =>
      let tail := scaledFold source target factor compare word
      let sourceHead := source index
      let targetHead := target index
      have firstEq : first = CoherentNamed.add sourceHead tail.first :=
        firstOriginal.trans (congrArg (fun value => CoherentNamed.add sourceHead value) tail.first_eq).symm
      have lastEq : last = CoherentNamed.add targetHead tail.last :=
        lastOriginal.trans (congrArg (fun value => CoherentNamed.add targetHead value) tail.last_eq).symm
      let before := Eq.ndrec (motive := fun name => NamedEquivalent last.name name)
        (NamedEquivalent.refl last.name) (congrArg (fun value : CoherentNamed => value.name) lastEq)
      let after := Eq.ndrec (motive := fun name => NamedEquivalent (CoherentNamed.mul factor first).name name)
        (NamedEquivalent.refl (CoherentNamed.mul factor first).name)
        (congrArg (fun value => (CoherentNamed.mul factor value).name) firstEq)
      let middle := (Congruence.coherentAdd_respects targetHead (CoherentNamed.mul factor sourceHead)
        tail.last (CoherentNamed.mul factor tail.first) (compare index) tail.relation).trans
          (Distributive.coherentMul_add_left factor sourceHead tail.first).symm
      before.trans (middle.trans after.symm)

end

end Purelib.Approximation.Gaussian.Coherent.Additive.Sum

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Sum

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Algebra.Ring

open Purelib.Data.List

set_option genInjectivity false in
/-- An exact coefficient fold retains its original complete coherent sum and exact signed reading. -/
private structure Coefficients (counts : List Int) where
  /-- The cached signed integer total of the coefficient list. -/
  total : Int
  /-- The retained total agrees with the right fold of the coefficient list. -/
  total_eq : total = counts.foldr Int.add 0
  /-- The retained ordered coherent sum of the exact scalar coefficients. -/
  value : CoherentNamed
  /-- The operational equivalence between the coherent sum and the exact total. -/
  meaning : NamedEquivalent value.name (CoherentNamed.Coherence.exact (total : Canonical)).name
  /-- The coherent value is the exact ordered sum of the mapped coefficients. -/
  value_eq : value = sumList (counts.map (fun count : Int => CoherentNamed.Coherence.exact (count : Canonical)))

/-- Construct each exact coefficient proper tail and its cached signed total once using original scalar addition. -/
private def coefficients : (counts : List Int) → Coefficients counts
  | [] => ⟨0, rfl, CoherentNamed.Coherence.exact 0, NamedEquivalent.refl _, rfl⟩
  | head :: tail =>
      let retained := coefficients tail
      let total := head + retained.total
      let first := CoherentNamed.Coherence.exact (head : Canonical)
      let last := CoherentNamed.Coherence.exact (retained.total : Canonical)
      let actual := CoherentNamed.add first retained.value
      let addition := Exact.exactAdd_named_equivalent (head : Canonical) (retained.total : Canonical)
      let scalar := IntCast.add (R := Canonical) head retained.total
      let exactSum := Eq.ndrec (motive := fun value : Canonical => NamedEquivalent
        (CoherentNamed.add first last).name (CoherentNamed.Coherence.exact value).name) addition scalar.symm
      let reading := (Congruence.coherentAdd_respects first first retained.value last
        (NamedEquivalent.refl _) retained.meaning).trans exactSum
      ⟨total, congrArg (Int.add head) retained.total_eq, actual,
        reading, congrArg (CoherentNamed.add first) retained.value_eq⟩

/-- Genuine per-head period readings interpret one supplied ordered source fold by its actual signed coefficient sum.

The whole output and its literal finite-fold equation remain supplied.
Only a missing exact coefficient fold is constructed; the existing scaled
comparison consumes the same source heads and retains the shared period.
No program, source observation or scanner factory is invoked.
-/
def periods_ofObservations {Index : Type} (heads : Index → CoherentNamed) (counts : Index → Int)
    (period : CoherentNamed)
    (compare : ∀ index, NamedEquivalent (heads index).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (counts index : Canonical)) period).name)
    (word : List Index) (whole : CoherentNamed) (wholeOriginal : whole = sumList (word.map heads)) :
    NamedEquivalent whole.name (CoherentNamed.mul
      (CoherentNamed.Coherence.exact (((word.map counts).foldl Int.add 0 : Int) : Canonical)) period).name := by
  let retained := coefficients (word.map counts)
  let source := fun index => CoherentNamed.Coherence.exact (counts index : Canonical)
  have sourceOriginal : retained.value = sumList (word.map source) :=
    retained.value_eq.trans (congrArg sumList (Map.map_map
      (fun count : Int => CoherentNamed.Coherence.exact (count : Canonical)) counts word))
  let scaled := scaled_ofObservations source heads period
    (fun index => (compare index).trans (Product.Laws.coherentMul_comm (source index) period))
    word retained.value whole sourceOriginal wholeOriginal
  have rightFold : (word.map counts).foldl Int.add 0 = (word.map counts).foldr Int.add 0 :=
    (Fold.int_foldl_add (word.map counts) 0).trans (by omega0)
  have count : (word.map counts).foldl Int.add 0 = retained.total := rightFold.trans retained.total_eq.symm
  let product := Product.Congruence.coherentMul_respects period period retained.value
    (CoherentNamed.Coherence.exact (retained.total : Canonical)) (NamedEquivalent.refl _) retained.meaning
  let interpreted := scaled.trans (product.trans (Product.Laws.coherentMul_comm period _))
  exact Eq.ndrec (motive := fun actual : Int => NamedEquivalent whole.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (actual : Canonical)) period).name) interpreted count.symm

section Requested

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name
open Purelib.Data.Gaussian

/-- A positive whole-fold request allocates one genuine squared-error target to every retained occurrence. -/
def occurrenceTarget {Index : Type} (epsilon : Rational) (word : List Index) : Rational :=
  (epsilon / 16) / ((word.length : Rational) + 1) ^ 2

/-- The same original allocation divides by the squared successor of the retained occurrence count. -/
theorem occurrenceTarget_formula {Index : Type} (epsilon : Rational) (word : List Index) :
    occurrenceTarget epsilon word = (epsilon / 16) / ((word.length : Rational) + 1) ^ 2 := (rfl)

/-- Every positive whole-fold request gives a positive occurrence allocation, including the empty word. -/
theorem occurrenceTarget_positive {Index : Type} (epsilon : Rational) (positive : 0 < epsilon)
    (word : List Index) : 0 < occurrenceTarget epsilon word := by
  have countNonnegative : (0 : Rational) ≤ (word.length : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have successorPositive : (0 : Rational) < (word.length : Rational) + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct countNonnegative (by decide)
  exact Field.div_pos_direct (Field.div_pos_direct positive (by decide))
    (Arithmetic.pow_pos_direct successorPositive 2)

/-- Equal occurrence counts retain the same allocation, independently of their original item types. -/
theorem occurrenceTarget_eq_of_length_eq {First Last : Type} (epsilon : Rational)
    (first : List First) (last : List Last) (same : first.length = last.length) :
    occurrenceTarget epsilon first = occurrenceTarget epsilon last := by
  dsimp only [occurrenceTarget]
  rewrite [same]
  rfl

/-- Adding genuine source occurrences only decreases their common nonnegative whole-request allocation.

The allocation depends on the actual retained lengths. This permits a
subset of active occurrences to consume the stronger original filling
budget without replaying any paid local source request.
-/
theorem occurrenceTarget_antitone_length {First Last : Type} (epsilon : Rational) (positive : 0 < epsilon)
    (first : List First) (last : List Last) (order : first.length ≤ last.length) :
    occurrenceTarget epsilon last ≤ occurrenceTarget epsilon first := by
  have countNonnegative : (0 : Rational) ≤ (first.length : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have denominatorPositive : 0 < (first.length : Rational) + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct countNonnegative (by decide)
  have denominatorOrder : (first.length : Rational) + 1 ≤ (last.length : Rational) + 1 :=
    Arithmetic.add_le_add_direct (Fraction.Cast.Order.natCast_le_direct order) (Basic.le_refl 1)
  have numeratorNonnegative : 0 ≤ epsilon / 16 :=
    Field.div_nonneg_direct positive.le (by decide)
  dsimp only [occurrenceTarget]
  rewrite [pow_two, pow_two]
  exact Field.scaled_div_square_antitone numeratorNonnegative denominatorPositive denominatorOrder

/-- The original occurrence allocation never exceeds its positive whole-fold request.

The actual finite word length gives a denominator at least one, including
for an empty word. Its division and the retained sixteenth allocation pay
this bound without exposing the budget definition or changing any fold.
-/
theorem occurrenceTarget_le {Index : Type} (epsilon : Rational) (positive : 0 < epsilon)
    (word : List Index) : occurrenceTarget epsilon word ≤ epsilon := by
  let count : Rational := word.length
  have countNonnegative : (0 : Rational) ≤ count :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have gap := Arithmetic.mul_nonneg_direct countNonnegative
    (Arithmetic.add_le_add_direct countNonnegative (by decide : (0 : Rational) ≤ 2))
  have denominator : (1 : Rational) ≤ (count + 1) ^ 2 :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) gap).trans_eq (by ring1))
  have portionNonnegative := Field.div_nonneg_direct positive.le (by decide : (0 : Rational) ≤ 16)
  exact (Field.divide_le_self portionNonnegative denominator).trans
    (Field.divide_le_self positive.le (by decide : (1 : Rational) ≤ 16))

/-- The true length-squared sum factor fits the same original positive request allocation. -/
theorem occurrenceTarget_paid {Index : Type} (epsilon : Rational) (positive : 0 < epsilon)
    (word : List Index) :
    (word.length : Rational) * ((word.length : Rational) * occurrenceTarget epsilon word) ≤ epsilon / 16 := by
  let count : Rational := word.length
  have countNonnegative : (0 : Rational) ≤ count :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have successorPositive : (0 : Rational) < count + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct countNonnegative (by decide)
  have portionPositive : (0 : Rational) < epsilon / 16 := Field.div_pos_direct positive (by decide)
  have gap : 0 ≤ 2 * count + 1 := (show (0 : Rational) = 0 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) countNonnegative)
      (by decide : (0 : Rational) ≤ 1))
  have counts : count * count ≤ (count + 1) ^ 2 :=
    (show count * count = count * count + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl (count * count)) gap).trans_eq (by ring1))
  have bounded := Arithmetic.mul_le_mul_of_nonneg_right_direct counts portionPositive.le
  have denominatorPositive := Arithmetic.pow_pos_direct successorPositive 2
  have numerator : (count * count) * (epsilon / 16) ≤ (epsilon / 16) * (count + 1) ^ 2 :=
    bounded.trans_eq (by ring1)
  have divided := (Field.div_le_iff_pos denominatorPositive).mpr numerator
  exact (show (word.length : Rational) * ((word.length : Rational) * occurrenceTarget epsilon word) =
    (count * count * (epsilon / 16)) / (count + 1) ^ 2 by
      dsimp only [occurrenceTarget, count]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1).trans_le divided

/-- Retain both common finite horizons, reading each supplied local comparison once in occurrence order. -/
private def horizons {Index : Type} {first last : Index → Named} {target : Rational}
    (comparisons : ∀ index, Comparison (Sampling.approximation (first index))
      (Sampling.approximation (last index)) 0 0 target) : List Index → Nat × Nat
  | [] => (0, 0)
  | index :: tail =>
      let head := comparisons index
      let rest := horizons comparisons tail
      (max head.leftIndex rest.1, max head.rightIndex rest.2)

/-- Every actual retained occurrence comparison is paid by its corresponding common horizon. -/
private theorem horizons_paid {Index : Type} {first last : Index → Named} {target : Rational}
    (comparisons : ∀ index, Comparison (Sampling.approximation (first index))
      (Sampling.approximation (last index)) 0 0 target) (word : List Index) :
    ∀ index ∈ word, (comparisons index).leftIndex ≤ (horizons comparisons word).1 ∧
      (comparisons index).rightIndex ≤ (horizons comparisons word).2 := by
  induction word with
  | nil => intro index member; cases member
  | cons head tail retained =>
      intro index member
      cases member with
      | head => exact ⟨Purelib.Data.Nat.Order.le_max_left _ _, Purelib.Data.Nat.Order.le_max_left _ _⟩
      | tail _ member =>
          have actual := retained index member
          exact ⟨actual.1.trans (Purelib.Data.Nat.Order.le_max_right _ _),
            actual.2.trans (Purelib.Data.Nat.Order.le_max_right _ _)⟩

/-- The three separate whole-fold comparison charges fit the original target. -/
private theorem fold_margin (epsilon : Rational) (positive : 0 < epsilon) :
    2 * (epsilon / 16 + 2 * (epsilon / 16 + epsilon / 16)) < epsilon := by
  have portionPositive : (0 : Rational) < epsilon / 16 := Field.div_pos_direct positive (by decide)
  have margin := Arithmetic.mul_lt_mul_of_pos_right_direct (by decide : (10 : Rational) < 16) portionPositive
  exact (show 2 * (epsilon / 16 + 2 * (epsilon / 16 + epsilon / 16)) = 10 * (epsilon / 16) by
    ring1).trans_lt (margin.trans_eq (by
      calc
        _ = (epsilon / 16) * 16 := by ring1
        _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)))

/-- Finite local physical comparisons control both retained whole folds at their original requested scale.

Each supplied comparison concerns the same original productive source head
and independently retained coherent target sampler. The two canonical sampling-view
equations identify only their genuine finite samples. The original ordered
word, both actual whole geometric folds and both output constructor equations
remain explicit. A length-squared Cauchy bound and retained common horizons
derive one requested whole comparison; no fixed local program is assumed
equivalent at every target, and no whole output or Stokes relation is supplied.
-/
def comparison_geometric_ofObservations {Index : Type}
    (heads targets : Index → CoherentNamed)
    (firstViews lastViews : Index → GeometricApproximation)
    (firstOriginal : ∀ index, firstViews index = GeometricApproximation.ofNamed (heads index).name)
    (lastOriginal : ∀ index, lastViews index = GeometricApproximation.ofNamed (targets index).name)
    (word : List Index) (first last : CoherentNamed)
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstFold : first = sumList (word.map heads))
    (firstGeometricFold : firstGeometric = geometricList (word.map firstViews))
    (lastGeometricFold : lastGeometric = geometricList (word.map lastViews))
    (lastFold : last = sumList (word.map targets))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ index, Comparison (Sampling.approximation (heads index).name)
      (Sampling.approximation (targets index).name) 0 0 (occurrenceTarget epsilon word))
    (leftStart rightStart : Nat) :
    Comparison (Sampling.approximation first.name) (Sampling.approximation last.name)
      leftStart rightStart epsilon := by
  let portion := epsilon / 16
  have portionPositive : 0 < portion := Field.div_pos_direct positive (by decide)
  let before : Equivalent (Sampling.approximation first.name) firstGeometric.toApproximation :=
    Equivalent.trans
      (equivalent_geometric_ofObservations heads firstViews firstOriginal word first firstGeometric
        firstFold firstGeometricFold) (Equivalent.toNamed_sampling firstGeometric.toApproximation)
  let after : Equivalent lastGeometric.toApproximation (Sampling.approximation last.name) :=
    (Equivalent.trans
      (equivalent_geometric_ofObservations targets lastViews lastOriginal word last lastGeometric
        lastFold lastGeometricFold) (Equivalent.toNamed_sampling lastGeometric.toApproximation)).symm
  let retained := horizons comparisons word
  let left := before.compare leftStart retained.1 portion portionPositive
  let right := after.compare retained.2 rightStart portion portionPositive
  refine ⟨left.leftIndex, right.rightIndex, left.left_ge, right.right_ge, ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have firstPaid := left.close leftOrder (Nat.le_refl _)
  have lastPaid := right.close (Nat.le_refl _) rightOrder
  have pointPaid (index : Index) (member : index ∈ word) :
      Norm.Basic.normSq ((firstViews index).sample left.rightIndex -
        (lastViews index).sample right.leftIndex) ≤ occurrenceTarget epsilon word := by
    have lower := horizons_paid comparisons word index member
    have paid := (comparisons index).close (lower.1.trans left.right_ge) (lower.2.trans right.left_ge)
    have firstSample := congrArg (fun view : GeometricApproximation => view.sample left.rightIndex)
      (firstOriginal index)
    have lastSample := congrArg (fun view : GeometricApproximation => view.sample right.leftIndex)
      (lastOriginal index)
    rewrite [firstSample, lastSample]
    exact paid.le
  have scalar := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le word
    (fun index => (firstViews index).sample left.rightIndex)
    (fun index => (lastViews index).sample right.leftIndex) pointPaid
  have firstSample : firstGeometric.sample left.rightIndex = Norm.Sum.Basic.gaussianSum
      (word.map (fun index => (firstViews index).sample left.rightIndex)) := by
    have same := congrArg (fun view : GeometricApproximation => view.sample left.rightIndex) firstGeometricFold
    exact same.trans ((geometricList_sample (word.map firstViews) left.rightIndex).trans
      (congrArg Norm.Sum.Basic.gaussianSum (Purelib.Data.List.Map.map_map
        (fun view : GeometricApproximation => view.sample left.rightIndex) firstViews word)))
  have lastSample : lastGeometric.sample right.leftIndex = Norm.Sum.Basic.gaussianSum
      (word.map (fun index => (lastViews index).sample right.leftIndex)) := by
    have same := congrArg (fun view : GeometricApproximation => view.sample right.leftIndex) lastGeometricFold
    exact same.trans ((geometricList_sample (word.map lastViews) right.leftIndex).trans
      (congrArg Norm.Sum.Basic.gaussianSum (Purelib.Data.List.Map.map_map
        (fun view : GeometricApproximation => view.sample right.leftIndex) lastViews word)))
  have middlePaid : Norm.Basic.normSq (firstGeometric.sample left.rightIndex -
      lastGeometric.sample right.leftIndex) ≤ portion := by
    rewrite [firstSample, lastSample]
    exact scalar.trans (occurrenceTarget_paid epsilon positive word)
  have triangle := Norm.Bounds.normSq_sub_le_weighted_sum
    ((Sampling.approximation first.name).sample leftLater) (firstGeometric.sample left.rightIndex)
    (lastGeometric.sample right.leftIndex) ((Sampling.approximation last.name).sample rightLater)
    portion portion portion firstPaid.le middlePaid lastPaid.le
  exact triangle.trans_lt (fold_margin epsilon positive)

end Requested

section Differences

open Purelib.Approximation.Gaussian.Coherent.Additive

set_option genInjectivity false in
/-- Three original proper tails retain their ordered fold identities and the difference comparison. -/
private structure DifferenceFold {Index : Type} (first last difference : Index → CoherentNamed)
    (word : List Index) where
  /-- The retained ordered sum of the first head bank. -/
  left : CoherentNamed
  /-- The retained ordered sum of the second head bank. -/
  right : CoherentNamed
  /-- The retained ordered sum of the difference head bank. -/
  value : CoherentNamed
  /-- The operational comparison between the difference fold and the difference of the two operand folds. -/
  relation : NamedEquivalent value.name (CoherentNamed.add left (CoherentNamed.neg right)).name
  /-- The left fold is the exact ordered sum of the mapped first heads. -/
  left_eq : left = sumList (word.map first)
  /-- The right fold is the exact ordered sum of the mapped second heads. -/
  right_eq : right = sumList (word.map last)
  /-- The difference fold is the exact ordered sum of the mapped difference heads. -/
  value_eq : value = sumList (word.map difference)

/-- Derive the finite difference comparison while constructing each missing proper-tail fold once. -/
private def differenceFold {Index : Type} (first last difference : Index → CoherentNamed)
    (compare : ∀ index (firstHead lastHead differenceHead : CoherentNamed),
      firstHead = first index → lastHead = last index → differenceHead = difference index →
      NamedEquivalent differenceHead.name (CoherentNamed.add firstHead (CoherentNamed.neg lastHead)).name) :
    (word : List Index) → DifferenceFold first last difference word
  | [] =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, zero, zero, (Neg.coherentAdd_neg_right zero).symm, rfl, rfl, rfl⟩
  | index :: word =>
      let tail := differenceFold first last difference compare word
      let relation := (Congruence.coherentAdd_respects (difference index)
        (CoherentNamed.add (first index) (CoherentNamed.neg (last index))) tail.value
        (CoherentNamed.add tail.left (CoherentNamed.neg tail.right))
        (compare index (first index) (last index) (difference index) rfl rfl rfl)
          tail.relation).trans
          ((coherentAdd_interchange (first index) (CoherentNamed.neg (last index))
            tail.left (CoherentNamed.neg tail.right)).trans
              (Congruence.coherentAdd_respects (CoherentNamed.add (first index) tail.left)
                (CoherentNamed.add (first index) tail.left)
                (CoherentNamed.add (CoherentNamed.neg (last index)) (CoherentNamed.neg tail.right))
                (CoherentNamed.neg (CoherentNamed.add (last index) tail.right))
                (NamedEquivalent.refl _) (coherentNeg_add (last index) tail.right)))
      ⟨CoherentNamed.add (first index) tail.left, CoherentNamed.add (last index) tail.right,
        CoherentNamed.add (difference index) tail.value, relation,
          congrArg (CoherentNamed.add (first index)) tail.left_eq,
          congrArg (CoherentNamed.add (last index)) tail.right_eq,
          congrArg (CoherentNamed.add (difference index)) tail.value_eq⟩

/-- Compare three supplied ordered folds from genuine per-occurrence difference comparisons.

All three whole folds and their original head banks remain operands. Only
missing proper-tail arithmetic is constructed; no source program, head
observation or supplied whole fold is executed again. Repeated and signed
occurrences retain their supplied list order.
-/
def difference_ofObservations {Index : Type} (first last difference : Index → CoherentNamed)
    (compare : ∀ index (firstHead lastHead differenceHead : CoherentNamed),
      firstHead = first index → lastHead = last index → differenceHead = difference index →
      NamedEquivalent differenceHead.name (CoherentNamed.add firstHead (CoherentNamed.neg lastHead)).name)
    (word : List Index) (left right value : CoherentNamed)
    (leftOriginal : left = sumList (word.map first))
    (rightOriginal : right = sumList (word.map last))
    (valueOriginal : value = sumList (word.map difference)) :
    NamedEquivalent value.name (CoherentNamed.add left (CoherentNamed.neg right)).name :=
  match word with
  | [] => by
      cases leftOriginal
      cases rightOriginal
      cases valueOriginal
      exact (Neg.coherentAdd_neg_right (CoherentNamed.Coherence.exact 0)).symm
  | index :: word => by
      let tail := differenceFold first last difference compare word
      have leftSame : left = CoherentNamed.add (first index) tail.left :=
        leftOriginal.trans (congrArg (CoherentNamed.add (first index)) tail.left_eq).symm
      have rightSame : right = CoherentNamed.add (last index) tail.right :=
        rightOriginal.trans (congrArg (CoherentNamed.add (last index)) tail.right_eq).symm
      have valueSame : value = CoherentNamed.add (difference index) tail.value :=
        valueOriginal.trans (congrArg (CoherentNamed.add (difference index)) tail.value_eq).symm
      cases leftSame
      cases rightSame
      cases valueSame
      exact (Congruence.coherentAdd_respects (difference index)
        (CoherentNamed.add (first index) (CoherentNamed.neg (last index))) tail.value
        (CoherentNamed.add tail.left (CoherentNamed.neg tail.right))
        (compare index (first index) (last index) (difference index) rfl rfl rfl)
          tail.relation).trans
          ((coherentAdd_interchange (first index) (CoherentNamed.neg (last index))
            tail.left (CoherentNamed.neg tail.right)).trans
              (Congruence.coherentAdd_respects (CoherentNamed.add (first index) tail.left)
                (CoherentNamed.add (first index) tail.left)
                (CoherentNamed.add (CoherentNamed.neg (last index)) (CoherentNamed.neg tail.right))
                (CoherentNamed.neg (CoherentNamed.add (last index) tail.right))
                (NamedEquivalent.refl _) (coherentNeg_add (last index) tail.right)))

end Differences

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The original empty geometric fold has the exact zero payload. -/
private theorem geometricList_nil_proof : geometricList [] = GeometricApproximation.exact 0 := rfl

/-- The original empty geometric fold retains the exact zero view. -/
theorem geometricList_nil : geometricList [] = GeometricApproximation.exact 0 := geometricList_nil_proof

/-- The original nonempty fold has the same supplied head and recursively retained tail. -/
private theorem geometricList_cons_proof (head : GeometricApproximation) (tail : List GeometricApproximation) :
    geometricList (head :: tail) = head.add (geometricList tail) := rfl

/-- The original nonempty geometric fold adds its supplied head to the same recursively retained tail. -/
theorem geometricList_cons (head : GeometricApproximation) (tail : List GeometricApproximation) :
    geometricList (head :: tail) = head.add (geometricList tail) := geometricList_cons_proof head tail

/-- The empty retained fold is the exact zero head, zero geometric view and original zero comparison. -/
theorem observedFold_nil {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed) :
    observedFold heads views compare [] =
      (⟨CoherentNamed.Coherence.exact 0, GeometricApproximation.exact 0,
        Geometric.Coherent.Comparison.geometricZero_equivalent_exact.symm, (by rfl), geometricList_nil.symm⟩ :
          ObservedFold heads views []) := by rfl

/-- A nonempty retained fold uses the same supplied head, comparison and once-completed original tail. -/
theorem observedFold_cons {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation)
    (compare : ∀ index, NamedEquivalent (heads index).name (views index).toApproximation.toNamed)
    (index : Index) (word : List Index) :
    observedFold heads views compare (index :: word) =
      (let tail := observedFold heads views compare word
       let head := heads index
       let view := views index
       let relation := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd head tail.value view
         tail.geometric (compare index) tail.relation
       ⟨CoherentNamed.add head tail.value, view.add tail.geometric, relation,
         (by exact congrArg (fun value => CoherentNamed.add head value) tail.value_eq),
         ((congrArg (fun value => view.add value) tail.geometric_eq).trans (geometricList_cons _ _).symm)⟩ :
        ObservedFold heads views (index :: word)) := by rfl

end Purelib.Approximation.Gaussian.Coherent.Additive.Sum

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Sum

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

set_option genInjectivity false in
/-- Two original ordered head words retain both whole folds and their completed comparison. -/
structure OutputComparison (source target : List CoherentNamed) where
  /-- The first retained ordered head fold. -/
  first : CoherentNamed
  /-- The second retained ordered head fold. -/
  last : CoherentNamed
  /-- The completed operational comparison between the two folds. -/
  comparison : NamedEquivalent first.name last.name
  /-- The first retained operand reads precisely its original ordered head fold. -/
  source_eq : first = sumList source
  /-- The second retained operand reads precisely its independent original ordered head fold. -/
  target_eq : last = sumList target

/-- Missing joined folds read saved entry heads over an already completed original tail. -/
theorem foldHeads_original {Cell : Type} (heads : Cell → CoherentNamed) (right : List Cell)
    (tail : CoherentNamed) (tailOriginal : tail = sumList (right.map heads)) :
    ∀ left : List Cell,
      left.foldr (fun cell total => CoherentNamed.add (heads cell) total) tail =
        sumList ((left ++ right).map heads)
  | [] => tailOriginal
  | cell :: remaining => congrArg (CoherentNamed.add (heads cell))
      (foldHeads_original heads right tail tailOriginal remaining)

/-- Retain only missing proper prefix folds beside the same supplied completed tail. -/
private def adjoinHeads {Cell : Type} (heads : Cell → CoherentNamed)
    (right : List Cell) (tail : CoherentNamed) (tailOriginal : tail = sumList (right.map heads)) :
    (left : List Cell) → (first : CoherentNamed) × (joined : CoherentNamed) ×
      { _comparison : NamedEquivalent joined.name (CoherentNamed.add first tail).name //
        first = sumList (left.map heads) ∧ joined = sumList ((left ++ right).map heads) }
  | [] => ⟨CoherentNamed.Coherence.exact 0, tail,
      ⟨(Arithmetic.Add.coherentAdd_zero_left tail).symm, rfl, tailOriginal⟩⟩
  | cell :: remaining =>
      let kept := adjoinHeads heads right tail tailOriginal remaining
      let head := heads cell
      let first := CoherentNamed.add head kept.1
      let joined := CoherentNamed.add head kept.2.1
      let comparison := (Congruence.coherentAdd_respects head head kept.2.1
        (CoherentNamed.add kept.1 tail) (NamedEquivalent.refl head.name) kept.2.2.val).trans
          (Arithmetic.Add.coherentAdd_assoc head kept.1 tail).symm
      ⟨first, joined, ⟨comparison, congrArg (CoherentNamed.add head) kept.2.2.property.1,
        congrArg (CoherentNamed.add head) kept.2.2.property.2⟩⟩

/-- Adopt three completed ordered folds in the original append comparison.

The two supplied subfolds and the supplied concatenated fold remain actual
operands. Only genuinely missing proper-prefix folds are constructed; the
entry callback reads saved heads and never rebuilds a source programme.
-/
def append_ofObservations {Cell : Type} (heads : Cell → CoherentNamed)
    (left right : List Cell) (first tail joined : CoherentNamed)
    (firstOriginal : first = sumList (left.map heads))
    (tailOriginal : tail = sumList (right.map heads))
    (joinedOriginal : joined = sumList ((left ++ right).map heads)) :
    NamedEquivalent joined.name (CoherentNamed.add first tail).name :=
  match left with
  | [] =>
      have same : joined = tail := joinedOriginal.trans tailOriginal.symm
      let before := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent joined.name value.name)
        (NamedEquivalent.refl joined.name) same
      have zeroRelation : NamedEquivalent tail.name
          (CoherentNamed.add (CoherentNamed.Coherence.exact 0) tail).name :=
        (Arithmetic.Add.coherentAdd_zero_left tail).symm
      let after := Eq.ndrec (motive := fun value : CoherentNamed =>
          NamedEquivalent tail.name (CoherentNamed.add value tail).name) zeroRelation firstOriginal.symm
      before.trans after
  | cell :: remaining =>
      let kept := adjoinHeads heads right tail tailOriginal remaining
      let head := heads cell
      have firstView : first = CoherentNamed.add head kept.1 :=
        firstOriginal.trans (congrArg (CoherentNamed.add head) kept.2.2.property.1).symm
      have joinedView : joined = CoherentNamed.add head kept.2.1 :=
        joinedOriginal.trans (congrArg (CoherentNamed.add head) kept.2.2.property.2).symm
      let before := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent joined.name value.name)
        (NamedEquivalent.refl joined.name) joinedView
      let after := Eq.ndrec (motive := fun value : CoherentNamed =>
          NamedEquivalent (CoherentNamed.add first tail).name (CoherentNamed.add value tail).name)
        (NamedEquivalent.refl (CoherentNamed.add first tail).name) firstView
      let middle := (Congruence.coherentAdd_respects head head kept.2.1
        (CoherentNamed.add kept.1 tail) (NamedEquivalent.refl head.name) kept.2.2.val).trans
          (Arithmetic.Add.coherentAdd_assoc head kept.1 tail).symm
      before.trans (middle.trans after.symm)

/-- Construct only missing proper-tail row folds from the same original compared head words. -/
def flattenedHeads {count : Nat} {SourceCell TargetCell : Type}
    (source : VectorData (List SourceCell) count) (target : VectorData (List TargetCell) count)
    (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
    (rows : DependentVector (fun index : Fin count =>
      OutputComparison ((source index).map sourceHeads) ((target index).map targetHeads))) :
    (word : List (Fin count)) → OutputComparison ((word.flatMap fun index => source index).map sourceHeads)
      ((word.flatMap fun index => target index).map targetHeads)
  | [] => ⟨CoherentNamed.Coherence.exact 0, CoherentNamed.Coherence.exact 0,
      NamedEquivalent.refl _, rfl, rfl⟩
  | [index] => by
      have first := Append.append_nil (source index)
      have last := Append.append_nil (target index)
      change OutputComparison (((source index) ++ []).map sourceHeads) (((target index) ++ []).map targetHeads)
      rewrite [first, last]
      exact rows.get index
  | index :: following :: remaining =>
      let kept := rows.get index
      let tails := flattenedHeads source target sourceHeads targetHeads rows (following :: remaining)
      let first := (source index).foldr (fun cell total => CoherentNamed.add (sourceHeads cell) total) tails.first
      let last := (target index).foldr (fun cell total => CoherentNamed.add (targetHeads cell) total) tails.last
      have firstOriginal := foldHeads_original sourceHeads _ tails.first tails.source_eq (source index)
      have lastOriginal := foldHeads_original targetHeads _ tails.last tails.target_eq (target index)
      let firstGrouped := append_ofObservations sourceHeads (source index)
        ((following :: remaining).flatMap fun index => source index)
        kept.first tails.first first kept.source_eq tails.source_eq firstOriginal
      let lastGrouped := append_ofObservations targetHeads (target index)
        ((following :: remaining).flatMap fun index => target index)
        kept.last tails.last last kept.target_eq tails.target_eq lastOriginal
      ⟨first, last, firstGrouped.trans ((Congruence.coherentAdd_respects _ _ _ _
        kept.comparison tails.comparison).trans lastGrouped.symm), firstOriginal, lastOriginal⟩

/-- Flatten original compared head rows while retaining both supplied whole operands.

The occurrence word fixes the signed order of both original cell banks.
The final proper row retains its completed tuple. Missing longer proper
tails use only supplied head readers, and the top append adopts both whole
operands; no programme, preparation or observation factory is replayed.
-/
@[expose] def flatMap_ofObservations {count : Nat} {SourceCell TargetCell : Type}
    (source : VectorData (List SourceCell) count) (target : VectorData (List TargetCell) count)
    (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
    (rows : DependentVector (fun index : Fin count =>
      OutputComparison ((source index).map sourceHeads) ((target index).map targetHeads)))
    (word : List (Fin count)) (first last : CoherentNamed)
    (firstOriginal : first = sumList ((word.flatMap fun index => source index).map sourceHeads))
    (lastOriginal : last = sumList ((word.flatMap fun index => target index).map targetHeads)) :
    OutputComparison ((word.flatMap fun index => source index).map sourceHeads)
      ((word.flatMap fun index => target index).map targetHeads) :=
  match word with
  | [] =>
      let comparison := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent first.name value.name)
        (NamedEquivalent.refl first.name) (firstOriginal.trans lastOriginal.symm)
      ⟨first, last, comparison, firstOriginal, lastOriginal⟩
  | index :: remaining =>
      let kept := rows.get index
      let tails := flattenedHeads source target sourceHeads targetHeads rows remaining
      let before := append_ofObservations sourceHeads (source index) (remaining.flatMap fun index => source index)
        kept.first tails.first first kept.source_eq tails.source_eq firstOriginal
      let after := append_ofObservations targetHeads (target index) (remaining.flatMap fun index => target index)
        kept.last tails.last last kept.target_eq tails.target_eq lastOriginal
      ⟨first, last, before.trans ((Congruence.coherentAdd_respects _ _ _ _
        kept.comparison tails.comparison).trans after.symm), firstOriginal, lastOriginal⟩

/-- The head-row constructor retains both supplied complete whole-fold operands literally. -/
theorem flatMap_ofObservations_original {count : Nat} {SourceCell TargetCell : Type}
    (source : VectorData (List SourceCell) count) (target : VectorData (List TargetCell) count)
    (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
    (rows : DependentVector (fun index : Fin count =>
      OutputComparison ((source index).map sourceHeads) ((target index).map targetHeads)))
    (word : List (Fin count)) (first last : CoherentNamed)
    (firstOriginal : first = sumList ((word.flatMap fun index => source index).map sourceHeads))
    (lastOriginal : last = sumList ((word.flatMap fun index => target index).map targetHeads)) :
    (flatMap_ofObservations source target sourceHeads targetHeads rows word first last firstOriginal lastOriginal).first
        = first ∧
    (flatMap_ofObservations source target sourceHeads targetHeads rows word first last firstOriginal lastOriginal).last
        = last := by
  cases word <;> exact ⟨rfl, rfl⟩

/-- Compare two supplied original source words after moving their retained first block to the end.

The original head bank, both block folds and both complete whole folds
remain operands. Exact ordered fold readbacks supply their ownership;
the original append comparisons and commutation derive the cyclic
transport without a source balance, zero correction or period premise.
-/
def cyclic_ofObservations {Index : Type} (heads : Index → CoherentNamed)
    (left right : List Index) (prefixHead suffixHead first last : CoherentNamed)
    (prefixOriginal : prefixHead = sumList (left.map heads))
    (suffixOriginal : suffixHead = sumList (right.map heads))
    (firstOriginal : first = sumList ((left ++ right).map heads))
    (lastOriginal : last = sumList ((right ++ left).map heads)) :
    NamedEquivalent first.name last.name :=
  let before := append_ofObservations heads left right prefixHead suffixHead first
    prefixOriginal suffixOriginal firstOriginal
  let after := append_ofObservations heads right left suffixHead prefixHead last
    suffixOriginal prefixOriginal lastOriginal
  before.trans ((Arithmetic.Add.coherentAdd_comm prefixHead suffixHead).trans after.symm)

section Grouped

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Compare an ordered flat observation fold with the fold of its original row folds.

The word fixes the order and multiplicity of the retained row observations. The
supplied whole values and every local fold are used directly, and only the
missing sum comparison is constructed.
-/
def observed_groups {Cell : Type} {count : Nat}
    (words : Fin count → List Cell)
    (heads : Cell → CoherentNamed) (views : Cell → GeometricApproximation)
    (locals : DependentVector (fun row : Fin count => ObservedFold heads views (words row)))
    (word : List (Fin count)) (whole grouped : CoherentNamed)
    (wholeOriginal : whole = sumList ((word.flatMap words).map heads))
    (groupedOriginal : grouped = sumList (word.map (fun row => (locals.get row).value))) :
    NamedEquivalent whole.name grouped.name := by
  let source := vectorOfFn words
  let target := vectorOfFn (fun row : Fin count => [row])
  let blocks (row : Fin count) := (locals.get row).value
  let rows : DependentVector (fun row : Fin count => OutputComparison
      ((source row).map heads) ((target row).map blocks)) := .ofFn fun row =>
    ⟨(locals.get row).value, CoherentNamed.add (locals.get row).value (CoherentNamed.Coherence.exact 0),
      (Add.coherentAdd_zero_right (locals.get row).value).symm,
      (locals.get row).value_eq.trans
        (congrArg (fun word : List Cell => sumList (word.map heads))
          (vectorOfFn_apply words row)).symm,
      (congrArg (fun word : List (Fin count) => sumList (word.map blocks))
        (vectorOfFn_apply (fun row : Fin count => [row]) row)).symm⟩
  have sourceWord : word.flatMap (fun row => source row) = word.flatMap words :=
    Flatten.flatMap_congr_direct _ _ word (fun row _ => vectorOfFn_apply _ row)
  have targetWord (selected : List (Fin count)) : selected.flatMap (fun row => target row) = selected := by
    induction selected with
    | nil => rfl
    | cons row tail retained =>
      exact (congrArg (fun block => block ++ tail.flatMap (fun row => target row))
        (vectorOfFn_apply (fun row : Fin count => [row]) row)).trans
          (congrArg (List.cons row) retained)
  have sourceOriginal : whole = sumList ((word.flatMap fun row => source row).map heads) :=
    wholeOriginal.trans (congrArg (fun selected => sumList (selected.map heads)) sourceWord).symm
  have targetOriginal : grouped = sumList ((word.flatMap fun row => target row).map blocks) :=
    groupedOriginal.trans (congrArg (fun selected => sumList (selected.map blocks)) (targetWord word)).symm
  let retained := flatMap_ofObservations source target heads blocks rows word whole grouped
    sourceOriginal targetOriginal
  have outputs := flatMap_ofObservations_original source target heads blocks rows word whole grouped
    sourceOriginal targetOriginal
  let first := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name retained.last.name)
    retained.comparison outputs.1
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent whole.name head.name) first outputs.2

end Grouped

section PairCancellation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Empty fibers flatten to the empty ordered word. -/
private theorem emptyFibers {Index Cell : Type} (word : List Index) :
    word.flatMap (fun _ => ([] : List Cell)) = [] := by
  induction word with
  | nil => rfl
  | cons head tail retained => exact retained

/-- Bounded pair views flatten to the same original ordered occurrences. -/
private theorem indexedPairs {Index : Type} (pairs : List (Index × Index)) :
    (List.ofFn (fun index : Fin pairs.length => index)).flatMap
      (fun index => [(pairs[index.val]'index.isLt).1, (pairs[index.val]'index.isLt).2]) =
      pairs.flatMap (fun pair => [pair.1, pair.2]) := by
  have mapped := OfFn.Basic.map_ofFn (function := fun index : Fin pairs.length => index)
    (transform := fun index => pairs[index.val]'index.isLt)
  have original := mapped.trans (OfFn.Basic.ofFn_getElem pairs)
  exact (Flatten.flatMap_map (fun pair => [pair.1, pair.2])
    (fun index : Fin pairs.length => pairs[index.val]'index.isLt) _).symm.trans
      (congrArg (List.flatMap (fun pair => [pair.1, pair.2])) original)

/-- Cancel proved zero pairs in a supplied ordered inventory while retaining its boundary fold.

An actual permutation identifies the same original occurrences with the
boundary followed by paired entries. Each retained pair has a genuine zero
comparison. The four supplied whole folds remain operands of the original
reordering, flattening and append operations; no whole fold is rebuilt.
-/
def cancelPairs {Index : Type} (heads : Index → CoherentNamed)
    (views : Index → GeometricApproximation) (pairs : List (Index × Index)) (boundaryWord : List Index)
    (inventoryWord : List Index)
    (permutation : List.Perm inventoryWord (boundaryWord ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (pairMeanings : ∀ index : Fin pairs.length,
      NamedEquivalent (CoherentNamed.add (heads (pairs[index.val]'index.isLt).1)
        (heads (pairs[index.val]'index.isLt).2)).name (CoherentNamed.Coherence.exact 0).name)
    (inventory : ObservedFold heads views inventoryWord)
    (boundary : ObservedFold heads views boundaryWord)
    (paired : ObservedFold heads views (pairs.flatMap (fun pair => [pair.1, pair.2])))
    (joined : ObservedFold heads views (boundaryWord ++ pairs.flatMap (fun pair => [pair.1, pair.2]))) :
    NamedEquivalent inventory.value.name boundary.value.name := by
  let first := vectorOfFn (fun index : Fin pairs.length =>
    [(pairs[index.val]'index.isLt).1, (pairs[index.val]'index.isLt).2])
  let last := vectorOfFn (fun _ : Fin pairs.length => ([] : List Index))
  let rows : DependentVector (fun index : Fin pairs.length =>
      OutputComparison ((first index).map heads) ((last index).map heads)) :=
    DependentVector.ofFn fun index =>
      let left := heads (pairs[index.val]'index.isLt).1
      let right := heads (pairs[index.val]'index.isLt).2
      ⟨CoherentNamed.add left (CoherentNamed.add right (CoherentNamed.Coherence.exact 0)),
        CoherentNamed.Coherence.exact 0,
        (Congruence.coherentAdd_respects left left
          (CoherentNamed.add right (CoherentNamed.Coherence.exact 0)) right
          (NamedEquivalent.refl _) (Add.coherentAdd_zero_right right)).trans (pairMeanings index),
        (by rewrite [vectorOfFn_apply]; rfl), (by rewrite [vectorOfFn_apply]; rfl)⟩
  have firstOriginal : paired.value = sumList
      (((List.ofFn (fun index : Fin pairs.length => index)).flatMap fun index => first index).map heads) := by
    have same : (List.ofFn (fun index : Fin pairs.length => index)).flatMap (fun index => first index) =
        pairs.flatMap (fun pair => [pair.1, pair.2]) :=
      (Flatten.flatMap_congr_direct _ _ _ (fun index _ => vectorOfFn_apply _ index)).trans (indexedPairs pairs)
    exact paired.value_eq.trans (congrArg (fun word => sumList (word.map heads)) same.symm)
  have lastOriginal : CoherentNamed.Coherence.exact 0 = sumList
      (((List.ofFn (fun index : Fin pairs.length => index)).flatMap fun index => last index).map heads) := by
    have same := emptyFibers (Cell := Index) (List.ofFn (fun index : Fin pairs.length => index))
    have readback := Flatten.flatMap_congr_direct (fun index => last index)
      (fun _ => ([] : List Index)) (List.ofFn (fun index : Fin pairs.length => index))
      (fun index _ => vectorOfFn_apply _ index)
    exact (congrArg (fun word => sumList (word.map heads)) (readback.trans same)).symm
  let flat := flatMap_ofObservations first last heads heads rows
    (List.ofFn (fun index : Fin pairs.length => index)) paired.value (CoherentNamed.Coherence.exact 0)
    firstOriginal lastOriginal
  have pairZero := flat.comparison
  have saved := flatMap_ofObservations_original first last heads heads rows
    (List.ofFn (fun index : Fin pairs.length => index)) paired.value (CoherentNamed.Coherence.exact 0)
    firstOriginal lastOriginal
  have kept : NamedEquivalent paired.value.name flat.last.name :=
    Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent value.name flat.last.name) saved.1) pairZero
  have pairZero : NamedEquivalent paired.value.name (CoherentNamed.Coherence.exact 0).name :=
    Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent paired.value.name value.name) saved.2) kept
  let reordered := reordering_ofComparisons heads views permutation inventory.value joined.value
    inventory.geometric joined.geometric inventory.value_eq joined.value_eq
    inventory.geometric_eq joined.geometric_eq inventory.relation joined.relation
  let appended := append_ofObservations heads boundaryWord (pairs.flatMap (fun pair => [pair.1, pair.2]))
    boundary.value paired.value joined.value boundary.value_eq paired.value_eq joined.value_eq
  exact reordered.trans (appended.trans
    ((Congruence.coherentAdd_respects boundary.value boundary.value paired.value (CoherentNamed.Coherence.exact 0)
      (NamedEquivalent.refl _) pairZero).trans (Add.coherentAdd_zero_right boundary.value)))

end PairCancellation

end Purelib.Approximation.Gaussian.Coherent.Additive.Sum

end
