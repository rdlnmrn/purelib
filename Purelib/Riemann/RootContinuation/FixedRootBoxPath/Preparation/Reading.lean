module

public import Purelib.Riemann.RootContinuation.FixedRootBoxPath.Preparation
import Purelib.RootIsolation.SquareRoot.Owner.Transport
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Requested-time readings of retained root preparations

A reading traverses the original finite preparation. Endpoints and join
parameters reuse their stored owners; an interior leaf point advances that
leaf's original source using its already retained whole-interval payment.
The original first-box comparison certifies every returned owner internally.
-/

public section

namespace Purelib.Riemann.RootContinuation.FixedRootBoxPath.Preparation

open Purelib
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
  (ownerRootName ownerRootName_castOwnerParameter)
open Purelib.Riemann.RootContinuation.FixedRootBoxBudget

variable {firstSource secondSource : Gaussian} {firstOwner : Owner firstSource} {secondOwner : Owner secondSource}
variable {first : Budget firstOwner} {second : Budget secondOwner} {path : PathData first second}

namespace Prepared

/-- Every preparation retains the original first-budget source at its exact left parameter. -/
theorem source_eq : ∀ {left right leftInside rightInside source target}
    (_prepared : Prepared path left right leftInside rightInside source target),
    source = path.First left leftInside
  | _, _, _, _, _, _, .step move => move.source_eq
  | _, _, _, _, _, _, .join _ firstHalf _ => firstHalf.source_eq

/-- Every preparation retains the original first-budget target at its exact right parameter. -/
theorem target_eq : ∀ {left right leftInside rightInside source target}
    (_prepared : Prepared path left right leftInside rightInside source target),
    target = path.First right rightInside
  | _, _, _, _, _, _, .step move => move.target_eq
  | _, _, _, _, _, _, .join _ _ secondHalf => secondHalf.target_eq

/-- The actual final advanced owner refines the same original first-source box. -/
theorem finishOwner_refines : ∀ {left right leftInside rightInside source target}
    (prepared : Prepared path left right leftInside rightInside source target),
    prepared.finishOwner.track.initial.box.Refines firstOwner.track.initial.box
  | _, right, _, rightInside, source, _, .step move => by
      have nested := source.advance_initial_box_refines (path.nonzero right rightInside) move.pointSmall
      have sourceBox : source.track.initial.box = firstOwner.track.initial.box := by
        rewrite [move.source_eq, path.first_box]
        rfl
      change move.advanced.track.initial.box.Refines firstOwner.track.initial.box
      rewrite [move.advanced_eq, move_eq_advance]
      exact Eq.mp (congrArg (fun box =>
        (source.advance (path.nonzero right rightInside) move.pointSmall).track.initial.box.Refines box)
          sourceBox) nested
  | _, _, _, _, _, _, .join _ _ secondHalf => secondHalf.finishOwner_refines

end Prepared

set_option genInjectivity false in
/-- A cached actual root reading at one exact requested parameter of the original path.

The returned owner keeps its original refinement witness into the first
source box. This is a trace query result, retaining an owner rather than
replacing its name by a sampler or re-isolating a root.
-/
structure Reading (path : PathData first second) (time : Coordinate) where
  /-- The complete actual owner at the exact requested path parameter. -/ owner : Owner (path.point time)
  /-- Its original initial box refines the retained first-source box. -/
  refines : owner.track.initial.box.Refines firstOwner.track.initial.box

constructive_injectivity Reading

namespace Reading

/-- Reindex one retained owner at an equal requested time, preserving its complete original box witness. -/
private def atOwner {endpoint time : Coordinate} (equal : endpoint = time)
    (owner : Owner (path.point endpoint))
    (refines : owner.track.initial.box.Refines firstOwner.track.initial.box) : Reading path time :=
  { owner := SquareRoot.Owner.Transport.castOwnerParameter (congrArg path.point equal) owner
    refines := by
      rewrite [SquareRoot.Owner.Transport.castOwnerParameter_initial_box]
      exact refines }

/-- Reuse an exact fixed-budget cache at the requested parameter. -/
private def atCache {endpoint time : Coordinate} (equal : endpoint = time) (inside : Inside endpoint)
    (owner : Owner (path.point endpoint)) (cache_eq : owner = path.First endpoint inside) : Reading path time :=
  atOwner equal owner (by rewrite [cache_eq, path.first_box]; exact Box.refines_refl _)

/-- Compare the retained queried owner with the separate original first-budget owner at the same requested time. -/
def agrees (reading : Reading path time) (inside : Inside time) :
    NamedEquivalent (ownerRootName reading.owner.parameterNonzero reading.owner)
      (ownerRootName (path.First time inside).parameterNonzero (path.First time inside)) :=
  (path.firstRetained time inside reading.owner reading.refines).symm

open Purelib.RootIsolation.SquareRoot.Owner in
/-- Compare a retained queried owner with a supplied owner at an equal parameter.

The supplied owner refines the original first-source box. The retained
query's agreement and the original path-reading comparison use the same
canonical first-budget reference; only the displayed parameter indices move.
-/
def retainedEquivalent {time : Coordinate} (reading : Reading path time) (inside : Inside time)
    {target : Gaussian} (equal : path.point time = target) (independent : Owner target)
    (refines : independent.track.initial.box.Refines firstOwner.track.initial.box) :
    NamedEquivalent
      (ownerRootName (Transport.castOwnerParameter equal reading.owner).parameterNonzero
        (Transport.castOwnerParameter equal reading.owner))
      (ownerRootName independent.parameterNonzero independent) := by
  let atPath := Transport.castOwnerParameter equal.symm independent
  have atPathRefines : atPath.track.initial.box.Refines firstOwner.track.initial.box :=
    Transport.castOwnerParameter_refines equal.symm independent refines
  have canonical := path.firstRetained time inside atPath atPathRefines
  have compared := (reading.agrees inside).trans canonical
  exact Approximation.Gaussian.Equivalence.NamedEquivalent.transport
    (ownerRootName_castOwnerParameter equal reading.owner).symm
    (ownerRootName_castOwnerParameter equal.symm independent) compared

end Reading

namespace Prepared

/-- Read a join with its literal caches, invoking only the selected finish or child query. -/
private def readJoin {left middle right : Coordinate} (leftInside : Inside left) (middleInside : Inside middle)
    (source : Owner (path.point left)) (center : Owner (path.point middle))
    (source_eq : source = path.First left leftInside) (center_eq : center = path.First middle middleInside)
    (time : Coordinate) (between : left ≤ time ∧ time ≤ right)
    (finish : right = time → Reading path time)
    (earlier : left ≤ time ∧ time ≤ middle → Reading path time)
    (later : middle ≤ time ∧ time ≤ right → Reading path time) : Reading path time :=
  if left_eq : left = time then
    Reading.atCache left_eq leftInside source source_eq
  else if right_eq : right = time then
    finish right_eq
  else if middle_eq : middle = time then
    Reading.atCache middle_eq middleInside center center_eq
  else if before : time ≤ middle then
    earlier ⟨between.1, before⟩
  else
    later ⟨Fraction.Order.Arithmetic.le_of_lt_direct
      (Fraction.Order.Arithmetic.lt_of_not_ge_direct before), between.2⟩

/-- Query the original prepared trace, reusing its exact endpoint and middle caches.

Only an interior leaf reading performs an advance. Its displacement is paid
by that leaf's original whole-subinterval movement certificate and source
clearance; no preparation or root isolation is repeated.
-/
def read : ∀ {left right leftInside rightInside source target},
    Prepared path left right leftInside rightInside source target → (time : Coordinate) →
    left ≤ time ∧ time ≤ right → Reading path time
  | left, right, leftInside, rightInside, source, _, .step move, time, between =>
      if left_eq : left = time then
        Reading.atCache left_eq leftInside source move.source_eq
      else if right_eq : right = time then
        Reading.atOwner right_eq move.advanced (Prepared.finishOwner_refines (.step move))
      else
        let inside : Inside time := ⟨leftInside.1.trans between.1, between.2.trans rightInside.2⟩
        let small := (move.movement time between).trans_lt move.small
        let advanced := source.advance (path.nonzero time inside) small
        { owner := advanced
          refines := by
            have sourceBox : source.track.initial.box = firstOwner.track.initial.box := by
              rewrite [move.source_eq, path.first_box]
              rfl
            exact Eq.mp (congrArg (fun box => advanced.track.initial.box.Refines box) sourceBox)
              (source.advance_initial_box_refines (path.nonzero time inside) small) }
  | _, _, leftInside, _, source, _, .join _ firstHalf secondHalf, time, between =>
      readJoin leftInside _ source _ firstHalf.source_eq firstHalf.target_eq time between
        (fun equal => Reading.atOwner equal secondHalf.finishOwner secondHalf.finishOwner_refines)
        (firstHalf.read time) (secondHalf.read time)

/-- A left-endpoint trace query returns the identical retained source owner. -/
theorem read_source {left right leftInside rightInside source target}
    (prepared : Prepared path left right leftInside rightInside source target) (ordered : left ≤ right) :
    (prepared.read left ⟨Fraction.Order.Basic.le_refl _, ordered⟩).owner = source := by
  cases prepared with
  | step move => simp only [read, dite_eq_left rfl, -eq_self, -iff_self]; rfl
  | join middle_eq firstHalf secondHalf => simp only [read, readJoin, dite_eq_left rfl, -eq_self, -iff_self]; rfl

/-- A distinct right-endpoint query returns the identical actual final advanced owner before its cached handoff. -/
theorem read_finish {left right leftInside rightInside source target}
    (prepared : Prepared path left right leftInside rightInside source target)
    (ordered : left ≤ right) (different : left ≠ right) :
    (prepared.read right ⟨ordered, Fraction.Order.Basic.le_refl _⟩).owner = prepared.finishOwner := by
  cases prepared with
  | step move => simp only [read, dite_eq_right different, dite_eq_left rfl, -eq_self, -iff_self]; rfl
  | join middle_eq firstHalf secondHalf =>
      simp only [read, readJoin, dite_eq_right different, dite_eq_left rfl, -eq_self, -iff_self]
      rfl

/-- Acquire the final advanced owner by visiting only the original subdivision's last leaf. -/
private def finishAtDepth : (depth : Nat) → (left right : Coordinate) →
    (leftInside : Inside left) → (rightInside : Inside right) →
    (source : Owner (path.point left)) → (target : Owner (path.point right)) →
    source = path.First left leftInside → target = path.First right rightInside → left ≤ right →
    quarterRadius (path.scale * (right - left) ^ 2) depth < first.clearance →
    {owner : Owner (path.point right) // owner.track.initial.box.Refines firstOwner.track.initial.box}
  | 0, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small =>
    let leaf := Prepared.step (Step.build path left right leftInside rightInside source target source_eq target_eq
      ordered (leaf_paid path small))
    ⟨leaf.finishOwner, leaf.finishOwner_refines⟩
  | depth + 1, left, right, leftInside, rightInside, _, target, _, target_eq, ordered, small =>
    let middle := (left + right) / 2
    let middleInside := PathData.midpoint_inside leftInside rightInside
    let center := path.First middle middleInside
    finishAtDepth depth middle right middleInside rightInside center target rfl target_eq
      (midpoint_ordered ordered).2 (midpoint_paid path small).2

/-- The selected last leaf gives exactly the complete preparation's finish and refinement. -/
private theorem finishAtDepth_eq : ∀ (depth : Nat) (left right : Coordinate)
    (leftInside : Inside left) (rightInside : Inside right)
    (source : Owner (path.point left)) (target : Owner (path.point right))
    (source_eq : source = path.First left leftInside) (target_eq : target = path.First right rightInside)
    (ordered : left ≤ right)
    (small : quarterRadius (path.scale * (right - left) ^ 2) depth < first.clearance),
    let complete := atDepth path depth left right leftInside rightInside source target source_eq target_eq ordered small
    finishAtDepth depth left right leftInside rightInside source target source_eq target_eq ordered small =
      ⟨complete.finishOwner, complete.finishOwner_refines⟩
  | 0, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small => by
    dsimp only
    rw [atDepth_zero]
    rfl
  | depth + 1, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small => by
    dsimp only
    rw [atDepth_succ]
    let middle := (left + right) / 2
    let middleInside := PathData.midpoint_inside leftInside rightInside
    exact finishAtDepth_eq depth middle right middleInside rightInside (path.First middle middleInside) target
      rfl target_eq (midpoint_ordered ordered).2 (midpoint_paid path small).2

/-- Read the original dyadic preparation along one selected branch.

The given endpoint caches and strict subdivision payment are those of
`atDepth`. The root, subdivision midpoint, and leaf operations coincide
with the complete reader. A query uses the selected cached endpoint,
an interior leaf, or the last leaf at the right endpoint.
-/
def readAtDepth : (depth : Nat) → (left right : Coordinate) →
    (leftInside : Inside left) → (rightInside : Inside right) →
    (source : Owner (path.point left)) → (target : Owner (path.point right)) →
    source = path.First left leftInside → target = path.First right rightInside → left ≤ right →
    quarterRadius (path.scale * (right - left) ^ 2) depth < first.clearance →
    (time : Coordinate) → left ≤ time ∧ time ≤ right → Reading path time
  | 0, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small, time, between =>
    let leaf := Prepared.step (Step.build path left right leftInside rightInside source target source_eq target_eq
      ordered (leaf_paid path small))
    leaf.read time between
  | depth + 1, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small,
      time, between =>
    let middle := (left + right) / 2
    let middleInside := PathData.midpoint_inside leftInside rightInside
    let center := path.First middle middleInside
    let orders := midpoint_ordered ordered
    let payments := midpoint_paid path small
    readJoin leftInside middleInside source center source_eq rfl time between
      (fun equal =>
        let final := finishAtDepth depth middle right middleInside rightInside center target rfl target_eq
          orders.2 payments.2
        Reading.atOwner equal final.val final.property)
      (readAtDepth depth left middle leftInside middleInside source center source_eq rfl orders.1 payments.1 time)
      (readAtDepth depth middle right middleInside rightInside center target rfl target_eq orders.2 payments.2 time)

/-- The selected branch returns the identical complete-tree reading, including its retained owner and refinement. -/
theorem readAtDepth_eq : ∀ (depth : Nat) (left right : Coordinate)
    (leftInside : Inside left) (rightInside : Inside right)
    (source : Owner (path.point left)) (target : Owner (path.point right))
    (source_eq : source = path.First left leftInside) (target_eq : target = path.First right rightInside)
    (ordered : left ≤ right)
    (small : quarterRadius (path.scale * (right - left) ^ 2) depth < first.clearance)
    (time : Coordinate) (between : left ≤ time ∧ time ≤ right),
    readAtDepth depth left right leftInside rightInside source target source_eq target_eq ordered small time between =
      (atDepth path depth left right leftInside rightInside source target source_eq target_eq ordered small).read
        time between
  | 0, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small, time, between => by
    rw [atDepth_zero]
    rfl
  | depth + 1, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small,
      time, between => by
    rw [atDepth_succ]
    let middle := (left + right) / 2
    let middleInside := PathData.midpoint_inside leftInside rightInside
    let center := path.First middle middleInside
    let orders := midpoint_ordered ordered
    let payments := midpoint_paid path small
    let earlier :=
      atDepth path depth left middle leftInside middleInside source center source_eq rfl orders.1 payments.1
    let later :=
      atDepth path depth middle right middleInside rightInside center target rfl target_eq orders.2 payments.2
    change readJoin leftInside middleInside source center source_eq rfl time between
      (fun equal =>
        let final := finishAtDepth depth middle right middleInside rightInside center target rfl target_eq
          orders.2 payments.2
        Reading.atOwner equal final.val final.property)
      (readAtDepth depth left middle leftInside middleInside source center source_eq rfl orders.1 payments.1 time)
      (readAtDepth depth middle right middleInside rightInside center target rfl target_eq orders.2 payments.2 time) =
      readJoin leftInside middleInside source center earlier.source_eq earlier.target_eq time between
        (fun equal => Reading.atOwner equal later.finishOwner later.finishOwner_refines)
        (earlier.read time) (later.read time)
    unfold readJoin
    by_cases left_eq : left = time
    · simp only [dite_eq_left left_eq, -eq_self, -iff_self]
      rfl
    · simp only [dite_eq_right left_eq, -eq_self, -iff_self]
      by_cases right_eq : right = time
      · simp only [dite_eq_left right_eq, -eq_self, -iff_self]
        exact congrArg (fun final : {owner : Owner (path.point right) //
            owner.track.initial.box.Refines firstOwner.track.initial.box} =>
          Reading.atOwner right_eq final.val final.property)
          (finishAtDepth_eq depth middle right middleInside rightInside center target rfl target_eq orders.2 payments.2)
      · simp only [dite_eq_right right_eq, -eq_self, -iff_self]
        by_cases midpoint_eq : (left + right) / 2 = time
        · simp only [dite_eq_left midpoint_eq, -eq_self, -iff_self]
          rfl
        · simp only [dite_eq_right midpoint_eq, -eq_self, -iff_self]
          by_cases before : time ≤ (left + right) / 2
          · simp only [dite_eq_left before, -eq_self, -iff_self]
            exact readAtDepth_eq depth left middle leftInside middleInside source center source_eq rfl
              orders.1 payments.1 time ⟨between.1, before⟩
          · simp only [dite_eq_right before, -eq_self, -iff_self]
            exact readAtDepth_eq depth middle right middleInside rightInside center target rfl target_eq
              orders.2 payments.2 time ⟨Fraction.Order.Arithmetic.le_of_lt_direct
                (Fraction.Order.Arithmetic.lt_of_not_ge_direct before), between.2⟩

end Prepared

namespace Result

/-- Query the retained complete preparation at an exact unit-interval parameter. -/
def read (result : Result path) (time : Coordinate) (inside : Inside time) : Reading path time :=
  result.prepared.read time inside

/-- The complete preparation's starting query retains its original cached source. -/
theorem read_source (result : Result path) :
    (result.read 0 (by decide +kernel)).owner = result.source :=
  result.prepared.read_source (by decide +kernel)

/-- The complete preparation's terminal query retains its actual final advanced owner. -/
theorem read_finish (result : Result path) :
    (result.read 1 (by decide +kernel)).owner = result.finishOwner :=
  result.prepared.read_finish (by decide +kernel) (by decide +kernel)

end Result

namespace Plan

/-- Query a single branch from the retained original depth, payment and endpoint caches. -/
def read (plan : Plan path) (time : Coordinate) (inside : Inside time) : Reading path time :=
  Prepared.readAtDepth plan.depth 0 1 Inside.zero Inside.one plan.source plan.target
    plan.source_eq plan.target_eq (by decide +kernel) plan.paid time inside

/-- The one-branch query gives the identical reading of the original complete preparation. -/
theorem read_eq (plan : Plan path) (time : Coordinate) (inside : Inside time) :
    plan.read time inside = plan.complete.read time inside := by
  exact Prepared.readAtDepth_eq plan.depth 0 1 Inside.zero Inside.one plan.source plan.target
    plan.source_eq plan.target_eq (by decide +kernel) plan.paid time inside

end Plan

end Purelib.Riemann.RootContinuation.FixedRootBoxPath.Preparation
