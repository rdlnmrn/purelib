module

public import Purelib.Riemann.RootContinuation.FixedRootBoxPath
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.RootIsolation.SquareRoot.Owner.Transport
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual finite owner moves on fixed-box parameter paths

Each dyadic leaf advances its retained source owner and keeps both the actual
advanced owner and the cached fixed-box endpoint owner. Their operational
handoff is derived internally. Recursive halves share the identical cached
middle owner, while each leaf bounds the whole original parameter subinterval.
-/

public section

namespace Purelib.Riemann.RootContinuation.FixedRootBoxPath.Preparation

open Purelib.Data.Gaussian

open Purelib.Data.Rat.Fraction.Order

open Purelib
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
  (ownerRootName ownerRootName_castOwnerParameter)
open Purelib.Riemann.RootContinuation.FixedRootBoxBudget
open Purelib.Approximation.Gaussian

attribute [local irreducible] ownerRootName

variable {firstSource secondSource : Gaussian} {firstOwner : Owner firstSource} {secondOwner : Owner secondSource}
variable {first : Budget firstOwner} {second : Budget secondOwner} (path : PathData first second)

/-- Advance the retained original owner to the same path's certified endpoint using its own movement payment. -/
@[irreducible] def move {left : Coordinate} (right : Coordinate) (rightInside : Inside right)
    (source : Owner (path.point left))
    (small : Norm.Basic.normSq (path.point left - path.point right) <
      source.track.initial.clearance.bound) : Owner (path.point right) :=
  source.advance (path.nonzero right rightInside) small

/-- The path move is the original owner's actual accepted advancement with the same endpoint and payment. -/
theorem move_eq_advance {left : Coordinate} (right : Coordinate) (rightInside : Inside right)
    (source : Owner (path.point left))
    (small : Norm.Basic.normSq (path.point left - path.point right) <
      source.track.initial.clearance.bound) :
    move path right rightInside source small = source.advance (path.nonzero right rightInside) small := by
  unfold move
  rfl

/-- The retained path scale bounds movement throughout an ordered original subinterval. -/
private theorem interval_movement {left right time : Coordinate}
    (leftInside : Inside left) (rightInside : Inside right) (between : left ≤ time ∧ time ≤ right) :
    Norm.Basic.normSq (path.point left - path.point time) ≤ path.scale * (right - left) ^ 2 := by
  rewrite [Norm.Basic.normSq_eq_canonical]
  have timeInside : Inside time := ⟨leftInside.1.trans between.1, between.2.trans rightInside.2⟩
  have difference := Arithmetic.sub_le_sub_right_direct between.2 left
  exact (path.variation left time leftInside timeInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct between.1) difference 2)
      path.scale_nonnegative)

set_option genInjectivity false in
/-- One actual owner advance with its original source, cached endpoint and whole-subinterval movement certificate. -/
structure Step (left right : Coordinate) (leftInside : Inside left) (rightInside : Inside right)
    (source : Owner (path.point left)) (target : Owner (path.point right)) where
  /-- The source cache is the original fixed-budget construction at the same parameter. -/
  source_eq : source = path.First left leftInside
  /-- The target cache is the original fixed-budget construction at the same endpoint. -/
  target_eq : target = path.First right rightInside
  /-- The retained original subinterval is ordered. -/ ordered : left ≤ right
  /-- The path's whole-subinterval scale is paid against this exact source owner. -/
  small : path.scale * (right - left) ^ 2 < source.track.initial.clearance.bound
  /-- The retained payment for the exact original endpoint displacement. -/
  pointSmall : Norm.Basic.normSq (path.point left - path.point right) <
    source.track.initial.clearance.bound
  /-- The actual advanced owner retained before its endpoint handoff. -/ advanced : Owner (path.point right)
  /-- The advanced cache is the original source owner's actual accepted move. -/
  advanced_eq : advanced = move path right rightInside source pointSmall
  /-- The actual moving owner agrees with the separate original cached endpoint owner. -/
  handoff : NamedEquivalent (ownerRootName advanced.parameterNonzero advanced)
    (ownerRootName target.parameterNonzero target)
  /-- Every intermediate original path point satisfies this same source-owned movement payment. -/
  movement : ∀ time, left ≤ time ∧ time ≤ right →
    Norm.Basic.normSq (path.point left - path.point time) ≤ path.scale * (right - left) ^ 2

constructive_injectivity Step

namespace Step

/-- Advance the retained original source and derive its handoff to the supplied exact endpoint cache. -/
def build (left right : Coordinate) (leftInside : Inside left) (rightInside : Inside right)
    (source : Owner (path.point left)) (target : Owner (path.point right))
    (source_eq : source = path.First left leftInside) (target_eq : target = path.First right rightInside)
    (ordered : left ≤ right) (small : path.scale * (right - left) ^ 2 < first.clearance) :
    Step path left right leftInside rightInside source target := by
  have sourceSmall : path.scale * (right - left) ^ 2 < source.track.initial.clearance.bound := by
    rewrite [source_eq, path.first_clearance]
    exact small
  have moveSmall : Norm.Basic.normSq (path.point left - path.point right) <
      source.track.initial.clearance.bound := by
    rewrite [Norm.Basic.normSq_eq_canonical]
    exact (path.variation left right leftInside rightInside).trans_lt sourceSmall
  let advanced := move path right rightInside source moveSmall
  have refines : advanced.track.initial.box.Refines firstOwner.track.initial.box := by
    have nested := source.advance_initial_box_refines (path.nonzero right rightInside) moveSmall
    have sourceBox : source.track.initial.box = firstOwner.track.initial.box := by
      rewrite [source_eq, path.first_box]
      rfl
    have moved : advanced = source.advance (path.nonzero right rightInside) moveSmall :=
      move_eq_advance path right rightInside source moveSmall
    rewrite [moved]
    exact Eq.mp (congrArg (fun targetBox =>
      (source.advance (path.nonzero right rightInside) moveSmall).track.initial.box.Refines targetBox) sourceBox) nested
  have handoff : NamedEquivalent (ownerRootName advanced.parameterNonzero advanced)
      (ownerRootName target.parameterNonzero target) := by
    rewrite [target_eq]
    exact (path.firstRetained right rightInside advanced refines).symm
  exact
    { source_eq := source_eq
      target_eq := target_eq
      ordered := ordered
      small := sourceSmall
      pointSmall := moveSmall
      advanced := advanced
      advanced_eq := rfl
      handoff := handoff
      movement := fun _ between => interval_movement path leftInside rightInside between }

end Step

set_option genInjectivity false in
/-- A finite dyadic preparation whose two halves share their exact retained middle owner. -/
inductive Prepared : (left right : Coordinate) → (leftInside : Inside left) → (rightInside : Inside right) →
    Owner (path.point left) → Owner (path.point right) → Type
  /-- An actual leaf keeps the source move and its cached endpoint handoff. -/
  | step {left right leftInside rightInside source target}
      (move : Step path left right leftInside rightInside source target) :
      Prepared left right leftInside rightInside source target
  /-- Adjacent halves retain the identical original middle owner as their dependent index. -/
  | join {left middle right leftInside middleInside rightInside source center target}
      (middle_eq : middle = (left + right) / 2)
      (firstHalf : Prepared left middle leftInside middleInside source center)
      (secondHalf : Prepared middle right middleInside rightInside center target) :
      Prepared left right leftInside rightInside source target

constructive_injectivity Prepared

namespace Prepared

/-- Read the actual final advanced owner before its retained fixed-box handoff. -/
@[expose] def finishOwner : ∀ {left right leftInside rightInside source target},
    Prepared path left right leftInside rightInside source target → Owner (path.point right)
  | _, _, _, _, _, _, .step move => move.advanced
  | _, _, _, _, _, _, .join _ _ secondHalf => secondHalf.finishOwner

/-- The actual final advanced owner agrees with the exact cached endpoint retained by the same preparation. -/
def finish_agrees : ∀ {left right leftInside rightInside source target}
    (prepared : Prepared path left right leftInside rightInside source target),
    NamedEquivalent (ownerRootName prepared.finishOwner.parameterNonzero prepared.finishOwner)
      (ownerRootName target.parameterNonzero target)
  | _, _, _, _, _, _, .step move => move.handoff
  | _, _, _, _, _, _, .join _ _ secondHalf => secondHalf.finish_agrees

/-- Both halves of the original dyadic subdivision retain the directed interval order. -/
theorem midpoint_ordered {left right : Coordinate} (ordered : left ≤ right) :
    left ≤ (left + right) / 2 ∧ (left + right) / 2 ≤ right := by
  let middle := (left + right) / 2
  have leftOrdered : left ≤ middle := by
    have translated := Arithmetic.add_le_add_right_direct ordered left
    apply (Fraction.Order.Field.le_div_iff_pos (by decide +kernel : (0 : Coordinate) < 2)).mpr
    calc
      left * 2 = left + left := by ring1
      _ ≤ right + left := translated
      _ = left + right := Fraction.Field.add_comm _ _
  have rightOrdered : middle ≤ right := by
    apply (Fraction.Order.Field.div_le_iff_pos (by decide +kernel : (0 : Coordinate) < 2)).mpr
    calc
      left + right ≤ right + right := Arithmetic.add_le_add_right_direct ordered right
      _ = right * 2 := by ring1
  exact ⟨leftOrdered, rightOrdered⟩

/-- Both original midpoint halves have the parent's exact quarter-radius payment.

The two equal squared half-widths turn one parent subdivision into one
fewer subdivision for either child, with the same strict first clearance.
-/
theorem midpoint_paid {depth : Nat} {left right : Coordinate}
    (small : quarterRadius (path.scale * (right - left) ^ 2) (depth + 1) < first.clearance) :
    quarterRadius (path.scale * ((left + right) / 2 - left) ^ 2) depth < first.clearance ∧
    quarterRadius (path.scale * (right - (left + right) / 2) ^ 2) depth < first.clearance := by
  let middle := (left + right) / 2
  have firstSmall : quarterRadius (path.scale * (middle - left) ^ 2) depth < first.clearance := by
    have equal : quarterRadius (path.scale * (middle - left) ^ 2) depth =
        quarterRadius (path.scale * (right - left) ^ 2) (depth + 1) := by
      unfold middle
      rewrite [PathData.midpoint_sub_left, PathData.half_square,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
      ring1
    exact Eq.mp (congrArg (fun value => value < first.clearance) equal.symm) small
  have secondSmall : quarterRadius (path.scale * (right - middle) ^ 2) depth < first.clearance := by
    have equal : quarterRadius (path.scale * (right - middle) ^ 2) depth =
        quarterRadius (path.scale * (right - left) ^ 2) (depth + 1) := by
      unfold middle
      rewrite [PathData.right_sub_midpoint, PathData.half_square,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
      ring1
    exact Eq.mp (congrArg (fun value => value < first.clearance) equal.symm) small
  exact ⟨firstSmall, secondSmall⟩

/-- Zero remaining subdivisions give the exact original full-width leaf payment. -/
theorem leaf_paid {left right : Coordinate}
    (small : quarterRadius (path.scale * (right - left) ^ 2) 0 < first.clearance) :
    path.scale * (right - left) ^ 2 < first.clearance := by
  rewrite [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct] at small
  exact small

/-- Prepare every original subinterval at a sufficient finite dyadic depth, computing each middle owner once. -/
def atDepth : (depth : Nat) → (left right : Coordinate) → (leftInside : Inside left) → (rightInside : Inside right) →
    (source : Owner (path.point left)) → (target : Owner (path.point right)) →
    source = path.First left leftInside → target = path.First right rightInside → left ≤ right →
    quarterRadius (path.scale * (right - left) ^ 2) depth < first.clearance →
    Prepared path left right leftInside rightInside source target
  | 0, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small =>
      .step (Step.build path left right leftInside rightInside source target source_eq target_eq ordered
        (leaf_paid path small))
  | depth + 1, left, right, leftInside, rightInside, source, target, source_eq, target_eq, ordered, small => by
      let middle := (left + right) / 2
      have middleInside : Inside middle := PathData.midpoint_inside leftInside rightInside
      let center := path.First middle middleInside
      have orderedHalves := midpoint_ordered ordered
      have paidHalves := midpoint_paid path small
      exact .join rfl
        (atDepth depth left middle leftInside middleInside source center source_eq rfl orderedHalves.1 paidHalves.1)
        (atDepth depth middle right middleInside rightInside center target rfl target_eq orderedHalves.2 paidHalves.2)

/-- A zero-depth preparation is exactly the original paid leaf. -/
theorem atDepth_zero {left right leftInside rightInside source target}
    (source_eq : source = path.First left leftInside) (target_eq : target = path.First right rightInside)
    (ordered : left ≤ right)
    (small : quarterRadius (path.scale * (right - left) ^ 2) 0 < first.clearance) :
    atDepth path 0 left right leftInside rightInside source target source_eq target_eq ordered small =
      .step (Step.build path left right leftInside rightInside source target source_eq target_eq ordered
        (leaf_paid path small)) := by
  rfl

/-- A positive-depth preparation joins exactly its two original paid halves at the same midpoint cache. -/
theorem atDepth_succ (depth : Nat) {left right leftInside rightInside source target}
    (source_eq : source = path.First left leftInside) (target_eq : target = path.First right rightInside)
    (ordered : left ≤ right)
    (small : quarterRadius (path.scale * (right - left) ^ 2) (depth + 1) < first.clearance) :
    let middle := (left + right) / 2
    let middleInside := PathData.midpoint_inside leftInside rightInside
    let center := path.First middle middleInside
    let orders := midpoint_ordered ordered
    let payments := midpoint_paid path small
    atDepth path (depth + 1) left right leftInside rightInside source target source_eq target_eq ordered small =
      .join rfl (atDepth path depth left middle leftInside middleInside source center source_eq rfl
        orders.1 payments.1)
        (atDepth path depth middle right middleInside rightInside center target rfl target_eq orders.2 payments.2) := by
  rfl

end Prepared

set_option genInjectivity false in
/-- A complete actual finite preparation with its computed depth and both original cached endpoint owners. -/
structure Result where
  /-- The computed sufficient dyadic preparation depth. -/ depth : Nat
  /-- The depth is the original finite quarter-radius search against the retained first clearance. -/
  depth_eq : depth = Geometric.Search.firstQuarterBelow path.scale 0 first.clearance
  /-- The actual cached starting fixed-box owner. -/ source : Owner (path.point 0)
  /-- The source is the original fixed-budget point construction. -/
  source_eq : source = path.First 0 (by decide +kernel)
  /-- The actual cached endpoint fixed-box owner. -/ target : Owner (path.point 1)
  /-- The endpoint cache is the original fixed-budget point construction. -/
  target_eq : target = path.First 1 (by decide +kernel)
  /-- The finite actual moves and original shared-owner handoffs. -/
  prepared : Prepared path 0 1 (by decide +kernel) (by decide +kernel) source target

constructive_injectivity Result

set_option genInjectivity false in
/-- The original dyadic request with its sufficient depth and cached endpoint owners.

The original width and strict first-box payment certify every split.
Both complete preparation and an individual query can use the same
retained endpoint data.
-/
structure Plan where
  /-- The original computed sufficient dyadic depth. -/ depth : Nat
  /-- Depth uses the original finite search at this path's first clearance. -/
  depth_eq : depth = Geometric.Search.firstQuarterBelow path.scale 0 first.clearance
  /-- The original strict movement payment for the selected subdivision depth. -/
  paid : quarterRadius (path.scale * (1 - 0) ^ 2) depth < first.clearance
  /-- The actual cached starting fixed-box owner. -/ source : Owner (path.point 0)
  /-- The source is the original fixed-budget point construction. -/
  source_eq : source = path.First 0 (by decide +kernel)
  /-- The actual cached endpoint fixed-box owner. -/ target : Owner (path.point 1)
  /-- The target is the original fixed-budget point construction. -/
  target_eq : target = path.First 1 (by decide +kernel)

constructive_injectivity Plan

namespace Plan

/-- Compute the original sufficient depth and the two original fixed-box endpoint caches. -/
def build : Plan path := by
  let depth := Geometric.Search.firstQuarterBelow path.scale 0 first.clearance
  have paid : quarterRadius (path.scale * (1 - 0) ^ 2) depth < first.clearance := by
    rewrite [show (1 - 0 : Coordinate) = 1 by ring1, one_pow, Fraction.Field.mul_one_direct]
    exact Geometric.Search.firstQuarterBelow_accurate path.scale path.scale_nonnegative 0 first.clearance
      first.clearance_positive
  exact
    { depth := depth
      depth_eq := rfl
      paid := paid
      source := path.First 0 (by decide +kernel)
      source_eq := rfl
      target := path.First 1 (by decide +kernel)
      target_eq := rfl }

/-- Construct the original complete dyadic preparation from the retained depth and endpoint caches. -/
@[expose] def complete (plan : Plan path) : Result path :=
  { depth := plan.depth
    depth_eq := plan.depth_eq
    source := plan.source
    source_eq := plan.source_eq
    target := plan.target
    target_eq := plan.target_eq
    prepared := Prepared.atDepth path plan.depth 0 1 (by decide +kernel) (by decide +kernel) plan.source plan.target
      plan.source_eq plan.target_eq (by decide +kernel) plan.paid }

end Plan

namespace Result

/-- Compute sufficient finite depth and construct actual moves retaining the same cached endpoint owners. -/
def build : Result path := (Plan.build path).complete

/-- Completing the original planned depth and caches gives exactly the original full builder. -/
theorem build_eq : build path = (Plan.build path).complete := by rfl

/-- The actual final advanced owner retained by the complete preparation. -/
@[expose] def finishOwner (result : Result path) : Owner (path.point 1) := result.prepared.finishOwner

/-- The complete preparation derives operational agreement of its actual advanced finish with its cached target. -/
def finish_agrees (result : Result path) :
    NamedEquivalent (ownerRootName result.finishOwner.parameterNonzero result.finishOwner)
      (ownerRootName result.target.parameterNonzero result.target) :=
  result.prepared.finish_agrees

open Purelib.RootIsolation.SquareRoot.Owner in
/-- Compare the retained source with a supplied owner at an equal initial parameter.

The supplied owner refines the original first-source box. The cached source
identity and original path-reading comparison retain both complete owners;
only their displayed parameter indices are transported.
-/
def sourceRetainedEquivalent (result : Result path) {target : Gaussian}
    (equal : path.point 0 = target) (reading : Owner target)
    (refines : reading.track.initial.box.Refines firstOwner.track.initial.box) :
    NamedEquivalent
      (ownerRootName (Transport.castOwnerParameter equal result.source).parameterNonzero
        (Transport.castOwnerParameter equal result.source))
      (ownerRootName reading.parameterNonzero reading) := by
  let atPath := Transport.castOwnerParameter equal.symm reading
  have atPathRefines : atPath.track.initial.box.Refines firstOwner.track.initial.box :=
    Transport.castOwnerParameter_refines equal.symm reading refines
  have independentAgreement := path.firstRetained 0 (by decide +kernel) atPath atPathRefines
  have cachedName := congrArg (fun owner : Owner (path.point 0) =>
    @ownerRootName (path.point 0) owner.parameterNonzero owner) result.source_eq
  have moved := Equivalence.NamedEquivalent.transport cachedName.symm rfl independentAgreement
  exact Equivalence.NamedEquivalent.transport
    (ownerRootName_castOwnerParameter equal result.source).symm
    (ownerRootName_castOwnerParameter equal.symm reading) moved

open Purelib.RootIsolation.SquareRoot.Owner in
/-- Compare the retained actual finish with a supplied owner at an equal endpoint parameter.

The supplied owner refines the original first-source box. The retained
finish agreement and cached target feed the original path-reading comparison.
Only the displayed parameter indices change; the retained preparation and
supplied owner remain fixed.
-/
def finishRetainedEquivalent (result : Result path) {target : Gaussian}
    (equal : path.point 1 = target) (reading : Owner target)
    (refines : reading.track.initial.box.Refines firstOwner.track.initial.box) :
    NamedEquivalent
      (ownerRootName (Transport.castOwnerParameter equal result.finishOwner).parameterNonzero
        (Transport.castOwnerParameter equal result.finishOwner))
      (ownerRootName reading.parameterNonzero reading) := by
  let atPath := Transport.castOwnerParameter equal.symm reading
  have atPathRefines : atPath.track.initial.box.Refines firstOwner.track.initial.box :=
    Transport.castOwnerParameter_refines equal.symm reading refines
  have independentAgreement := path.firstRetained 1 (by decide +kernel) atPath atPathRefines
  have cachedName := congrArg (fun owner : Owner (path.point 1) =>
    @ownerRootName (path.point 1) owner.parameterNonzero owner) result.target_eq
  have moved := result.finish_agrees.trans
    (Equivalence.NamedEquivalent.transport cachedName.symm rfl independentAgreement)
  exact Equivalence.NamedEquivalent.transport
    (ownerRootName_castOwnerParameter equal result.finishOwner).symm
    (ownerRootName_castOwnerParameter equal.symm reading) moved

end Result

end Purelib.Riemann.RootContinuation.FixedRootBoxPath.Preparation
