module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Meridian
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Annulus
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.Boundary.Roots
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Cofactor
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Coordinates
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot.Sampling
import Purelib.Roots.SquareRoot.Continuation.SquareRootProvenance.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.Ring

open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

/-! # Signed cubic re-lift of a named meridian image

The normalized named ordinate and its reconstructed base remain over the
actual target fibre. A paid comparison at the base selects a native tail
of that same name. Its enclosure pays the signed cofactor construction on
the original collision patch. A distinct retained fixed-box path query
supplies the exact lift for the signed cubic comparison.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Enclosure (Ball)
open Purelib.Approximation.Gaussian.Geometric (Enclosure)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Curves.Legendre.Degeneration.CoordinateChannels (Profile)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

variable {site : Fin 2} {parameter : Canonical} {time : Rational}

section NamedImage

variable {base : Canonical} {source : CoherentNamed}
  {unit : Owner ((unitPolynomial site).eval base)}
  {channels : CoordinateChannels site parameter base source unit}
  {plusFactor minusFactor : CoherentNamed}

/-- Reconstruct the actual base, normalized ordinate and cofactor of this named target-fibre image. -/
def NamedImage.reconstruct (image : NamedImage channels time plusFactor minusFactor) :
    NamedReconstruction site (parameterAt site parameter time) image.plus image.minus :=
  NamedReconstruction.build site (parameterAt site parameter time) image.plus image.minus image.product

end NamedImage

/-- The fixed ball about the exact reference point encloses a paid tail of the original named base. -/
@[expose] def baseBall (center : Canonical) : Ball :=
  { center := center, radiusSq := 1 / 64, radiusSq_nonneg := by decide +kernel }

/-- The native base enclosure retains the paid comparison and the exact source tail selected by it. -/
@[expose] def NativeBase (base : CoherentNamed) (point : Canonical) (floor : Nat) : Type :=
  (paid : Comparison (Name.Sampling.approximation base.name)
    (Name.Sampling.approximation (Named.exact point)) floor 0 (1 / 64)) ×
  { enclosed : Enclosure base // enclosed.source = nativeTail base paid.leftIndex ∧ enclosed.ball = baseBall point }

/-- Select one actual native tail using the given base comparison at one sixty-fourth squared error. -/
def nativeBase (base : CoherentNamed) (point : Canonical) (floor : Nat)
    (onBase : NamedEquivalent base.name (Named.exact point)) : NativeBase base point floor := by
  let paid := onBase.compare floor 0 (1 / 64) (by decide +kernel)
  let tail := nativeTail base paid.leftIndex
  have close (index : Nat) : (baseBall point).Contains (tail.sample index) := by
    have bound := paid.close (leftLater := paid.leftIndex + index) (rightLater := paid.rightIndex)
      (Nat.le_add_right _ _) (Nat.le_refl _)
    rewrite [Sequence.Name.Exact.exactNamedSample] at bound
    change Norm.Basic.normSq (tail.sample index - point) ≤ (1 / 64 : Rational)
    rewrite [nativeTail_sample]
    exact bound.le
  exact ⟨paid, ⟨⟨tail, nativeTail_agrees base paid.leftIndex, baseBall point, close⟩, rfl, rfl⟩⟩

/-- A native base tail around a bounded exact point lies in the original collision patch. -/
theorem NativeBase.contained {base : CoherentNamed} {point : Canonical} {floor : Nat}
    (native : NativeBase base point floor)
    (nodeDistance : Norm.Basic.normSq (point - criticalValue site) ≤ (5 / 128 : Rational))
    (value : Canonical) (inside : native.2.val.ball.Contains value) : (spatialBox site).Contains value := by
  have close : (baseBall point).Contains value :=
    Eq.mp (congrArg (fun ball : Ball => ball.Contains value) native.2.property.2) inside
  change Norm.Basic.normSq (value - point) ≤ (1 / 64 : Rational) at close
  have distance : Norm.Basic.normSq (value - criticalValue site) ≤ (1 / 2 : Rational) ^ 2 := by
    have displacement : value - criticalValue site =
        (value - point) + (point - criticalValue site) := by ring1
    rewrite [displacement]
    exact (Norm.Bounds.normSq_add_le_two _ _).trans
      ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Fraction.Order.Arithmetic.add_le_add_direct close nodeDistance) (by decide +kernel)).trans
        (by decide +kernel))
  exact Geometry.Rational.Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (by decide +kernel) distance

/-- The given exact large-coordinate transport stays within the native-base margin of the node. -/
theorem largeTransport.nodeDistance {point : Point site parameter}
    (regular : parameter ≠ criticalValue site)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inside : Contains site parameter point.plus) (time : Rational) :
    Norm.Basic.normSq ((largeTransport time point).base - criticalValue site) ≤ (5 / 128 : Rational) := by
  let targetParameter := parameterAt site parameter time
  let target := largeTransport time point
  have centered : center site targetParameter - halfGap site targetParameter = criticalValue site :=
    (center_sub_halfGap site targetParameter).trans (criticalValue_eq_branchPoint site targetParameter).symm
  have displacement : target.base - criticalValue site = halfGap site targetParameter + target.abscissa := by
    rewrite [← centered]
    change center site targetParameter + target.abscissa -
      (center site targetParameter - halfGap site targetParameter) = _
    ring1
  have abscissa := (congrArg Norm.Basic.normSq target.coordinate_base).symm.trans_le
    (Annulus.coordinate_bound target (regular_at regular time) (largeTransport_contains time point inside))
  have gap := halfGap_normSq_le site targetParameter (bound_at bound time)
  change Norm.Basic.normSq (target.base - criticalValue site) ≤ _
  rewrite [displacement]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct gap abscissa) (by decide +kernel)).trans_eq
      (by decide +kernel))

section

attribute [local irreducible]
  Purelib.Data.Rat.Fraction.mul Purelib.Data.Rat.Fraction.add Purelib.Data.Rat.Fraction.sub

/-- One named reconstruction with its paid base tail and signed cubic re-lift.

The comparison with the original exact base and normalized ordinate remains
on the very same retained target point. The paid tail retains its native
floor even when the reference point's separate root path uses other indices.
-/
structure PreparedRelift {site : Fin 2} {parameter : Canonical} {plus minus : CoherentNamed}
    (target : Point site parameter) (actual : NamedReconstruction site parameter plus minus)
    (floor : Nat) (near : Norm.Basic.normSq (target.base - criticalValue site) ≤ (5 / 128 : Rational)) where
  /-- Operational comparison between the reconstructed named base and the exact target base. -/
  onBase : NamedEquivalent actual.base.val.name (Named.exact target.base)
  /-- Operational comparison between the reconstructed named ordinate and the exact target ordinate. -/
  onOrdinate : NamedEquivalent actual.ordinate.val.name (Named.exact target.ordinate)
  /-- The paid native base enclosure selected from the base comparison at the requested floor. -/
  native : { value : NativeBase actual.base.val target.base floor //
    value = nativeBase actual.base.val target.base floor onBase }
  /-- The signed cofactor and cubic ordinate re-lift built from the native base enclosure. -/
  lifted : { lifted : NamedReconstruction.Lift actual native.val.2.val (native.val.contained near) //
    lifted = NamedReconstruction.lift actual native.val.2.val (native.val.contained near) }

end

/-- Use the two original coordinate comparisons to prepare one signed re-lift of the same named target. -/
def prepareRelift {site : Fin 2} {parameter : Canonical} {plus minus : CoherentNamed}
    (target : Point site parameter) (actual : NamedReconstruction site parameter plus minus)
    (floor : Nat) (near : Norm.Basic.normSq (target.base - criticalValue site) ≤ (5 / 128 : Rational))
    (onPlus : NamedEquivalent plus.name (Named.exact target.plus))
    (onMinus : NamedEquivalent minus.name (Named.exact target.minus)) : PreparedRelift target actual floor near :=
  let onBase := actual.base_agrees onPlus onMinus
  let onOrdinate := actual.ordinate_agrees onPlus onMinus
  let native := nativeBase actual.base.val target.base floor onBase
  let lifted := NamedReconstruction.lift actual native.2.val (native.contained near)
  ⟨onBase, onOrdinate, ⟨native, rfl⟩, ⟨lifted, rfl⟩⟩

namespace PreparedRelift

variable {site : Fin 2} {parameter : Canonical} {plus minus : CoherentNamed}
  {target : Point site parameter} {actual : NamedReconstruction site parameter plus minus}
  {floor : Nat} {near : Norm.Basic.normSq (target.base - criticalValue site) ≤ (5 / 128 : Rational)}
  (prepared : PreparedRelift target actual floor near)
  {exactUnit : Lift.CofactorOwner target} (exactLift : Lift target exactUnit)
  (signed : exactLift.unitOwner.track.initial.box.Refines (UnitRoot.box site))

include signed in
/-- Native readings of the given exact lift keep the original signed cofactor root box. -/
private theorem exactRoot_inside (index : Nat) :
    (UnitRoot.box site).Contains ((Name.Sampling.approximation exactLift.unitRoot.value.name).sample index) := by
  have possible := Process.Sampling.witnessAt_possible_start
    exactLift.unitRoot.value.name.process exactLift.unitRoot.value.name.state index
  exact signed.contains (CertifiedSquareRoot.Sampling.candidate_in_initial_box
    exactLift.unitOwner exactLift.unitRoot_eq possible)

/-- Independently compare the two actual signed roots and the corresponding cubic ordinate names.

Both squares reach the affine cofactor at the given target point. The
retained signed boxes pay a positive lower bound on the sum of the two
native root samples, which determines their operational agreement.
-/
def agrees :
    NamedEquivalent prepared.lifted.val.root.name exactLift.unitRoot.value.name ×
      NamedEquivalent prepared.lifted.val.ordinate.val.name exactLift.value.name := by
  let lifted := prepared.lifted.val
  have firstSquare := lifted.root_square.trans (actual.cofactor_agrees prepared.onBase)
  let roots := SquareRootProvenance.equivalent_of_sum_lower firstSquare exactLift.unitRoot.square
    1 (by decide +kernel) (fun leftIndex rightIndex => by
      have lower := UnitRoot.box_sum_lower site (lifted.root_native_inside leftIndex)
        (exactRoot_inside exactLift signed rightIndex)
      exact lower.trans_eq (Norm.Basic.normSq_eq_canonical _))
  have product := Congruence.coherentMul_respects lifted.root exactLift.unitRoot.value
    actual.ordinate.val (Coherence.exact target.ordinate) roots prepared.onOrdinate
  have reordered := (Laws.coherentMul_comm actual.ordinate.val lifted.root).trans product
  exact ⟨roots, NamedEquivalent.transport
    (congrArg CoherentNamed.name lifted.ordinate.property.symm)
    (congrArg CoherentNamed.name exactLift.value_eq.symm) reordered⟩

end PreparedRelift

section LargeTransport

variable {point : Point site parameter} {cofactor : Lift.CofactorOwner point}
  (original : Lift point cofactor) {bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational)}
  (profile : Profile original.coordinates bound)
  (phases : CollarPhases (height := profile.1.val) profile.2 time)
  (regular : parameter ≠ criticalValue site) (inside : Contains site parameter point.plus)
  (timeInside : 0 ≤ time ∧ time ≤ 1)

/-- Reconstruct and re-lift the given named image of the actual large-coordinate transport.

The target's node margin is derived from the original regular annulus.
The two cached coordinate comparisons and the separately paid native base
tail drive the single signed re-lift of this image.
-/
def largeTransport.prepareNamedRelift
    (image : NamedImage original.coordinates time phases.moving phases.forward) (floor : Nat) :
    (actual : { value : NamedReconstruction site (parameterAt site parameter time) image.plus image.minus //
      value = image.reconstruct }) ×
    PreparedRelift (largeTransport time point) actual.val floor
      (largeTransport.nodeDistance regular bound inside time) :=
  let actual := image.reconstruct
  let compared := largeTransportNamed_agrees original profile phases inside timeInside image
  ⟨⟨actual, rfl⟩,
    prepareRelift (largeTransport time point) actual floor
      (largeTransport.nodeDistance regular bound inside time) compared.1 compared.2⟩

end LargeTransport

namespace largeTransport

variable {point : Point site parameter}
  (regular : parameter ≠ criticalValue site)
  (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
  (inside : Contains site parameter point.plus)
  (source : Owner (UnitRoot.seed site ^ 2)) (sourceFactory : source = UnitRoot.Transport.source site)
  (budget : FixedRootBoxBudget.Budget source) (movement : budget.movement = 1 / 2)
  {actualPath : FixedRootBoxPath.PathData budget budget}
  (factory : actualPath = path point regular bound inside source budget movement)
  (queried : FixedRootBoxPath.Preparation.Reading actualPath time)

include sourceFactory in
/-- The original refines law puts the same retained exact lift in the node's signed root box. -/
private theorem readingLift_signed
    (exactLift : Lift (largeTransport time point)
      (unit point regular bound inside source budget movement factory time queried)) :
    exactLift.unitOwner.track.initial.box.Refines (UnitRoot.box site) := by
  have sourceBox : source.track.initial.box = UnitRoot.box site :=
    (congrArg (fun owner : Owner (UnitRoot.seed site ^ 2) => owner.track.initial.box) sourceFactory).trans
      (UnitRoot.Transport.source_box site)
  have same := congrArg (fun owner : Owner (cofactor point time) => owner.track.initial.box) exactLift.unitOwner_eq
  have refines := unit_refines point regular bound inside source budget movement factory time queried
  exact Eq.mp (congrArg₂ Box.Refines same.symm sourceBox) refines

/-- Compare the named cubic re-lift with the independent exact lift from this original fixed-box query.

The exact lift uses the same acquired path reading and retains its whole
construction. The path's actual box refinement derives signed admission
of the exact root; the named lift has its own paid native-base enclosure.
-/
def compareReading {plus minus : CoherentNamed}
    {actual : NamedReconstruction site (parameterAt site parameter time) plus minus}
    {floor : Nat} {near : Norm.Basic.normSq ((largeTransport time point).base - criticalValue site) ≤
      (5 / 128 : Rational)}
    (prepared : PreparedRelift (largeTransport time point) actual floor near) :
    (exactLift : { value : Lift (largeTransport time point)
      (unit point regular bound inside source budget movement factory time queried) //
      value = liftReading point regular bound inside source budget movement factory time queried }) ×
      NamedEquivalent prepared.lifted.val.root.name exactLift.val.unitRoot.value.name ×
        NamedEquivalent prepared.lifted.val.ordinate.val.name exactLift.val.value.name :=
  let exactLift := liftReading point regular bound inside source budget movement factory time queried
  let signed := readingLift_signed regular bound inside source sourceFactory budget movement factory queried exactLift
  ⟨⟨exactLift, rfl⟩, prepared.agrees exactLift signed⟩

/-- Read the named cubic image and the corresponding signed query of the original cofactor plan.

The shared collar profile produces one pair of phases at the requested
time. The named re-lift uses its own paid base tail, and the independent
exact reading uses the plan's original endpoints and selected subdivision
branch. Both signed comparisons retain those exact queries.
-/
def readNamedRelift {cofactor : Lift.CofactorOwner point}
    (original : Lift point cofactor) (profile : Profile original.coordinates bound)
    (planned : FixedRootBoxPath.Preparation.Plan actualPath)
    (timeInside : FixedRootBoxPath.Inside time) (floor : Nat) :
    (named : let phases := collarPhases profile time
      type_of% (prepareNamedRelift original profile phases regular inside timeInside
        (largeTransportNamed profile phases) floor)) ×
    (query : {value : FixedRootBoxPath.Preparation.Reading actualPath time //
      value = planned.read time timeInside}) ×
    type_of% (compareReading regular bound inside source sourceFactory budget movement factory query.val named.2) :=
  let phases := collarPhases profile time
  let image := largeTransportNamed profile phases
  let named := prepareNamedRelift original profile phases regular inside timeInside image floor
  let query := planned.read time timeInside
  let compared := compareReading regular bound inside source sourceFactory budget movement factory query named.2
  ⟨named, ⟨query, rfl⟩, compared⟩

end largeTransport

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian

end
