module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Geometry
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Comparison
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Euler invariance under matching directed exterior clocks -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation

/-- Two scans retaining the same unit clock have the same original interval. -/
private theorem interval_eq_of_unit {first last : Interval.Bounds}
    (before : first.lower = 0 ∧ first.upper = 1) (after : last.lower = 0 ∧ last.upper = 1) :
    first = last :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨before.1.trans after.1.symm, before.2.trans after.2.symm⟩

/-- Independently cleared tangent quotient scans agree when their exact quotient readings agree. -/
private theorem quotientCrossings_eq {before after : RationalCurve}
    (first : DirectionPreparation before 0 1) (last : DirectionPreparation after 0 1)
    (source : Comparison first.edge 1) (target : Comparison last.edge 1)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → before.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → after.denominatorAt time ≠ 0)
    (same : ∀ time, 0 ≤ time → time ≤ 1 → before.point time = after.point time) :
    source.traversal.crossings = target.traversal.crossings := by
  have left := Boundary.comparison_unit first source
  have right := Boundary.comparison_unit last target
  have lower {time : Rational} (inside : source.interval.Contains time) : 0 ≤ time := left.1 ▸ inside.1
  have upper {time : Rational} (inside : source.interval.Contains time) : time ≤ 1 := left.2 ▸ inside.2
  let clear (time : Rational) := (before.denominatorAt time).normSq
  have positive (time : Rational) (inside : source.interval.Contains time) : 0 < clear time :=
    first.scale_positive time (sourceDefined time (lower inside) (upper inside))
  symm
  refine last.crossings_eq_of_position_scale source target (interval_eq_of_unit left right) (fun time => (clear time)⁻¹)
    (fun time inside => targetDefined time (lower inside) (upper inside))
    (fun time inside => Field.inv_pos_direct (positive time inside)) ?_
  intro time inside
  rw [first.value_eq 1 time (sourceDefined time (lower inside) (upper inside)), Pair.scale_scale]
  change last.position 1 time = Pair.scale ((clear time)⁻¹ * clear time) (first.position 1 time)
  rw [Purelib.Data.Rat.Fraction.Field.inv_mul_cancel _ (positive time inside).ne', Pair.scale_one]
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (same time (lower inside) (upper inside)).symm

variable {firstBanks lastBanks firstVertices lastVertices : Nat}
  {firstStrips : Fin firstBanks → GraphStrip} {firstCuts : Fin firstBanks → List Rational}
  {firstPoints : Fin firstVertices → Point Rational} {first : Sewing firstStrips firstCuts firstPoints}
  {lastStrips : Fin lastBanks → GraphStrip} {lastCuts : Fin lastBanks → List Rational}
  {lastPoints : Fin lastVertices → Point Rational} {last : Sewing lastStrips lastCuts lastPoints}
  {firstIdentification : first.Identifications} {firstPrepared : first.Preparation firstIdentification}
  {lastIdentification : last.Identifications} {lastPrepared : last.Preparation lastIdentification}

namespace BoundaryJets

variable {firstAccepted : firstPrepared.Accepted} {lastAccepted : lastPrepared.Accepted}

/-- Matching directed boundary clocks preserve both exact original crossings at each exterior slot.

The side scans use the respective original quotient and its own positive
denominator clearing. Successor transport compares the same ordered
tangent rays at the following corner of each side.
-/
public theorem nativeCrossings_agree (left : BoundaryJets firstPrepared firstAccepted)
    (right : BoundaryJets lastPrepared lastAccepted)
    (before : ∀ item, Comparison (left.nativeSourceEdge item) 1)
    (after : ∀ item, Comparison (right.nativeSourceEdge item) 1)
    (slots : Bijection first.triangulation.boundary.length last.triangulation.boundary.length)
    (curves : ∀ index time, 0 ≤ time → time ≤ 1 →
      first.boundaryCurve index time = last.boundaryCurve (slots.forward index) time)
    (ordered : ∀ index, slots.forward (left.boundary.traversal.forward index) =
      right.boundary.traversal.forward (slots.forward index))
    (index : Fin first.triangulation.boundary.length) :
    (before (.inl index)).traversal.crossings = (after (.inl (slots.forward index))).traversal.crossings ∧
      (before (.inr index)).traversal.crossings = (after (.inr (slots.forward index))).traversal.crossings := by
  let following := left.boundary.traversal.forward index
  let source := left.edges.get index
  let target := right.edges.get (slots.forward index)
  have tangent (i : Fin first.triangulation.boundary.length) (time : Rational) (lo : 0 ≤ time) (hi : time ≤ 1) :=
    ((left.edges.get i).agrees (right.edges.get (slots.forward i)) (curves i) time lo hi).2.1
  have side : (before (.inl index)).traversal.crossings = (after (.inl (slots.forward index))).traversal.crossings :=
    quotientCrossings_eq source.tangentSource target.tangentSource (before (.inl index))
      (after (.inl (slots.forward index)))
      (fun time lo hi => source.first.tangentCurve_defined time (source.defined time lo hi))
      (fun time lo hi => target.first.tangentCurve_defined time (target.defined time lo hi))
      (fun time lo hi => (source.first.tangentCurve_point time).trans
        ((tangent index time lo hi).trans (target.first.tangentCurve_point time).symm))
  have incoming : left.incomingRay index = right.incomingRay (slots.forward index) :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
      (tangent index 1 (by decide +kernel) (by decide +kernel))
  have next := tangent following 0 (by decide +kernel) (by decide +kernel)
  change (left.edges.get following).first.tangent 0 =
    (right.edges.get (slots.forward following)).first.tangent 0 at next
  have following_eq : slots.forward following = right.boundary.traversal.forward (slots.forward index) := ordered index
  rw [following_eq] at next
  have outgoing : left.outgoingRay index = right.outgoingRay (slots.forward index) :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) next
  let leftScan := before (.inr index)
  let rightScan := after (.inr (slots.forward index))
  have unit := interval_eq_of_unit (left.nativeCorner_unit index leftScan)
    (right.nativeCorner_unit (slots.forward index) rightScan)
  refine ⟨side, (leftScan.crossings_eq_of_positive_scale rightScan unit (fun _ => 1)
    (fun _ _ => by decide +kernel) ?_).symm⟩
  intro time _
  change Path.value (right.nativeCornerEdge (slots.forward index)) 1 time =
    Pair.scale 1 (Path.value (left.nativeCornerEdge index) 1 time)
  rw [Pair.scale_one, left.nativeCorner_value, right.nativeCorner_value, incoming, outgoing]

end BoundaryJets

namespace NativeWinding

variable {inside : Point Rational → Prop} {firstRegion : Region firstPrepared inside}
  {lastRegion : Region lastPrepared inside}

/-- Sum the original signed component counts over the complete retained boundary-slot inventory. -/
private theorem chargeFold_eq_slots {bankCount vertexCount : Nat}
    {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
    {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
    {identification : layout.Identifications} {prepared : layout.Preparation identification}
    {region : Region prepared inside} (native : NativeWinding region) :
    native.componentCharges.foldl Int.add 0 = (List.ofFn fun index : Fin layout.triangulation.boundary.length =>
      (native.winding.scans (.inl index)).traversal.crossings +
        (native.winding.scans (.inr index)).traversal.crossings).foldl Int.add 0 := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let jets := native.exterior
  let components := jets.boundary.decomposition.components
  let scans := native.winding.scans
  let read := fun item => (scans item).traversal.crossings
  let charge := jets.componentCharge scans
  let paired := fun index => read (.inl index) + read (.inr index)
  let items := fun index : Fin layout.triangulation.boundary.length => [Sum.inl index, Sum.inr index]
  let readTurn := fun item => Lifted.integerTurns positive (read item)
  have byComponent :
      Lifted.sum positive readTurn (components.flatMap jets.calibratedComponentWord) =
        Lifted.integerTurns positive (native.componentCharges.foldl Int.add 0) := by
    refine (Lifted.sum_flatMap positive readTurn jets.calibratedComponentWord components).trans ?_
    refine (Lifted.sum_congr positive components _ (fun component => Lifted.integerTurns positive (charge component))
      (fun component _ => Lifted.sum_integerTurns positive read (jets.calibratedComponentWord component))).trans ?_
    rw [native.componentCharges_original]
    exact Lifted.sum_integerTurns positive charge components
  have bySlot :
      Lifted.sum positive readTurn (components.flatMap jets.calibratedComponentWord) =
        Lifted.sum positive (fun index => Lifted.integerTurns positive (paired index))
          (components.flatMap fun component => component.nodes) := by
    change Lifted.sum positive readTurn (components.flatMap fun component => component.nodes.flatMap items) = _
    rw [← Flatten.flatMap_assoc_direct, Lifted.sum_flatMap]
    apply Lifted.sum_congr
    intro index _
    refine (Lifted.sum_integerTurns positive read (items index)).trans
      (congrArg (Lifted.integerTurns positive) ?_)
    change (0 : Int) + read (.inl index) + read (.inr index) = read (.inl index) + read (.inr index)
    rw [Purelib.Data.Int.Arithmetic.zero_add]
  have overInventory := Lifted.sum_permutation positive
    (fun index => Lifted.integerTurns positive (paired index)) jets.boundary.inventory_permutation
  have flat := Lifted.sum_integerTurns positive paired
    (List.ofFn fun index : Fin layout.triangulation.boundary.length => index)
  rw [OfFn.Basic.map_ofFn] at flat
  exact congrArg Lifted.winding (byComponent.symm.trans (bySlot.trans (overInventory.trans flat)))

/-- Matching oriented exterior words have the same original total signed winding.

Both native preparations retain their own component decomposition and
scans. The slot bijection only compares the contributions in their complete
inventories, so the order in which components are listed may differ.
-/
public theorem chargeFold_eq_of_boundaryClocks (before : NativeWinding firstRegion)
    (after : NativeWinding lastRegion)
    (slots : Bijection first.triangulation.boundary.length last.triangulation.boundary.length)
    (curves : ∀ index time, 0 ≤ time → time ≤ 1 →
      first.boundaryCurve index time = last.boundaryCurve (slots.forward index) time)
    (ordered : ∀ index, slots.forward ((firstPrepared.manifold firstRegion.accepted).nextBoundary index) =
      (lastPrepared.manifold lastRegion.accepted).nextBoundary (slots.forward index)) :
    before.componentCharges.foldl Int.add 0 = after.componentCharges.foldl Int.add 0 := by
  let readFirst := fun index : Fin first.triangulation.boundary.length =>
    (before.winding.scans (.inl index)).traversal.crossings + (before.winding.scans (.inr index)).traversal.crossings
  let readLast := fun index : Fin last.triangulation.boundary.length =>
    (after.winding.scans (.inl index)).traversal.crossings + (after.winding.scans (.inr index)).traversal.crossings
  have successor (index : Fin first.triangulation.boundary.length) :
      slots.forward (before.exterior.boundary.traversal.forward index) =
        after.exterior.boundary.traversal.forward (slots.forward index) := by
    rw [before.exterior.boundary.traversal_forward, after.exterior.boundary.traversal_forward]
    exact ordered index
  have readings (index : Fin first.triangulation.boundary.length) :
      readFirst index = readLast (slots.forward index) := by
    have exact := before.exterior.nativeCrossings_agree after.exterior before.winding.scans after.winding.scans
      slots curves successor index
    exact congrArg₂ Int.add exact.1 exact.2
  have permutation : List.Perm (List.ofFn readFirst) (List.ofFn readLast) := by
    rw [OfFn.Basic.ofFn_congr readings]
    exact slots.ofFn_perm readLast
  have positive : (0 : Rational) < 1 := by decide +kernel
  have each := Lifted.sum_permutation positive (Lifted.integerTurns positive) permutation
  have flattened : (List.ofFn readFirst).foldl Int.add 0 = (List.ofFn readLast).foldl Int.add 0 := by
    have left := Lifted.sum_integerTurns positive id (List.ofFn readFirst)
    have right := Lifted.sum_integerTurns positive id (List.ofFn readLast)
    rw [OfFn.Basic.map_ofFn] at left right
    exact congrArg Lifted.winding (left.symm.trans (each.trans right))
  exact (chargeFold_eq_slots before).trans (flattened.trans (chargeFold_eq_slots after).symm)

/-- Two original accepted sewings have equal Euler characteristics when their directed exterior clocks match.

The two winding certificates use the same supplied physical predicate and
their respective actual accepted sewings. The directed exterior slot
bijection preserves the physical unit clocks and successor maps.
-/
public theorem euler_eq_of_boundaryClocks (before : NativeWinding firstRegion)
    (after : NativeWinding lastRegion)
    (slots : Bijection first.triangulation.boundary.length last.triangulation.boundary.length)
    (curves : ∀ index time, 0 ≤ time → time ≤ 1 →
      first.boundaryCurve index time = last.boundaryCurve (slots.forward index) time)
    (ordered : ∀ index, slots.forward ((firstPrepared.manifold firstRegion.accepted).nextBoundary index) =
      (lastPrepared.manifold lastRegion.accepted).nextBoundary (slots.forward index)) :
    first.triangulation.eulerCharacteristic = last.triangulation.eulerCharacteristic :=
  before.componentCharges_euler.symm.trans
    ((before.chargeFold_eq_of_boundaryClocks after slots curves ordered).trans after.componentCharges_euler)

end NativeWinding

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
