module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Truncation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Contact
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Integration.Box.Common.Tagged
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Geometry.Rational.Box.Intersection
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Strips
import Purelib.Integration.Partition.Unit.Chain
import Purelib.Data.List.Membership
import Purelib.Data.List.GetD
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Cartesian clock through the actual two height-disk banks and the cap -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Integration.Box.Common (ProductPartition ParentTags)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Integration.Partition.Unit (Normalized)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

/-- The true inside marker leaves a strictly positive complement in the original unit square. -/
public theorem marker_before_one : saved.lower.interval.lower < 1 := by
  refine ⟨saved.lower.interval.valid.trans saved.refines.1.2, ?_⟩
  intro after
  have before := saved.lower.interval.valid.trans saved.refines.1.2
  have equal := Basic.le_antisymm _ _ before after
  have reading : fiber 0 saved.lower.interval.lower ≤ 1 / 2 :=
    saved.lower.lower_eq ▸ saved.lower.below
  rw [equal] at reading
  exact (show ¬ fiber 0 1 ≤ (1 / 2 : Rational) by decide +kernel) reading

/-- The physical complement starts at the actual cap and ends on the original square's right wall. -/
@[expose] public def diskComplement : Bounds :=
  ⟨saved.lower.interval.lower, 1, saved.marker_before_one.le⟩

/-- The actual bank and complement clocks concatenate without duplicate interval occurrences. -/
@[expose] public def diskPhysicalIntervals (spatial : Nat) : List Clock :=
  Clock.dyadic (saved.diskStrip 0).horizontal spatial ++
    (Clock.dyadic (saved.diskStrip 1).horizontal spatial ++ Clock.dyadic saved.diskComplement spatial)

/-- A dyadic cell in a genuine interval keeps a strictly positive width. -/
private theorem dyadic_positive {span : Bounds} (proper : span.lower < span.upper) (spatial : Nat) :
    ∀ interval ∈ Clock.dyadic span spatial, interval.start < interval.finish := by
  intro interval member
  apply Arithmetic.lt_of_sub_pos_direct
  change 0 < interval.signedLength
  rw [Clock.dyadic_signedLength span spatial member]
  exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper)
    (Arithmetic.pow_pos_direct (by decide +kernel) _)

/-- The three actual horizontal words form one positive Cartesian clock. -/
private def diskHorizontal (spatial : Nat) :
    {partition : Normalized // partition.intervals = saved.diskPhysicalIntervals spatial} := by
  have first : Clock.Chain 0 (1 / 2) (Clock.dyadic (saved.diskStrip 0).horizontal spatial) := by
    rw [saved.diskStrip_left]
    exact Clock.dyadic_chain (GraphStrip.ofBox diskLeftBox).horizontal spatial
  have second : Clock.Chain (1 / 2) saved.lower.interval.lower
      (Clock.dyadic (saved.diskStrip 1).horizontal spatial) := by
    rw [saved.diskStrip_right]
    exact Clock.dyadic_chain saved.diskRightStrip.horizontal spatial
  have final : Clock.Chain saved.lower.interval.lower 1 (Clock.dyadic saved.diskComplement spatial) :=
    Clock.dyadic_chain saved.diskComplement spatial
  refine Normalized.ofChain _ (first.append (second.append final)) ?_
  intro interval member
  unfold diskPhysicalIntervals at member
  rcases Membership.mem_append.mp member with left | right
  · exact dyadic_positive (saved.diskStrip_proper proper 0) spatial interval left
  · rcases Membership.mem_append.mp right with curved | exterior
    · exact dyadic_positive (saved.diskStrip_proper proper 1) spatial interval curved
    · exact dyadic_positive saved.marker_before_one spatial interval exterior

/-- The actual physical grid keeps original bank intervals at the same spatial depth. -/
public def diskPhysicalPartition (spatial : Nat) : ProductPartition :=
  ⟨(saved.diskHorizontal proper spatial).val,
    (Normalized.ofChain (Clock.dyadic unit spatial) (Clock.dyadic_chain unit spatial)
      (dyadic_positive (by decide +kernel) spatial)).val⟩

/-- The horizontal grid keeps both original bank words and the actual cap-to-wall complement. -/
public theorem diskPhysicalPartition_horizontal (spatial : Nat) :
    (saved.diskPhysicalPartition proper spatial).horizontal.intervals = saved.diskPhysicalIntervals spatial :=
  (saved.diskHorizontal proper spatial).property

/-- The vertical grid keeps the original unit dyadic word used by the physical strip masks. -/
public theorem diskPhysicalPartition_vertical (spatial : Nat) :
    (saved.diskPhysicalPartition proper spatial).vertical.intervals = Clock.dyadic unit spatial :=
  (Normalized.ofChain (Clock.dyadic unit spatial) (Clock.dyadic_chain unit spatial)
    (dyadic_positive (by decide +kernel) spatial)).property

/-- Retain the actual lower tags of both physical strip meshes on the same Cartesian partition. -/
@[expose] public def diskPhysicalTags (spatial : Nat) : ParentTags (saved.diskPhysicalPartition proper spatial) := by
  let partition := saved.diskPhysicalPartition proper spatial
  let atIndex := @Purelib.Data.List.getElem? Clock
  let tag (x y : Nat) : Canonical :=
    match atIndex partition.horizontal.intervals x, atIndex partition.vertical.intervals y with
    | some a, some b => ⟨a.start, b.start⟩
    | _, _ => 0
  refine ⟨tag, ?_⟩
  intro i j x y hx hy
  unfold tag atIndex
  rw [hx, hy]
  exact ⟨le_rfl, (partition.horizontal.valid x (mem_of_getElem? _ _ _ hx)).2.1.le, le_rfl,
    (partition.vertical.valid y (mem_of_getElem? _ _ _ hy)).2.1.le⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
