module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Slice
import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite coordinate round trips through two clipped graph charts -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box other : Box} {normal otherNormal : Fin 3}
  {anchor : Fin 3 → Rational}

set_option genInjectivity false in
/-- A checked leg of a transition retains the exact clipped inspection and any refined crossing. -/
public inductive SliceStep (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) (depth : Nat) where
  /-- A successful leg retains the original crossing, its inspection identity and its bracket refinement. -/
  | crossed (crossing : SliceCrossing patch here there)
      (reads : patch.inspectOverlapSlice here there = .crossing crossing) (saved : SliceSample crossing depth)
  /-- A failed leg keeps the exact signed endpoint and the exclusion already proved by the clipped inspection. -/
  | refused (attempt : SliceInspection patch here there) (reads : patch.inspectOverlapSlice here there = attempt)
      (excludesCrossing : ∀ saved, attempt ≠ .crossing saved)

/-- Inspect once at the new transverse anchor and refine only an admitted common bracket. -/
public def inspectOverlapStep (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) (depth : Nat) : SliceStep patch here there depth :=
  match reads : patch.inspectOverlapSlice here there with
  | .crossing crossing => .crossed crossing reads (crossing.sample depth)
  | .positive lower excludes => .refused (.positive lower excludes) reads (fun _ different => nomatch different)
  | .negative upper excludes => .refused (.negative upper excludes) reads (fun _ different => nomatch different)

namespace SliceSample

variable {patch : Patch equation box normal} {here : box.Contains anchor} {there : other.Contains anchor}
  {crossing : SliceCrossing patch here there} {depth : Nat}

/-- The common sample's coordinate movement is paid by the original residual and native and clipped widths. -/
public theorem gap_to_anchor_le (saved : SliceSample crossing depth) {residual : Rational}
    (small : Fraction.abs (equation.eval anchor) ≤ residual) (axis : Fin 3) :
    Fraction.abs (saved.point axis - anchor axis) ≤
      saved.nativeAllowance depth axis + patch.liftAtAllowance residual depth axis := by
  let native := patch.liftAt (patch.project anchor) (patch.project_inside here) depth axis
  let lifted := saved.point axis
  let incoming := anchor axis
  have sum := abs_add_le_direct (lifted - native) (native - incoming)
  rw [show lifted - native + (native - incoming) = lifted - incoming by ring1,
    abs_sub_comm_direct lifted native] at sum
  exact sum.trans (Arithmetic.add_le_add_direct (saved.native_lift_gap depth axis)
    (patch.liftAtAllowance_covers here small depth axis))

set_option genInjectivity false in
/-- A round trip keeps the outgoing inspection and attempts a return only after a checked outgoing sample. -/
public inductive RoundTrip (source : SliceSample crossing depth) (otherPatch : Patch equation other otherNormal)
    (middleDepth returnDepth : Nat) where
  /-- The other chart's slice through the original common sample has a strict sign. -/
  | refused (attempt : SliceInspection otherPatch source.inside.2 source.inside.1)
      (reads : otherPatch.inspectOverlapSlice source.inside.2 source.inside.1 = attempt)
      (excludesCrossing : ∀ saved, attempt ≠ .crossing saved)
  /-- The exact middle crossing and refined sample determine the return inspection. -/
  | attempted {middleCrossing : SliceCrossing otherPatch source.inside.2 source.inside.1}
      (reads : otherPatch.inspectOverlapSlice source.inside.2 source.inside.1 = .crossing middleCrossing)
      (middle : SliceSample middleCrossing middleDepth)
      (back : SliceStep patch middle.inside.2 middle.inside.1 returnDepth)

namespace RoundTrip

/-- The checked round trip reached a successfully refined original return slice. -/
@[expose] public def Returned {source : SliceSample crossing depth} {last : Patch equation other otherNormal}
    {middleDepth returnDepth : Nat} : RoundTrip source last middleDepth returnDepth → Prop
  | .attempted _ _ (.crossed ..) => True
  | .attempted _ _ (.refused ..) => False
  | .refused .. => False

end RoundTrip

/-- Reinspect the common slice in each chart, using exactly the preceding retained lower sample as the anchor.

The return attempt is made on the first chart, through the lower point
actually obtained in the second chart. Either leg can keep a strict
whole-slice sign if its new transverse anchor has no root in the overlap.
-/
@[expose] public def roundTrip (source : SliceSample crossing depth) (otherPatch : Patch equation other otherNormal)
    (middleDepth returnDepth : Nat) : RoundTrip source otherPatch middleDepth returnDepth :=
  match otherPatch.inspectOverlapStep source.inside.2 source.inside.1 middleDepth with
  | .refused attempt reads excludesCrossing => .refused attempt reads excludesCrossing
  | .crossed _ reads middle =>
    .attempted reads middle (patch.inspectOverlapStep middle.inside.2 middle.inside.1 returnDepth)

variable {source : SliceSample crossing depth} {otherPatch : Patch equation other otherNormal}
  {middleDepth returnDepth : Nat} {middleCrossing : SliceCrossing otherPatch source.inside.2 source.inside.1}
  {middle : SliceSample middleCrossing middleDepth}
  {returnCrossing : SliceCrossing patch middle.inside.2 middle.inside.1}

/-- The actual returned point preserves coordinates transverse to both original charts exactly. -/
public theorem roundTrip_transverse (returned : SliceSample returnCrossing returnDepth) (axis : Fin 3)
    (offFirst : axis ≠ normal) (offLast : axis ≠ otherNormal) : returned.point axis = anchor axis :=
  (returned.point_transverse axis offFirst).trans
    ((middle.point_transverse axis offLast).trans (source.point_transverse axis offFirst))

/-- On either original transverse coordinate, the first and return refinements introduce zero movement.

Only the middle chart can move such a coordinate. Its bracket widths and
margin pay the first sample's cached polynomial residual at that coordinate.
-/
public theorem roundTrip_gap_le (returned : SliceSample returnCrossing returnDepth) (axis : Fin 3)
    (transverse : axis ≠ normal) :
    Fraction.abs (returned.point axis - anchor axis) ≤
      middle.nativeAllowance middleDepth axis + otherPatch.liftAtAllowance source.residual middleDepth axis := by
  rw [returned.point_transverse axis transverse, ← source.point_transverse axis transverse]
  exact middle.gap_to_anchor_le source.residual_eq.ge axis

/-- The two original ordered base coordinates have the certified round-trip allowances. -/
public theorem roundTrip_project_le (returned : SliceSample returnCrossing returnDepth) :
    let original := patch.project anchor
    let back := patch.project returned.point
    let axes := graphAxes normal
    Fraction.abs (back.x - original.x) ≤ middle.nativeAllowance middleDepth axes.t +
      otherPatch.liftAtAllowance source.residual middleDepth axes.t ∧
    Fraction.abs (back.y - original.y) ≤ middle.nativeAllowance middleDepth axes.r +
      otherPatch.liftAtAllowance source.residual middleDepth axes.r :=
  ⟨roundTrip_gap_le (source := source) (middle := middle) returned
      (graphAxes normal).t (graphAxes_distinct normal).2.1,
    roundTrip_gap_le (source := source) (middle := middle) returned
      (graphAxes normal).r (graphAxes_distinct normal).2.2⟩

end SliceSample

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
