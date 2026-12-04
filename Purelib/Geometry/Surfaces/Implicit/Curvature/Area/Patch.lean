module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
import Purelib.Data.List.Filter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Signed finite curvature readings of an original implicit graph patch -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (Observation Sample)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}
variable {first : DerivativeRanges equation ambient}

/-- The original two transverse intervals viewed as a tagged planar integration box. -/
@[expose] public def parameterBox (_patch : Patch equation ambient normal) : Box :=
  let axes := graphAxes normal
  let horizontal := ambient.axis axes.t
  let vertical := ambient.axis axes.r
  ⟨horizontal.lower, horizontal.upper, vertical.lower, vertical.upper, horizontal.valid, vertical.valid⟩

/-- A point in the original planar box is a point of the graph's original parameter domain. -/
public theorem parameterBox_contains (patch : Patch equation ambient normal) (tag : Canonical) :
    patch.parameterBox.Contains tag ↔ patch.Contains ⟨tag.re, tag.im⟩ := by
  constructor
  · exact fun inside => ⟨⟨inside.1, inside.2.1⟩, ⟨inside.2.2.1, inside.2.2.2⟩⟩
  · exact fun inside => ⟨inside.1.1, inside.1.2, inside.2.1, inside.2.2⟩

/-- Select the latest bracket on the actual original parameter fiber after the specified finite depth. -/
@[expose] public def selectedBracket (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    Bracket ((patch.tests.secants normal).orientedEval (fiber := patch.fiber tag inside) patch.orientation) 0 :=
  Bracket.latest ((patch.bracket tag inside).refine depth)

/-- The retained original normal bracket refines the chart's normal span. -/
public theorem selectedBracket_refines (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    (patch.selectedBracket tag inside depth).interval.Refines (ambient.axis normal) :=
  patch.refine_nested tag inside depth

/-- The selected original normal interval has the squared-width decay of the actual bracket refinement. -/
public theorem selectedBracket_width_sq (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    (patch.selectedBracket tag inside depth).interval.width ^ 2 =
      quarterRadius ((ambient.axis normal).width ^ 2) depth :=
  patch.sample_width_sq tag inside depth

/-- The original normal bracket's width is its exact dyadic width at the selected depth. -/
public theorem selectedBracket_width (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    (patch.selectedBracket tag inside depth).interval.width =
      (1 / 2 : Rational) ^ depth * (ambient.axis normal).width := by
  unfold selectedBracket
  rw [← patch.bracket_interval tag inside]
  induction depth with
  | zero => rw [Bracket.refine_latest_zero, pow_zero, one_mul]
  | succ depth narrow =>
    rw [Bracket.refine_latest_succ, Bracket.bisect_width, narrow, pow_succ]
    ring1

/-- The ambient sample at a retained bracket's lower clock on the original tagged fiber. -/
public def liftAt (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) : Fin 3 → Rational :=
  let saved := patch.selectedBracket tag inside depth
  (patch.fiber tag inside).point saved.interval.lower

/-- The lift is the exact original fiber evaluated at the selected lower clock. -/
public theorem liftAt_eq_fiber (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    patch.liftAt tag inside depth =
      (patch.fiber tag inside).point (patch.selectedBracket tag inside depth).interval.lower :=
  (rfl)

/-- The finite lift has the exact selected bracket's lower clock on the original normal axis. -/
public theorem liftAt_height (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    patch.liftAt tag inside depth normal = (patch.selectedBracket tag inside depth).interval.lower :=
  (patch.fiber tag inside).point_direction _

/-- The two projected coordinates of the selected ambient point are the original tag. -/
public theorem liftAt_project (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    patch.project (patch.liftAt tag inside depth) = tag := by
  let axes := graphAxes normal
  let fiber := patch.fiber tag inside
  let height := (patch.selectedBracket tag inside depth).interval.lower
  have horizontal : fiber.point height axes.t = tag.x := by
    rw [fiber.point_transverse _ _ (graphAxes_distinct normal).2.1]
    exact ite_eq_left rfl
  have vertical : fiber.point height axes.r = tag.y := by
    rw [fiber.point_transverse _ _ (graphAxes_distinct normal).2.2]
    exact ite_eq_right (Ne.symm (graphAxes_distinct normal).1)
  change (⟨fiber.point height axes.t, fiber.point height axes.r⟩ : Point Rational) = tag
  rw [horizontal, vertical]

/-- The finite ambient point belongs to the original box used to compute the cached jet. -/
public theorem liftAt_inside (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) : ambient.Contains (patch.liftAt tag inside depth) :=
  patch.sample_inside tag inside depth

/-- The original residual at the finite ambient lift is paid by its exact retained bracket width. -/
public theorem liftAt_residual (patch : Patch equation ambient normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) :
    Fraction.abs (equation.eval (patch.liftAt tag inside depth)) ≤
      max (-(patch.tests.secants normal).range.lower) (patch.tests.secants normal).range.upper *
        (patch.selectedBracket tag inside depth).interval.width :=
  patch.sample_residual tag inside depth

/-- At any actual original rational zero, the retained lift differs in height by at most its own bracket width.

This compares two heights over the same original parameter. The bracket's
lower clock supplies the finite lift and the original equation supplies the
covered zero.
-/
public theorem liftAt_gap_le (patch : Patch equation ambient normal) {point : Fin 3 → Rational}
    (inside : ambient.Contains point) (zero : equation.eval point = 0) (depth : Nat) :
    let tag := patch.project point
    let retained := patch.project_inside inside
    Fraction.abs (patch.liftAt tag retained depth normal - point normal) ≤
      (patch.selectedBracket tag retained depth).interval.width := by
  let tag := patch.project point
  let retained := patch.project_inside inside
  let saved := patch.selectedBracket tag retained depth
  change Fraction.abs (patch.liftAt tag retained depth normal - point normal) ≤ saved.interval.width
  rw [patch.liftAt_height]
  exact saved.interval.abs_sub_le_width ⟨le_rfl, saved.interval.valid⟩ (patch.cover inside zero depth).1

/-- Extend the finite lift to the total function required by tagged observation. -/
public def taggedLift (patch : Patch equation ambient normal) (depth : Nat) (tag : Canonical) :
    Fin 3 → Rational :=
  if retained : patch.parameterBox.Contains tag then
    patch.liftAt ⟨tag.re, tag.im⟩ ((patch.parameterBox_contains tag).mp retained) depth
  else fun coordinate => (ambient.axis coordinate).lower

/-- Every tag of the original parameter box reads the lift of that same tag. -/
public theorem taggedLift_eq (patch : Patch equation ambient normal) (depth : Nat) (tag : Canonical)
    (retained : patch.parameterBox.Contains tag) :
    patch.taggedLift depth tag =
      patch.liftAt ⟨tag.re, tag.im⟩ ((patch.parameterBox_contains tag).mp retained) depth := by
  unfold taggedLift
  exact dite_eq_left retained

/-- Compute the lower bracket clock before returning the coordinate lookup for an original tag. -/
public def prepareTaggedLift (patch : Patch equation ambient normal) (depth : Nat) (tag : Canonical) :
    {point : Fin 3 → Rational // point = patch.taggedLift depth tag} :=
  if inside : patch.parameterBox.Contains tag then
    let base : Point Rational := ⟨tag.re, tag.im⟩
    let retained := (patch.parameterBox_contains tag).mp inside
    let saved := patch.selectedBracket base retained depth
    ⟨(patch.fiber base retained).point saved.interval.lower, (patch.taggedLift_eq depth tag inside).symm⟩
  else
    ⟨patch.taggedLift depth tag, rfl⟩

/-- Use the retained signed diagonal secant for the normal entry of the original graph jet. -/
public def certifiedGradient (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient) :
    Vector3 Bounds :=
  let cached := PolynomialJet.gradientBounds first normal
  ⟨cached.t, cached.r, (patch.tests.secants normal).range⟩

/-- The pivot interval is the retained signed interval of the same original patch test. -/
public theorem certifiedGradient_pivot (patch : Patch equation ambient normal)
    (first : DerivativeRanges equation ambient) :
    (patch.certifiedGradient first).s = (patch.tests.secants normal).range :=
  (rfl)

/-- The original signed secant interval contains the exact normal partial of the original jet. -/
public theorem gradient_pivot_mem (patch : Patch equation ambient normal)
    (first : DerivativeRanges equation ambient) {point : Fin 3 → Rational} (inside : ambient.Contains point) :
    (patch.tests.secants normal).range.Contains (PolynomialJet.gradient first normal point).s := by
  rw [PolynomialJet.gradient_pivot, (patch.tests.secants normal).range_eq]
  exact equation.derivative_mem_encloseSecant ambient.axis normal point inside

/-- All original gradient entries at any in-box point lie in the cached transverse and signed normal ranges. -/
public theorem gradient_mem (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    {point : Fin 3 → Rational} (inside : ambient.Contains point) :
    let bounds := patch.certifiedGradient first
    let value := PolynomialJet.gradient first normal point
    bounds.t.Contains value.t ∧ bounds.r.Contains value.r ∧ bounds.s.Contains value.s :=
  let entries := PolynomialJet.gradient_mem first normal inside
  ⟨entries.1, entries.2.1, patch.gradient_pivot_mem first inside⟩

/-- Enclose the finite normalized signed curvature coefficient of the original derivative bank. -/
public def curvatureRange (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : QuarterPeriod.Quadrature) :
    {range : Bounds // ∀ point, ambient.Contains point → range.Contains (jet.fullTurnValue normal grid point)} :=
  let saved := CurvatureEnclosure.ofSignedJet (patch.certifiedGradient first) (jet.hessianBounds normal)
    ((congrArg StrictSign (patch.certifiedGradient_pivot first)).symm ▸ patch.orientation)
  let coefficient := saved.fullTurnReadRange grid
  ⟨coefficient.val, fun point inside => by
    rw [jet.fullTurnValue_formula]
    exact coefficient.property _ _ (patch.gradient_mem first inside) (jet.hessian_mem normal inside)⟩

/-- The exact normalization and ambient jet at a retained original mesh sample use that sample's lifted tag. -/
public theorem sample_value (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : QuarterPeriod.Quadrature) (depth : Nat)
    (sample : Sample (jet.fullTurnSource normal grid (patch.taggedLift depth)))
    (inside : patch.parameterBox.Contains sample.tag.point) :
    sample.value = jet.fullTurnValue normal grid
      (patch.liftAt ⟨sample.tag.point.re, sample.tag.point.im⟩
        ((patch.parameterBox_contains sample.tag.point).mp inside) depth) := by
  rw [sample.value_eq, jet.fullTurnSource_eval, patch.taggedLift_eq depth _ inside]

/-- Compute the finite signed curvature area of the actual retained graph tags with a separate boundary cover.

The original mesh, bracket depth and common period grid determine every
signed sample. The gradient and Hessian bounds enclose those samples on
the original box. The cover pays its omitted sample weights by area.
-/
public def observeCurvature (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : QuarterPeriod.Quadrature) (depth : Nat) (mesh : Mesh patch.parameterBox) (cover : List Box)
    (margin : Rational) (marginNonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    (original : Observation mesh (jet.fullTurnSource normal grid (patch.taggedLift depth))) ×
      (ceiling : Rational) × CurvatureArea.Bank original cover margin ceiling marginNonnegative := by
  let source := jet.fullTurnSource normal grid (patch.taggedLift depth)
  let original := mesh.observe source
  let paid := patch.curvatureRange jet grid
  let ceiling := paid.val.magnitude
  have samplePaid (sample : Sample source) (inside : patch.parameterBox.Contains sample.tag.point) :
      paid.val.Contains sample.value := by
    rw [patch.sample_value jet grid depth sample inside]
    exact paid.property _ (patch.liftAt_inside _ _ depth)
  have clear (sample : Sample source) (member : sample ∈ (original.partitionCover id cover).2) :
      CurvatureArea.Resolved sample := by
    have originalMember := member
    rw [original.partitionCover_original] at originalMember
    have present := (Purelib.Data.List.Filter.mem_filter.mp originalMember).1
    rw [original.samples_eq] at present
    exact ⟨paid.val, samplePaid sample (mesh.samples_tag_inside source sample present)⟩
  have covered (sample : Sample source) (member : sample ∈ original.boundarySamples cover) :
      -ceiling ≤ sample.value ∧ sample.value ≤ ceiling := by
    have inside := original.boundarySamples_tag_inside cover sample member
    have value := paid.val.abs_le_magnitude (samplePaid sample inside)
    have first := (Basic.le_max_right sample.value (-sample.value)).trans value
    have last := (Basic.le_max_left sample.value (-sample.value)).trans value
    have lower := Arithmetic.neg_le_neg_direct first
    rw [show -(-sample.value) = sample.value by ring1] at lower
    exact ⟨lower, last⟩
  exact ⟨original, ceiling, CurvatureArea.ofCover original cover margin ceiling marginNonnegative
    paid.val.magnitude_nonneg fine clear covered⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
