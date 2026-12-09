module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMapProjectiveAtlasVariation
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Projective normal variation over an original finite lifted graph cell -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Fin.Cases (three)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph (Patch)

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}

/-- Retain the ambient-order secants of the same three original derivative polynomials. -/
public abbrev NormalSecants (first : DerivativeRanges equation ambient) :=
  (out : Fin 3) → SecantRanges (first.polynomials.get out) ambient

/-- Materialize each of the three original derivative secant rows once for all source cells. -/
public def NormalSecants.prepare (first : DerivativeRanges equation ambient) : NormalSecants first :=
  let x := SecantRanges.ofEquation (first.polynomials.get 0) ambient
  let y := SecantRanges.ofEquation (first.polynomials.get 1) ambient
  let z := SecantRanges.ofEquation (first.polynomials.get 2) ambient
  Fin.cases x (Fin.cases y (Fin.cases z (fun impossible => Fin.elim0 impossible)))

/-- Read the actual original normal from the retained first derivative polynomials. -/
@[expose] public def originalNormal (first : DerivativeRanges equation ambient) (point : Fin 3 → Rational) :
    Fin 3 → Rational :=
  fun out => (first.polynomials.get out).eval point

/-- The normal evaluation uses the same original derivative at every ambient coordinate. -/
public theorem originalNormal_eq (first : DerivativeRanges equation ambient) (point : Fin 3 → Rational)
    (axis : Fin 3) : originalNormal first point axis = (equation.coordinateDerivative axis).eval point :=
  congrArg (fun polynomial : Sparse Rational 3 => polynomial.eval point) (first.polynomials_eq axis)

/-- Read the sum of the original three secant magnitudes of one derivative row. -/
private def rowRate {first : DerivativeRanges equation ambient} (secants : NormalSecants first)
    (out : Fin 3) : Rational :=
  ((secants out 0).range.magnitude + (secants out 1).range.magnitude) + (secants out 2).range.magnitude

/-- The three derivative row rates have one common finite bound. -/
public def NormalSecants.rate {first : DerivativeRanges equation ambient} (secants : NormalSecants first) :
    Rational :=
  max (rowRate secants 0) (max (rowRate secants 1) (rowRate secants 2))

/-- The retained common original derivative rate is nonnegative. -/
public theorem NormalSecants.rate_nonneg {first : DerivativeRanges equation ambient}
    (secants : NormalSecants first) : 0 ≤ secants.rate :=
  (show (0 : Rational) = (0 + 0) + 0 by ring1).trans_le
    ((Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (secants 0 0).range.magnitude_nonneg
      (secants 0 1).range.magnitude_nonneg) (secants 0 2).range.magnitude_nonneg).trans
        (Basic.le_max_left (rowRate secants 0) _))

/-- One common ambient displacement pays every exact original normal entry. -/
public theorem NormalSecants.normalGap_le {first : DerivativeRanges equation ambient}
    (secants : NormalSecants first) {anchor point : Fin 3 → Rational}
    (anchorIn : ambient.Contains anchor) (pointIn : ambient.Contains point) {diameter : Rational}
    (gaps : ∀ axis, ratAbs (point axis - anchor axis) ≤ diameter) (out : Fin 3) :
    ratAbs (originalNormal first point out - originalNormal first anchor out) ≤ diameter * secants.rate := by
  have diameterNonnegative := (Arithmetic.abs_nonneg_direct _).trans (gaps 0)
  have rowBound (axis : Fin 3) : rowRate secants axis ≤ secants.rate := by
    rcases three axis with rfl | rfl | rfl
    · exact Basic.le_max_left _ _
    · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
    · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have paid (axis : Fin 3) := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (gaps axis) (secants out axis).range.magnitude_nonneg
  calc
    _ ≤ _ := (secants out).abs_eval_sub_le anchorIn pointIn
    _ ≤ (diameter * (secants out 0).range.magnitude + diameter * (secants out 1).range.magnitude) +
        diameter * (secants out 2).range.magnitude :=
      Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (paid 0) (paid 1)) (paid 2)
    _ = diameter * rowRate secants out := by dsimp only [rowRate]; ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct (rowBound out) diameterNonnegative

namespace SourceCell

/-- The actual lower-left planar tag of the given original source cell. -/
@[expose] public def tag (source : Box) : Point Rational :=
  ⟨source.anchor.re, source.anchor.im⟩

/-- The original lower-left tag lies in the original patch domain. -/
public theorem tag_inside (patch : Patch equation ambient normal) {source : Box}
    (inside : source.Refines patch.parameterBox) : patch.Contains (tag source) :=
  (patch.parameterBox_contains _).mp (inside.contains source.contains_anchor)

/-- The original signed fiber secant and transverse widths pay the ambient height displacement.

The first residual belongs to the actual retained lift. The second is
the largest residual allowed of an original query in the same source
cell. Exact original zeros can use residual allowance zero.
-/
@[expose] public def heightAllowance (patch : Patch equation ambient normal) (source : Box)
    (firstResidual residual : Rational) : Rational :=
  let axes := graphAxes normal
  let secants := patch.tests.secants
  (residual + firstResidual +
      (source.widthX * (secants axes.t).range.magnitude + source.widthY * (secants axes.r).range.magnitude)) /
    patch.orientation.margin

/-- One bound pays the displacement of all three original ambient coordinates. -/
@[expose] public def ambientAllowance (patch : Patch equation ambient normal) (source : Box)
    (firstResidual residual : Rational) : Rational :=
  max source.widthX (max source.widthY (heightAllowance patch source firstResidual residual))

/-- The finite ambient lift and every original low-residual point obey the same cell displacement bound. -/
public theorem ambientGap_le (patch : Patch equation ambient normal) {source : Box}
    {depth : Nat} (inside : source.Refines patch.parameterBox) {point : Fin 3 → Rational}
    (pointIn : ambient.Contains point)
    (projected : source.Contains ⟨(patch.project point).x, (patch.project point).y⟩) {residual : Rational}
    (pointSmall : ratAbs (equation.eval point) ≤ residual) (axis : Fin 3) :
    let anchor := patch.liftAt (tag source) (tag_inside patch inside) depth
    ratAbs (point axis - anchor axis) ≤ ambientAllowance patch source (ratAbs (equation.eval anchor)) residual := by
  dsimp only
  let anchor := patch.liftAt (tag source) (tag_inside patch inside) depth
  let axes := graphAxes normal
  let secants := patch.tests.secants
  let fiber := patch.fiber (patch.project point) (patch.project_inside pointIn)
  have anchorIn := patch.liftAt_inside (tag source) (tag_inside patch inside) depth
  have projectedAnchor := patch.liftAt_project (tag source) (tag_inside patch inside) depth
  have xAnchor : anchor axes.t = source.xLower := congrArg Point.x projectedAnchor
  have yAnchor : anchor axes.r = source.yLower := congrArg Point.y projectedAnchor
  have xGap : ratAbs (point axes.t - anchor axes.t) ≤ source.widthX := by
    rw [xAnchor]
    exact Bounds.abs_sub_le_width (interval := ⟨source.xLower, source.xUpper, source.x_valid⟩)
      ⟨projected.1, projected.2.1⟩ ⟨le_rfl, source.x_valid⟩
  have yGap : ratAbs (point axes.r - anchor axes.r) ≤ source.widthY := by
    rw [yAnchor]
    exact Bounds.abs_sub_le_width (interval := ⟨source.yLower, source.yUpper, source.y_valid⟩)
      ⟨projected.2.2.1, projected.2.2.2⟩ ⟨le_rfl, source.y_valid⟩
  rcases graphAxes_complete normal axis with first | second | self
  · rw [first]
    exact xGap.trans (Basic.le_max_left _ _)
  · rw [second]
    exact yGap.trans ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _))
  · rw [self]
    have lastSmall : ratAbs (equation.eval (fiber.point (point normal))) ≤ residual := by
      rw [equation.eval_congr _ _ (patch.fiber_project_point pointIn)]
      exact pointSmall
    have height := Graph.abs_normalGap_le secants (lastFiber := fiber) patch.orientation
      anchorIn (pointIn normal) (le_rfl : ratAbs (equation.eval anchor) ≤ ratAbs (equation.eval anchor)) lastSmall
    change ratAbs (point normal - anchor normal) ≤
      (residual + ratAbs (equation.eval anchor) +
        (ratAbs (fiber.base axes.t - anchor axes.t) * (secants axes.t).range.magnitude +
          ratAbs (fiber.base axes.r - anchor axes.r) * (secants axes.r).range.magnitude)) / patch.orientation.margin
      at height
    have xBase : fiber.base axes.t = point axes.t := ite_eq_left rfl
    have yBase : fiber.base axes.r = point axes.r := ite_eq_right (Ne.symm (graphAxes_distinct normal).1)
    rw [xBase, yBase] at height
    have transverse := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct xGap (secants axes.t).range.magnitude_nonneg)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct yGap (secants axes.r).range.magnitude_nonneg)
    have paid : ratAbs (point normal - anchor normal) ≤
        heightAllowance patch source (ratAbs (equation.eval anchor)) residual :=
      height.trans (Field.div_le_div_of_cross patch.orientation.margin_pos patch.orientation.margin_pos
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.add_le_add_direct le_rfl transverse)
          patch.orientation.margin_pos.le))
    exact paid.trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))

set_option genInjectivity false in
/-- The retained anchor lift and equation residual sampled from one original source cell. -/
public structure AnchorSample (patch : Patch equation ambient normal) (source : Box) where
  /-- The original source cell lies over the same patch used to produce the lift. -/
  sourceIn : source.Refines patch.parameterBox
  /-- The chosen depth of the original bracket. -/
  depth : Nat
  /-- The original point at the lower clock of that bracket. -/
  point : Fin 3 → Rational
  /-- The retained point really uses the same cell's original bracket. -/
  point_eq : point = patch.liftAt (tag source) (tag_inside patch sourceIn) depth
  /-- The absolute original equation residual at that sampled point. -/
  residual : Rational
  /-- The cached residual is the original equation evaluation. -/
  residual_eq : residual = ratAbs (equation.eval point)

set_option genInjectivity false in
/-- The ambient and normal entry displacement bounds over one original source cell. -/
public structure NormalMotion (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    (source : Box) (anchorResidual residual : Rational) (derivative : Fin 3 → Rational) where
  /-- The original ambient coordinate displacement paid for every matching query. -/
  ambientMotion : Rational
  /-- The displacement bound uses the original cell widths and both original residuals. -/
  ambientMotion_eq : ambientMotion = ambientAllowance patch source anchorResidual residual
  /-- The common normal entry displacement computed from the original derivative secants. -/
  normalMotion : Rational
  /-- The retained normal error bound holds on the original ambient points with the given cell and residual. -/
  normalGap : ∀ point, ambient.Contains point →
    source.Contains ⟨(patch.project point).x, (patch.project point).y⟩ →
    ratAbs (equation.eval point) ≤ residual →
    ∀ axis, ratAbs (originalNormal first point axis - derivative axis) ≤ normalMotion
  /-- The computed normal error is nonnegative even if no query is submitted. -/
  normalMotion_nonneg : 0 ≤ normalMotion

set_option genInjectivity false in
/-- The exact lift, normal and finite motion data from one original source cell.

The original patch and original cell index the observation. The
submitted query residual and selected bracket depth are retained.
-/
public structure Attempt (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    (source : Box) where
  /-- The retained anchor lift and equation residual from the original source cell. -/
  sample : AnchorSample patch source
  /-- The requested allowance on the original equation at query points. -/
  residual : Rational
  /-- The retained original gradient components at the sample. -/
  derivative : Fin 3 → Rational
  /-- The original gradient agrees coordinatewise with the cached readings. -/
  derivative_eq : ∀ axis, derivative axis = originalNormal first sample.point axis
  /-- The chart chosen by comparing the actual three gradient entries at the same sample. -/
  chart : DominantChart derivative
  /-- The retained ambient and normal motion bounds across the original source cell. -/
  motion : NormalMotion patch first source sample.residual residual derivative

namespace Attempt

variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient} {source : Box}

/-- Observe the actual original lift and consume the given derivative-secant cache. -/
public def measure (patch : Patch equation ambient normal) {first : DerivativeRanges equation ambient}
    (secants : NormalSecants first) (source : Box) (inside : source.Refines patch.parameterBox)
    (depth : Nat) (residual : Rational) : Attempt patch first source := by
  let anchor := patch.liftAt (tag source) (tag_inside patch inside) depth
  let anchorResidual := ratAbs (equation.eval anchor)
  let diameter := ambientAllowance patch source anchorResidual residual
  let x := originalNormal first anchor 0
  let y := originalNormal first anchor 1
  let z := originalNormal first anchor 2
  let derivative : Fin 3 → Rational :=
    Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  have derivative_eq (axis : Fin 3) : derivative axis = originalNormal first anchor axis := by
    rcases three axis with rfl | rfl | rfl <;> rfl
  have anchorIn := patch.liftAt_inside (tag source) (tag_inside patch inside) depth
  have noZero : derivative normal ≠ 0 := by
    rw [derivative_eq, originalNormal_eq]
    apply patch.orientation.ne_zero
    rw [(patch.tests.secants normal).range_eq]
    exact equation.derivative_mem_encloseSecant ambient.axis normal anchor anchorIn
  let chart := DominantChart.ofNormal derivative ⟨normal, noZero⟩
  let motion := diameter * secants.rate
  refine ⟨⟨inside, depth, anchor, rfl, anchorResidual, rfl⟩, residual, derivative, derivative_eq, chart,
    ⟨diameter, rfl, motion, ?_, ?_⟩⟩
  · intro point pointIn projected small axis
    rw [derivative_eq]
    exact secants.normalGap_le anchorIn pointIn
      (fun coord => ambientGap_le patch (depth := depth) inside pointIn projected small coord) axis
  · exact Arithmetic.mul_nonneg_direct (source.widthX_nonneg.trans (Basic.le_max_left _ _)) secants.rate_nonneg

/-- The enclosure at preparation uses the same derivative rate and stored ambient displacement. -/
public theorem measure_normalMotion {first : DerivativeRanges equation ambient}
    (patch : Patch equation ambient normal) (secants : NormalSecants first) (source : Box)
    (inside : source.Refines patch.parameterBox) (depth : Nat) (residual : Rational) :
    let saved := measure patch secants source inside depth residual
    saved.motion.normalMotion = saved.motion.ambientMotion * secants.rate := (rfl)

/-- The retained source anchor is the exact lower-left tagged lift used by the curvature reader. -/
public theorem anchor_eq_taggedLift (saved : Attempt patch first source) :
    saved.sample.point = patch.taggedLift saved.sample.depth source.anchor :=
  saved.sample.point_eq.trans (patch.taggedLift_eq saved.sample.depth source.anchor
    (saved.sample.sourceIn.contains source.contains_anchor)).symm

/-- The anchor error decreases at the selected original bracket's exact dyadic width. -/
public theorem anchorResidual_le (saved : Attempt patch first source) :
    saved.sample.residual ≤ (patch.tests.secants normal).range.magnitude *
      ((1 / 2 : Rational) ^ saved.sample.depth * (ambient.axis normal).width) := by
  rw [saved.sample.residual_eq, saved.sample.point_eq, ← patch.selectedBracket_width]
  exact patch.liftAt_residual _ _ _

/-- The lower magnitude floor of the actual projective pivot throughout the original cell. -/
@[expose] public def pivotFloor (saved : Attempt patch first source) : Rational :=
  ratAbs (saved.derivative saved.chart.axis) - saved.motion.normalMotion

/-- The explicit projective displacement budget in both original target coordinates. -/
@[expose] public def radius (saved : Attempt patch first source) : Rational :=
  (2 * saved.motion.normalMotion) / saved.pivotFloor

/-- The radius is nonnegative when the actual retained pivot passes its strict test. -/
public theorem radius_nonneg (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor) :
    0 ≤ saved.radius :=
  Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) saved.motion.normalMotion_nonneg) positive.le

/-- The actual normal remains in the retained signed chart at every matching original query. -/
public theorem chart_valid (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    {point : Fin 3 → Rational} (pointIn : ambient.Contains point)
    (projected : source.Contains ⟨(patch.project point).x, (patch.project point).y⟩)
    (small : ratAbs (equation.eval point) ≤ saved.residual) :
    saved.pivotFloor ≤ ratAbs (originalNormal first point saved.chart.axis) ∧
      (0 < originalNormal first point saved.chart.axis ↔ 0 < saved.derivative saved.chart.axis) :=
  let gap := saved.motion.normalGap point pointIn projected small saved.chart.axis
  ⟨DominantChart.floor_le_next gap, DominantChart.samePivotSign gap positive⟩

/-- Read the unchanged project's two original signed-chart coordinates at the original ambient query. -/
@[expose] public def project (saved : Attempt patch first source) (point : Fin 3 → Rational) : Point Rational :=
  saved.chart.read (originalNormal first point)

/-- Both actual normalized coordinates pay the same explicit rational radius. -/
public theorem project_gap_le (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    {point : Fin 3 → Rational} (pointIn : ambient.Contains point)
    (projected : source.Contains ⟨(patch.project point).x, (patch.project point).y⟩)
    (small : ratAbs (equation.eval point) ≤ saved.residual) :
    ratAbs ((saved.project point).x - saved.chart.point.x) ≤ saved.radius ∧
      ratAbs ((saved.project point).y - saved.chart.point.y) ≤ saved.radius :=
  saved.chart.read_shift_le (saved.motion.normalGap point pointIn projected small) positive

/-- The actual rational square retaining both projective displacement bounds. -/
@[expose] public def image (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor) : Box :=
  let center := saved.chart.point
  Box.Square.Centered.Affine.centeredSquare ⟨center.x, center.y⟩ saved.radius (saved.radius_nonneg positive)

/-- Absolute offsets give the two ordinary signed endpoint bounds. -/
private theorem signedGap {center point radius : Rational} (gap : ratAbs (point - center) ≤ radius) :
    center - radius ≤ point ∧ point ≤ center + radius := by
  have first := (Basic.le_max_left (point - center) _).trans gap
  have last := (Basic.le_max_right (point - center) _).trans gap
  have reversed : center - point ≤ radius := (show center - point = -(point - center) by ring1).trans_le last
  exact ⟨Arithmetic.sub_le_iff_le_add_direct.mpr
    ((Arithmetic.sub_le_iff_le_add_direct.mp reversed).trans_eq (by ring1)),
      (Arithmetic.sub_le_iff_le_add_direct.mp first).trans_eq (by ring1)⟩

/-- Every matching ambient query maps into the retained square, including exact original zeros. -/
public theorem image_contains (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    {point : Fin 3 → Rational} (pointIn : ambient.Contains point)
    (projected : source.Contains ⟨(patch.project point).x, (patch.project point).y⟩)
    (small : ratAbs (equation.eval point) ≤ saved.residual) :
    (saved.image positive).Contains ⟨(saved.project point).x, (saved.project point).y⟩ := by
  have paid := saved.project_gap_le positive pointIn projected small
  exact ⟨(signedGap paid.1).1, (signedGap paid.1).2, (signedGap paid.2).1, (signedGap paid.2).2⟩

/-- The enclosure also contains the actual finite lift at any original source tag with a paid bracket error.

The query lift uses its own original tag and may use a different depth.
The exact dyadic width and original signed secant pay its contribution
to the same projective image of the original retained source cell.
-/
public theorem image_contains_taggedLift (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    (tag : Data.Gaussian.Basic.Canonical) (inside : source.Contains tag) (depth : Nat)
    (paid : (patch.tests.secants normal).range.magnitude *
      ((1 / 2 : Rational) ^ depth * (ambient.axis normal).width) ≤ saved.residual) :
    let ray := saved.project (patch.taggedLift depth tag)
    (saved.image positive).Contains ⟨ray.x, ray.y⟩ := by
  have parameter := saved.sample.sourceIn.contains inside
  let original := (patch.parameterBox_contains tag).mp parameter
  let point := patch.liftAt ⟨tag.re, tag.im⟩ original depth
  rw [patch.taggedLift_eq depth tag parameter]
  apply saved.image_contains positive (patch.liftAt_inside _ _ _)
  · rw [patch.liftAt_project]
    exact inside
  · change ratAbs (equation.eval point) ≤ saved.residual
    have residual := patch.liftAt_residual ⟨tag.re, tag.im⟩ original depth
    rw [patch.selectedBracket_width] at residual
    exact residual.trans paid

end Attempt
end SourceCell
end Purelib.Geometry.Surfaces.Implicit.GaussMap
