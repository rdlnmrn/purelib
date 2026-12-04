module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original affine arcs under quadratic-parameter transport

The actual retained parameter factor acts on the original endpoints and
their genuine supplied derivative banks. Its coefficient law derives an
operational comparison of independently admitted programs. Independent
original scanners retain their own resolutions and normalization caches;
their signed lifts are compared separately from the integral sources.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian

variable {source target : Rational}

/-- Apply the same retained quadratic-parameter factor to an original Gaussian coordinate point. -/
@[expose] def parameterPoint (change : Pair.ParameterMap Rational source target) (value : Canonical) : Canonical :=
  ⟨value.re, change.factor * value.im⟩

/-- Construct the affine image of the same original endpoints under their retained parameter map. -/
@[expose] def parameterSegment (change : Pair.ParameterMap Rational source target) (start finish : Canonical) :
    RationalCurve := segment (parameterPoint change start) (parameterPoint change finish)

/-- The original image curve reads the same parameter map on every original affine point. -/
theorem parameterSegment_point (change : Pair.ParameterMap Rational source target) (start finish : Canonical)
    (time : Rational) : (parameterSegment change start finish).point time =
      parameterPoint change ((segment start finish).point time) := by
  dsimp only [parameterSegment]
  rewrite [segment_point, segment_point]
  apply Basic.ext <;> dsimp only [parameterPoint]
  ring1

/-- Supplied original derivative banks read the true linear parameter map on the original tangent. -/
theorem parameterSegment_tangent (change : Pair.ParameterMap Rational source target) (start finish : Canonical)
    (original : RationalCurve.Differential (segment start finish))
    (image : RationalCurve.Differential (parameterSegment change start finish)) (time : Rational) :
    image.tangent time = parameterPoint change (original.tangent time) := by
  rewrite [segment_tangent start finish original]
  have actual := segment_tangent (parameterPoint change start) (parameterPoint change finish) (image.cast rfl) time
  have retained := RationalCurve.Differential.cast_tangent image rfl time
  rewrite [retained.symm.trans actual]
  apply Basic.ext <;> dsimp only [parameterPoint, Basic.sub_re, Basic.sub_im]
  ring1

/-- The actual image endpoint determinant is scaled by the same original parameter factor. -/
theorem parameterPoint_determinant (change : Pair.ParameterMap Rational source target) (start finish : Canonical) :
    (parameterPoint change start).re * (parameterPoint change finish).im -
      (parameterPoint change start).im * (parameterPoint change finish).re =
        change.factor * (start.re * finish.im - start.im * finish.re) := by
  dsimp only [parameterPoint]
  ring1

section

variable (change : Pair.ParameterMap Rational source target) (start finish : Canonical)
variable {first last : Rational} (original : Prepared (segment start finish) first last)
variable (image : Prepared (parameterSegment change start finish) first last)

/-- Supplied original preparations read the actual parameter map at every original position. -/
theorem parameter_position (time : Rational) :
    image.position target time = change.apply (original.position source time) := by
  dsimp only [Prepared.position]
  rewrite [parameterSegment_point]
  rfl

/-- Supplied original preparations read the actual parameter map on their same genuine tangent caches. -/
theorem parameter_tangent (time : Rational) :
    image.tangent target time = change.apply (original.tangent source time) := by
  dsimp only [Prepared.tangent]
  rewrite [parameterSegment_tangent change start finish original.differential image.differential]
  rfl

/-- Parameter transport retains the same actual quadratic denominator at every original arc position. -/
theorem parameter_norm (time : Rational) :
    (image.position target time).norm = (original.position source time).norm := by
  rewrite [parameter_position change start finish original image]
  exact change.apply_norm _

/-- The genuine original coefficient is scaled by the retained parameter factor on every oriented interval.

The actual position and derivative readbacks derive the turning-form law.
The same interval width is retained, including descending and coincident
endpoints; no source comparison or scanner equality is an input.
-/
theorem parameter_coefficient (time : Rational) : image.turningCoefficient target time =
    (⟨change.factor, 0⟩ : Canonical) * original.turningCoefficient source time := by
  dsimp only [Prepared.turningCoefficient]
  rewrite [parameter_position change start finish original image,
    parameter_tangent change start finish original image, Differential.parameterMap]
  apply Basic.ext
  · change _ * (change.factor * _) = change.factor * (_ * _) - 0 * 0
    ring1
  · change 0 = change.factor * 0 + 0 * (_ * _)
    ring1

/-- Genuine original admission certifies the same retained scaled program as a source for the actual image arc.

The supplied image program keeps its literal original scaling provenance.
The original position and tangent laws derive its image coefficient on
every original oriented interval without reconstructing either preparation.
-/
theorem parameter_admitted (sourceProgram scaled : RefinementProgram)
    (scaled_eq : scaled = sourceProgram.scale ⟨change.factor, 0⟩)
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient source)) :
    scaled.Admits (image.turningCoefficient target) := by
  cases scaled_eq
  exact (sourceAdmitted.scale ⟨change.factor, 0⟩).congr
    (fun time _ _ => (parameter_coefficient change start finish original image time).symm)

/-- Actual retained source and image programs have a paid finite discrepancy after their genuine parameter scaling.

The scaled program is a supplied original cache with its literal scaling
provenance. Both original whole-cell admissions derive the discrepancy;
no desired output or lifted-turn equality is assumed.
-/
theorem parameter_sample_le (sourceProgram imageProgram scaled : RefinementProgram)
    (scaled_eq : scaled = sourceProgram.scale ⟨change.factor, 0⟩)
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient source))
    (imageAdmitted : imageProgram.Admits (image.turningCoefficient target)) (stage : Nat) :
    Norm.Basic.normSq ((imageProgram.model stage).integralSample - (scaled.model stage).integralSample) ≤
      quarterRadius
        (4 * (imageProgram.errorScale + scaled.errorScale)) stage := by
  exact imageAdmitted.difference_sample_le
    (parameter_admitted change start finish original image sourceProgram scaled scaled_eq sourceAdmitted) stage

/-- Independent genuine admissions compare the image source with the same retained scaled original source output. -/
def parameter_output_equivalent (sourceProgram imageProgram scaled : RefinementProgram)
    (scaled_eq : scaled = sourceProgram.scale ⟨change.factor, 0⟩)
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient source))
    (imageAdmitted : imageProgram.Admits (image.turningCoefficient target)) :
    Equivalence.NamedEquivalent imageProgram.output.name scaled.output.name := by
  exact imageAdmitted.output_equivalent
    (parameter_admitted change start finish original image sourceProgram scaled scaled_eq sourceAdmitted)

end

/-- The same original image preparation admits an independent affine scan from its genuine endpoint determinant. -/
@[expose] def parameterComparison (change : Pair.ParameterMap Rational source target) (targetPositive : 0 < target)
    (start finish : Canonical) (image : Prepared (parameterSegment change start finish) 0 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    Path.Winding.Comparison image.edge target :=
  Path.Winding.Comparison.ofAffine image.edge targetPositive
    (parameterPoint change start) (parameterPoint change finish)
    (segment_edge_real _ _ image) (segment_edge_imaginary _ _ image)
    (segment_edge_start _ _ image) (segment_edge_stop _ _ image) (by
      rewrite [parameterPoint_determinant]
      exact Rat.Fraction.Field.mul_ne_zero_direct change.nonzero noncollinear)

/-- Actual original pair readings identify retained normalization caches across parameter maps. -/
private theorem sample_parameter {firstEdge lastEdge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge}
    {firstTime lastTime : Rational} (change : Pair.ParameterMap Rational source target)
    (first : Path.Sample firstEdge source firstTime) (last : Path.Sample lastEdge target lastTime)
    (same : Path.value lastEdge target lastTime = change.apply (Path.value firstEdge source firstTime)) :
    last.direction = Direction.transport change first.direction := by
  calc
    last.direction = Direction.ofPair (Path.value lastEdge target lastTime) last.nonzero := last.direction_eq.symm
    _ = Direction.ofPair (change.apply (Path.value firstEdge source firstTime))
        (change.apply_nonzero _ first.nonzero) := Direction.ext (congrArg Direction.normalizedPair same)
    _ = Direction.transport change (Direction.ofPair (Path.value firstEdge source firstTime) first.nonzero) :=
      (Direction.transport_ofPair change _ first.nonzero).symm
    _ = Direction.transport change first.direction := congrArg (Direction.transport change) first.direction_eq

/-- The two retained original cleared paths have the same actual parameter-map values. -/
private theorem parameter_value (change : Pair.ParameterMap Rational source target) (start finish : Canonical)
    (original : Prepared (segment start finish) 0 1)
    (image : Prepared (parameterSegment change start finish) 0 1) (time : Rational) :
    Path.value image.edge target time = change.apply (Path.value original.edge source time) := by
  apply Pair.ext
  · change image.edge.realPart.eval time = original.edge.realPart.eval time
    exact (segment_edge_real (parameterPoint change start) (parameterPoint change finish) image time).trans
      (segment_edge_real start finish original time).symm
  · change image.edge.imagPart.eval time = change.factor * original.edge.imagPart.eval time
    refine (segment_edge_imaginary (parameterPoint change start) (parameterPoint change finish) image time).trans ?_
    rewrite [segment_edge_imaginary start finish original time]
    dsimp only [parameterPoint]
    ring1

/-- The two independently retained affine scanners realize the original positive parameter transport of the same arc.

The genuine whole-path sector law determines both signed traversals.
Their own endpoint normalization caches follow the actual coordinate map;
the original parameter transport preserves the resulting branch convention.
-/
theorem parameter_turn (change : Pair.ParameterMap Rational source target)
    (factorPositive : 0 < change.factor) (sourcePositive : 0 < source) (targetPositive : 0 < target)
    (start finish : Canonical) (original : Prepared (segment start finish) 0 1)
    (image : Prepared (parameterSegment change start finish) 0 1)
    (first : Path.Winding.Comparison original.edge source) (last : Path.Winding.Comparison image.edge target)
    (oriented : 0 < start.re * finish.im - start.im * finish.re) :
    last.traversal.turn = Lifted.transport change factorPositive targetPositive first.traversal.turn := by
  have firstPoint : last.interval.lower = first.interval.lower := by
    exact (last.start_eq.trans (segment_edge_start _ _ image)).trans
      (first.start_eq.trans (segment_edge_start _ _ original)).symm
  have lastPoint : last.interval.upper = first.interval.upper := by
    exact (last.stop_eq.trans (segment_edge_stop _ _ image)).trans
      (first.stop_eq.trans (segment_edge_stop _ _ original)).symm
  have initial := sample_parameter change first.traversal.initial last.traversal.initial
    ((congrArg (Path.value image.edge target) firstPoint).trans
      (parameter_value change start finish original image first.interval.lower))
  have terminal := sample_parameter change first.traversal.terminal last.traversal.terminal
    ((congrArg (Path.value image.edge target) lastPoint).trans
      (parameter_value change start finish original image first.interval.upper))
  have firstTurn := Path.Winding.Comparison.turn_of_affine original.edge start finish
    (segment_edge_real _ _ original) (segment_edge_imaginary _ _ original)
    (segment_edge_start _ _ original) (segment_edge_stop _ _ original) first oriented
  have lastTurn := Path.Winding.Comparison.turn_of_affine image.edge
    (parameterPoint change start) (parameterPoint change finish)
    (segment_edge_real _ _ image) (segment_edge_imaginary _ _ image)
    (segment_edge_start _ _ image) (segment_edge_stop _ _ image) last
    ((parameterPoint_determinant change start finish).trans_gt (Arithmetic.mul_pos_direct factorPositive oriented))
  rewrite [firstTurn, lastTurn, initial, terminal, Lifted.transport_positiveTurn,
    Direction.transport_multiply change sourcePositive targetPositive,
    Direction.transport_conjugate change sourcePositive targetPositive]
  rfl

end Purelib.RationalFunctions.Curve.Canonical.Line
