module

public import Purelib.Riemann.Paths.PreparedTraceEdges
public import Purelib.Riemann.Paths.OwnerTracePath
public import Purelib.Riemann.Paths.OwnerTracePath.Reverse
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.PreparedSheetContinuationCore
import Purelib.Tactic.Ring

/-! # Signed links on a paid subinterval of an original prepared trace step -/

public section

namespace Purelib.Riemann.Paths.PreparedTraceEdges.PreparedTraceBudget

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Riemann.Branches
open Purelib.Riemann.Branches.PreparedSheetContinuation (Endpoint StepRequest CachedSource)
open Purelib.Riemann.Paths (PreparedTraceBudget)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner OwnerTail)
open Purelib.Riemann.Paths.OwnerTracePath (OwnerLink)
open Purelib.Riemann.RootContinuation.SquareRootTrace (Edge EdgeData)

variable {polynomial : CoefficientPolynomial} {ambient : Box}
variable {start finish : Canonical} {segment : ClearSegment polynomial ambient start finish}
variable {first last current : Endpoint} {inherited : Owner (polynomial.eval (segment.pointAt current.parameter))}
variable {request : StepRequest} {cached : CachedSource segment current inherited request}

/-- Affine interpolation between two original segment parameters is the same physical chord. -/
private theorem interpolate_point (segment : ClearSegment polynomial ambient start finish)
    (lower upper time : Fraction.Rational) :
    Geometry.Rational.Affine.line (segment.pointAt lower) (segment.pointAt upper - segment.pointAt lower) time =
      segment.pointAt (lower + time * (upper - lower)) := by
  apply Basic.ext <;>
    simp only [Geometry.Rational.Affine.line, ClearSegment.pointAt, Scale.scale_re, Scale.scale_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im] <;> ring1

/-- The accepted interval pays the directed movement from either chord endpoint to every interpolated point. -/
private theorem within_movement (budget : PreparedTraceBudget segment first last) (within : segment.WithinAmbient)
    (movement : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (source target : Endpoint)
    (sourceBetween : current.parameter ≤ source.parameter ∧ source.parameter ≤ request.endpoint.parameter)
    (targetBetween : current.parameter ≤ target.parameter ∧ target.parameter ≤ request.endpoint.parameter)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    normSq (polynomial.eval (Geometry.Rational.Affine.line (segment.pointAt source.parameter)
      (segment.pointAt target.parameter - segment.pointAt source.parameter) time) -
      polynomial.eval (segment.pointAt source.parameter)) ≤ budget.movementBudget := by
  rewrite [interpolate_point]
  let parameter := source.parameter + time * (target.parameter - source.parameter)
  have between := Geometry.Rational.Box.coordinate_between sourceBetween targetBetween inside
  have parameterInside : 0 ≤ parameter ∧ parameter ≤ 1 :=
    ⟨current.inside.1.trans between.1, between.2.trans request.endpoint.inside.2⟩
  have evaluation := ClearSheetContinuation.evaluation_variation_le segment within parameter
    source.parameter parameterInside source.inside
  rewrite [Norm.Basic.normSq_eq_canonical] at evaluation
  refine evaluation.trans (LE.le.trans ?_ movement)
  rcases Fraction.Order.Basic.le_total parameter source.parameter with ordered | ordered
  · exact ClearSheetContinuation.variationBound_le_of_subinterval segment between.1 ordered sourceBetween.2
  · have swapped : ClearSheetContinuation.variationBound segment parameter source.parameter =
        ClearSheetContinuation.variationBound segment source.parameter parameter := by
      rewrite [ClearSheetContinuation.variationBound_eq_denseLipschitz,
        ClearSheetContinuation.variationBound_eq_denseLipschitz]
      congr 1
      ring1
    rewrite [swapped]
    exact ClearSheetContinuation.variationBound_le_of_subinterval segment sourceBetween.1 ordered between.2

/-- The exact polynomial variation on one oriented physical chord. -/
private def chordVariation (polynomial : CoefficientPolynomial) (base finish : Canonical) :=
  (Substitution.Affine.composeLine polynomial base (finish - base) - constant (polynomial.eval base)).normalize

/-- Realize a directed chord with the two original readings and the supplied exact displacement.

The accepted interval and its prepared-source box pay the variation and
displacement. The direction selects the source reading's norm and residual.
-/
private def realizeWithin (budget : PreparedTraceBudget segment first last) (within : segment.WithinAmbient)
    (diameter : request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (startPoint endPoint : Endpoint)
    (startBetween : current.parameter ≤ startPoint.parameter ∧ startPoint.parameter ≤ request.endpoint.parameter)
    (endBetween : current.parameter ≤ endPoint.parameter ∧ endPoint.parameter ≤ request.endpoint.parameter)
    (left : Owner (polynomial.eval (segment.pointAt startPoint.parameter)))
    (right : Owner (polynomial.eval (segment.pointAt endPoint.parameter)))
    (leftRefines : left.track.initial.box.Refines cached.preparedOwner.track.initial.box)
    (rightRefines : right.track.initial.box.Refines cached.preparedOwner.track.initial.box)
    (variation : Polynomial.Dense.Basic.DensePolynomial Canonical)
    (variationEq : variation = chordVariation polynomial (segment.pointAt startPoint.parameter)
      (segment.pointAt endPoint.parameter))
    {leftTail : OwnerTail left} {rightTail : OwnerTail right}
    (source : OwnerTail.Reading leftTail) (target : OwnerTail.Reading rightTail) (distance : Fraction.Rational)
    (distanceEq : distance = normSq (target.value - source.value)) :
    Edge polynomial source.value target.value (segment.pointAt startPoint.parameter)
      (segment.pointAt endPoint.parameter) := by
  let base := segment.pointAt startPoint.parameter
  let finish := segment.pointAt endPoint.parameter
  have lowerBound : budget.lower ≤ source.norm := by
    rewrite [source.norm_eq, source.value_eq]
    exact budget.root_lower startPoint.parameter startPoint.inside left source.index
  have sourceInside := left.certificate_candidate_in_initial_box left.parameterNonzero leftTail.state source.possible
  have targetInside := right.certificate_candidate_in_initial_box right.parameterNonzero rightTail.state
    target.possible
  have diagonal : cached.preparedOwner.track.initial.box.diagonalSq ≤ budget.rootDiameter := by
    rewrite [cached.preparedOwner_eq]
    exact (PreparedSheetContinuation.prepared_diagonal_lt segment current inherited request).le.trans diameter
  have distanceBound : distance ≤ source.norm / 1024 := by
    have bounded := (cached.preparedOwner.track.initial.box.normSq_sub_le_diagonalSq
      (rightRefines.contains targetInside) (leftRefines.contains sourceInside)).trans diagonal
    rewrite [budget.rootDiameter_eq, Norm.Basic.normSq_eq_canonical] at bounded
    exact distanceEq.trans_le (bounded.trans (div_1024_mono lowerBound))
  let data : EdgeData polynomial source.value target.value base finish :=
    { rootNorm := source.norm
      distance := distance
      residual := source.residualNorm
      variation := variation
      movementBound := budget.movementBudget
      laws :=
        { rootNorm_eq := source.norm_eq
          distance_eq := distanceEq
          residual_eq := source.residualNorm_eq
          variation_eq := by
            intro time
            rewrite [variationEq, chordVariation, eval_normalize, eval_sub, eval_constant,
              Substitution.Affine.eval_composeLine]
            rfl
          movementBound_valid := by
            intro time inside
            rewrite [variationEq, chordVariation, eval_normalize, eval_sub, eval_constant,
              Substitution.Affine.eval_composeLine]
            exact within_movement budget within movement startPoint endPoint startBetween endBetween time inside } }
  refine ⟨data, budget.lower_positive.trans_le lowerBound, distanceBound, source.residual_small, ?_⟩
  change budget.movementBudget ≤ source.norm ^ 2 / 1024
  rewrite [budget.movementBudget_eq]
  exact div_1024_mono (Fraction.Order.Arithmetic.pow_le_pow_direct budget.lower_positive.le lowerBound 2)

/-- Construct a paid forward chord with the exact supplied residual tails.

Both tails belong to the original endpoint owners. A stationary handoff at
either endpoint may pass its retained tail directly into this moving link.
-/
def linkWithinTails (budget : PreparedTraceBudget segment first last) (within : segment.WithinAmbient)
    (diameter : request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (lower upper : Endpoint) (firstLower : current.parameter ≤ lower.parameter)
    (ordered : lower.parameter ≤ upper.parameter) (upperLast : upper.parameter ≤ request.endpoint.parameter)
    (left : Owner (polynomial.eval (segment.pointAt lower.parameter)))
    (right : Owner (polynomial.eval (segment.pointAt upper.parameter)))
    (leftRefines : left.track.initial.box.Refines cached.preparedOwner.track.initial.box)
    (rightRefines : right.track.initial.box.Refines cached.preparedOwner.track.initial.box)
    (leftTail : OwnerTail left) (rightTail : OwnerTail right) :
    OwnerLink polynomial (segment.pointAt lower.parameter) (segment.pointAt upper.parameter) left right :=
  let variation := chordVariation polynomial (segment.pointAt lower.parameter) (segment.pointAt upper.parameter)
  { leftSide := ⟨leftTail, leftTail.first, le_rfl⟩
    rightSide := ⟨rightTail, rightTail.first, le_rfl⟩
    realize := fun source target _ _ =>
      realizeWithin (cached := cached) budget within diameter movement lower upper
        ⟨firstLower, ordered.trans upperLast⟩ ⟨firstLower.trans ordered, upperLast⟩ left right leftRefines rightRefines
        variation rfl source target (normSq (target.value - source.value)) rfl }

/-- Construct a certified forward link inside the original prepared box and paid accepted interval.

The input owners and their box refinements stay fixed. The link acquires
their original residual tails and constructs the oriented chord variation
once. The original request-fit bounds pay displacement and movement.
-/
def linkWithin (budget : PreparedTraceBudget segment first last) (within : segment.WithinAmbient)
    (diameter : request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (lower upper : Endpoint) (firstLower : current.parameter ≤ lower.parameter)
    (ordered : lower.parameter ≤ upper.parameter) (upperLast : upper.parameter ≤ request.endpoint.parameter)
    (left : Owner (polynomial.eval (segment.pointAt lower.parameter)))
    (right : Owner (polynomial.eval (segment.pointAt upper.parameter)))
    (leftRefines : left.track.initial.box.Refines cached.preparedOwner.track.initial.box)
    (rightRefines : right.track.initial.box.Refines cached.preparedOwner.track.initial.box) :
    OwnerLink polynomial (segment.pointAt lower.parameter) (segment.pointAt upper.parameter) left right :=
  linkWithinTails (cached := cached) budget within diameter movement lower upper firstLower ordered upperLast
    left right leftRefines rightRefines (OwnerTail.acquire left) (OwnerTail.acquire right)

/-- Reverse the original paid chord using its two retained readings and checked forward displacement.

The reverse edge retains the forward displacement verbatim and takes its
norm and residual from the original target reading. The same accepted
request pays the reverse chord and the original prepared box bounds both
readings. The reverse operation can consume an already realized forward edge.
-/
def linkWithinReverseData (budget : PreparedTraceBudget segment first last) (within : segment.WithinAmbient)
    (diameter : request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (lower upper : Endpoint) (firstLower : current.parameter ≤ lower.parameter)
    (ordered : lower.parameter ≤ upper.parameter) (upperLast : upper.parameter ≤ request.endpoint.parameter)
    (left : Owner (polynomial.eval (segment.pointAt lower.parameter)))
    (right : Owner (polynomial.eval (segment.pointAt upper.parameter)))
    (leftRefines : left.track.initial.box.Refines cached.preparedOwner.track.initial.box)
    (rightRefines : right.track.initial.box.Refines cached.preparedOwner.track.initial.box) :
    OwnerLink.ReverseData (linkWithin (cached := cached) budget within diameter movement lower upper
      firstLower ordered upperLast left right leftRefines rightRefines) :=
  let variation := chordVariation polynomial (segment.pointAt upper.parameter) (segment.pointAt lower.parameter)
  fun first last _ _ forward => by
    have symmetry : normSq (last.value - first.value) = normSq (first.value - last.value) := by
      simp only [normSq, Basic.sub_re, Basic.sub_im]
      ring1
    let backward := realizeWithin (cached := cached) budget within diameter movement upper lower
      ⟨firstLower.trans ordered, upperLast⟩ ⟨firstLower, ordered.trans upperLast⟩ right left rightRefines leftRefines
      variation rfl last.reading first.reading forward.data.distance (forward.data.distance_eq.trans symmetry)
    exact ⟨backward, rfl, rfl, rfl⟩

end Purelib.Riemann.Paths.PreparedTraceEdges.PreparedTraceBudget

end
