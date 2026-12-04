module

public import Purelib.Riemann.RootContinuation.CoherentRoot.PointComparison
public import Purelib.Geometry.Rational.Box.Interval
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
-- Reduce CertifiedName.stateIndex to the original process-state transport.
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Riemann.RootContinuation.CoherentRoot.Reality
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Approximation.Gaussian.Provenance.Algebraic.Imaginary
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Exact real interval placement of an original root track

An original algebraic conjugation comparison either pays for strictly
nonreal refinement or identifies the same root with its conjugate. In
the real case, complete comparisons with the two exact interval endpoints
place a single later original cached box or identify an endpoint root.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Interval

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Bounds.AccuracyRadius
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Power.Gaussian
open Purelib.Polynomial.Approximation.Gaussian (Residual)

variable {polynomial : GaussianPolynomial} {ambient : Box}
  {track : WindingOneTrack polynomial ambient}

set_option genInjectivity false in
/-- An exact real-root obstruction on the interval with its original cached track. -/
public inductive Root (root : CertifiedName track) (interval : Bounds) : Type 1 where
  /-- The original root channel agrees with one displayed endpoint in the interval. -/
  | endpoint (point : Rational) (inside : interval.Contains point)
      (identity : NamedEquivalent root.value.name
        (CoherentNamed.Coherence.exact (Cast.Path.ofCoordinate point)).name)
  /-- The original root equals its conjugate and its actual cached state is strictly between the endpoints. -/
  | interior (identity : NamedEquivalent root.value.name root.value.conj.name)
      (index : Nat) (current : WindingOneState polynomial ambient)
      (current_eq : current = root.stateAt index)
      (left : interval.lower < current.box.xLower) (right : current.box.xUpper < interval.upper)

constructive_injectivity Root

set_option genInjectivity false in
/-- A strict original cached refinement or an exact real-root obstruction on the interval. -/
public inductive Location (root : CertifiedName track) (interval : Bounds) : Type 1 where
  /-- The actual later cached box has a strict coordinate gap from the closed interval. -/
  | apart (index : Nat) (current : WindingOneState polynomial ambient)
      (current_eq : current = root.stateAt index)
      (strict : current.box.StrictInterior track.initial.box)
      (separated : current.box.Separated (Box.Interval.intervalBox interval))
  /-- The original algebraic root obstructs avoidance of the closed interval. -/
  | root (obstruction : Root root interval)

constructive_injectivity Location

/-- A positive cache index lies strictly inside the same initial winding box. -/
private theorem strict_of_later (root : CertifiedName track) {index : Nat}
    (later : 1 ≤ index) : (root.stateAt index).box.StrictInterior track.initial.box := by
  rewrite [root.stateAt_eq]
  have strict : (state track 1).box.StrictInterior track.initial.box :=
    track.strict (state track 0) (accuracyRadius (stepTarget track 0))
      (accuracyRadius_pos (stepTarget_positive track 0))
  exact Box.Refinement.StrictInterior.of_refines strict (state_refines_of_le track later)

/-- A later sample is possible at the transported state of its original sequence-backed channel. -/
private theorem raw_sample_possible (approximation : Approximation) (channel : CoherentNamed)
    (same : channel = CoherentNamed.ofApproximation approximation)
    (actual : channel.name.process.State) (index : Nat)
    (later : (show Nat from Eq.mp (congrArg (fun value : CoherentNamed => value.name.process.State) same) actual) ≤
      index) : channel.name.process.Possible actual (approximation.sample index) := by
  cases same
  exact ⟨index, later, rfl⟩

/-- A paid box of squared diagonal below the certified imaginary gap cannot meet the axis. -/
private theorem separation_of_imaginary (root : CertifiedName track) (interval : Bounds)
    (apart : Process.Imaginary.Separation root.value)
    (refinement : Refinement root (Nat.max (root.stateIndex apart.state) 1))
    (request : refinement.targetSq = apart.gap ^ 2) :
    refinement.current.box.Separated (Box.Interval.intervalBox interval) := by
  by_cases above : 0 < refinement.current.box.yLower
  · exact Or.inr (Or.inr (Or.inr above))
  by_cases below : refinement.current.box.yUpper < 0
  · exact Or.inr (Or.inr (Or.inl below))
  have possible := raw_sample_possible root.approximation root.value root.value_approximation
    apart.state refinement.index ((Nat.Order.le_max_left (root.stateIndex apart.state) 1).trans refinement.index_ge)
  have lower := apart.squared_lower possible
  let sample := root.approximation.sample refinement.index
  have sampleInside : refinement.current.box.Contains sample := by
    change refinement.current.box.Contains (root.approximation.sample refinement.index)
    rewrite [root.sample_stateAt, ← refinement.current_eq]
    exact refinement.current.box.contains_anchor
  let projection := Cast.Path.ofCoordinate sample.re
  have projectionInside : refinement.current.box.Contains projection :=
    ⟨sampleInside.1, sampleInside.2.1, Arithmetic.le_of_not_gt_direct above, Arithmetic.le_of_not_gt_direct below⟩
  have close := refinement.current.box.normSq_sub_le_diagonalSq sampleInside projectionInside
  have norm : Norm.Basic.normSq (sample - projection) = sample.im ^ 2 := by
    change (sample.re - sample.re) ^ 2 + (sample.im - 0) ^ 2 = sample.im ^ 2
    rw [sub_self, Fraction.Arithmetic.sub_eq_add_neg_direct sample.im 0, neg_zero,
      Fraction.Field.add_comm sample.im 0, Fraction.Field.zero_add, zero_pow (by decide : 2 ≠ 0),
      Fraction.Field.zero_add]
  rewrite [norm] at close
  exact (not_lt_of_ge (lower.trans close) (refinement.diagonal_lt.trans_eq request)).elim

/-- Pay a strict original refinement using the retained imaginary separation. -/
private def separateNonreal (root : CertifiedName track) (interval : Bounds)
    (apart : Process.Imaginary.Separation root.value) : Location root interval :=
  let start := Nat.max (root.stateIndex apart.state) 1
  let target := apart.gap ^ 2
  let positive := Arithmetic.pow_pos_direct apart.positive 2
  let refinement := Refinement.ofTarget root start target positive
  .apart refinement.index refinement.current refinement.current_eq
    (refinement.current_eq.symm ▸ strict_of_later root ((Nat.Order.le_max_right _ _).trans refinement.index_ge))
    (separation_of_imaginary root interval apart refinement
      (Refinement.ofTarget_targetSq root start target positive))

/-- Every original cached box of a real channel contains a point on the real axis. -/
private theorem meets_axis (root : CertifiedName track)
    (real : NamedEquivalent root.value.name root.value.conj.name) (floor : Nat) :
    (root.stateAt floor).box.yLower ≤ 0 ∧ 0 ≤ (root.stateAt floor).box.yUpper := by
  let reflected := root.geometric.conj.toApproximation
  have original : root.value.name = root.approximation.toNamed :=
    congrArg CoherentNamed.name root.value_approximation
  let toRaw : NamedEquivalent root.value.name root.approximation.toNamed := original.symm ▸
    NamedEquivalent.refl root.approximation.toNamed
  let toReflected := toRaw.symm.trans (real.trans (conj_geometric root.geometric root.geometric_agrees))
  let equivalent : Equivalent root.approximation reflected :=
    (Equivalent.toNamed_sampling root.approximation).symm.trans
    (Equivalent.trans toReflected (Equivalent.toNamed_sampling reflected))
  have compare (gap : Rational) (positive : 0 < gap) :
      ∃ left right : Canonical,
        (root.stateAt floor).box.Contains left ∧ (root.stateAt floor).box.Contains right ∧
          Norm.Basic.normSq (left - right.conj) < gap ^ 2 := by
    let compared := equivalent.compare floor floor (gap ^ 2) (Arithmetic.pow_pos_direct positive 2)
    have close := compared.close (Nat.le_refl compared.leftIndex) (Nat.le_refl compared.rightIndex)
    exact ⟨root.approximation.sample compared.leftIndex, root.approximation.sample compared.rightIndex,
      root.sample_state_inside floor _ compared.left_ge, root.sample_state_inside floor _ compared.right_ge, close⟩
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro above
    obtain ⟨left, right, leftInside, rightInside, close⟩ := compare _ above
    have lower : (root.stateAt floor).box.yLower ≤ left.im - right.conj.im := by
      change _ ≤ left.im - -right.im
      rewrite [Fraction.Arithmetic.sub_eq_add_neg_direct, neg_neg]
      exact leftInside.2.2.1.trans (le_add_of_nonneg_right (above.le.trans rightInside.2.2.1))
    exact not_lt_of_ge (Norm.Bounds.sq_le_normSq_sub_of_imaginary_forward above.le lower) close
  · apply Arithmetic.le_of_not_gt_direct
    intro below
    have positive : 0 < -(root.stateAt floor).box.yUpper := by
      have reversed := Arithmetic.neg_lt_neg_direct below
      rewrite [neg_zero] at reversed
      exact reversed
    obtain ⟨left, right, leftInside, rightInside, close⟩ := compare _ positive
    have lower : -(root.stateAt floor).box.yUpper ≤ right.conj.im - left.im := by
      change _ ≤ -right.im - left.im
      rewrite [Fraction.Arithmetic.sub_eq_add_neg_direct]
      have nonnegative := Arithmetic.neg_le_neg_direct (leftInside.2.2.2.trans below.le)
      rewrite [neg_zero] at nonnegative
      exact (Arithmetic.neg_le_neg_direct rightInside.2.2.2).trans (le_add_of_nonneg_right nonnegative)
    exact not_lt_of_ge (Norm.Bounds.sq_le_normSq_sub_of_imaginary_reverse positive.le lower) close

set_option genInjectivity false in
/-- A paid original state that excludes a displayed endpoint. -/
private structure EndpointApart (root : CertifiedName track) (point : Canonical) (start : Nat) where
  /-- The original selected cache index. -/
  index : Nat
  /-- The selected index follows the supplied start. -/
  later : start ≤ index
  /-- The actual retained state at the selected index. -/
  current : WindingOneState polynomial ambient
  /-- Its original cached state readback. -/
  current_eq : current = root.stateAt index
  /-- The retained state excludes the displayed endpoint. -/
  outside : ¬ current.box.Contains point

constructive_injectivity EndpointApart

/-- A positive coordinate gap from a singleton excludes its displayed point. -/
private theorem outside_of_separated (box : Box) (point : Canonical)
    (separation : Box.SeparationCertificate box (Box.Point.pointBox point)) : ¬ box.Contains point := by
  intro inside
  have positive := Arithmetic.pow_pos_direct separation.positive 2
  have lower := separation.lower inside (Box.Point.pointBox_contains point)
  rewrite [Basic.sub_self, Norm.Basic.normSq_zero] at lower
  exact not_lt_of_ge lower positive

/-- Read exact agreement or the retained endpoint exclusion from the original comparison. -/
private def readEndpoint (root : CertifiedName track) (point : Canonical) (start : Nat)
    (comparison : PointComparison root point start) :
    Sum (NamedEquivalent root.value.name (CoherentNamed.Coherence.exact point).name)
      (EndpointApart root point start) :=
  match comparison with
  | .nonroot apart =>
      .inr ⟨apart.index, apart.index_ge, apart.current, apart.current_eq,
        outside_of_separated apart.current.box point apart.separation⟩
  | .root _ refinement _ (.distinct apart) =>
      .inr ⟨refinement.index, refinement.index_ge, refinement.current, refinement.current_eq,
        outside_of_separated refinement.current.box point apart⟩
  | .root _ _ _ (.equal identity) => .inl identity

/-- Place a real original root using complete comparisons with the displayed endpoints. -/
private def placeReal (root : CertifiedName track) (input : FTA.Positive.Input.PositiveInput polynomial)
    (interval : Bounds) (real : NamedEquivalent root.value.name root.value.conj.name) : Location root interval := by
  let left := Cast.Path.ofCoordinate interval.lower
  let right := Cast.Path.ofCoordinate interval.upper
  match readEndpoint root left 1 (PointComparison.prepare root input left 1) with
  | .inl identity => exact .root (.endpoint interval.lower ⟨le_rfl, interval.valid⟩ identity)
  | .inr first =>
    match readEndpoint root right first.index (PointComparison.prepare root input right first.index) with
    | .inl identity => exact .root (.endpoint interval.upper ⟨interval.valid, le_rfl⟩ identity)
    | .inr last =>
      have nested : last.current.box.Refines first.current.box := by
        rewrite [last.current_eq, first.current_eq, root.stateAt_eq, root.stateAt_eq]
        exact state_refines_of_le track last.later
      have strict : last.current.box.StrictInterior track.initial.box := by
        rewrite [last.current_eq]
        exact strict_of_later root (first.later.trans last.later)
      if leftOf : last.current.box.xUpper < interval.lower then
        exact .apart last.index last.current last.current_eq strict (Or.inl leftOf)
      else if rightOf : interval.upper < last.current.box.xLower then
        exact .apart last.index last.current last.current_eq strict (Or.inr (Or.inl rightOf))
      else
        have axis := meets_axis root real last.index
        rewrite [← last.current_eq] at axis
        have leftInside : interval.lower < last.current.box.xLower := by
          apply Arithmetic.lt_of_not_ge_direct
          intro order
          exact first.outside (nested.contains
            ⟨order, Arithmetic.le_of_not_gt_direct leftOf, axis.1, axis.2⟩)
        have rightInside : last.current.box.xUpper < interval.upper := by
          apply Arithmetic.lt_of_not_ge_direct
          intro order
          exact last.outside ⟨Arithmetic.le_of_not_gt_direct rightOf, order, axis.1, axis.2⟩
        exact .root (.interior real last.index last.current last.current_eq leftInside rightInside)

/-- Check an original interior box and the exact coefficients of its real quadratic factor.

The normalized coefficients must agree with a nonzero scalar multiple of the
real quadratic. Reality then follows from the original residual certificate
on the same cached tail.
-/
private def initialQuadratic (root : CertifiedName track) (interval : Bounds) : Option (Root root interval) := by
  let current := root.stateAt 0
  let box := current.box
  if interior : interval.lower < box.xLower ∧ box.xUpper < interval.upper ∧ 0 < box.xLower then
    let scalar := polynomial.coeffs.headD 0
    if nonzero : scalar ≠ 0 then
      let parameter := (-(polynomial.eval 0) / scalar).re
      let monic := rootPolynomial ⟨parameter, 0⟩ ⟨2, by decide⟩
      if shape : polynomial = DensePolynomial.scale scalar monic then
        let real := Residual.real_of_scaled_quadratic root.residualCertificate parameter scalar nonzero
          (fun point => ((congrArg (fun value : GaussianPolynomial => value.eval point) shape).trans
            (DensePolynomial.eval_scale scalar monic point)))
          0 box interior.2.2.le
          (Arithmetic.mul_pos_direct (by decide +kernel) interior.2.2)
          (fun index order => root.sample_state_inside 0 index order)
        exact some (.interior real 0 current rfl interior.1 interior.2.1)
      else exact none
    else exact none
  else exact none

/-- Decide exact interval placement from the original squarefree polynomial and retained root track.

The original imaginary comparison computes a positive gap or exact reality.
An already separated original box pays the first strict refinement directly.
A checked real quadratic inside the interval uses that original box and the
same residual tail.
An imaginary gap pays one finite original refinement. For a real root the two
complete endpoint comparisons each have a coefficient-computed sufficient
request. No separate successful-search assumption is required.
-/
public def locate (root : CertifiedName track) (input : FTA.Positive.Input.PositiveInput polynomial)
    (interval : Bounds) : Location root interval := by
  let region := Box.Interval.intervalBox interval
  if already : track.initial.box.Separated region then
    let current := root.stateAt 1
    have strict := strict_of_later root (Nat.le_refl 1)
    exact .apart 1 current rfl strict
      (already.of_refines (Box.Refinement.StrictInterior.refines strict) (Box.refines_refl region))
  else
    match initialQuadratic root interval with
    | some obstruction => exact .root obstruction
    | none =>
      let source := Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root input)
      let inspection := Algebraic.Sidecar.inspectImaginary root.value source
      match decision : inspection.compared.decision with
      | .excluded zero =>
        exact placeReal root input interval (Difference.equivalent_of_difference_zero root.value.conj root.value zero)
      | .prepared _ =>
        have evidence := inspection.evidence
        unfold Algebraic.Sidecar.ImaginaryEvidence at evidence
        rewrite [decision] at evidence
        exact separateNonreal root interval evidence.2.val

end Purelib.Riemann.RootContinuation.CoherentRoot.Interval
