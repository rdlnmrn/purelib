module

public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Hull
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Clearance.Box.Line.Elimination.Provider
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Elimination.Axis.Preparation
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.Extension.NonrootConnector
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Total polynomial-clear polygonal routes between nonroots

Any two Gaussian-rational nonroots of a dense Gaussian polynomial are joined
by an explicit polygonal chain carrying positive squared-modulus lower bounds
on every segment, handling constant and positive-degree polynomials uniformly.
-/

public section

namespace Purelib.Polynomial.Geometry.NonrootRoute

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormMajorant denseEvalNormMajorant_pos
  normSq_eval_le_denseEvalNormMajorant)
open Purelib.Polynomial.Elimination.Axis.Preparation (prepare)
open Purelib.Polynomial.Clearance.Box.Line.Elimination.Provider (AxisClearances)
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Polynomial.Geometry.Grid.Extension (NonrootConnector connectNonrootsInHull)

set_option genInjectivity false in
/-- One certified affine segment with an ambient box and positive polynomial clearance.

Every point `line start (finish - start) t` for `0 ≤ t ≤ 1` stays in `ambient`
and satisfies `bound ≤ normSq (polynomial.eval point)`.
-/
structure ClearEdge (polynomial : CoefficientPolynomial) (start finish : Canonical) where
  /-- Ambient rational box containing the entire segment. -/
  ambient : Box
  /-- Positive lower bound for the squared modulus of `polynomial` on the segment. -/
  bound : Rational
  /-- Positivity of the retained clearance bound. -/
  bound_pos : 0 < bound
  /-- Every segment parameter stays inside the ambient box. -/
  inside : ∀ t : Rational, 0 ≤ t → t ≤ 1 → ambient.Contains (line start (finish - start) t)
  /-- Uniform lower bound along the segment. -/
  lower : ∀ t : Rational, 0 ≤ t → t ≤ 1 → bound ≤ normSq (polynomial.eval (line start (finish - start) t))

constructive_injectivity ClearEdge

namespace ClearEdge

/-- Lift a certified `ClearSegment` staying within its ambient box to a `ClearEdge`. -/
private def ofSegment {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {mode : ClearPath.ClearSegment.Mode}
    (segment : ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) : ClearEdge polynomial start finish where
  ambient := ambient
  bound := segment.clearanceBound
  bound_pos := segment.clearanceBound_positive
  inside := fun t h0 h1 => by
    rw [← segment.pointAt_eq_line t]
    exact segment.pointAt_contains within t ⟨h0, h1⟩
  lower := fun t h0 h1 => by
    rw [← segment.pointAt_eq_line t]
    exact segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine t ⟨h0, h1⟩)

/-- A rational box enclosing two Gaussian-rational endpoints. -/
private def pairBox (start finish : Canonical) : Box :=
  ⟨min start.re finish.re, max start.re finish.re, min start.im finish.im, max start.im finish.im,
    (Basic.min_le_left start.re finish.re).trans (Basic.le_max_left start.re finish.re),
    (Basic.min_le_left start.im finish.im).trans (Basic.le_max_left start.im finish.im)⟩

/-- Every affine point between two endpoints stays inside their coordinate bounding box. -/
private theorem pairBox_contains_line (start finish : Canonical) (t : Rational)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : (pairBox start finish).Contains (line start (finish - start) t) := by
  have startIn : (pairBox start finish).Contains start :=
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _, Basic.min_le_left _ _, Basic.le_max_left _ _⟩
  have finishIn : (pairBox start finish).Contains finish :=
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _, Basic.min_le_right _ _, Basic.le_max_right _ _⟩
  exact Box.contains_line startIn finishIn ⟨h0, h1⟩

/-- Any nonzero constant polynomial clears the straight segment between any two endpoints. -/
def ofConstant {polynomial : CoefficientPolynomial} (nonzero : polynomial.isZero = false)
    (degreeZero : polynomial.natDegree = 0) (start finish : Canonical) :
    ClearEdge polynomial start finish := by
  have constNorm : polynomial.normalize = DensePolynomial.constant polynomial.leadingCoeff :=
    DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degreeZero
  have leadNe : polynomial.leadingCoeff ≠ 0 :=
    DensePolynomial.leadingCoeff_ne_zero nonzero
  refine
    { ambient := pairBox start finish
      bound := normSq polynomial.leadingCoeff
      bound_pos := normSq_pos leadNe
      inside := pairBox_contains_line start finish
      lower := fun t _ _ => ?_ }
  have evalEq : polynomial.eval (line start (finish - start) t) = polynomial.leadingCoeff := by
    rw [← DensePolynomial.eval_normalize, constNorm, DensePolynomial.eval_constant]
  rw [evalEq]

/-- Derive a clear edge for the left factor of a product from a clear edge for the product. -/
def factorLeft {polynomial left right : CoefficientPolynomial} {start finish : Canonical}
    (edge : ClearEdge polynomial start finish)
    (product : ∀ z, polynomial.eval z = left.eval z * right.eval z) :
    ClearEdge left start finish where
  ambient := edge.ambient
  bound := edge.bound / denseEvalNormMajorant right edge.ambient
  bound_pos := Field.div_pos_direct edge.bound_pos (denseEvalNormMajorant_pos right edge.ambient)
  inside := edge.inside
  lower := fun t h0 h1 => by
    have prodBound := edge.lower t h0 h1
    rw [product, Purelib.Data.Gaussian.Norm.Basic.normSq_mul] at prodBound
    have rightBound := normSq_eval_le_denseEvalNormMajorant right (edge.inside t h0 h1)
    apply (Field.div_le_iff_pos (denseEvalNormMajorant_pos right edge.ambient)).mpr
    exact prodBound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct rightBound (normSq_nonneg _))

/-- Derive a clear edge for the right factor of a product from a clear edge for the product. -/
def factorRight {polynomial left right : CoefficientPolynomial} {start finish : Canonical}
    (edge : ClearEdge polynomial start finish)
    (product : ∀ z, polynomial.eval z = left.eval z * right.eval z) :
    ClearEdge right start finish :=
  edge.factorLeft (fun z => (product z).trans (mul_comm _ _))

end ClearEdge

set_option genInjectivity false in
/-- A finite polygonal chain of certified polynomial-clear edges from `start` to `finish`. -/
inductive ClearRoute (polynomial : CoefficientPolynomial) : Canonical → Canonical → Type where
  /-- Empty route at a single point. -/
  | nil (point : Canonical) : ClearRoute polynomial point point
  /-- Prepend one certified clear edge to a remaining clear route. -/
  | cons {start middle finish : Canonical} (edge : ClearEdge polynomial start middle)
      (rest : ClearRoute polynomial middle finish) : ClearRoute polynomial start finish

constructive_injectivity ClearRoute

namespace ClearRoute

/-- Concatenate two certified clear routes at their shared endpoint. -/
def append {polynomial : CoefficientPolynomial} {start middle finish : Canonical} :
    ClearRoute polynomial start middle → ClearRoute polynomial middle finish →
      ClearRoute polynomial start finish
  | .nil _, second => second
  | .cons edge rest, second => .cons edge (rest.append second)

/-- Number of affine edges in a clear route. -/
@[expose] def edgeCount {polynomial : CoefficientPolynomial} :
    {start finish : Canonical} → ClearRoute polynomial start finish → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.edgeCount + 1

/-- Every region-mode clear segment is automatically within its ambient box. -/
private theorem region_withinAmbient {polynomial : CoefficientPolynomial} {ambient : Box}
    {start finish : Canonical} (segment : ClearPath.ClearSegment polynomial ambient start finish .region) :
    segment.WithinAmbient := by
  cases segment
  exact True.intro

/-- Convert a certified ambient-contained `ClearPath` to a `ClearRoute`. -/
private def ofClearPath {polynomial : CoefficientPolynomial} {ambient : Box} :
    {start finish : Canonical} → (path : ClearPath polynomial ambient start finish) →
      path.WithinAmbient → ClearRoute polynomial start finish
  | _, _, .nil point, _ => .nil point
  | _, _, .cons segment rest, within =>
      have segWithin : segment.WithinAmbient := by cases within with | cons h _ => exact h
      have restWithin : rest.WithinAmbient := by cases within with | cons _ h => exact h
      .cons (ClearEdge.ofSegment segment segWithin) (ofClearPath rest restWithin)

/-- Convert a three-piece `NonrootConnector` to a uniform `ClearRoute`. -/
private def ofNonrootConnector {polynomial : CoefficientPolynomial} {ambient : Box}
    {start finish : Canonical} (connector : NonrootConnector polynomial ambient start finish) :
    ClearRoute polynomial start finish :=
  .cons (ClearEdge.ofSegment connector.first (region_withinAmbient connector.first))
    ((ofClearPath connector.middle connector.middleWithin).append
      (.cons (ClearEdge.ofSegment connector.last (region_withinAmbient connector.last)) (.nil finish)))

/-- A polynomial evaluating nonzero at a point is not the zero polynomial. -/
theorem isZero_false_of_eval_ne_zero {polynomial : CoefficientPolynomial} {point : Canonical}
    (nonroot : polynomial.eval point ≠ 0) : polynomial.isZero = false := by
  cases zero : polynomial.isZero with
  | false => rfl
  | true =>
      exfalso
      apply nonroot
      rw [← DensePolynomial.eval_normalize,
        DensePolynomial.normalize_eq_zero_of_isZero zero,
        DensePolynomial.eval_zero]

/-- Connect any two Gaussian-rational nonroots of a dense Gaussian polynomial by a certified clear route.

For positive-degree polynomials, Sylvester axis elimination and `connectNonrootsInHull`
produce a four-edge clear route; constant polynomials use the direct single-edge route.
-/
def connect (polynomial : CoefficientPolynomial) (start finish : Canonical)
    (startNonroot : polynomial.eval start ≠ 0) (finishNonroot : polynomial.eval finish ≠ 0) :
    ClearRoute polynomial start finish :=
  let nonzero := isZero_false_of_eval_ne_zero startNonroot
  if degPos : 0 < polynomial.natDegree then
    let prepared := prepare polynomial nonzero
    let cert := prepared.certificate nonzero degPos
    let clearances := AxisClearances.canonical cert
    ofNonrootConnector (connectNonrootsInHull cert clearances start finish startNonroot finishNonroot)
  else
    have degZero : polynomial.natDegree = 0 := by omega0
    .cons (ClearEdge.ofConstant nonzero degZero start finish) (.nil finish)

/-- Derive a clear route for the left factor of a polynomial product. -/
@[expose] def factorLeft {polynomial left right : CoefficientPolynomial}
    (product : ∀ z, polynomial.eval z = left.eval z * right.eval z) :
    {start finish : Canonical} → ClearRoute polynomial start finish →
      ClearRoute left start finish
  | _, _, .nil point => .nil point
  | _, _, .cons edge rest => .cons (edge.factorLeft product) (rest.factorLeft product)

/-- Derive a clear route for the right factor of a polynomial product. -/
@[expose] def factorRight {polynomial left right : CoefficientPolynomial}
    (product : ∀ z, polynomial.eval z = left.eval z * right.eval z) :
    {start finish : Canonical} → ClearRoute polynomial start finish →
      ClearRoute right start finish
  | _, _, .nil point => .nil point
  | _, _, .cons edge rest => .cons (edge.factorRight product) (rest.factorRight product)

/-- Minimum clearance bound across all edges of a route, bounded above by `1` on empty routes. -/
@[expose] def minBound {polynomial : CoefficientPolynomial} :
    {start finish : Canonical} → ClearRoute polynomial start finish → Rational
  | _, _, .nil _ => 1
  | _, _, .cons edge rest => min edge.bound rest.minBound

/-- The uniform minimum clearance bound of any route is strictly positive. -/
theorem minBound_pos {polynomial : CoefficientPolynomial} :
    {start finish : Canonical} → (route : ClearRoute polynomial start finish) → 0 < route.minBound
  | _, _, .nil _ => by unfold minBound; decide
  | _, _, .cons edge rest => by
      unfold minBound
      exact Basic.lt_min edge.bound_pos (minBound_pos rest)

/-- An ambient box enclosing every edge's ambient box along the route. -/
@[expose] def ambientBox {polynomial : CoefficientPolynomial} :
    {start finish : Canonical} → ClearRoute polynomial start finish → Box
  | _, _, .nil point => ⟨point.re, point.re, point.im, point.im, Basic.le_refl _, Basic.le_refl _⟩
  | _, _, .cons edge rest => Box.Hull.hull edge.ambient rest.ambientBox

end ClearRoute

end Purelib.Polynomial.Geometry.NonrootRoute
