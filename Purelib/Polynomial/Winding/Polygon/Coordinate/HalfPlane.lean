module

public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Triangle
public import Purelib.Polynomial.Dense.Gaussian.Constants
public import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic
public import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Geometry.Rational.Affine.Triangle.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Winding.Polygon.HalfPlane
import Purelib.Polynomial.Winding.Polygon.Power.Bounds
import Purelib.Polynomial.Winding.Polygon.Product.Constant
import Purelib.Polynomial.Dense.Gaussian.Path.Components.Bounds
import Purelib.Polynomial.Dense.Gaussian.Path.Components.Nonzero
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Bounds
import Purelib.Geometry.Rational.Affine.Segment.HalfPlane
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # Coordinate winding beyond a finite boundary's real-coordinate bound -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data renaming Vector → Vec
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.List.Membership (mem_singleton)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Winding
open Purelib.Polynomial.Winding.Polygon.Basic (segmentRaw_reverse)

/-- A triangle excluding zero gives the exact difference of its original anchor-connector indices.

The original triangle index is zero. Its same retained closing edge is
reversed once, leaving both directed anchor connectors explicitly.
-/
private theorem segment_winding_of_triangle_outside (anchor first last : Canonical)
    (outside : ¬Triangle.Contains anchor first last 0) :
    (Path.Segment.segment coordinatePolynomial first last).doubledWinding =
      (Path.Segment.segment coordinatePolynomial anchor last).doubledWinding -
        (Path.Segment.segment coordinatePolynomial anchor first).doubledWinding := by
  have zero := triangle_winding_zero_of_outside anchor first last outside
  rewrite [segmentRaw_reverse coordinatePolynomial anchor last] at zero
  calc
    _ = ((Path.Segment.segment coordinatePolynomial anchor last).doubledWinding -
        (Path.Segment.segment coordinatePolynomial anchor first).doubledWinding) +
      ((Path.Segment.segment coordinatePolynomial anchor first).doubledWinding +
        (Path.Segment.segment coordinatePolynomial first last).doubledWinding -
          (Path.Segment.segment coordinatePolynomial anchor last).doubledWinding) := by ring1
    _ = _ := by
      simp only [-eq_self, -iff_self, Int.sub_eq_add_neg]
      rewrite [zero]
      ring1

/-- A segment to the left of a query has the difference of its two anchor-connector windings.

The anchor lies in that same strict half-plane. Its fan triangle excludes
the query, so its exact winding is zero and the reversed connector cancels.
-/
private theorem segment_winding_of_real_lt (query anchor first last : Canonical)
    (anchorBelow : anchor.re < query.re) (firstBelow : first.re < query.re) (lastBelow : last.re < query.re) :
    (Path.Segment.segment (Translated.translatedCoordinate query) first last).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate query) anchor last).doubledWinding -
        (Path.Segment.segment (Translated.translatedCoordinate query) anchor first).doubledWinding := by
  have outside := Triangle.not_contains_of_re_lt (anchor - query) (first - query) (last - query) 0
    (Arithmetic.sub_neg_direct anchorBelow) (Arithmetic.sub_neg_direct firstBelow) (Arithmetic.sub_neg_direct lastBelow)
  rewrite [segment_winding_translated query first last, segment_winding_translated query anchor last,
    segment_winding_translated query anchor first]
  exact segment_winding_of_triangle_outside (anchor - query) (first - query) (last - query) outside

universe u v

/-- A finite path strictly to the left of its query retains only its endpoint connector difference.

The same displayed anchor supplies the fan triangles. Induction follows
the original ordered endpoint path and cancels each intermediate connector
without changing the vertex owner or edge occurrences.
-/
theorem pathSum_of_real_lt
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (coordinates : Vertex → Canonical) (query anchor : Canonical) (anchorBelow : anchor.re < query.re)
    (below : ∀ vertex, (coordinates vertex).re < query.re) :
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum =
      (Path.Segment.segment (Translated.translatedCoordinate query) anchor (coordinates last)).doubledWinding -
        (Path.Segment.segment (Translated.translatedCoordinate query) anchor (coordinates first)).doubledWinding := by
  induction path with
  | nil vertex =>
      change 0 = _ - _
      ring1
  | @cons edge remaining finish tail previous =>
      change (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding +
        (remaining.map fun next => (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates (edgeStart next)) (coordinates (edgeFinish next))).doubledWinding).sum = _
      rewrite [segment_winding_of_real_lt query anchor _ _ anchorBelow (below _) (below _), previous]
      ring1

/-- A closed original cyclic boundary has winding zero at a query to the right of all its vertices. -/
theorem cyclicSum_eq_zero_of_real_lt {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query : Canonical)
    (below : ∀ vertex, (coordinates vertex).re < query.re) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum = 0 := by
  have zero := pathSum_of_real_lt (PathEndpoints.cyclic_indices positive) coordinates query
    (coordinates ⟨0, positive⟩) (below _) below
  rewrite [map_ofFn] at zero
  exact zero.trans (by ring1)

/-- The same anchored word has winding zero at a query to the right of all its retained coordinates. -/
theorem vertexWordSum_eq_zero_of_real_lt {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical) (query : Canonical)
    (below : ∀ index, (coordinates (values index)).re < query.re) :
    ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn]
  exact cyclicSum_eq_zero_of_real_lt (Nat.zero_lt_succ size) (fun index => coordinates (values index)) query below

/-- A positive real margin constructs the original coordinate half-plane formulas on the same target word.

Each edge uses the original positive-power clearance at exponent zero.
The retained terminal coordinate is read by structural recursion through
that same ordered word, including repeated and stationary occurrences.
-/
private theorem chain_formula_of_real_lower (base : Canonical) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ base.re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ vertex.re) :
    HalfPlane.ChainHalfPlaneFormula coordinatePolynomial base vertices ∧
      margin ≤ (Polygon.Chain.terminal base vertices).re := by
  induction vertices generalizing base with
  | nil => exact ⟨.nil base, baseLower⟩
  | cons vertex remaining inductionHypothesis =>
      have vertexBound := vertexLower vertex (List.Mem.head remaining)
      have tail := inductionHypothesis vertex vertexBound
        (fun point member => vertexLower point (List.Mem.tail vertex member))
      let clearance := Power.edgePowerClearance (margin ^ 2)
        (Arithmetic.pow_pos_direct positive 2) (base, vertex)
        (fun time inside => Segment.normSq_line_lower_of_real base vertex positive.le baseLower vertexBound inside) 0
      have edge := CauchyIndex.HalfPlane.formula_of_positive_real clearance (by decide) (by
        intro time inside
        rewrite [Path.Components.eval_pathReal]
        change 0 < (coordinatePolynomial.eval (line base (vertex - base) time)).re
        rewrite [coordinatePolynomial_eval]
        exact positive.trans_le (Segment.line_real_lower base vertex baseLower vertexBound inside))
      exact ⟨.cons edge tail.1, tail.2⟩

/-- A coordinate chain with one positive real margin has exactly its same endpoint chord's raw index.

The original half-plane formulas telescope on the supplied ordered target
word. The same formulas on its actual endpoint chord have precisely those
two endpoint corrections, so no closed-word or winding witness is supplied.
-/
theorem chainRaw_eq_endpoint_chord_of_real_lower (base : Canonical) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ base.re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ vertex.re) :
    Basic.chainRaw coordinatePolynomial base vertices =
      (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding := by
  have actual := chain_formula_of_real_lower base vertices margin positive baseLower vertexLower
  have chord := chain_formula_of_real_lower base [Polygon.Chain.terminal base vertices] margin positive baseLower (by
    intro point member
    cases member with
    | head => exact actual.2
    | tail _ impossible => nomatch impossible)
  have actualReading := HalfPlane.chainRaw_eq_endpoint_corrections_of_halfPlane coordinatePolynomial
    base vertices actual.1
  have chordReading := HalfPlane.chainRaw_eq_endpoint_corrections_of_halfPlane coordinatePolynomial
    base [Polygon.Chain.terminal base vertices] chord.1
  change (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding + 0 =
    (HalfPlane.vertexHalfPlaneCorrection2 coordinatePolynomial base : Int) -
      HalfPlane.vertexHalfPlaneCorrection2 coordinatePolynomial (Polygon.Chain.terminal base vertices) at chordReading
  have chordIdentity := (show
    (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding =
      (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding + 0 by
        ring1).trans chordReading
  exact actualReading.trans chordIdentity.symm

/-- The raw index of the same quantitative right-half-plane coordinate chain lies between minus two and two.

Its actual endpoint chord has the internally derived quadrance floor
`margin ^ 2`. The original exponent-zero powered-chord bound therefore
pays both endpoint pairs, with all original endpoint half-jumps retained.
-/
theorem chainRaw_bounds_of_real_lower (base : Canonical) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ base.re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ vertex.re) :
    (-2 : Int) ≤ Basic.chainRaw coordinatePolynomial base vertices ∧
      Basic.chainRaw coordinatePolynomial base vertices ≤ 2 := by
  have actual := chain_formula_of_real_lower base vertices margin positive baseLower vertexLower
  have chord := Power.segment_doubledWinding_bounds base (Polygon.Chain.terminal base vertices)
    (margin ^ 2) (Arithmetic.pow_pos_direct positive 2)
    (fun time inside => Segment.normSq_line_lower_of_real base (Polygon.Chain.terminal base vertices)
      positive.le baseLower actual.2 inside) 0
  change (-2 : Int) ≤
      (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding ∧
    (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding ≤ 2 at chord
  exact Eq.mpr (congrArg (fun value : Int => (-2 : Int) ≤ value ∧ value ≤ 2)
    (chainRaw_eq_endpoint_chord_of_real_lower base vertices margin positive baseLower vertexLower)) chord

/-- A fixed scalar projection half-plane cancels every intermediate anchor connector on the original target word.

The anchor and actual vertices share one positive projected real margin.
Each same filled fan triangle excludes zero. The existing triangle-zero
law then telescopes the unrotated coordinate indices in their given order.
-/
private theorem chainRaw_fan_of_rotated_real_lower (scalar anchor : Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (anchorLower : margin ≤ (scalar * anchor).re) :
    ∀ (base : Canonical) (vertices : List Canonical),
      margin ≤ (scalar * base).re →
      (∀ vertex, vertex ∈ vertices → margin ≤ (scalar * vertex).re) →
      Basic.chainRaw coordinatePolynomial base vertices =
        (Path.Segment.segment coordinatePolynomial anchor (Polygon.Chain.terminal base vertices)).doubledWinding -
          (Path.Segment.segment coordinatePolynomial anchor base).doubledWinding
  | base, [], _baseLower, _vertexLower => by
      change 0 = (Path.Segment.segment coordinatePolynomial anchor base).doubledWinding -
        (Path.Segment.segment coordinatePolynomial anchor base).doubledWinding
      ring1
  | base, vertex :: remaining, baseLower, vertexLower => by
      have vertexBound := vertexLower vertex (List.Mem.head remaining)
      have outside := Triangle.not_contains_zero_of_rotated_real_lower scalar anchor base vertex margin positive
        anchorLower baseLower vertexBound
      have edge := segment_winding_of_triangle_outside anchor base vertex outside
      have tail := chainRaw_fan_of_rotated_real_lower scalar anchor margin positive anchorLower vertex remaining
        vertexBound (fun point member => vertexLower point (List.Mem.tail vertex member))
      change (Path.Segment.segment coordinatePolynomial base vertex).doubledWinding +
        Basic.chainRaw coordinatePolynomial vertex remaining =
          (Path.Segment.segment coordinatePolynomial anchor
            (Polygon.Chain.terminal vertex remaining)).doubledWinding -
              (Path.Segment.segment coordinatePolynomial anchor base).doubledWinding
      rewrite [edge, tail]
      ring1

/-- A coordinate chain in one fixed scalar projection half-plane equals its same unrotated endpoint chord.

Only the projection is rotated. The actual coordinate index, source,
terminal and ordered target occurrences are unchanged. Triangle-zero fan
cancellation therefore requires no raw-index rotation-invariance claim.
-/
theorem chainRaw_eq_endpoint_chord_of_rotated_real_lower (scalar base : Canonical) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ (scalar * base).re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ (scalar * vertex).re) :
    Basic.chainRaw coordinatePolynomial base vertices =
      (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding := by
  have fan := chainRaw_fan_of_rotated_real_lower scalar base margin positive baseLower base vertices
    baseLower vertexLower
  rewrite [coordinate_segment_self_doubledWinding] at fan
  exact fan.trans (by ring1)

/-- A fixed scalar projection margin bounds the same unrotated coordinate-chain raw index by two.

The scalar is nonzero because the actual source projection is positive.
Its exact positive quadrance derives the original endpoint chord floor
`margin ^ 2 / normSq scalar`; the exponent-zero bound pays that same chord.
-/
theorem chainRaw_bounds_of_rotated_real_lower (scalar base : Canonical) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ (scalar * base).re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ (scalar * vertex).re) :
    (-2 : Int) ≤ Basic.chainRaw coordinatePolynomial base vertices ∧
      Basic.chainRaw coordinatePolynomial base vertices ≤ 2 := by
  have nonzero : scalar ≠ 0 := by
    intro zero
    have impossible := positive.trans_le baseLower
    rewrite [zero, Basic.zero_mul, Basic.zero_re] at impossible
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) impossible
  have terminalLower : margin ≤ (scalar * Polygon.Chain.terminal base vertices).re := by
    induction vertices generalizing base with
    | nil => exact baseLower
    | cons vertex remaining inductionHypothesis =>
        exact inductionHypothesis vertex (vertexLower vertex (List.Mem.head remaining))
          (fun point member => vertexLower point (List.Mem.tail vertex member))
  have chord := Power.segment_doubledWinding_bounds base (Polygon.Chain.terminal base vertices)
    (margin ^ 2 / Norm.Basic.normSq scalar)
    (Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (Norm.Basic.normSq_pos nonzero))
    (fun time inside => Segment.normSq_line_lower_of_rotated_real scalar base (Polygon.Chain.terminal base vertices)
      nonzero positive.le baseLower terminalLower inside) 0
  change (-2 : Int) ≤
      (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding ∧
    (Path.Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding ≤ 2 at chord
  exact Eq.mpr (congrArg (fun value : Int => (-2 : Int) ≤ value ∧ value ≤ 2)
    (chainRaw_eq_endpoint_chord_of_rotated_real_lower scalar base vertices margin positive baseLower vertexLower)) chord

/-- Every original directed coordinate edge reads its two projected endpoint margins from the same target list. -/
private theorem edge_projection_lower (scalar : Canonical) (margin : Fraction.Rational) :
    ∀ (base : Canonical) (vertices : List Canonical),
      margin ≤ (scalar * base).re →
      (∀ vertex, vertex ∈ vertices → margin ≤ (scalar * vertex).re) →
      ∀ edge, edge ∈ Polygon.Chain.edges base vertices →
        margin ≤ (scalar * edge.1).re ∧ margin ≤ (scalar * edge.2).re
  | _, [], _baseLower, _vertexLower, _, impossible => nomatch impossible
  | base, vertex :: remaining, baseLower, vertexLower, edge, member => by
      cases member with
      | head => exact ⟨baseLower, vertexLower vertex (List.Mem.head remaining)⟩
      | tail _ member =>
          exact edge_projection_lower scalar margin vertex remaining
            (vertexLower vertex (List.Mem.head remaining))
            (fun point pointMember => vertexLower point (List.Mem.tail vertex pointMember)) edge member

/-- A fixed nonzero constant preserves endpoint-chord agreement on the same projection-half-plane coordinate word.

The actual polynomial is the displayed left constant times coordinate.
The original left-constant product formula is applied to both unchanged
words. Its two endpoint corrections are the same retained observations
and cancel in the comparison.
-/
theorem chainRaw_constant_eq_endpoint_chord_of_rotated_real_lower
    (constant scalar base : Canonical) (constantNonzero : constant ≠ 0) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ (scalar * base).re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ (scalar * vertex).re) :
    Basic.chainRaw (Constants.gaussianConstant constant * coordinatePolynomial) base vertices =
      (Path.Segment.segment (Constants.gaussianConstant constant * coordinatePolynomial)
        base (Polygon.Chain.terminal base vertices)).doubledWinding := by
  have scalarNonzero : scalar ≠ 0 := by
    intro zero
    have impossible := positive.trans_le baseLower
    rewrite [zero, Basic.zero_mul, Basic.zero_re] at impossible
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) impossible
  let floor := margin ^ 2 / Norm.Basic.normSq scalar
  have floorPositive : 0 < floor :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (Norm.Basic.normSq_pos scalarNonzero)
  have terminalLower : margin ≤ (scalar * Polygon.Chain.terminal base vertices).re := by
    induction vertices generalizing base with
    | nil => exact baseLower
    | cons vertex remaining inductionHypothesis =>
        exact inductionHypothesis vertex (vertexLower vertex (List.Mem.head remaining))
          (fun point member => vertexLower point (List.Mem.tail vertex member))
  have actual := Product.chainRaw_constant_mul coordinatePolynomial constant constantNonzero base vertices (by
    intro edge member
    have endpointBounds := edge_projection_lower scalar margin base vertices baseLower vertexLower edge member
    exact Power.edgePowerClearance floor floorPositive edge
      (fun time inside => Segment.normSq_line_lower_of_rotated_real scalar edge.1 edge.2 scalarNonzero
        positive.le endpointBounds.1 endpointBounds.2 inside) 0)
  have chord := Product.chainRaw_constant_mul coordinatePolynomial constant constantNonzero
    base [Polygon.Chain.terminal base vertices] (by
      intro edge member
      change List.Mem edge [(base, Polygon.Chain.terminal base vertices)] at member
      have same := mem_singleton.mp member
      cases same
      exact Power.edgePowerClearance floor floorPositive (base, Polygon.Chain.terminal base vertices)
        (fun time inside => Segment.normSq_line_lower_of_rotated_real scalar base
          (Polygon.Chain.terminal base vertices) scalarNonzero positive.le baseLower terminalLower inside) 0)
  have coordinateRead := chainRaw_eq_endpoint_chord_of_rotated_real_lower scalar base vertices
    margin positive baseLower vertexLower
  simp only [-eq_self, -iff_self, Basic.chainRaw, Polygon.Chain.terminal, Int.add_zero] at chord
  rewrite [coordinateRead] at actual
  exact actual.trans chord.symm

/-- The same left constant-coordinate polynomial has raw chain index between minus two and two.

The actual original source and terminal chord have an internally paid
positive floor. The checked constant-times-positive-power counts at index
zero and the genuine nonzero endpoint pair readbacks pay its sharp index
bound, which transports through the same-word chord agreement.
-/
theorem chainRaw_constant_bounds_of_rotated_real_lower
    (constant scalar base : Canonical) (constantNonzero : constant ≠ 0) (vertices : List Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin) (baseLower : margin ≤ (scalar * base).re)
    (vertexLower : ∀ vertex, vertex ∈ vertices → margin ≤ (scalar * vertex).re) :
    (-2 : Int) ≤ Basic.chainRaw (Constants.gaussianConstant constant * coordinatePolynomial) base vertices ∧
      Basic.chainRaw (Constants.gaussianConstant constant * coordinatePolynomial) base vertices ≤ 2 := by
  have scalarNonzero : scalar ≠ 0 := by
    intro zero
    have impossible := positive.trans_le baseLower
    rewrite [zero, Basic.zero_mul, Basic.zero_re] at impossible
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) impossible
  have terminalLower : margin ≤ (scalar * Polygon.Chain.terminal base vertices).re := by
    induction vertices generalizing base with
    | nil => exact baseLower
    | cons vertex remaining inductionHypothesis =>
        exact inductionHypothesis vertex (vertexLower vertex (List.Mem.head remaining))
          (fun point member => vertexLower point (List.Mem.tail vertex member))
  let floor := margin ^ 2 / Norm.Basic.normSq scalar
  have floorPositive : 0 < floor :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (Norm.Basic.normSq_pos scalarNonzero)
  have nonzero (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      (Constants.gaussianConstant constant * coordinatePolynomial).eval
        (line base (Polygon.Chain.terminal base vertices - base) time) ≠ 0 := by
    have originalNonzero : line base (Polygon.Chain.terminal base vertices - base) time ≠ 0 := by
      intro zero
      have bounded := floorPositive.trans_le (Segment.normSq_line_lower_of_rotated_real scalar base
        (Polygon.Chain.terminal base vertices) scalarNonzero positive.le baseLower terminalLower inside)
      rewrite [zero, Norm.Basic.normSq_zero] at bounded
      exact (by decide : ¬ (0 : Fraction.Rational) < 0) bounded
    rewrite [DensePolynomial.eval_mul, Constants.gaussianConstant_eval, coordinatePolynomial_eval]
    exact mul_ne_zero_direct constantNonzero originalNonzero
  have counts := Path.Components.constant_mul_coordinatePositivePower_counts constant 0
    base (Polygon.Chain.terminal base vertices - base)
  have firstPair := Path.Components.Nonzero.ofLine_coordinatePair_ne_zero
    (Constants.gaussianConstant constant * coordinatePolynomial)
    base (Polygon.Chain.terminal base vertices - base) 0 (nonzero 0 ⟨by decide, by decide⟩)
  have lastPair := Path.Components.Nonzero.ofLine_coordinatePair_ne_zero
    (Constants.gaussianConstant constant * coordinatePolynomial)
    base (Polygon.Chain.terminal base vertices - base) 1 (nonzero 1 ⟨by decide, by decide⟩)
  have chord := CauchyIndex.Bounds.cauchyIndex2_bounds_of_counts
    (Path.Components.pathReal (Constants.gaussianConstant constant * coordinatePolynomial)
      base (Polygon.Chain.terminal base vertices - base))
    (Path.Components.pathImag (Constants.gaussianConstant constant * coordinatePolynomial)
      base (Polygon.Chain.terminal base vertices - base))
    0 1 1 counts.1 counts.2 firstPair lastPair
  change (-2 : Int) ≤ (Path.Segment.segment (Constants.gaussianConstant constant * coordinatePolynomial)
      base (Polygon.Chain.terminal base vertices)).doubledWinding ∧
    (Path.Segment.segment (Constants.gaussianConstant constant * coordinatePolynomial)
      base (Polygon.Chain.terminal base vertices)).doubledWinding ≤ 2 at chord
  exact Eq.mpr (congrArg (fun value : Int => (-2 : Int) ≤ value ∧ value ≤ 2)
    (chainRaw_constant_eq_endpoint_chord_of_rotated_real_lower constant scalar base constantNonzero vertices
      margin positive baseLower vertexLower)) chord

/-- The clockwise unit diamond retains raw index minus four after multiplication by one plus i.

The four original directed affine chords run from minus one through i,
one and minus i, then return to minus one. This closed scalar computation
uses the actual left constant-coordinate polynomial and its original index.
-/
theorem closedRaw_clockwise_unit_diamond_mul_one_add_i :
    Basic.closedRaw (Constants.gaussianConstant (⟨1, 1⟩ : Canonical) * coordinatePolynomial)
      (-1) [⟨0, 1⟩, 1, ⟨0, -1⟩] = -4 := by
  decide

end Purelib.Polynomial.Winding.Polygon.Coordinate
