module
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Gaussian.Path.Components.Nonzero
import Purelib.Polynomial.Dense.Gaussian.Path.Pair
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

open Purelib.Data

open Purelib.Geometry.Rational

open Purelib.Polynomial

section
@[expose] public section

/-!
# Constructive winding on finite closed polygonal walks

The box winding developed earlier is sufficient for root counting, but a
finite monodromy calculation also has to follow one displayed rational sample
through a finite chain of owner boxes.  The resulting trace is a polygonal
walk rather than the boundary of one rectangle.

This file folds the existing affine-edge Cauchy index over an explicit list
of rational Gaussian vertices.  Product and Rouché endpoint corrections are
kept locally and telescope only because the list is explicitly closed.  No
completed curve, limiting path, or topological winding construction occurs.
-/

namespace Purelib.Polynomial.Winding.Polygon.Comparison

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

universe u v

/-- Complete finite data comparing one source segment with one target
segment.  `LineData` contains the signed-remainder-chain product and
right-half-plane formulas; the endpoint facts justify conjugating the source
index. -/
structure SegmentHomotopyFormula
    (p q : CoefficientPolynomial)
    (sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical) : Prop where
  /-- The source polynomial is nonzero at the source segment's initial vertex. -/ sourceStartNonzero : p.eval
    sourceStart ≠ 0
  /-- The source polynomial is nonzero at the source segment's final vertex. -/ sourceFinishNonzero : p.eval
    sourceFinish ≠ 0
  /-- The synchronized coordinate pairs carry both the conjugate-product and half-plane formulas. -/ data :
    Dense.Rational.CauchyIndex.Comparison.Basic.LineData
    (Components.pathReal p sourceStart (sourceFinish - sourceStart))
    (Components.pathImag p sourceStart (sourceFinish - sourceStart))
    (Components.pathReal q targetStart (targetFinish - targetStart))
    (Components.pathImag q targetStart (targetFinish - targetStart)) 0 1

/-- One synchronized Rouché segment changes raw winding only by the
difference of its two displayed endpoint corrections. -/
theorem segmentRaw_eq_of_homotopy
    {p q : CoefficientPolynomial}
    {sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical}
    (formula : SegmentHomotopyFormula p q
      sourceStart sourceFinish targetStart targetFinish) :
    (Segment.segment q targetStart targetFinish).doubledWinding =
      (Segment.segment p sourceStart sourceFinish).doubledWinding +
        Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
          (p.eval sourceStart) (q.eval targetStart) -
        Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
          (p.eval sourceFinish) (q.eval targetFinish) := open Purelib in by
  have sourceStartPair :=
    Components.Nonzero.ofLine_coordinatePair_ne_zero p
      sourceStart (sourceFinish - sourceStart) 0 (by
        simpa only [Affine.Segment.line_segment_zero] using formula.sourceStartNonzero)
  have sourceFinishPair :=
    Components.Nonzero.ofLine_coordinatePair_ne_zero p
      sourceStart (sourceFinish - sourceStart) 1 (by
        simpa only [Affine.Segment.line_segment_one] using formula.sourceFinishNonzero)
  have indexFormula := formula.data.index_eq sourceStartPair sourceFinishPair
  simpa only [Segment.segment, Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding,
    Dense.Rational.Pair.Path.Basic.PolynomialEdge.ofLine, Components.pathParts_eq,
    Components.eval_pathReal, Components.eval_pathImag,
    Affine.Segment.line_segment_zero, Affine.Segment.line_segment_one] using indexFormula

/-- Synchronized segment formulas for two open chains with the same finite
number of edges. -/
inductive ChainHomotopyFormula (p q :
  CoefficientPolynomial) :
    Gaussian.Basic.Canonical → List Gaussian.Basic.Canonical → Gaussian.Basic.Canonical → List Gaussian.Basic.Canonical
      → Prop
  /-- Two empty chains carry the trivial synchronized comparison. -/ | nil (sourceStart targetStart :
    Gaussian.Basic.Canonical) :
      ChainHomotopyFormula p q sourceStart [] targetStart []
  /-- Prepend one certified synchronized segment to the comparison of the remaining chains. -/ | cons
      {sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical}
      {sourceRemaining targetRemaining : List Gaussian.Basic.Canonical}
      (edge : SegmentHomotopyFormula p q
        sourceStart sourceFinish targetStart targetFinish)
      (tail : ChainHomotopyFormula p q
        sourceFinish sourceRemaining targetFinish targetRemaining) :
      ChainHomotopyFormula p q
        sourceStart (sourceFinish :: sourceRemaining)
        targetStart (targetFinish :: targetRemaining)

/-- Build the synchronized finite comparison along an original exact endpoint path.

Both readings consume the same ordered labels and retained vertices.
Each original edge supplies its own complete segment comparison, and
structural recursion preserves the shared source and target observations.
-/
theorem ChainHomotopyFormula.ofPath (p q : CoefficientPolynomial)
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (source target : Vertex → Gaussian.Basic.Canonical)
    (formulas : ∀ edge ∈ edges, SegmentHomotopyFormula p q
      (source (edgeStart edge)) (source (edgeFinish edge)) (target (edgeStart edge)) (target (edgeFinish edge))) :
    ChainHomotopyFormula p q (source first) (edges.map fun edge => source (edgeFinish edge))
      (target first) (edges.map fun edge => target (edgeFinish edge)) := by
  revert formulas
  induction path with
  | nil =>
      intro _
      exact .nil _ _
  | @cons edge remaining last tail previous =>
      intro formulas
      exact .cons (formulas edge List.mem_cons_self)
        (previous (fun next member => formulas next (List.mem_cons_of_mem edge member)))

/-- Concatenate synchronized finite homotopies at their explicitly displayed
terminal vertices. -/
theorem ChainHomotopyFormula.append
    {p q : CoefficientPolynomial} :
    ∀ {sourceStart targetStart : Gaussian.Basic.Canonical}
      {sourceVertices targetVertices sourceRemaining targetRemaining :
        List Gaussian.Basic.Canonical},
      ChainHomotopyFormula p q sourceStart sourceVertices
          targetStart targetVertices →
        ChainHomotopyFormula p q
          (Polygon.Chain.terminal sourceStart sourceVertices) sourceRemaining
          (Polygon.Chain.terminal targetStart targetVertices) targetRemaining →
        ChainHomotopyFormula p q sourceStart
          (sourceVertices ++ sourceRemaining) targetStart
          (targetVertices ++ targetRemaining)
  | _, _, [], [], _, _, .nil _ _, tail => tail
  | _, _, _ :: _, _ :: _, _, _, .cons edge remaining, tail =>
      .cons edge (remaining.append tail)

/-- Open synchronized chains retain the two uncancelled endpoint
corrections. -/
theorem chainRaw_eq_of_homotopy
    (p q : CoefficientPolynomial) :
    ∀ (sourceStart : Gaussian.Basic.Canonical) (sourceVertices : List Gaussian.Basic.Canonical)
      (targetStart : Gaussian.Basic.Canonical) (targetVertices : List Gaussian.Basic.Canonical),
      ChainHomotopyFormula p q sourceStart sourceVertices
        targetStart targetVertices →
      Basic.chainRaw q targetStart targetVertices =
        Basic.chainRaw p sourceStart sourceVertices +
          Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
            (p.eval sourceStart) (q.eval targetStart) -
          Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
            (p.eval (Polygon.Chain.terminal sourceStart sourceVertices))
            (q.eval (Polygon.Chain.terminal targetStart targetVertices))
  | sourceStart, [], targetStart, [], .nil _ _ => by
      simp only [Basic.chainRaw, Polygon.Chain.terminal]
      ring1
  | sourceStart, sourceFinish :: sourceRemaining,
      targetStart, targetFinish :: targetRemaining, .cons edge tail => by
      have edgeFormula := segmentRaw_eq_of_homotopy edge
      have tailFormula := chainRaw_eq_of_homotopy p q
        sourceFinish sourceRemaining targetFinish targetRemaining tail
      simp only [Basic.chainRaw, Polygon.Chain.terminal]
      rw [edgeFormula, tailFormula]
      ring1

/-- Synchronized formulas for two explicitly closed finite polygons. -/
abbrev ClosedHomotopyFormula
    (p q : CoefficientPolynomial)
    (sourceBase : Gaussian.Basic.Canonical) (sourceVertices : List Gaussian.Basic.Canonical)
    (targetBase : Gaussian.Basic.Canonical) (targetVertices : List Gaussian.Basic.Canonical) :=
  ChainHomotopyFormula p q
    sourceBase (sourceVertices ++ [sourceBase])
    targetBase (targetVertices ++ [targetBase])

/-- All endpoint corrections telescope when both synchronized chains close. -/
theorem closedRaw_eq_of_homotopy
    (p q : CoefficientPolynomial)
    (sourceBase : Gaussian.Basic.Canonical) (sourceVertices : List Gaussian.Basic.Canonical)
    (targetBase : Gaussian.Basic.Canonical) (targetVertices : List Gaussian.Basic.Canonical)
    (formula : ClosedHomotopyFormula p q
      sourceBase sourceVertices targetBase targetVertices) :
    Basic.closedRaw q targetBase targetVertices =
      Basic.closedRaw p sourceBase sourceVertices := by
  unfold Basic.closedRaw
  rw [chainRaw_eq_of_homotopy p q
    sourceBase (sourceVertices ++ [sourceBase])
    targetBase (targetVertices ++ [targetBase]) formula,
    Polygon.Chain.terminal_append_singleton, Polygon.Chain.terminal_append_singleton]
  ring1
end Purelib.Polynomial.Winding.Polygon.Comparison

end

public section

namespace Purelib.Polynomial.Winding.Polygon.Comparison

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Synchronized comparisons along the same closed finite path preserve its complete ordered index sum.

Each original edge retains both polynomial readings and its segment
comparison. The same endpoint path closes both readbacks, so the two
endpoint corrections cancel without changing any occurrence or edge order.
-/
theorem pathSum_eq_of_homotopy (p q : CoefficientPolynomial)
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {anchor : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges anchor anchor)
    (source target : Vertex → Gaussian.Basic.Canonical)
    (formulas : ∀ edge ∈ edges, SegmentHomotopyFormula p q
      (source (edgeStart edge)) (source (edgeFinish edge)) (target (edgeStart edge)) (target (edgeFinish edge))) :
    (edges.map fun edge => (Dense.Gaussian.Path.Segment.segment q
        (target (edgeStart edge)) (target (edgeFinish edge))).doubledWinding).sum =
      (edges.map fun edge => (Dense.Gaussian.Path.Segment.segment p
        (source (edgeStart edge)) (source (edgeFinish edge))).doubledWinding).sum := by
  have endpoints (read : Vertex → Gaussian.Basic.Canonical) :
      Polygon.Chain.terminal (read anchor) (edges.map fun edge => read (edgeFinish edge)) = read anchor := by
    have terminal := Polygon.Chain.terminal_of_path (path.mapVertices read)
    rewrite [List.Map.map_map] at terminal
    exact terminal
  have comparison := chainRaw_eq_of_homotopy p q (source anchor) _ (target anchor) _
    (ChainHomotopyFormula.ofPath p q path source target formulas)
  rewrite [endpoints source, endpoints target] at comparison
  exact (Basic.chainRaw_eq_pathSum q path target).symm.trans
    ((comparison.trans (by ring1)).trans (Basic.chainRaw_eq_pathSum p path source))

end Purelib.Polynomial.Winding.Polygon.Comparison
