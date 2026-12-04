module

public import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
public import Purelib.Geometry.Polygons.SignedArea.IntervalFlux
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Oriented box-side chains

These identities read the original ordered indexed edge occurrences. A chain
requires consecutive edges to share their actual vertex index; its endpoints
are explicit, and no coverage follows from the side equations alone.
-/

@[expose] public section

namespace Purelib.Geometry.Polygons.SignedArea.BoxChains

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary (edgeSum edgeSum_append)

/-- A side-constrained ordered path of actual indexed directed edge occurrences.

The empty path retains its vertex; each successor starts at the preceding index
and supplies the side predicate at both ends. No distinctness or monotonicity
is imposed on the occurrences. -/
inductive Chain {n : Nat} (coordinates : Fin n → Canonical) (side : Canonical → Prop) :
    Fin n → List (OrientedEdge n) → Fin n → Prop where
  /-- A zero-edge chain at an on-side vertex. -/
  | nil (vertex) (onSide : side (coordinates vertex)) : Chain coordinates side vertex [] vertex
  /-- Prepend one actual directed edge to a chain starting at its finish. -/
  | cons (edge) {rest last} (startSide : side (coordinates edge.start))
      (finishSide : side (coordinates edge.finish))
      (tail : Chain coordinates side edge.finish rest last) :
      Chain coordinates side edge.start (edge :: rest) last

/-- A vertical chain telescopes to the displacement of its actual endpoints. -/
theorem vertical {n : Nat} (coordinates : Fin n → Canonical) (x : Rational)
    {first last : Fin n} {edges : List (OrientedEdge n)}
    (chain : Chain coordinates (fun p => p.re = x) first edges last) :
    edgeSum coordinates edges = x * ((coordinates last).im - (coordinates first).im) / 2 := by
  induction chain with
  | nil vertex onSide =>
      change (0 : Rational) = x * ((coordinates vertex).im - (coordinates vertex).im) / 2
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | cons edge startSide finishSide tail ih =>
      change ((coordinates edge.start).re * (coordinates edge.finish).im -
        (coordinates edge.finish).re * (coordinates edge.start).im) / 2 + edgeSum coordinates _ = _
      rw [ih, startSide, finishSide]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- A horizontal chain telescopes to the displacement of its actual endpoints. -/
theorem horizontal {n : Nat} (coordinates : Fin n → Canonical) (y : Rational)
    {first last : Fin n} {edges : List (OrientedEdge n)}
    (chain : Chain coordinates (fun p => p.im = y) first edges last) :
    edgeSum coordinates edges = y * ((coordinates first).re - (coordinates last).re) / 2 := by
  induction chain with
  | nil vertex onSide =>
      change (0 : Rational) = y * ((coordinates vertex).re - (coordinates vertex).re) / 2
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | cons edge startSide finishSide tail ih =>
      change ((coordinates edge.start).re * (coordinates edge.finish).im -
        (coordinates edge.finish).re * (coordinates edge.start).im) / 2 + edgeSum coordinates _ = _
      rw [ih, startSide, finishSide]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The area fold of arbitrary horizontal occurrences is their signed x-displacement.

Both endpoints of each original occurrence must lie on the fixed horizontal
line. The list need not form a chain, and repeated, reversed and zero-length
occurrences retain their original positions. -/
theorem horizontal_displacement {n : Nat} (coordinates : Fin n → Canonical) (y : Rational)
    (edges : List (OrientedEdge n))
    (onSide : ∀ edge ∈ edges, (coordinates edge.start).im = y ∧
      (coordinates edge.finish).im = y) :
    edgeSum coordinates edges = -y * IntervalFlux.displacement
      (edges.map (fun edge => ((coordinates edge.start).re, (coordinates edge.finish).re))) / 2 := by
  induction edges with
  | nil =>
      change (0 : Rational) = -y * 0 / 2
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | cons edge rest ih =>
      have head := onSide edge (List.Mem.head rest)
      have tail : ∀ e ∈ rest, (coordinates e.start).im = y ∧ (coordinates e.finish).im = y :=
        fun e member => onSide e (List.Mem.tail edge member)
      change ((coordinates edge.start).re * (coordinates edge.finish).im -
        (coordinates edge.finish).re * (coordinates edge.start).im) / 2 + edgeSum coordinates rest =
        -y * (((coordinates edge.finish).re - (coordinates edge.start).re) +
          IntervalFlux.displacement (rest.map (fun e => ((coordinates e.start).re, (coordinates e.finish).re)))) / 2
      rw [ih tail, head.1, head.2]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The area fold of arbitrary vertical occurrences is their signed y-displacement.

Both endpoints of each original occurrence must lie on the fixed vertical line;
no adjacency, uniqueness, or direction condition is imposed on the list. -/
theorem vertical_displacement {n : Nat} (coordinates : Fin n → Canonical) (x : Rational)
    (edges : List (OrientedEdge n))
    (onSide : ∀ edge ∈ edges, (coordinates edge.start).re = x ∧
      (coordinates edge.finish).re = x) :
    edgeSum coordinates edges = x * IntervalFlux.displacement
      (edges.map (fun edge => ((coordinates edge.start).im, (coordinates edge.finish).im))) / 2 := by
  induction edges with
  | nil =>
      change (0 : Rational) = x * 0 / 2
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | cons edge rest ih =>
      have head := onSide edge (List.Mem.head rest)
      have tail : ∀ e ∈ rest, (coordinates e.start).re = x ∧ (coordinates e.finish).re = x :=
        fun e member => onSide e (List.Mem.tail edge member)
      change ((coordinates edge.start).re * (coordinates edge.finish).im -
        (coordinates edge.finish).re * (coordinates edge.start).im) / 2 + edgeSum coordinates rest =
        x * (((coordinates edge.finish).im - (coordinates edge.start).im) +
          IntervalFlux.displacement (rest.map (fun e => ((coordinates e.start).im, (coordinates e.finish).im)))) / 2
      rw [ih tail, head.1, head.2]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Four joined side chains from the lower left corner counterclockwise enclose the box's signed area.

The corner readings and each chain's side constraint are explicit inputs. The
result uses the concatenated original edge lists, including repeated edges. -/
theorem counterclockwise {n : Nat} (coordinates : Fin n → Canonical) (box : Box)
    (a b c d : Fin n) (bottom right top left : List (OrientedEdge n))
    (ha : coordinates a = ⟨box.xLower, box.yLower⟩)
    (hb : coordinates b = ⟨box.xUpper, box.yLower⟩)
    (hc : coordinates c = ⟨box.xUpper, box.yUpper⟩)
    (hd : coordinates d = ⟨box.xLower, box.yUpper⟩)
    (hbottom : Chain coordinates (fun p => p.im = box.yLower) a bottom b)
    (hright : Chain coordinates (fun p => p.re = box.xUpper) b right c)
    (htop : Chain coordinates (fun p => p.im = box.yUpper) c top d)
    (hleft : Chain coordinates (fun p => p.re = box.xLower) d left a) :
    edgeSum coordinates (bottom ++ right ++ top ++ left) =
      (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
  rw [edgeSum_append, edgeSum_append, edgeSum_append,
    horizontal coordinates _ hbottom, vertical coordinates _ hright,
    horizontal coordinates _ htop, vertical coordinates _ hleft, ha, hb, hc, hd]
  calc
    _ = ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) / 2 +
        ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) / 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := Fraction.Field.two_halves _

/-- Four joined side chains traversed clockwise have the negative signed box area. -/
theorem clockwise {n : Nat} (coordinates : Fin n → Canonical) (box : Box)
    (a b c d : Fin n) (left top right bottom : List (OrientedEdge n))
    (ha : coordinates a = ⟨box.xLower, box.yLower⟩)
    (hb : coordinates b = ⟨box.xLower, box.yUpper⟩)
    (hc : coordinates c = ⟨box.xUpper, box.yUpper⟩)
    (hd : coordinates d = ⟨box.xUpper, box.yLower⟩)
    (hleft : Chain coordinates (fun p => p.re = box.xLower) a left b)
    (htop : Chain coordinates (fun p => p.im = box.yUpper) b top c)
    (hright : Chain coordinates (fun p => p.re = box.xUpper) c right d)
    (hbottom : Chain coordinates (fun p => p.im = box.yLower) d bottom a) :
    edgeSum coordinates (left ++ top ++ right ++ bottom) =
      -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) := by
  rw [edgeSum_append, edgeSum_append, edgeSum_append,
    vertical coordinates _ hleft, horizontal coordinates _ htop,
    vertical coordinates _ hright, horizontal coordinates _ hbottom, ha, hb, hc, hd]
  calc
    _ = (-((box.xUpper - box.xLower) * (box.yUpper - box.yLower))) / 2 +
        (-((box.xUpper - box.xLower) * (box.yUpper - box.yLower))) / 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := Fraction.Field.two_halves _

end Purelib.Geometry.Polygons.SignedArea.BoxChains

end
