module

public import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Geometry.Gaussian.UnitCircle.Basic
public import Purelib.Geometry.Rational.Polygon.Chain
public import Purelib.RootIsolation.Power.Unit.Chain.Basic
import Purelib.RootIsolation.Power.Unit.Move.Budget

open Purelib.Geometry.Gaussian

open Purelib.Data

open Purelib

open Purelib.Geometry.Rational

open Purelib.RootIsolation

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic

open Purelib.Data.Gaussian
namespace UnitChain

/-- Parameter vertices reached after each finite move, including the final
vertex but excluding the initial one. -/
@[expose] def vertices {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value} :
    {start finish : UnitCircle.Basic.UnitVertex} →
      Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start finish → List Gaussian.Basic.Canonical
  | _, _, .nil _ => []
  | _, _, .cons (middle := middle) _ remaining =>
      middle.value :: remaining.vertices

/-- The original unit vertex at the source of every retained move, in order.

The terminal duplicate is excluded. Stationary joins remain actual cons
occurrences, so their two differently packaged equal-value endpoints are
not merged or removed from the source word.
-/
@[expose] def sourceVertices {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value} :
    {start finish : UnitCircle.Basic.UnitVertex} →
      Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start finish →
      List UnitCircle.Basic.UnitVertex
  | _, _, .nil _ => []
  | source, _, .cons _ remaining => source :: remaining.sourceVertices

/-- Appending two original chains appends their ordered source occurrences. -/
theorem sourceVertices_append
    {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value}
    {start middle finish : UnitCircle.Basic.UnitVertex}
    (first : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start middle)
    (second : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo middle finish) :
    (first.append second).sourceVertices = first.sourceVertices ++ second.sourceVertices := by
  induction first with
  | nil => rfl
  | cons small remaining inductionHypothesis =>
    exact congrArg (List.cons _) (inductionHypothesis second)

/-- Ordered source values followed by the finish equal the original start followed by every reached value. -/
theorem sourceVertices_values
    {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitCircle.Basic.UnitVertex}
      (chain : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start finish),
      (chain.sourceVertices.map (fun vertex => vertex.value)) ++ [finish.value] = start.value :: chain.vertices
  | _, _, .nil _ => rfl
  | source, _, .cons _ remaining =>
    congrArg (List.cons source.value) (sourceVertices_values remaining)

/-- Every nonempty original source word starts with that chain's exact unit vertex. -/
theorem sourceVertices_first
    {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value}
    {start finish : UnitCircle.Basic.UnitVertex}
    (chain : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start finish)
    (positive : 0 < chain.sourceVertices.length) :
    chain.sourceVertices.get ⟨0, positive⟩ = start := by
  cases chain with
  | nil => exact (Nat.not_lt_zero _ positive).elim
  | cons => rfl

/-- Retain the original unit-chain prefix ending at a bounded source occurrence.

Every small-move witness is the original cons witness before the selected
source. The selected source vertex is the dependent finish; neither its
frame nor any root or path preparation is constructed here.
-/
@[expose] def sourcePrefix {degree : Data.Nat.Positive.RootDegree}
    {degreeAtLeastTwo : 2 ≤ degree.value} :
    {start finish : UnitCircle.Basic.UnitVertex} →
      (chain : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start finish) →
      (position : Fin chain.sourceVertices.length) →
        Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start (chain.sourceVertices.get position)
  | _, _, .nil _, position => Fin.elim0 position
  | source, _, .cons _ _, ⟨0, _⟩ => .nil source
  | _, _, .cons small remaining, ⟨position + 1, bound⟩ =>
      .cons small (sourcePrefix remaining ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

end UnitChain
end Purelib.RootIsolation.Power.Unit.Chain.Basic

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic

open Purelib.Data.Gaussian
namespace UnitChain

/-- Concatenating unit-move chains concatenates their retained parameter-vertex lists. -/
theorem vertices_append
    {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value}
    {start middle finish : UnitCircle.Basic.UnitVertex}
    (first : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start middle)
    (second : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo middle finish) :
    (first.append second).vertices = first.vertices ++ second.vertices := by
  induction first with
  | nil => rfl
  | cons small remaining inductionHypothesis =>
      simp only [-eq_self, -iff_self, Power.Unit.Chain.Basic.UnitChain.append,
        Power.Unit.Chain.Basic.UnitChain.vertices, List.cons_append, inductionHypothesis]
      rfl
end UnitChain
end Purelib.RootIsolation.Power.Unit.Chain.Basic

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic

open Purelib.Data.Gaussian
namespace UnitChain

/-- Following the retained parameter vertices reaches the chain's exact dependent finish vertex. -/
theorem vertices_terminal
    {degree : Data.Nat.Positive.RootDegree} {degreeAtLeastTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitCircle.Basic.UnitVertex}
      (chain : Power.Unit.Chain.Basic.UnitChain degree degreeAtLeastTwo start finish),
      Polygon.Chain.terminal start.value chain.vertices = finish.value
  | _, _, .nil _ => rfl
  | _, _, .cons _ remaining => Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.vertices_terminal remaining
/-- Transporting only the retained finish index preserves the complete original target-vertex word. -/
theorem vertices_castFinish {degree : Nat.Positive.RootDegree} {two : 2 ≤ degree.value}
    {start left right : UnitCircle.Basic.UnitVertex}
    (same : left = right) (chain : UnitChain degree two start left) :
    (castFinish same chain).vertices = chain.vertices := by
  cases same
  rfl

/-- Concatenating original unit chains concatenates their directed parameter-edge occurrences. -/
theorem edges_append {degree : Nat.Positive.RootDegree} {two : 2 ≤ degree.value}
    {start middle finish : UnitCircle.Basic.UnitVertex}
    (first : UnitChain degree two start middle) (last : UnitChain degree two middle finish) :
    Polygon.Chain.edges start.value (first.append last).vertices =
      Polygon.Chain.edges start.value first.vertices ++ Polygon.Chain.edges middle.value last.vertices :=
  (congrArg (Polygon.Chain.edges start.value) (vertices_append first last)).trans
    ((Polygon.Chain.edges_append start.value first.vertices last.vertices).trans
      (congrArg (fun point => Polygon.Chain.edges start.value first.vertices ++
        Polygon.Chain.edges point last.vertices) (vertices_terminal first)))

/-- The original equal-value join retains its genuine stationary edge occurrence. -/
theorem edges_equalValue {degree : Nat.Positive.RootDegree} {two : 2 ≤ degree.value}
    {left right : UnitCircle.Basic.UnitVertex} (same : left.value = right.value) :
    Polygon.Chain.edges left.value (equalValue (degree := degree) (degreeAtLeastTwo := two) same).vertices =
      [(left.value, right.value)] := by rfl

open Purelib.Data.Gaussian.Basic (Canonical)

/-- Reversing one original equal-value join retains its single stationary input occurrence. -/
theorem edges_equalValue_reverse {degree : Nat.Positive.RootDegree} {two : 2 ≤ degree.value}
    {left right : UnitCircle.Basic.UnitVertex} (same : left.value = right.value) :
    (Polygon.Chain.edges left.value
      (equalValue (degree := degree) (degreeAtLeastTwo := two) same).vertices).reverse.map Prod.swap =
        [(right.value, right.value)] :=
  (congrArg (fun edges : List (Canonical × Canonical) => edges.reverse.map Prod.swap)
    (edges_equalValue (degree := degree) (two := two) same)).trans
      (congrArg (fun value : Canonical => [(right.value, value)]) same)

end UnitChain
end Purelib.RootIsolation.Power.Unit.Chain.Basic

end

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

/-- Mapping original source values reads the first endpoint of every same retained directed parameter edge. -/
theorem sourceVertices_edges
    {degree : Data.Nat.Positive.RootDegree} {two : 2 ≤ degree.value} :
    ∀ {start finish : UnitCircle.Basic.UnitVertex}
      (chain : UnitChain degree two start finish),
      chain.sourceVertices.map (fun vertex => vertex.value) =
        (Polygon.Chain.edges start.value chain.vertices).map Prod.fst
  | _, _, .nil _ => rfl
  | source, _, .cons _ remaining =>
      congrArg (List.cons source.value) (sourceVertices_edges remaining)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

end
