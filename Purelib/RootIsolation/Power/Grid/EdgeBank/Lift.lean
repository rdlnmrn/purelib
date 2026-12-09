module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Frame.SegmentLift.Homotopy
public import Purelib.Polynomial.Winding.Polygon.Comparison.Reverse
public import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.RootIsolation.Power.Grid.Edge
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
import Purelib.RootIsolation.Power.Frame.SegmentLift
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport.Lift
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Geometry.Rational.Polygon.Chain.Reverse
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring

/-! Signed grid connections sample their same original forward transport.
The chosen forward label, raw lift, oriented root and base words and final
label are materialized once. Reverse traversal consumes the stored inverse
matching and reverses those same finite readings without preparing roots.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Connection

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon
open Frame.Preparation.Segment
open Purelib.Riemann.Branches

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
  {frames : FrameBank grid degree} {start finish : Gaussian.Basic.Canonical}

/-- Select the original forward source label using the same retained edge's cached inverse in reverse orientation. -/
@[expose] def forwardSheet (connection : Connection frames start finish) (sheet : Fin degree.value) :
    Fin degree.value :=
  match connection with
  | .forward _ _ => sheet
  | .backward entry _ => entry.matching.backward sheet

/-- The original forward sampled transport of the same stored edge entry and selected forward label. -/
abbrev RawLift (connection : Connection frames start finish) (sheet : Fin degree.value) :=
  Budget.Transport.Lift connection.entry.transport.transport sheet

set_option genInjectivity false in
/-- Cached oriented final label, root start and targets, and synchronized original base start and targets. -/
structure Readings (degree : Nat.Positive.RootDegree) : Type where
  /-- The materialized final label in the original signed target frame. -/
  target : Fin degree.value
  /-- The cached starting point of the actual oriented rational root polygon. -/
  base : Gaussian.Basic.Canonical
  /-- The cached oriented target word without repeating the original reversal. -/
  vertices : List Gaussian.Basic.Canonical
  /-- The retained starting coordinate of the synchronized original base polygon. -/
  basePoint : Gaussian.Basic.Canonical
  /-- The cached oriented original base targets in their same synchronized order. -/
  baseVertices : List Gaussian.Basic.Canonical

/-- Orient the same original sampled transport's root and base words once, retaining its original selected label.

Forward traversal retains both original words. Reverse traversal reads its
root start from the same terminal fibre, reverses both words and returns
the original forward source label as its signed target.
-/
@[expose] def orient : (connection : Connection frames start finish) → (sheet : Fin degree.value) →
    RawLift connection sheet → Readings degree
  | .forward entry _, _, raw =>
      ⟨raw.target, raw.samples.base, raw.samples.vertices, entry.edge.segment.pointAt Budget.startParameter.parameter,
        raw.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter⟩
  | .backward entry _, sheet, raw =>
      let base := entry.edge.segment.pointAt Budget.startParameter.parameter
      let vertices := raw.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter
      ⟨sheet, Preparation.Budget.FibreAt.center raw.terminal raw.samples.finish,
        Polygon.Chain.reverseVertices raw.samples.base raw.samples.vertices,
        Polygon.Chain.terminal base vertices, Polygon.Chain.reverseVertices base vertices⟩

/-- The retained raw lift and checked cached readings of one signed connection on its original incoming sheet.

The forward label retains the actual inverse-map selection when traversed
backward. All later reads consume that label, the same original raw lift
and the materialized oriented words, without reversing or sampling again.
-/
@[expose] def Lift (connection : Connection frames start finish) (sheet : Fin degree.value) : Type 1 :=
  (forward : {value : Fin degree.value // value = connection.forwardSheet sheet}) ×
    (raw : RawLift connection forward.val) ×
      {readings : Readings degree // readings = connection.orient forward.val raw}

namespace Lift

/-- Materialize the signed original edge once using its retained transport and cached endpoint matching. -/
def ofConnection (connection : Connection frames start finish) (sheet : Fin degree.value) : Lift connection sheet :=
  let forward := connection.forwardSheet sheet
  let raw := connection.entry.transport.lift forward
  let readings := connection.orient forward raw
  ⟨⟨forward, rfl⟩, raw, readings, rfl⟩

variable {connection : Connection frames start finish} {sheet : Fin degree.value}

/-- Read the cached original forward source label without computing the inverse map again. -/
@[expose] def forwardLabel (lifted : Lift connection sheet) : Fin degree.value := lifted.1.val

/-- Read the original retained forward lift without traversing or preparing its trace again. -/
@[expose] def raw (lifted : Lift connection sheet) : RawLift connection lifted.forwardLabel := lifted.2.1

/-- Read the materialized final label in the original signed target frame. -/
@[expose] def target (lifted : Lift connection sheet) : Fin degree.value := lifted.2.2.val.target

/-- Read the cached starting point of the actual oriented rational root polygon. -/
@[expose] def base (lifted : Lift connection sheet) : Gaussian.Basic.Canonical := lifted.2.2.val.base

/-- Read the cached oriented target word without repeating the original reversal. -/
@[expose] def vertices (lifted : Lift connection sheet) : List Gaussian.Basic.Canonical := lifted.2.2.val.vertices

/-- Read the retained starting coordinate of the synchronized original base polygon. -/
@[expose] def basePoint (lifted : Lift connection sheet) : Gaussian.Basic.Canonical := lifted.2.2.val.basePoint

/-- Read the cached oriented original base targets in their same synchronized order. -/
@[expose] def baseVertices (lifted : Lift connection sheet) : List Gaussian.Basic.Canonical :=
  lifted.2.2.val.baseVertices

/-- The retained forward label is the original signed connection's exact selection. -/
theorem forwardLabel_eq (lifted : Lift connection sheet) :
    lifted.forwardLabel = connection.forwardSheet sheet := lifted.1.property

/-- The cached original-target label equals the same signed connection's stored endpoint action. -/
theorem target_eq (lifted : Lift connection sheet) : lifted.target = connection.matching.forward sheet := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same =>
      change forward = sheet at sameForward
      cases sameForward
      exact raw.target_eq.trans (congrArg (fun matching => matching.forward sheet) entry.matching_eq.symm)
  | backward entry same => exact sameForward

/-- The cached synchronized base polygon starts at the original signed connection's requested coordinate. -/
theorem basePoint_eq (lifted : Lift connection sheet) : lifted.basePoint = start := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same => exact entry.edge.segment.pointAt_zero.trans (congrArg Prod.fst same)
  | backward entry same =>
      exact raw.samples.parameter_endpoint.trans
        ((congrArg (fun endpoint : ClearSheetContinuation.Subdivision.Endpoint =>
          entry.edge.segment.pointAt endpoint.parameter)
          entry.transport.transport.endpoint).trans
            (entry.edge.segment.pointAt_one.trans (congrArg Prod.snd same)))

/-- The cached synchronized base polygon finishes at the same original signed connection's requested coordinate. -/
theorem base_endpoint (lifted : Lift connection sheet) :
    Polygon.Chain.terminal lifted.basePoint lifted.baseVertices = finish := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same =>
      exact raw.samples.parameter_endpoint.trans
        ((congrArg (fun endpoint : ClearSheetContinuation.Subdivision.Endpoint =>
          entry.edge.segment.pointAt endpoint.parameter)
          entry.transport.transport.endpoint).trans
            (entry.edge.segment.pointAt_one.trans (congrArg Prod.snd same)))
  | backward entry same =>
      exact (Polygon.Chain.terminal_reverseVertices _ _).trans
        (entry.edge.segment.pointAt_zero.trans (congrArg Prod.fst same))

/-- Both cached oriented words keep the same number of original sample positions. -/
theorem synchronized (lifted : Lift connection sheet) : lifted.vertices.length = lifted.baseVertices.length := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same =>
      change raw.samples.vertices.length =
        (raw.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter).length
      rewrite [List.Map.length_map]
      exact raw.samples.synchronized
  | backward entry same =>
      change (Polygon.Chain.reverseVertices raw.samples.base raw.samples.vertices).length =
        (Polygon.Chain.reverseVertices (entry.edge.segment.pointAt Budget.startParameter.parameter)
          (raw.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter)).length
      rewrite [Polygon.Chain.length_reverseVertices, Polygon.Chain.length_reverseVertices, List.Map.length_map]
      exact raw.samples.synchronized

/-- The actual oriented root polygon is homotopic to the original polynomial on its synchronized oriented base polygon.

Forward traversal consumes the original trace homotopy. Reverse traversal
reverses those same finite formulas and words; its root start reads the
cached terminal fibre at the original trace label.
-/
theorem homotopy (lifted : Lift connection sheet) :
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same => exact raw.samples.homotopy
  | backward entry same =>
      have reversed := raw.samples.homotopy.reverse
      rewrite [raw.endpoint] at reversed
      exact reversed

/-- Every actual edge of either oriented cached root word retains the original budget's positive coordinate bound.

Each reverse occurrence identifies its original forward edge. Reversing
the unit parameter transfers that same retained whole-chord bound without
changing the root budget or preparing another fibre.
-/
theorem edge_normSq_lower (lifted : Lift connection sheet)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    connection.entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same => exact raw.samples.edge_normSq_lower edge member inside
  | backward entry same =>
      change edge ∈ Polygon.Chain.edges (Preparation.Budget.FibreAt.center raw.terminal raw.samples.finish)
        (Polygon.Chain.reverseVertices raw.samples.base raw.samples.vertices) at member
      have originalMember := (congrArg (fun base => edge ∈ Polygon.Chain.edges base
        (Polygon.Chain.reverseVertices raw.samples.base raw.samples.vertices)) raw.endpoint).mpr member
      rewrite [Polygon.Chain.edges_reverseVertices] at originalMember
      rcases List.Map.mem_map.mp originalMember with ⟨original, originalMember, sameEdge⟩
      have retained := (List.Reverse.mem_reverse _).mp originalMember
      cases sameEdge
      have reverseInside : 0 ≤ 1 - time ∧ 1 - time ≤ 1 := by
        have upper := Fraction.Order.Arithmetic.sub_le_sub_left_direct inside.1 (1 : Fraction.Rational)
        rewrite [show (1 : Fraction.Rational) - 0 = 1 by ring1] at upper
        exact ⟨Fraction.Order.Arithmetic.sub_nonneg_direct inside.2, upper⟩
      exact (raw.samples.edge_normSq_lower original retained reverseInside).trans_eq
        (congrArg Gaussian.Norm.Basic.normSq (Affine.Segment.line_reverse original.2 original.1 time))

/-- The actual cached signed root word constructs its finite phase telescope from its original whole-edge clearance.

The original numerical budget supplies one positive floor outside the edge
family. Both orientations consume their cached root words and that same
floor throughout the finite phase construction.
-/
def phase (connection : Connection frames start finish) (lifted : Lift connection sheet)
     :
    Phase.ChainPhaseFormula Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices :=
  let floor := connection.entry.transport.budget.rootQuadranceFloor
  Phase.ChainPhaseFormula.ofEdges Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices
    (fun edge member =>
      { bound := floor
        positive := connection.entry.transport.budget.rootQuadranceFloor_positive
        lower := by
          intro time inside
          have lower := lifted.edge_normSq_lower edge member inside
          simpa only [-eq_self, -iff_self, Path.Components.eval_pathReal, Path.Components.eval_pathImag,
            Monomial.Coordinate.coordinatePolynomial_eval, Gaussian.Norm.Basic.normSq] using lower })

end Lift

end Purelib.RootIsolation.Power.Grid.EdgeBank.Connection
