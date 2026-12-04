module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Tagged readings on the original sewn edge inventory -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (BoundaryComponents Corner Gluing LinkOrder Manifold)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational}
variable {layout : Sewing strips cuts points}

/-- Both original quotient derivatives at each original directed face occurrence. -/
public abbrev EdgeJetBank (layout : Sewing strips cuts points) :=
  DependentVector (fun code : Fin (layout.occurrences.length * 3) =>
    EdgeJet layout (Corner.ofCode layout.triangulation code))

namespace EdgeJetBank

/-- Prepare every original face occurrence's quotient jet once, in original corner-code order. -/
public def ofLayout (layout : Sewing strips cuts points) : EdgeJetBank layout :=
  DependentVector.ofFn fun code => layout.edgeJet (Corner.ofCode layout.triangulation code)

/-- Read a retained quotient jet by its original directed corner. -/
@[expose] public def atCorner (jets : EdgeJetBank layout) (corner : Corner layout.triangulation) :
    EdgeJet layout corner :=
  Corner.ofCode_code corner ▸ jets.get corner.code

end EdgeJetBank

/-- One original common-clock reading at each directed edge occurrence.

The vector is indexed by the original face-corner codes. Each entry reads
the supplied coefficient of that occurrence's retained quotient jet.
-/
public abbrev EdgeSamples (jets : EdgeJetBank layout)
    (coefficient : (corner : Corner layout.triangulation) → EdgeJet layout corner → Rational → Rational)
    (clock : QuarterPeriod.Quadrature) :=
  { values : VectorData Rational (layout.occurrences.length * 3) // ∀ corner,
    values.get corner.code = ClockCell.taggedReading clock.cells (coefficient corner (jets.atCorner corner)) }

namespace EdgeSamples

variable {jets : EdgeJetBank layout}
variable {coefficient : (corner : Corner layout.triangulation) → EdgeJet layout corner → Rational → Rational}
variable {clock : QuarterPeriod.Quadrature}

/-- Evaluate the coefficient once at every original directed occurrence on the retained clock. -/
public def observe (jets : EdgeJetBank layout)
    (coefficient : (corner : Corner layout.triangulation) → EdgeJet layout corner → Rational → Rational)
    (clock : QuarterPeriod.Quadrature) : EdgeSamples jets coefficient clock :=
  ⟨vectorOfFn fun code =>
    let corner := Corner.ofCode layout.triangulation code
    ClockCell.taggedReading clock.cells (coefficient corner (jets.atCorner corner)), fun corner => by
      rw [vectorOfFn_apply, Corner.ofCode_code]⟩

/-- Read the saved coefficient observation of a specified original corner occurrence. -/
@[expose] public def atCorner (samples : EdgeSamples jets coefficient clock)
    (corner : Corner layout.triangulation) : Rational :=
  samples.val.get corner.code

/-- The stored entry evaluates the same original jet on the common clock. -/
public theorem atCorner_eq (samples : EdgeSamples jets coefficient clock)
    (corner : Corner layout.triangulation) :
    samples.atCorner corner = ClockCell.taggedReading clock.cells (coefficient corner (jets.atCorner corner)) :=
  samples.property corner

/-- The original face-ordered signed sum of the cached directed readings. -/
@[expose] public def whole (samples : EdgeSamples jets coefficient clock) : Rational :=
  ((Corner.faceBlocks layout.triangulation).map samples.atCorner).sum

/-- The original exterior-bank signed sum, selecting the same cached values. -/
@[expose] public def exterior (samples : EdgeSamples jets coefficient clock) : Rational :=
  (layout.incidence.property.boundaryCorners.map samples.atCorner).sum

/-- The original exterior slots select the same stored directed readings. -/
public def boundaryValues (samples : EdgeSamples jets coefficient clock) :
    VectorData Rational layout.triangulation.boundary.length :=
  vectorOfFn fun index => samples.atCorner (layout.incidence.property.boundaryCorner index)

/-- The vector stores the reading of the exact exterior occurrence at each original slot. -/
public theorem boundaryValues_get (samples : EdgeSamples jets coefficient clock)
    (index : Fin layout.triangulation.boundary.length) :
    samples.boundaryValues.get index = samples.atCorner (layout.incidence.property.boundaryCorner index) :=
  vectorOfFn_apply _ index

/-- The original exterior vector and the exterior occurrence word sum the same readings. -/
public theorem boundaryValues_sum (samples : EdgeSamples jets coefficient clock) :
    (List.ofFn samples.boundaryValues.get).sum = samples.exterior := by
  unfold exterior
  rw [layout.incidence.property.boundaryCorners_original, OfFn.Basic.map_ofFn]
  apply congrArg List.sum
  exact OfFn.Basic.ofFn_congr samples.boundaryValues_get

/-- The retained component cycles sum the exterior values of the same occurrence bank.

The boundary decomposes the original slots of this layout. Each sum
follows its retained component order, with no recomputation of values.
-/
public theorem boundaryValues_component_sum (samples : EdgeSamples jets coefficient clock)
    {gluing : Gluing layout.triangulation} {orders : VectorData (LinkOrder layout.triangulation) vertexCount}
    {surface : Manifold gluing orders} (boundary : BoundaryComponents surface) :
    (boundary.decomposition.components.map fun component =>
      (component.nodes.map samples.boundaryValues.get).sum).sum = samples.exterior := by
  let read := samples.boundaryValues.get
  have order := sum_permutation read boundary.inventory_permutation
  rw [flatMap_sum Component.nodes read, OfFn.Basic.map_ofFn] at order
  exact order.trans samples.boundaryValues_sum

/-- The original whole word is exactly the exterior word plus both orientations of each actual seam. -/
public theorem whole_eq_exterior_add_pairs (samples : EdgeSamples jets coefficient clock) :
    samples.whole = samples.exterior + (layout.incidence.property.internalCornerPairs.map
      (fun pair => samples.atCorner pair.1 + samples.atCorner pair.2)).sum := by
  let incidence := layout.incidence.property
  let pairs := incidence.internalCornerPairs
  let read := samples.atCorner
  have order := sum_permutation read incidence.corner_occurrence_permutation
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, flatMap_sum] at order
  refine order.trans (congrArg (samples.exterior + ·) ?_)
  apply sum_congr
  intro pair _
  change read pair.1 + (read pair.2 + 0) = read pair.1 + read pair.2
  ring1

/-- The original endpoint difference of a once-oriented internal occurrence. -/
@[expose] public def seamEndpointDifference (jets : EdgeJetBank layout)
    (coefficient : (corner : Corner layout.triangulation) → EdgeJet layout corner → Rational → Rational)
    (first : Corner layout.triangulation) : Rational :=
  let read := coefficient first (jets.atCorner first)
  read 0 - read 1

/-- Two original reversed readings add to the exact common-clock endpoint correction.

The reflected coefficient relates the two supplied occurrences at their
actual reversed tags. The original forward reading supplies both endpoints.
-/
public theorem add_eq_of_reverse (samples : EdgeSamples jets coefficient clock)
    (first last : Corner layout.triangulation)
    (reversed : ∀ time : Rational, QuarterPeriod.span.Contains time →
      coefficient last (jets.atCorner last) time = -coefficient first (jets.atCorner first) (1 - time)) :
    samples.atCorner first + samples.atCorner last =
      (1 / 2 : Rational) ^ clock.depth * seamEndpointDifference jets coefficient first := by
  rw [samples.atCorner_eq, samples.atCorner_eq, clock.cells_eq]
  have paid := ClockCell.taggedReading_add_reverse_eq QuarterPeriod.span clock.depth
    (coefficient first (jets.atCorner first)) (coefficient last (jets.atCorner last))
    (fun time inside => by
      change _ = -coefficient first (jets.atCorner first) (0 + 1 - time)
      rw [Fraction.Field.zero_add]
      exact reversed time inside)
  rw [show QuarterPeriod.span.width = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- The signed endpoint correction across all actual internal pairs. -/
@[expose] public def seamEndpointTotal (jets : EdgeJetBank layout)
    (coefficient : (corner : Corner layout.triangulation) → EdgeJet layout corner → Rational → Rational) : Rational :=
  (layout.incidence.property.internalCornerPairs.map fun pair => seamEndpointDifference jets coefficient pair.1).sum

/-- The same stored directed readings differ from the exterior by the exact signed clock correction.

The coefficient's reflection law is used at the actual, checked mate of
each selected pair. Equal clock widths telescope the original forward
coefficient's endpoint difference.
-/
public theorem whole_sub_exterior_eq (samples : EdgeSamples jets coefficient clock)
    (reversed : ∀ first last, layout.incidence.property.mate first = some last →
      ∀ time : Rational, QuarterPeriod.span.Contains time →
        coefficient last (jets.atCorner last) time = -coefficient first (jets.atCorner first) (1 - time)) :
    samples.whole - samples.exterior = (1 / 2 : Rational) ^ clock.depth *
      seamEndpointTotal jets coefficient := by
  let incidence := layout.incidence.property
  let pairs := incidence.internalCornerPairs
  let scale := (1 / 2 : Rational) ^ clock.depth
  let endpoint (pair : Corner layout.triangulation × Corner layout.triangulation) :=
    seamEndpointDifference jets coefficient pair.1
  have paired :
      (pairs.map (fun pair => samples.atCorner pair.1 + samples.atCorner pair.2)).sum =
        scale * seamEndpointTotal jets coefficient := by
    calc
      _ = (pairs.map fun pair => endpoint pair * scale).sum := by
        apply sum_congr
        intro pair member
        let selected := incidence.internalCornerPairIndex pair member
        have mate : incidence.mate pair.1 = some pair.2 := by
          rw [← selected.property]
          exact incidence.mate_internal_corner selected.val false
        exact (samples.add_eq_of_reverse pair.1 pair.2 (reversed pair.1 pair.2 mate)).trans
          (Fraction.Field.mul_comm _ _)
      _ = _ := by
        change (pairs.map fun pair => endpoint pair * scale).sum = scale * (pairs.map endpoint).sum
        exact (sum_mul_right endpoint scale pairs).trans (Fraction.Field.mul_comm _ _)
  have cancel (total correction : Rational) : total + correction - total = correction := by ring1
  rw [samples.whole_eq_exterior_add_pairs, paired, cancel]

end EdgeSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
