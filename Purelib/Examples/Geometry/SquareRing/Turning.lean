module

public import Purelib.Examples.Geometry.SquareRing.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
public import Purelib.Geometry.Plane.Metric.Turning.Axis
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring
-- The finite label checks reduce the original ring and its accepted boundary constructors.
import Purelib.Examples.Geometry.SquareRing
-- The constant-field readback uses the original Euclidean example definition.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation

/-! # Exterior winding of the original directed square ring -/

namespace Purelib.Examples.Geometry.SquareRing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Field Gram Connection)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.List

/-- One actual retained edge occurrence in the original exterior boundary word. -/
private abbrev Slot := Fin layout.triangulation.boundary.length

/-- Adopt the plane coordinates of an original quotient-curve sample. -/
private def point (value : Canonical) : Point Rational := ⟨value.re, value.im⟩

/-- Adopt an original plane point as an affine quotient-curve endpoint. -/
private def gaussianPoint (value : Point Rational) : Canonical := ⟨value.x, value.y⟩

/-- The original oriented boundary edge at its stored slot. -/
private def originalEdge (slot : Slot) : Stokes.OrientedEdge 16 :=
  layout.triangulation.boundary[slot.val]'slot.isLt

/-- The actual directed displacement between the original exterior labels. -/
private def ray (slot : Slot) : Point Rational :=
  let first := points (originalEdge slot).start
  let last := points (originalEdge slot).finish
  ⟨last.x - first.x, last.y - first.y⟩

/-- The retained exterior jets over the square ring's exact original accepted preparation. -/
private abbrev RingJets :=
  @Sewing.BoundaryJets 8 16 strips (fun _ => []) points layout identifications preparation
    (by with_reducible exact accepted)

/-- The actual retained directed successor at one exterior slot. -/
private def next (slot : Slot) : Slot := boundary.traversal.forward slot

set_option genInjectivity false in
/-- The equal-speed axis choices of a genuine corner in the original exterior order. -/
private structure AxisChoices where
  /-- The original incoming ray is vertical. -/
  verticalFirst : Bool
  /-- The original nonzero axis coordinates have the same sign. -/
  sameSign : Bool
  /-- The nonzero original signed incoming coordinate. -/
  speed : Rational

/-- Inspect the actual consecutive exterior lattice displacements. -/
private def axes (slot : Slot) : Option AxisChoices :=
  let first := ray slot
  let last := ray (next slot)
  if first.x = 0 then
    if last.x = 0 then none else some ⟨true, decide (last.x = first.y), first.y⟩
  else
    if last.y = 0 then none else some ⟨false, decide (last.y = first.x), first.x⟩

/-- The axes test is genuine for the actual original rays at a given exterior slot. -/
private def AxisSound (slot : Slot) : Prop :=
  match axes slot with
  | none => positionDeterminant (ray slot) (ray (next slot)) = 0
  | some choice => choice.speed ≠ 0 ∧ ray slot = Gram.axisRay choice.verticalFirst choice.speed ∧
      ray (next slot) = Gram.axisFollowingRay choice.verticalFirst choice.sameSign choice.speed

/-- The original finite coordinate predicate is decidable on both cases of the original axes test. -/
private instance (slot : Slot) : Decidable (AxisSound slot) := by
  unfold AxisSound
  cases axes slot <;> infer_instance

/-- The original coordinate test identifies every true corner and every straight subdivision. -/
private theorem axes_sound : ∀ slot : Slot, AxisSound slot := by
  decide +kernel

/-- The signed quarter fractions of the actual axes, and zero for a straight link. -/
private def expected (slot : Slot) : Rational :=
  match axes slot with
  | none => 0
  | some choice => Gram.axisTurnSign choice.verticalFirst choice.sameSign / 4

/-- Count the actual quarter corners while retaining all original subdivisions in the word. -/
private def cornerWeight (slot : Slot) : Rational :=
  match axes slot with
  | none => 0
  | some _ => 1

/-- The actual positive exterior and negative hole each have four axis turns in their retained order. -/
private theorem component_counts : ∀ i : Fin boundary.decomposition.components.length,
    (((boundary.component i).nodes).map cornerWeight).sum = 4 ∧
      (((boundary.component i).nodes).map expected).sum = (if i.val = 0 then 1 else -1) := by
  decide +kernel

/-- The accepted checked preparation retains precisely the original ring boundary. -/
private theorem prepared_boundary :
    @Sewing.Preparation.boundary 8 16 strips (fun _ => []) points layout identifications preparation
      (by with_reducible exact accepted) = boundary := by
  unfold Sewing.Preparation.boundary boundary
  rfl

/-- The saved boundary uses precisely the same actual checked ring order. -/
private theorem saved_boundary (saved : RingJets) :
    saved.boundary = boundary := saved.boundary_eq.trans prepared_boundary

/-- The original affine edge identity also identifies the retained formal tangent on its actual domain. -/
private theorem edge_tangent {corner : Corner layout.triangulation} (jet : Sewing.EdgeJet layout corner)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    jet.first.tangent time = gaussianPoint (points corner.next.vertex) - gaussianPoint (points corner.vertex) := by
  let first := gaussianPoint (points corner.vertex)
  let last := gaussianPoint (points corner.next.vertex)
  let source := Line.segment first last
  let differential := RationalCurve.Differential.ofCurve source
  have targetDefined (t : Rational) (lo : 0 ≤ t) (hi : t ≤ 1) : jet.curve.denominatorAt t ≠ 0 := by
    rw [jet.curve_eq]
    exact (layout.edgeLine corner).defined t (layout.edgeMap_defined corner t lo hi)
  have samples (t : Rational) (lo : 0 ≤ t) (hi : t ≤ 1) :
      source.denominatorAt t ≠ 0 ∧ jet.curve.denominatorAt t ≠ 0 ∧ jet.curve.point t = source.point t := by
    refine ⟨Line.segment_defined first last t, targetDefined t lo hi, ?_⟩
    have exactPosition := (Sewing.EdgeJet.point layout corner jet t lo hi).trans
      (congrArg gaussianPoint (edgePoint_affine corner t lo hi))
    rw [Line.segment_point]
    exact exactPosition.trans (Purelib.Data.Gaussian.Basic.ext (by
      dsimp only [first, last, gaussianPoint, affineCombination]
      ring1) (by
      dsimp only [first, last, gaussianPoint, affineCombination]
      ring1))
  exact (RationalCurve.Differential.tangent_eq_of_interval differential jet.first 0 1
    (by decide +kernel) samples time
    (Line.segment_defined first last time) (targetDefined time lower upper)).trans
      (Line.segment_tangent first last differential time)

/-- The retained boundary jet tangent is the actual oriented original exterior displacement. -/
private theorem saved_tangent (saved : RingJets) (slot : Slot)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    point ((saved.edges.get slot).first.tangent time) = ray slot := by
  let corner := layout.incidence.property.boundaryCorner slot
  have incidence := layout.incidence.property.boundaryCorner_edge slot
  have sourceLabel := congrArg (fun edge : Stokes.OrientedEdge 16 => edge.start) incidence
  have targetLabel := congrArg (fun edge : Stokes.OrientedEdge 16 => edge.finish) incidence
  change corner.vertex = (originalEdge slot).start at sourceLabel
  change corner.next.vertex = (originalEdge slot).finish at targetLabel
  rw [edge_tangent (saved.edges.get slot) time lower upper, sourceLabel, targetLabel]
  dsimp only [ray, point, gaussianPoint]
  apply Point.ext
  · exact Purelib.Data.Gaussian.Basic.Canonical.sub_re _ _
  · exact Purelib.Data.Gaussian.Basic.Canonical.sub_im _ _

/-- The retained jet's terminal vertex is the same original exterior finish label. -/
private theorem saved_vertex (saved : RingJets) (slot : Slot) :
    point ((saved.edges.get slot).curve.point 1) = points (originalEdge slot).finish := by
  let corner := layout.incidence.property.boundaryCorner slot
  have incidence := layout.incidence.property.boundaryCorner_edge slot
  have targetLabel := congrArg (fun edge : Stokes.OrientedEdge 16 => edge.finish) incidence
  change corner.next.vertex = (originalEdge slot).finish at targetLabel
  rw [Sewing.EdgeJet.point layout corner (saved.edges.get slot) 1 (by decide +kernel) (by decide +kernel),
    layout.edgePoint_finish, targetLabel]
  rfl

/-- The fixed determinant enclosure for either original directed exterior cycle. -/
@[expose] public def cornerDeterminants : Interval.Bounds := ⟨1, 7 / 4, by decide +kernel⟩

/-- The original lattice vertices supply the exact determinant interval enclosure. -/
private theorem varying_at_vertices : ∀ label : Fin 16,
    cornerDeterminants.Contains (1 + (1 / 4) * (points label).x) := by
  decide +kernel

/-- The two output cycles are those of the original accepted square-ring boundary. -/
private theorem cycle_counts (saved : RingJets) :
    ∀ i : Fin saved.boundary.decomposition.components.length,
      (((saved.boundary.component i).nodes).map cornerWeight).sum = 4 ∧
        (((saved.boundary.component i).nodes).map expected).sum = (if i.val = 0 then 1 else -1) :=
  Eq.ndrec (motive := fun actual => ∀ i : Fin actual.decomposition.components.length,
    (((actual.component i).nodes).map cornerWeight).sum = 4 ∧
      (((actual.component i).nodes).map expected).sum = (if i.val = 0 then 1 else -1))
    component_counts (saved_boundary saved).symm

section

variable {ring : @Sewing.Region 8 16 strips (fun _ => []) points layout identifications preparation Contains}

section
variable {metric : Field} {grid clock : Quadrature} {spatial : Nat}
  (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
    ring metric grid clock spatial)

/-- The original slot observation in the same full-turn units as its retained component. -/
private def normalizedCorner (slot : Slot) : Rational :=
  samples.exterior.corners.get slot / samples.divisorCache.value

/-- The exact observer corner adopts the original Gram form, turn rays, clock and reference divisor. -/
private theorem normalizedCorner_eq (slot : Slot) :
    normalizedCorner samples slot =
      (metric.formAt (points (originalEdge slot).finish)).affineCornerReading grid clock (ray slot) (ray (next slot)) :=
    by
  let saved := samples.jetsCache.value
  have successor : saved.boundary.traversal.forward slot = next slot :=
    congrArg (fun value => value.traversal.forward slot) (saved_boundary saved)
  unfold normalizedCorner
  rw [samples.exterior.corners_eq, samples.divisorCache.eq]
  unfold Gram.affineCornerReading
  apply congrArg (fun total : Rational => total / grid.fullTurnDenominator)
  apply ClockCell.taggedReading_congr
  intro cell _member
  unfold Sewing.BoundaryJets.cornerCoefficient Gram.affineTurningForm
  let incoming := point ((saved.edges.get slot).first.tangent 1)
  let outgoing := point ((saved.edges.get (saved.boundary.traversal.forward slot)).first.tangent 0)
  let vertex := point ((saved.edges.get slot).curve.point 1)
  let time := cell.start
  change grid.density (metric.formAt vertex).determinant * (metric.formAt vertex).turningForm
    (affineCombination (1 - time) incoming time outgoing) ⟨outgoing.x - incoming.x, outgoing.y - incoming.y⟩ = _
  have first := saved_tangent saved slot 1 (by decide +kernel) (by decide +kernel)
  have last := saved_tangent saved (saved.boundary.traversal.forward slot) 0 (by decide +kernel) (by decide +kernel)
  have terminal := saved_vertex saved slot
  rw [show vertex = _ from terminal, show incoming = _ from first, show outgoing = _ from last, successor]

/-- The retained component sums its individual normalized original corner slots. -/
private theorem cornerComponent_readback (i : Fin samples.jetsCache.value.boundary.decomposition.components.length) :
    samples.cornerComponent i =
      (((samples.jetsCache.value.boundary.component i).nodes).map (normalizedCorner samples)).sum := by
  rw [samples.cornerComponent_eq]
  let nodes := (samples.jetsCache.value.boundary.component i).nodes
  let raw (slot : Slot) := samples.exterior.corners.get slot
  have distributed := Rat.Linear.sum_mul_right raw samples.divisorCache.value⁻¹ nodes
  change (nodes.map raw).sum / samples.divisorCache.value = _
  rw [Fraction.Field.div_eq_mul_inv_direct, ← distributed]
  exact Rat.Linear.sum_congr _ _ nodes (fun _ _ => rfl)

end

/-- A retained square-ring observation has the same two original exterior cycles. -/
public theorem observed_corner_cycle_count {metric : Field} {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring metric grid clock spatial) :
    samples.jetsCache.value.boundary.decomposition.components.length = 2 := by
  have count := congrArg (fun labels : List (List (Fin 16)) => labels.length) boundaryLabels_eq
  unfold boundaryLabels at count
  rw [Map.length_map] at count
  exact (congrArg (fun value => value.decomposition.components.length)
    (saved_boundary samples.jetsCache.value)).trans count

/-- On the shared Euclidean grid, the original outer and inner cycles read exactly one and minus one.

Their actual endpoints determine the signed axis turns. The original
collinear subdivisions remain in the lists and contribute zero.
-/
public theorem euclidean_corner_winding {grid : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.euclidean grid grid spatial)
    (component : Fin samples.jetsCache.value.boundary.decomposition.components.length) :
    samples.cornerComponent component = (if component.val = 0 then 1 else -1) := by
  let nodes := (samples.jetsCache.value.boundary.component component).nodes
  rw [cornerComponent_readback samples]
  have each (slot : Slot) (_member : slot ∈ nodes) : normalizedCorner samples slot = expected slot := by
    rw [normalizedCorner_eq samples]
    have form : Metric.euclidean.formAt (points (originalEdge slot).finish) = Gram.ofCoefficients 1 0 1 :=
      Field.constant_formAt Gram.euclidean (points (originalEdge slot).finish)
    rw [form]
    have actual := axes_sound slot
    unfold AxisSound expected at *
    cases choiceOriginal : axes slot with
    | none =>
      rw [choiceOriginal] at actual
      exact (Gram.ofCoefficients 1 0 1).affineCornerReading_collinear grid grid _ _ actual
    | some choice =>
      rw [choiceOriginal] at actual
      rw [actual.2.1, actual.2.2]
      exact Gram.affineCornerReading_axis_unit grid choice.speed actual.1 choice.verticalFirst choice.sameSign
  exact (Rat.Linear.sum_congr _ _ nodes each).trans (cycle_counts samples.jetsCache.value component).2

/-- One original varying-metric corner pays its signed angle, with zero error at straight subdivisions. -/
private theorem varying_corner_paid {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.varying grid clock spatial)
    (slot : Slot) :
    Fraction.abs (normalizedCorner samples slot - expected slot) ≤
      cornerWeight slot * (Gram.axisCornerClockBudget grid clock cornerDeterminants / 4) := by
  let label := (originalEdge slot).finish
  let vertex := points label
  let parameter := 1 + (1 / 4 : Rational) * vertex.x
  let form := Gram.ofCoefficients 1 0 parameter
  let budget := Gram.axisCornerClockBudget grid clock cornerDeterminants
  have originalForm : Metric.varying.formAt vertex = form := Metric.varying_formAt vertex
  rw [normalizedCorner_eq samples, originalForm]
  have actual := axes_sound slot
  unfold AxisSound at actual
  unfold expected cornerWeight
  cases choiceOriginal : axes slot with
  | none =>
    rw [choiceOriginal] at actual
    rw [form.affineCornerReading_collinear grid clock (ray slot) (ray (next slot)) actual]
    change Fraction.abs ((0 : Rational) - 0) ≤ 0 * (budget / 4)
    rw [Fraction.Field.zero_mul_direct]
    decide +kernel
  | some choice =>
    rw [choiceOriginal] at actual
    rw [actual.2.1, actual.2.2]
    have inside : cornerDeterminants.Contains parameter := varying_at_vertices label
    have paid := Gram.affineCornerReading_axis_clock_error_le grid clock cornerDeterminants
      (by decide +kernel) (by decide +kernel) (parameter := parameter) inside choice.speed actual.1
      choice.verticalFirst choice.sameSign
    exact paid.trans_eq (Fraction.Field.one_mul (budget / 4)).symm

/-- The independently tagged original positive outer and negative inner corner sums have the fixed finite budget.

Both actual cycles retain four noncollinear turns. The original varying
diagonal field, which can have nonsquare determinant, is sampled at the
same physical endpoint of each true turn.
-/
public theorem varying_corner_winding {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.varying grid clock spatial)
    (component : Fin samples.jetsCache.value.boundary.decomposition.components.length) :
    Fraction.abs (samples.cornerComponent component - (if component.val = 0 then 1 else -1)) ≤
      Gram.axisCornerClockBudget grid clock cornerDeterminants := by
  let nodes := (samples.jetsCache.value.boundary.component component).nodes
  let budget := Gram.axisCornerClockBudget grid clock cornerDeterminants
  let localError (slot : Slot) := cornerWeight slot * (budget / 4)
  have each (slot : Slot) (_member : slot ∈ nodes) :
      Fraction.abs (normalizedCorner samples slot - expected slot) ≤ localError slot :=
    varying_corner_paid samples slot
  have counted := cycle_counts samples.jetsCache.value component
  rw [cornerComponent_readback samples, ← counted.2]
  have fold := Rat.sum_sub_le (normalizedCorner samples) expected localError nodes each
  have mass : (nodes.map localError).sum = budget := by
    change (nodes.map (fun slot => cornerWeight slot * (budget / 4))).sum = budget
    rw [Rat.Linear.sum_mul_right, counted.1]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = budget * ((4 : Rational) * 4⁻¹) := by ring1
      _ = budget := by rw [show (4 : Rational) * 4⁻¹ = 1 by decide +kernel, Fraction.Field.mul_one_direct]
  exact fold.trans_eq mass

/-- Reordering a finite original occurrence word preserves its rational fold. -/
private theorem sum_perm {Item : Type} (value : Item → Rational) {first last : List Item}
    (original : List.Perm first last) : (first.map value).sum = (last.map value).sum := by
  induction original with
  | nil => rfl
  | cons head _ retained =>
      exact congrArg (fun total : Rational => value head + total) retained
  | swap first second tail =>
      change value second + (value first + (tail.map value).sum) =
        value first + (value second + (tail.map value).sum)
      ring1
  | trans _ _ first last => exact first.trans last

/-- The original normalized total folds the exact complete stored component partition. -/
private theorem corner_total_eq {metric : Field} {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring metric grid clock spatial) :
    samples.corners = (List.ofFn samples.cornerComponent).sum := by
  let saved := samples.jetsCache.value.boundary
  let components := saved.decomposition.components
  let occurrences := List.ofFn (fun slot : Slot => slot)
  let normalized := normalizedCorner samples
  let raw (slot : Slot) := samples.exterior.corners.get slot
  have exactTotal : samples.corners = (occurrences.map normalized).sum := by
    rw [samples.corners_eq]
    have original : List.ofFn samples.exterior.corners.get = occurrences.map raw :=
      (OfFn.Basic.map_ofFn (function := fun slot : Slot => slot) (transform := raw)).symm
    rw [original, Fraction.Field.div_eq_mul_inv_direct]
    have folded := Rat.Linear.sum_mul_right raw samples.divisorCache.value⁻¹ occurrences
    exact folded.symm.trans (Rat.Linear.sum_congr _ _ occurrences (fun _ _ => rfl))
  have original := sum_perm normalized saved.inventory_permutation
  have componentsOriginal : components = List.ofFn saved.component :=
    OfFn.Basic.ofFn_getElem components |>.symm
  have folded := Rat.Linear.flatMap_sum (fun component => component.nodes) normalized components
  have resolved : ((components.map fun component => ((component.nodes).map normalized).sum).sum) =
      (List.ofFn samples.cornerComponent).sum := by
    rw [componentsOriginal, OfFn.Basic.map_ofFn]
    exact congrArg List.sum (OfFn.Basic.ofFn_congr fun i => (cornerComponent_readback samples i).symm)
  exact exactTotal.trans (original.symm.trans (folded.trans resolved))

/-- The original two retained component terms account for the normalized corner total. -/
private theorem corner_total_two {metric : Field} {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring metric grid clock spatial) :
    let arity := observed_corner_cycle_count samples
    let outer : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
      ⟨0, arity.symm ▸ (by decide +kernel)⟩
    let hole : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
      ⟨1, arity.symm ▸ (by decide +kernel)⟩
    samples.corners = samples.cornerComponent outer + samples.cornerComponent hole := by
  let arity := observed_corner_cycle_count samples
  let original (index : Fin 2) : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
    ⟨index.val, arity.symm ▸ index.isLt⟩
  have matching : List.ofFn samples.cornerComponent =
      List.ofFn (fun index => samples.cornerComponent (original index)) :=
    OfFn.Basic.ofFn_congr_size arity _ _ (fun _ _ same => congrArg samples.cornerComponent (Fin.ext same))
  rw [corner_total_eq samples, matching]
  change samples.cornerComponent (original 0) + (samples.cornerComponent (original 1) + 0) = _
  rw [add_zero]
  rfl

/-- The opposite Euclidean component turns cancel in the actual complete original exterior reading. -/
public theorem euclidean_corner_total {grid : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.euclidean grid grid spatial) :
    samples.corners = 0 := by
  let arity := observed_corner_cycle_count samples
  let outer : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
    ⟨0, arity.symm ▸ (by decide +kernel)⟩
  let hole : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
    ⟨1, arity.symm ▸ (by decide +kernel)⟩
  have fold : samples.corners = samples.cornerComponent outer + samples.cornerComponent hole := corner_total_two samples
  have positive : samples.cornerComponent outer = 1 := by
    have winding := euclidean_corner_winding samples outer
    rw [ite_eq_left (rfl : outer.val = 0)] at winding
    exact winding
  have negative : samples.cornerComponent hole = -1 := by
    have winding := euclidean_corner_winding samples hole
    rw [ite_eq_right (Nat.succ_ne_zero 0 : ¬hole.val = 0)] at winding
    exact winding
  rw [fold, positive, negative]
  decide +kernel

/-- The complete original varying corner reading has the sum of both opposite-cycle errors. -/
public theorem varying_corner_total_le {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.varying grid clock spatial) :
    Fraction.abs samples.corners ≤ 2 * Gram.axisCornerClockBudget grid clock cornerDeterminants := by
  let arity := observed_corner_cycle_count samples
  let outer : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
    ⟨0, arity.symm ▸ (by decide +kernel)⟩
  let hole : Fin samples.jetsCache.value.boundary.decomposition.components.length :=
    ⟨1, arity.symm ▸ (by decide +kernel)⟩
  have fold : samples.corners = samples.cornerComponent outer + samples.cornerComponent hole := corner_total_two samples
  have positive := varying_corner_winding samples outer
  have negative := varying_corner_winding samples hole
  rw [ite_eq_left (rfl : outer.val = 0)] at positive
  rw [ite_eq_right (Nat.succ_ne_zero 0 : ¬hole.val = 0)] at negative
  rw [fold, show samples.cornerComponent outer + samples.cornerComponent hole =
    (samples.cornerComponent outer - 1) + (samples.cornerComponent hole - (-1)) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct positive negative).trans_eq (by ring1))

/-- The retained original exterior tangent curves have zero formal acceleration on the unit clock. -/
private theorem edge_acceleration {corner : Corner layout.triangulation} (jet : Sewing.EdgeJet layout corner)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    jet.second.tangent time = 0 := by
  let velocity := gaussianPoint (points corner.next.vertex) - gaussianPoint (points corner.vertex)
  let source := Line.segment velocity velocity
  let derivative := RationalCurve.Differential.ofCurve source
  have targetDefined (t : Rational) (lo : 0 ≤ t) (hi : t ≤ 1) :
      jet.first.tangentCurve.denominatorAt t ≠ 0 := by
    apply jet.first.tangentCurve_defined t
    rw [jet.curve_eq]
    exact (layout.edgeLine corner).defined t (layout.edgeMap_defined corner t lo hi)
  have samples (t : Rational) (lo : 0 ≤ t) (hi : t ≤ 1) :
      source.denominatorAt t ≠ 0 ∧ jet.first.tangentCurve.denominatorAt t ≠ 0 ∧
        jet.first.tangentCurve.point t = source.point t := by
    refine ⟨Line.segment_defined velocity velocity t, targetDefined t lo hi, ?_⟩
    rw [jet.first.tangentCurve_point t]
    have original : jet.first.tangent t = velocity := edge_tangent jet t lo hi
    have constant : source.point t = velocity := by
      rw [Line.segment_point]
      apply Purelib.Data.Gaussian.Basic.ext <;> ring1
    exact original.trans constant.symm
  have reading := RationalCurve.Differential.tangent_eq_of_interval derivative jet.second 0 1
    (by decide +kernel) samples time (Line.segment_defined velocity velocity time) (targetDefined time lower upper)
  exact reading.trans ((Line.segment_tangent velocity velocity derivative time).trans
    (Purelib.Data.Gaussian.Basic.ext (by rw [Canonical.sub_re]; change velocity.re - velocity.re = 0; ring1)
      (by rw [Canonical.sub_im]; change velocity.im - velocity.im = 0; ring1)))

/-- Every true exterior displacement is a nonzero original coordinate ray. -/
private theorem ray_is_axis : ∀ slot : Slot,
    ray slot ≠ ⟨0, 0⟩ ∧ ((ray slot).x = 0 ∨ (ray slot).y = 0) := by
  decide +kernel

/-- The original diagonal metric and its genuine coordinate partials have zero mixed entry. -/
private theorem mixed_partial_zero {metric : Field} (mixed : metric.xy = .constant 0)
    (position : Point Rational) (index : Fin 2) :
    (metric.derivative position index).b = 0 := by
  change (metric.xy.derivative index).eval (Point.environment position) = 0
  rw [mixed, RationalFunction.derivative_eval_constant]

/-- The varying-parameter angle is stationary along each straight coordinate ray in a diagonal metric. -/
private theorem diagonal_axis_turning_eq {metric : Field} {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) (mixed : metric.xy = .constant 0)
    (position velocity : Point Rational) (admitted : metric.Admitted position)
    (nonzero : velocity ≠ ⟨0, 0⟩) (axis : velocity.x = 0 ∨ velocity.y = 0) :
    Geodesic.covariantTurningExpression connection position velocity velocity ⟨0, 0⟩ =
      (connection.along position velocity).c / (metric.formAt position).matrix.a := by
  let data := Field.Differential.ofPoint partials position admitted
  let actual := Connection.ofDifferential data
  have covariant := Geodesic.covariantTurningExpression_eq connection rfl actual velocity velocity ⟨0, 0⟩
  have along := connection.along_eval position admitted data rfl actual velocity
  have variance := Geodesic.covariantTurning_eq_variableParameter actual velocity velocity ⟨0, 0⟩ nonzero
  let row := data.form.matrix
  let first := data.firstVariation velocity
  let parameter := data.form.determinant
  let p : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
  let v : Pair Rational parameter := ⟨first.a * velocity.x + first.b * velocity.y + (row.a * 0 + row.b * 0), 0⟩
  let derivative := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  have rowMixed : row.b = 0 := by
    change metric.xy.eval (Point.environment position) = 0
    rw [mixed, RationalFunction.eval_constant]
  have firstMixed : first.b = 0 := by
    change velocity.x * (data.first.get 0).b + velocity.y * (data.first.get 1).b = 0
    rw [data.first_original 0, data.first_original 1,
      mixed_partial_zero mixed position 0, mixed_partial_zero mixed position 1]
    ring1
  have zeroAngular : Turn.Differential.VariableParameter.eta p v derivative = 0 := by
    have numerator : p.re * v.im - p.im * v.re + p.re * p.im * (derivative / (2 * parameter)) = 0 := by
      dsimp only [p, v]
      rw [rowMixed, firstMixed]
      rcases axis with horizontalCoordinate | verticalCoordinate
      · rw [horizontalCoordinate]
        ring1
      · rw [verticalCoordinate]
        ring1
    change (p.re * v.im - p.im * v.re + p.re * p.im * (derivative / (2 * parameter))) / p.norm = 0
    rw [numerator, Fraction.Field.zero_div_direct]
  change Geodesic.covariantTurningExpression connection position velocity velocity ⟨0, 0⟩ =
    (connection.along position velocity).c / row.a
  rw [covariant, along]
  change Geodesic.covariantTurning actual velocity velocity ⟨0, 0⟩ =
    Turn.Differential.VariableParameter.eta p v derivative + (actual.along velocity).c / row.a at variance
  rw [variance, zeroAngular, Fraction.Field.zero_add]

/-- The actual original point and acceleration of a retained straight axis clock cancel its angular term. -/
private theorem original_slot_angular_zero {metric : Field} {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring metric grid clock spatial) (mixed : metric.xy = .constant 0)
    (slot : Slot) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    samples.jetsCache.value.geodesicCoefficient samples.connection grid slot time =
      samples.jetsCache.value.connectionCoefficient samples.connection grid slot time := by
  let saved := samples.jetsCache.value
  let corner := layout.incidence.property.boundaryCorner slot
  let jet := saved.edges.get slot
  let position := point (jet.curve.point time)
  let velocity := ray slot
  have read : position = layout.edgePoint corner time :=
    congrArg point (Sewing.EdgeJet.point layout corner jet time lower upper)
  have inside := layout.edgePoint_mem corner time lower upper
  have admitted : metric.Admitted position :=
    read.symm ▸ (samples.admission (layout.source corner.face).1).admitted _ inside
  have tangent := saved_tangent saved slot time lower upper
  have acceleration := edge_acceleration jet time lower upper
  have derivative : point (jet.second.tangent time) = ⟨0, 0⟩ := by rw [acceleration]; rfl
  have same := diagonal_axis_turning_eq samples.connection mixed position velocity admitted
    (ray_is_axis slot).1 (ray_is_axis slot).2
  unfold Sewing.BoundaryJets.geodesicCoefficient Sewing.BoundaryJets.connectionCoefficient
  dsimp only [Geodesic.weightedTurningCoefficient, Geodesic.weightedConnectionCoefficient]
  change grid.density (metric.formAt position).determinant * Geodesic.covariantTurningExpression samples.connection
    position (point (jet.first.tangent time)) (point (jet.first.tangent time)) (point (jet.second.tangent time)) =
      grid.density (metric.formAt position).determinant *
        ((samples.connection.along position (point (jet.first.tangent time))).c / (metric.formAt position).matrix.a)
  rw [tangent, derivative, same]

/-- The original angular part vanishes on every observed axis edge of a diagonal ring field.

Both retained sums use the same original tagged edges. The actual
affine positions, velocities and accelerations give equality at every
tag, with no metric square root or estimate.
-/
public theorem rawGeodesic_eq_rawConnection_of_diagonal {metric : Field} {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring metric grid clock spatial) (mixed : metric.xy = .constant 0) :
    samples.rawGeodesic = samples.rawConnection := by
  rw [samples.rawGeodesic_eq, samples.rawConnection_eq]
  apply congrArg List.sum
  apply OfFn.Basic.ofFn_congr
  intro slot
  rw [samples.exterior.smooth_eq, samples.exterior.connections_eq]
  apply ClockCell.taggedReading_congr
  intro cell member
  have interval := (clock.contained member).1
  exact original_slot_angular_zero samples mixed slot cell.start interval.1 interval.2

/-- The original Euclidean ring samples have zero exterior angular term. -/
public theorem euclidean_rawGeodesic_eq_rawConnection {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.euclidean grid clock spatial) :
    samples.rawGeodesic = samples.rawConnection :=
  rawGeodesic_eq_rawConnection_of_diagonal samples rfl

/-- The original nonsquare-varying diagonal ring samples have zero exterior angular term. -/
public theorem varying_rawGeodesic_eq_rawConnection {grid clock : Quadrature} {spatial : Nat}
    (samples : @Sewing.PeriodSamples 8 16 strips (fun _ => []) points layout identifications preparation Contains
      ring Metric.varying grid clock spatial) :
    samples.rawGeodesic = samples.rawConnection :=
  rawGeodesic_eq_rawConnection_of_diagonal samples rfl

end

end Purelib.Examples.Geometry.SquareRing
