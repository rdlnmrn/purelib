module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Stability
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal.Comparison
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # Finite corrected displacement in the original lifted mesh coordinates

A feasible affine step moves the two normalized endpoints. The
fixed-clock error and the change in the clock direction account for
this motion. The polynomial linearization then reads the actual
retained residual difference of both finite samples.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- Read a fixed-clock remainder from the original normalized endpoint differentials. -/
private def fiberRemainderRead (point next : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time step : Rational) (change values : Fin 4 → Rational) : Rational :=
  let part := fun side =>
    -(step ^ 2 * Barycentric.faceMassSlope change labels side *
      point.faceSlope labels mixed side change values) / next.mass labels side
  (1 - time) * part false + time * part true

/-- Read the exact scalar fixed-clock remainder of a feasible step in the original face. -/
private def chartRemainderRead (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time step : Rational) (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot)
    (values : Fin 4 → Rational) : Rational :=
  fiberRemainderRead lifted.point (lifted.shiftedPoint direction step feasible) lifted.readings.label
    lifted.mixed time step (lifted.weightTangent direction) values

/-- The exact spatial fixed-clock remainder uses the two original endpoint remainders.

Each endpoint term uses the actual face mass after the parameter step.
The original clock gives their spatial affine weights.
-/
public def chartRemainder (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time step : Rational) (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) :
    Vector3 Rational :=
  let reading := chartRemainderRead lifted direction time step feasible
  ⟨reading (fun vertex => (lifted.vertices vertex).t),
    reading (fun vertex => (lifted.vertices vertex).r), reading (fun vertex => (lifted.vertices vertex).s)⟩

/-- The actual spatial fixed-clock displacement has the computed quadratic remainder. -/
public theorem chartRemainder_eq (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (step : Rational)
    (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) :
    let next := lifted.shifted direction step feasible
    (((next.fiber.atTime time lower upper).position next.vertices).sub
        ((lifted.fiber.atTime time lower upper).position lifted.vertices)).sub
        ((lifted.chartTangent direction time).scale step) =
      lifted.chartRemainder direction time step feasible := by
  let next := lifted.shifted direction step feasible
  change (((next.fiber.atTime time lower upper).position next.vertices).sub
      ((lifted.fiber.atTime time lower upper).position lifted.vertices)).sub
      ((lifted.chartTangent direction time).scale step) = _
  rw [lifted.chartTangent_coordinates]
  exact Vector3.ext
    (lifted.chartSlope_remainder direction time lower upper step feasible (fun vertex => (lifted.vertices vertex).t))
    (lifted.chartSlope_remainder direction time lower upper step feasible (fun vertex => (lifted.vertices vertex).r))
    (lifted.chartSlope_remainder direction time lower upper step feasible (fun vertex => (lifted.vertices vertex).s))

/-- The signed four original tetrahedral weight changes between two reweighted parameters. -/
private def weightChange (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (vertex : Fin 4) : Rational :=
  (seed.withWeights last).point.weight vertex - (seed.withWeights first).point.weight vertex

/-- The original fixed-clock differential applied to a full signed parameter displacement.

Both weight families are on the same retained physical triangle. The
original common tetrahedron supplies the four weights and vertex values.
-/
public def reweightTangent (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (time : Rational) : Vector3 Rational :=
  let origin := seed.withWeights first
  origin.point.fiberTangent origin.readings.label origin.mixed time (weightChange seed first last) origin.vertices

/-- The full reweighting differential combines the two original independent barycentric parameter tangents.

The displayed coefficients are the actual changes in the last two
original convex weights. The zero-slot change is forced by the common
total, so the exact original tangent basis reads the full step.
-/
public theorem reweightTangent_eq (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (time : Rational) :
    let origin := seed.withWeights first
    seed.reweightTangent first last time =
      ((origin.chartTangent 0 time).scale (last.val 1 - first.val 1)).add
        ((origin.chartTangent 1 time).scale (last.val 2 - first.val 2)) := by
  let origin := seed.withWeights first
  have three (values : Fin 3 → Rational) : sumFin values = values 0 + values 1 + values 2 := by
    rw [sumFin_succ, sumFin_succ, sumFin_succ]
    change values 0 + (values 1 + (values 2 + 0)) = _
    ring1
  have normalized (point : ConvexWeights) : point.val 0 = 1 - point.val 1 - point.val 2 := by
    have total := (three point.val).symm.trans point.property.2
    exact (show point.val 0 = (point.val 0 + point.val 1 + point.val 2) - point.val 1 - point.val 2 by ring1).trans
      (congrArg (fun amount => amount - point.val 1 - point.val 2) total)
  have direction (vertex : Fin 4) : weightChange seed first last vertex =
      (last.val 1 - first.val 1) * origin.weightTangent 0 vertex +
        (last.val 2 - first.val 2) * origin.weightTangent 1 vertex := by
    let component := fun slot => (origin.corners slot).weight vertex
    have weight (point : ConvexWeights) : (seed.withWeights point).point.weight vertex =
        point.val 0 * component 0 + point.val 1 * component 1 + point.val 2 * component 2 := by
      let picked := seed.withWeights point
      have read := (picked.coordinates.property.2.2 vertex).symm
      have transformed : sumFin (fun slot => picked.coordinates.val slot * component slot) =
          sumFin (fun slot => point.val slot * component slot) :=
        sumFin_congr (fun slot => congrArg (fun coef => coef * component slot) (picked.weights_eq slot))
      exact read.trans (transformed.trans (three _))
    unfold weightChange
    rw [weight last, weight first, normalized last, normalized first, origin.weightTangent_eq, origin.weightTangent_eq]
    change _ = (last.val 1 - first.val 1) * (component 1 - component 0) +
      (last.val 2 - first.val 2) * (component 2 - component 0)
    ring1
  dsimp only
  rw [reweightTangent, origin.chartTangent_eq, origin.chartTangent_eq]
  exact origin.point.fiberTangent_linear origin.readings.label origin.mixed time
    (weightChange seed first last) (origin.weightTangent 0) (origin.weightTangent 1) _ _ direction origin.vertices

/-- Transversal correction preserves the two exact original reweighting coefficients. -/
public theorem reweightTangent_corrected_eq (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (time : Rational) (gradient : Vector3 Rational) :
    let origin := seed.withWeights first
    let clock := origin.clockDirection
    Transversal.tangent gradient clock (seed.reweightTangent first last time) =
      ((Transversal.tangent gradient clock (origin.chartTangent 0 time)).scale (last.val 1 - first.val 1)).add
        ((Transversal.tangent gradient clock (origin.chartTangent 1 time)).scale (last.val 2 - first.val 2)) := by
  let origin := seed.withWeights first
  let clock := origin.clockDirection
  let one := origin.chartTangent 0 time
  let two := origin.chartTangent 1 time
  let x := last.val 1 - first.val 1
  let y := last.val 2 - first.val 2
  change Transversal.tangent gradient clock (seed.reweightTangent first last time) =
    ((Transversal.tangent gradient clock one).scale x).add ((Transversal.tangent gradient clock two).scale y)
  rw [seed.reweightTangent_eq, Transversal.tangent_eq, Transversal.tangent_eq, Transversal.tangent_eq]
  change (((one.scale x).add (two.scale y)).sub
      (clock.scale (gradient.dot ((one.scale x).add (two.scale y)) / gradient.dot clock))) =
    ((one.sub (clock.scale (gradient.dot one / gradient.dot clock))).scale x).add
      ((two.sub (clock.scale (gradient.dot two / gradient.dot clock))).scale y)
  rw [Vector3.dot_add_right, Vector3.dot_scale_right, Vector3.dot_scale_right]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, Vector3.sub] <;>
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
  all_goals ring1

/-- The exact fixed-clock remainder for the full original barycentric displacement.

Each of the two terms uses the original initial normalized slope and
the corresponding final complementary-face mass.
-/
public def reweightRemainder (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (time : Rational) : Vector3 Rational :=
  let origin := seed.withWeights first
  let target := seed.withWeights last
  let read := fiberRemainderRead origin.point target.point origin.readings.label origin.mixed time 1
    (weightChange seed first last)
  ⟨read (fun vertex => (origin.vertices vertex).t), read (fun vertex => (origin.vertices vertex).r),
    read (fun vertex => (origin.vertices vertex).s)⟩

/-- The original fixed-clock displacement splits exactly into its full differential and normalized remainder. -/
public theorem reweightRemainder_eq (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let origin := seed.withWeights first
    let target := seed.withWeights last
    (((target.fiber.atTime time lower upper).position target.vertices).sub
      ((origin.fiber.atTime time lower upper).position origin.vertices)).sub
        (seed.reweightTangent first last time) = seed.reweightRemainder first last time := by
  let origin := seed.withWeights first
  let target := seed.withWeights last
  let change := weightChange seed first last
  have weights_eq (vertex : Fin 4) :
      target.point.weight vertex = origin.point.weight vertex + 1 * change vertex := by
    dsimp only [change, weightChange, origin, target]
    ring1
  have scalar (values : Fin 4 → Rational) :
      (target.fiber.atTime time lower upper).affine values -
          (origin.fiber.atTime time lower upper).affine values -
          origin.point.fiberSlope origin.readings.label origin.mixed time change values =
        fiberRemainderRead origin.point target.point origin.readings.label origin.mixed time 1 change values := by
    have original := Barycentric.fiberSlope_remainder origin.point target.point origin.readings.label
      origin.mixed target.mixed time lower upper 1 change values weights_eq
    rw [one_mul] at original
    exact original
  dsimp only
  rw [reweightTangent, reweightRemainder, Barycentric.fiberTangent_coordinates]
  exact Vector3.ext (scalar (fun vertex => (origin.vertices vertex).t))
    (scalar (fun vertex => (origin.vertices vertex).r)) (scalar (fun vertex => (origin.vertices vertex).s))

/-- Read the fixed-clock remainder on the original scalar tetrahedron-coordinate bank. -/
private theorem reweightRemainder_coordinate (seed : FaceLift prepared index weights)
    (first last : ConvexWeights) (time : Rational) (axis : Fin 3) :
    let origin := seed.withWeights first
    let target := seed.withWeights last
    let values := (input.partition.leaves.get (divNat seed.cell)).tetrahedronCoordinate (modNat seed.cell) axis
    spatialCoordinate (seed.reweightRemainder first last time) axis =
      fiberRemainderRead origin.point target.point origin.readings.label origin.mixed time 1
        (weightChange seed first last) values := by
  let origin := seed.withWeights first
  let target := seed.withWeights last
  let child := input.partition.leaves.get (divNat seed.cell)
  let native := modNat seed.cell
  let change := weightChange seed first last
  have same (axis : Fin 3) (read : Vector3 Rational → Rational)
      (components : ∀ vertex, read (origin.vertices vertex) = child.tetrahedronCoordinate native axis vertex) :
      fiberRemainderRead origin.point target.point origin.readings.label origin.mixed time 1 change
          (fun vertex => read (origin.vertices vertex)) =
        fiberRemainderRead origin.point target.point origin.readings.label origin.mixed time 1 change
          (child.tetrahedronCoordinate native axis) := by
    unfold fiberRemainderRead
    dsimp only
    rw [Barycentric.faceSlope_congr_values _ _ _ false _ components,
      Barycentric.faceSlope_congr_values _ _ _ true _ components]
  have every : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases every axis with h | h | h <;> subst axis <;> dsimp only [reweightRemainder]
  · exact same 0 Vector3.t (fun vertex => congrArg Vector3.t (child.tetrahedronVertices_eq native vertex))
  · exact same 1 Vector3.r (fun vertex => congrArg Vector3.r (child.tetrahedronVertices_eq native vertex))
  · exact same 2 Vector3.s (fun vertex => congrArg Vector3.s (child.tetrahedronVertices_eq native vertex))

/-- The fixed-clock remainder is paid by the actual weight gap and the original endpoint motion.

The same preserved mass floor pays the product of two original
first-order contributions. In particular the bound is quadratic in the
weight budget, while the displayed clock remains exactly the input clock.
-/
public theorem reweightRemainder_abs_le (seed : FaceLift prepared index weights)
    (first last : ConvexWeights) (time : Rational) (clock : 0 ≤ time ∧ time ≤ 1)
    (budget : Rational) (paid : weightGap first last ≤ budget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (seed.reweightRemainder first last time) axis) ≤
      budget * seed.endpointAllowance budget axis / seed.massFloor := by
  let origin := seed.withWeights first
  let target := seed.withWeights last
  let change := weightChange seed first last
  let child := input.partition.leaves.get (divNat seed.cell)
  let values := child.tetrahedronCoordinate (modNat seed.cell) axis
  let labels := origin.readings.label
  let allowance := budget * seed.endpointAllowance budget axis / seed.massFloor
  let part := fun side =>
    -(1 ^ 2 * Barycentric.faceMassSlope change labels side *
      origin.point.faceSlope labels origin.mixed side change values) / target.point.mass labels side
  have weights_eq (vertex : Fin 4) :
      target.point.weight vertex = origin.point.weight vertex + 1 * change vertex := by
    dsimp only [change, weightChange, origin, target]
    ring1
  have endpoints := seed.endpointGap_le first last budget paid axis
  have endpoint (side : Bool) : Fraction.abs ((target.fiber.endpoint side).affine values -
      (origin.fiber.endpoint side).affine values) ≤ seed.endpointAllowance budget axis := by
    rw [abs_sub_comm_direct]
    cases side
    · rw [Fiber.endpoint_false,
        Fiber.endpoint_false]
      exact endpoints.1
    · rw [Fiber.endpoint_true,
        Fiber.endpoint_true]
      exact endpoints.2
  have partPaid (side : Bool) : Fraction.abs (part side) ≤ allowance := by
    have mass : Fraction.abs (target.point.mass labels side - origin.point.mass labels side) ≤ budget :=
      (abs_sub_comm_direct _ _).le.trans ((origin.point.mass_distance target.point labels side).trans
        ((seed.reweight_weightDistance_le first last).trans paid))
    have remainder := Barycentric.faceSlope_remainder origin.point target.point labels origin.mixed target.mixed
      side 1 change values weights_eq
    have bounded := Barycentric.faceSlope_remainder_abs_le origin.point target.point labels origin.mixed target.mixed
      side 1 change values weights_eq seed.massFloor budget (seed.endpointAllowance budget axis)
      seed.massFloor_pos (seed.massFloor_le origin.coordinates side) mass (endpoint side)
    exact (congrArg Fraction.abs remainder.symm).le.trans bounded
  rw [seed.reweightRemainder_coordinate first last time axis]
  change Fraction.abs ((1 - time) * part false + time * part true) ≤ allowance
  have combined := abs_add_le_direct ((1 - time) * part false) (time * part true)
  have complement := Arithmetic.sub_nonneg_direct clock.2
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative complement, abs_of_nonnegative clock.1] at combined
  exact combined.trans ((Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (partPaid false) complement)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (partPaid true) clock.1)).trans_eq (by ring1))

namespace CrossingSample

variable {lifted : FaceLift prepared index weights} {depth : Nat}

/-- Assemble the original retained coordinate readings into the spatial point. -/
public def position (sample : lifted.CrossingSample depth) : Vector3 Rational :=
  ⟨sample.point 0, sample.point 1, sample.point 2⟩

/-- The assembled spatial point reads the original three retained sample coordinates. -/
public theorem position_eq (sample : lifted.CrossingSample depth) :
    sample.position = ⟨sample.point 0, sample.point 1, sample.point 2⟩ := (rfl)

/-- The retained spatial sample lies at its own actual lower clock on the original fiber. -/
public theorem position_eq_fiber (sample : lifted.CrossingSample depth) :
    sample.position =
      (lifted.fiber.atTime sample.bracket.interval.lower sample.clock.1 sample.clock.2).position lifted.vertices := by
  rw [← sample.barycentric_eq]
  let child := input.partition.leaves.get (divNat lifted.cell)
  let tetrahedron := modNat lifted.cell
  have spatial := child.tetrahedron_position_eq tetrahedron sample.barycentric
  change sample.position = sample.barycentric.position (child.tetrahedronVertices tetrahedron)
  rw [spatial]
  exact Vector3.ext (sample.point_eq 0) (sample.point_eq 1) (sample.point_eq 2)

/-- The original cached gradient pairs the finite displacement with the exact remaining polynomial increment. -/
private theorem gradient_displacement
    (initial : lifted.CrossingSample depth) (otherPoint : Fin 3 → Rational)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))) :
    (PolynomialJet.gradient derivatives 2 initial.point).dot
        ((⟨otherPoint 0, otherPoint 1, otherPoint 2⟩ : Vector3 Rational).sub initial.position) =
      equation.eval otherPoint - equation.eval initial.point -
        SecantRanges.affineError equation initial.point otherPoint := by
  have axes : graphAxes 2 = ⟨0, 1, 2⟩ := rfl
  rw [PolynomialJet.gradient_original, axes, SecantRanges.affineError]
  dsimp only [position, Vector3.dot, Vector3.sub, SecantRanges.coordinatePairing]
  ring1

/-- Assemble a fixed-clock tangent and two clock directions into the actual finite displacement. -/
private theorem join_displacement (initial atStart last tangentStep chartError initialClock lastClock :
    Vector3 Rational) (gap : Rational)
    (fixed : (atStart.sub initial).sub tangentStep = chartError)
    (changing : last.sub atStart = lastClock.scale gap) :
    last.sub initial = (tangentStep.add (chartError.add ((lastClock.sub initialClock).scale gap))).add
      (initialClock.scale gap) := by
  calc
    _ = ((atStart.sub initial).sub tangentStep).add (tangentStep.add (last.sub atStart)) := by
      apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub] <;> ring1
    _ = chartError.add (tangentStep.add (lastClock.scale gap)) := by rw [fixed, changing]
    _ = _ := by apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub, Vector3.scale] <;> ring1

/-- The two retained clocks split actual spatial motion into the original tangent, remainder and clock direction. -/
private theorem displacement_split (initial : lifted.CrossingSample depth)
    (direction : Fin 2) (step : Rational) (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot)
    {nextDepth : Nat} (last : (lifted.shifted direction step feasible).CrossingSample nextDepth) :
    let time := initial.bracket.interval.lower
    let clockGap := last.bracket.interval.lower - time
    let remainder := (lifted.chartRemainder direction time step feasible).add
      ((((lifted.shifted direction step feasible).clockDirection).sub lifted.clockDirection).scale clockGap)
    last.position.sub initial.position =
      (((lifted.chartTangent direction time).scale step).add remainder).add (lifted.clockDirection.scale clockGap) := by
  let next := lifted.shifted direction step feasible
  let time := initial.bracket.interval.lower
  let nextTime := last.bracket.interval.lower
  let clockGap := nextTime - time
  let atStart := (next.fiber.atTime time initial.clock.1 initial.clock.2).position next.vertices
  let tangentStep := (lifted.chartTangent direction time).scale step
  let chartError := lifted.chartRemainder direction time step feasible
  have fixed : (atStart.sub initial.position).sub tangentStep = chartError := by
    rw [initial.position_eq_fiber]
    exact lifted.chartRemainder_eq direction time initial.clock.1 initial.clock.2 step feasible
  have changing : last.position.sub atStart = next.clockDirection.scale clockGap := by
    rw [last.position_eq_fiber]
    exact next.clockDirection_displacement time nextTime initial.clock.1 initial.clock.2 last.clock.1 last.clock.2
  exact join_displacement initial.position atStart last.position tangentStep chartError
    lifted.clockDirection next.clockDirection clockGap fixed changing

/-- Compare two actual implicit crossing samples with the first-order corrected tangent.

Both finite clock refinements retain their own exact polynomial residual.
The corrected remainder uses the original fixed-clock chart remainder
and the new clock direction's change. The transversal contribution uses
the same original cached gradient and polynomial affine error.
-/
public theorem displacement_sub_tangent (initial : lifted.CrossingSample depth)
    (direction : Fin 2) (step : Rational) (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot)
    {nextDepth : Nat} (last : (lifted.shifted direction step feasible).CrossingSample nextDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (sufficient : lifted.interiorDepth ≤ depth) :
    let time := initial.bracket.interval.lower
    let clockGap := last.bracket.interval.lower - time
    let clock := lifted.clockDirection
    let gradient := PolynomialJet.gradient derivatives 2 initial.point
    let original := lifted.chartTangent direction time
    let remainder := (lifted.chartRemainder direction time step feasible).add
      ((((lifted.shifted direction step feasible).clockDirection).sub clock).scale clockGap)
    let residual := last.bracket.lowerValue - initial.bracket.lowerValue -
      SecantRanges.affineError equation initial.point last.point
    (last.position.sub initial.position).sub ((Transversal.tangent gradient clock original).scale step) =
      (Transversal.tangent gradient clock remainder).add (clock.scale (residual / gradient.dot clock)) := by
  let time := initial.bracket.interval.lower
  let clockGap := last.bracket.interval.lower - time
  let clock := lifted.clockDirection
  let gradient := PolynomialJet.gradient derivatives 2 initial.point
  let original := lifted.chartTangent direction time
  let remainder := (lifted.chartRemainder direction time step feasible).add
    ((((lifted.shifted direction step feasible).clockDirection).sub clock).scale clockGap)
  let displacement := last.position.sub initial.position
  let residual := last.bracket.lowerValue - initial.bracket.lowerValue
  let error := SecantRanges.affineError equation initial.point last.point
  have regular := (initial.gradient_dot_clockDirection_pos derivatives sufficient).ne'
  have comparison := Transversal.displacement_sub_tangent gradient clock original displacement remainder step clockGap
    regular (initial.displacement_split direction step feasible last)
  have read : gradient.dot displacement = residual - error := by
    change gradient.dot ((⟨last.point 0, last.point 1, last.point 2⟩ : Vector3 Rational).sub initial.position) =
      residual - error
    rw [initial.gradient_displacement last.point derivatives, ← initial.value_eq, ← last.value_eq]
  change displacement.sub ((Transversal.tangent gradient clock original).scale step) =
    (Transversal.tangent gradient clock remainder).add (clock.scale ((residual - error) / gradient.dot clock))
  rw [← read]
  exact comparison

/-- The exact corrected tangent remainder between two arbitrary original rational face parameters.

The two finite observations belong to the same retained triangle and
keep both original bracket residuals. The initial corrected tangent
uses the differential on their full parameter displacement. The
remaining clock contribution divides by the original positive pivot.
-/
public theorem displacement_sub_reweight_tangent (seed : FaceLift prepared index weights)
    (first last : ConvexWeights) {firstDepth lastDepth : Nat}
    (initial : (seed.withWeights first).CrossingSample firstDepth)
    (target : (seed.withWeights last).CrossingSample lastDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights first).interiorDepth ≤ firstDepth) :
    let origin := seed.withWeights first
    let next := seed.withWeights last
    let time := initial.bracket.interval.lower
    let clockGap := target.bracket.interval.lower - time
    let clock := origin.clockDirection
    let gradient := PolynomialJet.gradient derivatives 2 initial.point
    let remainder := (seed.reweightRemainder first last time).add ((next.clockDirection.sub clock).scale clockGap)
    let residual := target.bracket.lowerValue - initial.bracket.lowerValue -
      SecantRanges.affineError equation initial.point target.point
    (target.position.sub initial.position).sub
        (Transversal.tangent gradient clock (seed.reweightTangent first last time)) =
      (Transversal.tangent gradient clock remainder).add (clock.scale (residual / gradient.dot clock)) := by
  let origin := seed.withWeights first
  let next := seed.withWeights last
  let time := initial.bracket.interval.lower
  let nextTime := target.bracket.interval.lower
  let clockGap := nextTime - time
  let clock := origin.clockDirection
  let gradient := PolynomialJet.gradient derivatives 2 initial.point
  let tangent := seed.reweightTangent first last time
  let chartError := seed.reweightRemainder first last time
  let remainder := chartError.add ((next.clockDirection.sub clock).scale clockGap)
  let displacement := target.position.sub initial.position
  let atStart := (next.fiber.atTime time initial.clock.1 initial.clock.2).position next.vertices
  have fixed : (atStart.sub initial.position).sub tangent = chartError := by
    rw [initial.position_eq_fiber]
    exact seed.reweightRemainder_eq first last time initial.clock.1 initial.clock.2
  have changing : target.position.sub atStart = next.clockDirection.scale clockGap := by
    rw [target.position_eq_fiber]
    exact next.clockDirection_displacement time nextTime initial.clock.1 initial.clock.2
      target.clock.1 target.clock.2
  have split : displacement = ((tangent.scale 1).add remainder).add (clock.scale clockGap) := by
    have unit : tangent.scale 1 = tangent := by
      apply Vector3.ext <;> dsimp only [Vector3.scale] <;> rw [one_mul]
    rw [unit]
    exact join_displacement initial.position atStart target.position tangent chartError
      clock next.clockDirection clockGap fixed changing
  have read : gradient.dot displacement = target.bracket.lowerValue - initial.bracket.lowerValue -
      SecantRanges.affineError equation initial.point target.point := by
    change (PolynomialJet.gradient derivatives 2 initial.point).dot
      ((⟨target.point 0, target.point 1, target.point 2⟩ : Vector3 Rational).sub initial.position) = _
    exact (initial.gradient_displacement target.point derivatives).trans
      (congrArg (fun gap => gap - SecantRanges.affineError equation initial.point target.point)
        (congrArg₂ (fun final start => final - start) target.value_eq.symm initial.value_eq.symm))
  have regular := (initial.gradient_dot_clockDirection_pos derivatives sufficient).ne'
  have comparison := Transversal.displacement_sub_tangent gradient clock tangent displacement remainder 1 clockGap
    regular split
  have unit : (Transversal.tangent gradient clock tangent).scale 1 = Transversal.tangent gradient clock tangent := by
    apply Vector3.ext <;> dsimp only [Vector3.scale] <;> rw [one_mul]
  rw [unit, read] at comparison
  exact comparison

end CrossingSample
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
