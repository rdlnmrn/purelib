module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Calibration
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Coordinates.Frame
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The signed differential and curvature density of an implicit graph axis change -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Integration.Partition renaming Interval → Cell
open GaussMap (ambientPoint chartPoint chartPoint_ambientPoint chartPoint_determinant chartPoint_dot chartPoint_last
  chartPoint_transverse)

/-- The two normalized tangent columns of the selected graph, in ambient order. -/
private def tangentColumns (gradient : Vector3 Rational) (axis : Fin 3) : Vector3 Rational × Vector3 Rational :=
  let localSlope := slope (chartPoint axis gradient)
  (ambientPoint axis (tangentX localSlope), ambientPoint axis (tangentY localSlope))

/-- The differential of projecting the source graph onto the target graph's cyclic coordinate plane.

Its columns are the two ambient source-graph tangents, with each
column read in the target's two original transverse coordinates.
-/
public def transitionJacobian (gradient : Vector3 Rational) (source target : Fin 3) : Matrix2 Rational :=
  let columns := tangentColumns gradient source
  let left := chartPoint target columns.1
  let right := chartPoint target columns.2
  ⟨left.t, right.t, left.r, right.r⟩

/-- The selected ambient axis vector reads exactly that coordinate in a dot product. -/
private theorem dot_axis (axis : Fin 3) (point : Vector3 Rational) :
    point.dot (ambientPoint axis ⟨0, 0, 1⟩) = spatialCoordinate point axis := by
  rw [← chartPoint_dot axis point (ambientPoint axis ⟨0, 0, 1⟩), chartPoint_ambientPoint, ← chartPoint_last]
  unfold Vector3.dot
  ring1

/-- The source graph cross product is its normal divided by the selected partial in chart coordinates. -/
private theorem tangentCross (gradient : Vector3 Rational) (regular : gradient.s ≠ 0) :
    (tangentX (slope gradient)).cross (tangentY (slope gradient)) = gradient.scale gradient.s⁻¹ := by
  apply Vector3.ext
  · dsimp only [tangentX, tangentY, slope, Vector3.cross, Vector3.scale]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · dsimp only [tangentX, tangentY, slope, Vector3.cross, Vector3.scale]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · dsimp only [tangentX, tangentY, Vector3.cross, Vector3.scale]
    rw [Fraction.Field.inv_mul_cancel _ regular]
    ring1

/-- The projected minor is the exact signed ratio of the original target and source partial derivatives.

The cyclic orders preserve orientation. A change of sign in the partials
therefore reverses the actual parameter orientation.
-/
public theorem transitionJacobian_determinant (gradient : Vector3 Rational) (source target : Fin 3)
    (regular : spatialCoordinate gradient source ≠ 0) :
    (transitionJacobian gradient source target).determinant =
      spatialCoordinate gradient target / spatialCoordinate gradient source := by
  let columns := tangentColumns gradient source
  let axis := ambientPoint target ⟨0, 0, 1⟩
  let rotated := chartPoint source gradient
  let left := tangentX (slope rotated)
  let right := tangentY (slope rotated)
  have originalPivot : rotated.s = spatialCoordinate gradient source := chartPoint_last source gradient
  have pivot : rotated.s ≠ 0 := fun gone => regular (originalPivot.symm.trans gone)
  calc
    _ = Vector3.determinant (chartPoint target columns.1) (chartPoint target columns.2)
        (chartPoint target axis) := by
      unfold transitionJacobian axis
      rw [chartPoint_ambientPoint]
      dsimp only [Vector3.determinant, Matrix2.determinant, columns]
      ring1
    _ = Vector3.determinant columns.1 columns.2 axis := chartPoint_determinant _ _ _ _
    _ = Vector3.determinant (chartPoint source columns.1) (chartPoint source columns.2) (chartPoint source axis) :=
      (chartPoint_determinant _ _ _ _).symm
    _ = (left.cross right).dot (chartPoint source axis) := by
      dsimp only [columns, tangentColumns, rotated, left, right]
      rw [chartPoint_ambientPoint, chartPoint_ambientPoint, Vector3.scalar_triple_product]
    _ = rotated.s⁻¹ * (rotated.dot (chartPoint source axis)) := by
      rw [tangentCross rotated pivot, Vector3.dot_scale_left]
    _ = _ := by
      rw [show rotated = chartPoint source gradient by rfl, chartPoint_dot, dot_axis, originalPivot,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The orientation of the actual projection agrees with the sign product of the two original partials. -/
public theorem transitionJacobian_sign (gradient : Vector3 Rational) (source target : Fin 3)
    (regular : spatialCoordinate gradient source ≠ 0) :
    let determinant := (transitionJacobian gradient source target).determinant
    let signs := spatialCoordinate gradient target * spatialCoordinate gradient source
    (0 < determinant ↔ 0 < signs) ∧ (determinant < 0 ↔ signs < 0) := by
  intro determinant signs
  let first := spatialCoordinate gradient source
  let last := spatialCoordinate gradient target
  have cleared : determinant * first = last := by
    unfold determinant first last
    rw [transitionJacobian_determinant _ _ _ regular, Fraction.Field.div_mul_cancel_of_ne _ _ regular]
  have read : first ^ 2 * determinant = signs := calc
    _ = (determinant * first) * first := by ring1
    _ = signs := congrArg (fun value => value * first) cleared
  have positive : 0 < first ^ 2 := Arithmetic.exact_rational_sq_pos regular
  rw [← read]
  constructor
  · exact ⟨fun signed => Arithmetic.mul_pos_direct positive signed,
      fun signed => Arithmetic.pos_of_mul_pos_right_direct signed positive.le⟩
  · constructor
    · intro signed
      have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct positive signed
      rw [mul_zero] at scaled
      exact scaled
    · intro signed
      apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := first ^ 2) _ positive
      rw [zero_mul, show determinant * first ^ 2 = first ^ 2 * determinant by ring1]
      exact signed

/-- The oriented quarter density in the selected graph coordinates.

The ambient calibrated quarter uses the common original gradient and
Hessian. Dividing by the selected partial gives the coefficient of the
signed coordinate area form in the positive cyclic order of that graph.
-/
public def orientedNormalQuarter (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (hessian : Matrix3 Rational) (axis : Fin 3) : Rational :=
  Transversal.normalQuarter grid gradient hessian / spatialCoordinate gradient axis

/-- The calibrated oriented normal quarter uses the exact original selected partial. -/
public theorem orientedNormalQuarter_eq_div (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (hessian : Matrix3 Rational) (axis : Fin 3) :
    orientedNormalQuarter grid gradient hessian axis =
      Transversal.normalQuarter grid gradient hessian / spatialCoordinate gradient axis :=
  (rfl)

/-- Pulling the target's oriented density back by the actual differential gives the source density. -/
public theorem orientedNormalQuarter_transition (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (hessian : Matrix3 Rational) (source target : Fin 3) (first : spatialCoordinate gradient source ≠ 0)
    (last : spatialCoordinate gradient target ≠ 0) :
    (transitionJacobian gradient source target).determinant * orientedNormalQuarter grid gradient hessian target =
      orientedNormalQuarter grid gradient hessian source := by
  let value := Transversal.normalQuarter grid gradient hessian
  let p := spatialCoordinate gradient source
  let q := spatialCoordinate gradient target
  let jacobian := (transitionJacobian gradient source target).determinant
  have cleared : jacobian * p = q := by
    unfold jacobian p q
    rw [transitionJacobian_determinant _ _ _ first, Fraction.Field.div_mul_cancel_of_ne _ _ first]
  change jacobian * (value / q) = value / p
  apply Fraction.Field.mul_right_cancel_of_ne first
  calc
    _ = (value / q) * (jacobian * p) := by ring1
    _ = value := by rw [cleared, Fraction.Field.div_mul_cancel_of_ne _ _ last]
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ first).symm

namespace Patch

open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open GaussMap (chartPoint_gradient)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {sourceRanges : DerivativeRanges equation sourceBox} {targetRanges : DerivativeRanges equation targetBox}

/-- The ambient jet reads the original ambient partial at an arbitrary selected chart axis. -/
public theorem gradient_coordinate (ranges : DerivativeRanges equation sourceBox) (point : Fin 3 → Rational)
    (axis : Fin 3) : spatialCoordinate (PolynomialJet.gradient ranges 2 point) axis =
      (equation.coordinateDerivative axis).eval point := by
  rw [← chartPoint_last, chartPoint_gradient, PolynomialJet.gradient_pivot]

/-- The original patch's certified secant sign keeps its actual normal partial nonzero at the shared point. -/
private theorem pivot_ne_zero (patch : Patch equation sourceBox source) (point : Fin 3 → Rational)
    (inside : sourceBox.Contains point) :
    spatialCoordinate (PolynomialJet.gradient sourceRanges 2 point) source ≠ 0 := by
  rw [gradient_coordinate]
  exact patch.orientation.ne_zero ((patch.tests.secants source).derivative_contains inside)

/-- Form the actual overlap Jacobian from the original retained gradient at the common ambient point. -/
public def transitionAt (ranges : DerivativeRanges equation sourceBox) (source target : Fin 3)
    (point : Fin 3 → Rational) : Matrix2 Rational :=
  transitionJacobian (PolynomialJet.gradient ranges 2 point) source target

/-- A finite projected chord differs from the transition prediction only in the original height coordinate. -/
public theorem transitionAt_chord (ranges : DerivativeRanges equation sourceBox)
    (source target : Fin 3) (first last : Fin 3 → Rational) :
    let span := fun axis => last axis - first axis
    let u := span (graphAxes source).t
    let v := span (graphAxes source).r
    let J := transitionAt ranges source target first
    let error := sampleError ranges source first last
    span (graphAxes target).t - (J.a * u + J.b * v) =
      (if (graphAxes target).t = source then error else 0) ∧
    span (graphAxes target).r - (J.c * u + J.d * v) =
      (if (graphAxes target).r = source then error else 0) := by
  let span := fun axis => last axis - first axis
  let axes := graphAxes source
  let u := span axes.t
  let v := span axes.r
  let localSlope := slope (PolynomialJet.gradient ranges source first)
  let left := ambientPoint source (tangentX localSlope)
  let right := ambientPoint source (tangentY localSlope)
  have leftRead := chartPoint_ambientPoint source (tangentX localSlope)
  have rightRead := chartPoint_ambientPoint source (tangentY localSlope)
  have distinct := graphAxes_distinct source
  have coordinate (axis : Fin 3) :
      span axis - (spatialCoordinate left axis * u + spatialCoordinate right axis * v) =
        if axis = source then sampleError ranges source first last else 0 := by
    rcases graphAxes_complete source axis with read | read | read
    · have lx : spatialCoordinate left axes.t = 1 :=
        (chartPoint_transverse source left).1.symm.trans (congrArg Vector3.t leftRead)
      have rx : spatialCoordinate right axes.t = 0 :=
        (chartPoint_transverse source right).1.symm.trans (congrArg Vector3.t rightRead)
      rw [read, lx, rx, ite_eq_right distinct.2.1]
      change u - (1 * u + 0 * v) = 0
      ring1
    · have ly : spatialCoordinate left axes.r = 0 :=
        (chartPoint_transverse source left).2.symm.trans (congrArg Vector3.r leftRead)
      have ry : spatialCoordinate right axes.r = 1 :=
        (chartPoint_transverse source right).2.symm.trans (congrArg Vector3.r rightRead)
      rw [read, ly, ry, ite_eq_right distinct.2.2]
      change v - (0 * u + 1 * v) = 0
      ring1
    · have lz : spatialCoordinate left source = localSlope.x :=
        (chartPoint_last source left).symm.trans (congrArg Vector3.s leftRead)
      have rz : spatialCoordinate right source = localSlope.y :=
        (chartPoint_last source right).symm.trans (congrArg Vector3.s rightRead)
      rw [read, lz, rz, ite_eq_left rfl]
      rfl
  unfold transitionAt transitionJacobian tangentColumns
  rw [chartPoint_gradient]
  change span (graphAxes target).t - ((chartPoint target left).t * u + (chartPoint target right).t * v) = _ ∧
    span (graphAxes target).r - ((chartPoint target left).r * u + (chartPoint target right).r * v) = _
  have onLeft := chartPoint_transverse target left
  have onRight := chartPoint_transverse target right
  rw [onLeft.1, onLeft.2, onRight.1, onRight.2]
  exact ⟨coordinate (graphAxes target).t, coordinate (graphAxes target).r⟩

/-- The overlap determinant uses the original partials from the exact common observation. -/
public theorem transitionAt_determinant (first : Patch equation sourceBox source)
    (ranges : DerivativeRanges equation sourceBox) (target : Fin 3) (point : Fin 3 → Rational)
    (inside : sourceBox.Contains point) :
    (transitionAt ranges source target point).determinant =
      (equation.coordinateDerivative target).eval point / (equation.coordinateDerivative source).eval point := by
  unfold transitionAt
  rw [transitionJacobian_determinant _ _ _ (pivot_ne_zero first point inside), gradient_coordinate, gradient_coordinate]

/-- Both original patch admissions certify that this transition has nonzero signed determinant. -/
public theorem transitionAt_ne_zero (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (ranges : DerivativeRanges equation sourceBox)
    (point : Fin 3 → Rational) (inFirst : sourceBox.Contains point) (inLast : targetBox.Contains point) :
    (transitionAt ranges source target point).determinant ≠ 0 := by
  let sourcePartial := (equation.coordinateDerivative source).eval point
  let targetPartial := (equation.coordinateDerivative target).eval point
  have sourceRegular : sourcePartial ≠ 0 :=
    first.orientation.ne_zero ((first.tests.secants source).derivative_contains inFirst)
  have targetRegular : targetPartial ≠ 0 :=
    last.orientation.ne_zero ((last.tests.secants target).derivative_contains inLast)
  intro zero
  apply targetRegular
  calc
    targetPartial = (targetPartial / sourcePartial) * sourcePartial :=
      (Fraction.Field.div_mul_cancel_of_ne _ _ sourceRegular).symm
    _ = (transitionAt ranges source target point).determinant * sourcePartial := by
      rw [transitionAt_determinant first ranges target point inFirst]
    _ = 0 := by rw [zero, zero_mul]

/-- Read the original calibrated oriented graph density from this patch's retained polynomial jet. -/
public def orientedQuarterAt (jet : PolynomialJet sourceRanges) (normal : Fin 3)
    (point : Fin 3 → Rational) (grid : QuarterPeriod.Quadrature) : Rational :=
  orientedNormalQuarter grid (PolynomialJet.gradient sourceRanges 2 point) (jet.hessian 2 point) normal

/-- The oriented quarter reads both original ambient polynomial jet orders in ambient order. -/
public theorem orientedQuarterAt_eq (jet : PolynomialJet sourceRanges) (normal : Fin 3)
    (point : Fin 3 → Rational) (grid : QuarterPeriod.Quadrature) :
    orientedQuarterAt jet normal point grid =
      orientedNormalQuarter grid (PolynomialJet.gradient sourceRanges 2 point) (jet.hessian 2 point) normal :=
  (rfl)

/-- Pull back one original patch's calibrated signed curvature density to the other at the shared observation.

The two retained jets can come from independent admitted boxes. Their
published polynomial evaluations give the same ambient gradient and
Hessian at the common rational point. Both patch sign certificates
supply the exact nonzero partials used by the calculation.
-/
public theorem orientedQuarterAt_transition (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (firstJet : PolynomialJet sourceRanges)
    (lastJet : PolynomialJet targetRanges) (point : Fin 3 → Rational) (inFirst : sourceBox.Contains point)
    (inLast : targetBox.Contains point) (grid : QuarterPeriod.Quadrature) :
    (transitionAt sourceRanges source target point).determinant * orientedQuarterAt lastJet target point grid =
      orientedQuarterAt firstJet source point grid := by
  have sameGradient : PolynomialJet.gradient targetRanges 2 point = PolynomialJet.gradient sourceRanges 2 point := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have sameHessian : lastJet.hessian 2 point = firstJet.hessian 2 point := by
    rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  have targetRegular : spatialCoordinate (PolynomialJet.gradient sourceRanges 2 point) target ≠ 0 :=
    sameGradient ▸ pivot_ne_zero last point inLast
  unfold transitionAt orientedQuarterAt
  rw [sameGradient, sameHessian]
  exact orientedNormalQuarter_transition _ _ _ _ _ (pivot_ne_zero first point inFirst) targetRegular

/-- The third unit vector pairs with the third coordinate of the gradient. -/
private theorem dot_last_unit (gradient : Vector3 Rational) : gradient.dot ⟨0, 0, 1⟩ = gradient.s := by
  unfold Vector3.dot
  ring1

/-- The usual graph period integrand is the integrand of the unit transversal frame. -/
private theorem periodDensity_axisFrame (gradient : Vector3 Rational) (hessian : Matrix3 Rational)
    (time : Rational) (regular : gradient.s ≠ 0) :
    periodDensity gradient hessian time =
      Transversal.periodDensity gradient ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ hessian time := by
  have frame : Vector3.determinant (⟨1, 0, 0⟩ : Vector3 Rational) ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = 1 := by
    decide +kernel
  have valid : Vector3.determinant (⟨1, 0, 0⟩ : Vector3 Rational) ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ≠ 0 := by
    rw [frame]
    decide +kernel
  rw [periodDensity_eq_quotient _ _ _ regular, Transversal.periodDensity_eq_quotient _ _ _ _ _ _
    ((dot_last_unit gradient).symm ▸ regular) valid, Transversal.periodDenominator_def, periodDenominator_def, frame,
    dot_last_unit, show (1 : Rational) ^ 2 = 1 by decide +kernel, mul_one, one_mul]

/-- The finite auxiliary correction between the original signed chart reading and its common calibrated density.

The result concerns the graph reader's actual full-turn value, with
orientation supplied by the selected axis. Its evaluated defect uses
the original finite quarter grid, gradient, Hessian and axis frame.
-/
public def orientedFullTurnDefectAt (patch : Patch equation sourceBox source)
    (jet : PolynomialJet sourceRanges) (point : Fin 3 → Rational) (inside : sourceBox.Contains point)
    (grid : QuarterPeriod.Quadrature) :
    let pivot := (equation.coordinateDerivative source).eval point
    {defect : Rational //
      (Fraction.abs pivot / pivot) * jet.fullTurnValue source grid point -
        orientedQuarterAt jet source point grid / grid.fullTurnDenominator = defect} := by
  let g := PolynomialJet.gradient sourceRanges 2 point
  let h := jet.hessian 2 point
  let x : Vector3 Rational := ambientPoint source ⟨1, 0, 0⟩
  let y : Vector3 Rational := ambientPoint source ⟨0, 1, 0⟩
  let z : Vector3 Rational := ambientPoint source ⟨0, 0, 1⟩
  let p := spatialCoordinate g source
  let weight := Fraction.abs p / p
  let q := Transversal.normalQuarter grid g h
  let scale := grid.fullTurnDenominator
  have pivotRead : g.dot z = p := dot_axis source g
  have regular : p ≠ 0 := pivot_ne_zero patch point inside
  have volume : Vector3.determinant x y z = 1 := by
    rw [← chartPoint_determinant source x y z]
    unfold x y z
    rw [chartPoint_ambientPoint, chartPoint_ambientPoint, chartPoint_ambientPoint]
    decide +kernel
  have frame : Vector3.determinant x y z ≠ 0 := by
    rw [volume]
    decide +kernel
  let correction := Transversal.evaluatedNormalQuarterDefect grid g z x y h (pivotRead.symm ▸ regular) frame
  let tagged := Cell.taggedReading grid.cells (Transversal.periodDensity g z x y h)
  have raw : jet.fullTurnValue source grid point = tagged / scale := by
    rw [jet.fullTurnValue_periodReading]
    apply congrArg (fun value => value / scale)
    apply Cell.taggedReading_congr
    intro cell _
    rw [jet.periodValue_eq, ← GaussMap.chartMatrix_hessian source jet point,
      ← chartPoint_gradient source sourceRanges point, ← GaussMap.chartMatrix_periodDensity source g z x y h
        cell.start (pivotRead.symm ▸ regular) frame]
    unfold x y z
    rw [chartPoint_ambientPoint, chartPoint_ambientPoint, chartPoint_ambientPoint]
    exact periodDensity_axisFrame _ _ _ ((chartPoint_last source g).symm ▸ regular)
  have area : Transversal.frameAreaScale g z x y = Fraction.abs (1 / p) := by
    rw [Transversal.frameAreaScale_eq_ratio, volume, pivotRead]
  have reciprocal : Fraction.abs p * Fraction.abs (1 / p) = 1 := by
    rw [← Bounds.Abs.abs_mul_direct, show p * (1 / p) = 1 by
      rw [mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ regular]]
    decide +kernel
  have signed : weight * (Fraction.abs (1 / p) * q) = q / p := by
    unfold weight
    simp only [Fraction.Field.div_eq_mul_inv_direct (Fraction.abs p) p, Fraction.Field.div_eq_mul_inv_direct q p]
    exact (show Fraction.abs p * p⁻¹ * (Fraction.abs (1 / p) * q) =
      (Fraction.abs p * Fraction.abs (1 / p)) * (q * p⁻¹) by ring1).trans (by rw [reciprocal, one_mul])
  have reference : orientedQuarterAt jet source point grid = q / p := (rfl)
  refine ⟨weight * correction.val / scale, ?_⟩
  rw [← gradient_coordinate sourceRanges point source, raw, reference, ← signed]
  change weight * (tagged / scale) - weight * (Fraction.abs (1 / p) * q) / scale = _
  have read : tagged - Fraction.abs (1 / p) * q = correction.val := calc
    _ = tagged - Transversal.frameAreaScale g z x y * q :=
      congrArg (fun measure => tagged - measure * q) area.symm
    _ = _ := correction.property
  calc
    _ = weight * (tagged - Fraction.abs (1 / p) * q) / scale := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [read]

/-- The two original finite graph values transport after subtracting their signed auxiliary defects.

The original quarter clock and two separate jet banks remain in the
identity. The negative determinant case changes the sign of the
pulled-back coordinate density exactly as in the tangent matrix.
-/
public theorem fullTurnValue_transition_corrected (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (firstJet : PolynomialJet sourceRanges)
    (lastJet : PolynomialJet targetRanges) (point : Fin 3 → Rational) (inFirst : sourceBox.Contains point)
    (inLast : targetBox.Contains point) (grid : QuarterPeriod.Quadrature) :
    let firstPivot := (equation.coordinateDerivative source).eval point
    let lastPivot := (equation.coordinateDerivative target).eval point
    let firstDefect := first.orientedFullTurnDefectAt firstJet point inFirst grid
    let lastDefect := last.orientedFullTurnDefectAt lastJet point inLast grid
    (transitionAt sourceRanges source target point).determinant *
      ((Fraction.abs lastPivot / lastPivot) * lastJet.fullTurnValue target grid point - lastDefect.val) =
      (Fraction.abs firstPivot / firstPivot) * firstJet.fullTurnValue source grid point - firstDefect.val := by
  intro firstPivot lastPivot firstDefect lastDefect
  let jacobian := (transitionAt sourceRanges source target point).determinant
  let firstRaw := (Fraction.abs firstPivot / firstPivot) * firstJet.fullTurnValue source grid point
  let lastRaw := (Fraction.abs lastPivot / lastPivot) * lastJet.fullTurnValue target grid point
  let firstQuarter := orientedQuarterAt firstJet source point grid
  let lastQuarter := orientedQuarterAt lastJet target point grid
  let scale := grid.fullTurnDenominator
  have firstRead : firstRaw - firstDefect.val = firstQuarter / scale := by
    exact (congrArg (fun residue => firstRaw - residue) firstDefect.property.symm).trans (by ring1)
  have lastRead : lastRaw - lastDefect.val = lastQuarter / scale := by
    exact (congrArg (fun residue => lastRaw - residue) lastDefect.property.symm).trans (by ring1)
  have transported : jacobian * lastQuarter = firstQuarter :=
    orientedQuarterAt_transition first last firstJet lastJet point inFirst inLast grid
  change jacobian * (lastRaw - lastDefect.val) = firstRaw - firstDefect.val
  rw [firstRead, lastRead]
  calc
    _ = (jacobian * lastQuarter) / scale := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
    _ = _ := congrArg (fun value => value / scale) transported

end Patch

end Purelib.Geometry.Surfaces.Implicit.Graph
