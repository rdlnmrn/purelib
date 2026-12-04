module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Bounded rational projective charts for all original normal directions -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Choose a largest entry of the original ordered triple by finite comparisons. -/
private def argMax (value : Fin 3 → Rational) : {index : Fin 3 // ∀ axis, value axis ≤ value index} := by
  let first : {index : Fin 3 // value 0 ≤ value index ∧ value 1 ≤ value index} :=
    if ordered : value 1 ≤ value 0 then ⟨0, le_rfl, ordered⟩
    else ⟨1, (Arithmetic.lt_of_not_ge_direct ordered).le, le_rfl⟩
  if third : value 2 ≤ value first.val then
    exact ⟨first.val, fun axis => by
      rcases three axis with rfl | rfl | rfl
      · exact first.property.1
      · exact first.property.2
      · exact third⟩
  else
    have large : value first.val ≤ value 2 := (Arithmetic.lt_of_not_ge_direct third).le
    exact ⟨2, fun axis => by
      rcases three axis with rfl | rfl | rfl
      · exact first.property.1.trans large
      · exact first.property.2.trans large
      · exact le_rfl⟩

set_option genInjectivity false in
/-- One of the six signed dominant-coordinate charts of the given original normal.

The selected nonzero coordinate bounds the magnitudes of both retained
transverse coordinates. Dividing by it puts every represented ray in a
bounded rational square with a separately retained sign.
-/
public structure DominantChart (normal : Fin 3 → Rational) where
  /-- The original ambient index of the normal coordinate. -/
  axis : Fin 3
  /-- The selected original normal coordinate is apart from zero. -/
  apart : normal axis ≠ 0
  /-- The selected coordinate's magnitude dominates the entire original normal. -/
  dominates : ∀ index, ratAbs (normal index) ≤ ratAbs (normal axis)

namespace DominantChart

variable {normal : Fin 3 → Rational}

/-- Select a bounded projective chart by the magnitudes of the actual original normal. -/
public def ofNormal (normal : Fin 3 → Rational) (nonzero : ∃ axis, normal axis ≠ 0) : DominantChart normal := by
  let selected := argMax (fun axis => ratAbs (normal axis))
  refine ⟨selected.val, ?_, selected.property⟩
  intro vanished
  obtain ⟨axis, away⟩ := nonzero
  have positive := Bounds.Abs.abs_pos_direct away
  have paid := positive.trans_le (selected.property axis)
  rw [vanished] at paid
  exact paid.false

/-- The sign records which actual ray of the selected coordinate is represented. -/
public def positiveRay (chart : DominantChart normal) : Bool :=
  decide (0 < normal chart.axis)

/-- Retain the positively ordered cyclic chart axes and their original normal readings. -/
public def reindexed (chart : DominantChart normal) : Vector3 Rational :=
  let axes := graphAxes chart.axis
  ⟨normal axes.t, normal axes.r, normal chart.axis⟩

/-- Read the original two projective ratios in the selected chart. -/
public def point (chart : DominantChart normal) : Point Rational :=
  projectiveCoordinates chart.reindexed

/-- Read the original dominant chart point from its two exact projective ratios. -/
public theorem point_eq_ratios (chart : DominantChart normal) :
    chart.point = ⟨normal (graphAxes chart.axis).t / normal chart.axis,
      normal (graphAxes chart.axis).r / normal chart.axis⟩ := by
  unfold point
  rw [projectiveCoordinates_eq]
  rfl

/-- Divide any original ambient coordinate by this chart's nonzero signed pivot. -/
public def normalizedCoordinate (chart : DominantChart normal) (index : Fin 3) : Rational :=
  normal index / normal chart.axis

/-- Each normalized coordinate returns the original ambient coordinate after clearing the actual pivot. -/
public theorem normalizedCoordinate_mul (chart : DominantChart normal) (index : Fin 3) :
    chart.normalizedCoordinate index * normal chart.axis = normal index :=
  Fraction.Field.div_mul_cancel_of_ne _ _ chart.apart

/-- The selected coordinate of the normalized projective normal is one. -/
public theorem normalizedCoordinate_axis (chart : DominantChart normal) : chart.normalizedCoordinate chart.axis = 1 :=
  Fraction.Field.mul_right_cancel_of_ne chart.apart
    ((chart.normalizedCoordinate_mul chart.axis).trans (Fraction.Field.one_mul _).symm)

/-- The chart's first projective ratio reads the original first transverse coordinate. -/
public theorem point_x_eq (chart : DominantChart normal) :
    chart.point.x = chart.normalizedCoordinate (graphAxes chart.axis).t := by
  unfold point
  rw [projectiveCoordinates_eq]
  rfl

/-- The chart's second projective ratio reads the original second transverse coordinate. -/
public theorem point_y_eq (chart : DominantChart normal) :
    chart.point.y = chart.normalizedCoordinate (graphAxes chart.axis).r := by
  unfold point
  rw [projectiveCoordinates_eq]
  rfl

/-- The first projective ratio clears back to the exact first original transverse coordinate. -/
public theorem x_mul_pivot (chart : DominantChart normal) :
    chart.point.x * normal chart.axis = normal (graphAxes chart.axis).t := by
  rw [chart.point_x_eq]
  exact chart.normalizedCoordinate_mul _

/-- The second projective ratio clears back to the exact second original transverse coordinate. -/
public theorem y_mul_pivot (chart : DominantChart normal) :
    chart.point.y * normal chart.axis = normal (graphAxes chart.axis).r := by
  rw [chart.point_y_eq]
  exact chart.normalizedCoordinate_mul _

/-- Clearing a projective pivot also clears the magnitudes of the two original coordinates. -/
private theorem abs_ratio_mul {coordinate pivot ratio : Rational} (read : ratio * pivot = coordinate) :
    ratAbs ratio * ratAbs pivot = ratAbs coordinate :=
  (Bounds.Abs.abs_mul_direct ratio pivot).symm.trans (congrArg ratAbs read)

/-- A coordinate dominated by the original pivot yields a projective magnitude at most one. -/
private theorem abs_ratio_le_one {pivot ratio : Rational} (positive : 0 < ratAbs pivot)
    (covered : ratAbs ratio * ratAbs pivot ≤ ratAbs pivot) : ratAbs ratio ≤ 1 :=
  Arithmetic.le_of_mul_le_mul_right_direct (covered.trans_eq (Fraction.Field.one_mul _).symm) positive

/-- The dominant chart places the actual projective point in the common closed rational square. -/
public theorem point_in_square (chart : DominantChart normal) :
    ratAbs chart.point.x ≤ 1 ∧ ratAbs chart.point.y ≤ 1 := by
  have positive := Bounds.Abs.abs_pos_direct chart.apart
  exact ⟨abs_ratio_le_one positive ((abs_ratio_mul chart.x_mul_pivot).trans_le (chart.dominates _)),
    abs_ratio_le_one positive ((abs_ratio_mul chart.y_mul_pivot).trans_le (chart.dominates _))⟩

/-- The projective quadrance of any bounded normal chart is at least one and at most three. -/
public theorem quadrance_bounds (chart : DominantChart normal) :
    1 ≤ projectiveQuadrance chart.point ∧ projectiveQuadrance chart.point ≤ 3 := by
  have squared (value : Rational) (covered : ratAbs value ≤ 1) : value ^ 2 ≤ 1 := by
    have paid := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct value) covered 2
    rw [Bounds.Abs.abs_sq_direct, show (1 : Rational) ^ 2 = 1 by decide +kernel] at paid
    exact paid
  refine ⟨one_le_projectiveQuadrance _, ?_⟩
  rw [projectiveQuadrance_eq]
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (le_rfl : (1 : Rational) ≤ 1)
    (squared _ chart.point_in_square.1)) (squared _ chart.point_in_square.2)).trans_eq (by decide +kernel)

/-- A second dominant coordinate lies on the first chart's projective square boundary.

Both axes dominate the same original normal. Their magnitudes agree,
and the other axis is one of the two actual transverse coordinates.
-/
public theorem onBoundary_of_distinct (chart other : DominantChart normal) (distinct : chart.axis ≠ other.axis) :
    ratAbs chart.point.x = 1 ∨ ratAbs chart.point.y = 1 := by
  have same := Basic.le_antisymm _ _ (other.dominates chart.axis) (chart.dominates other.axis)
  have atEdge {ratio coordinate : Rational} (read : ratio * normal chart.axis = coordinate)
      (equal : ratAbs coordinate = ratAbs (normal chart.axis)) : ratAbs ratio = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne (Bounds.Abs.abs_ne_zero_direct chart.apart)
    exact ((abs_ratio_mul read).trans equal).trans (Fraction.Field.one_mul _).symm
  rcases graphAxes_complete chart.axis other.axis with first | last | self
  · exact Or.inl (atEdge chart.x_mul_pivot ((congrArg (fun axis => ratAbs (normal axis)) first.symm).trans same.symm))
  · exact Or.inr (atEdge chart.y_mul_pivot ((congrArg (fun axis => ratAbs (normal axis)) last.symm).trans same.symm))
  · exact False.elim (distinct self.symm)

/-- The exact rational change of pivot divides by the other original normal coordinate.

Both charts retain the same actual normal. In the first chart the
second chart's pivot stays nonzero, so the coordinate change has its
exact signed rational denominator even at a shared edge or corner.
-/
public theorem normalizedCoordinate_transition (chart other : DominantChart normal) (index : Fin 3) :
    other.normalizedCoordinate index = chart.normalizedCoordinate index / chart.normalizedCoordinate other.axis := by
  let divisor := chart.normalizedCoordinate other.axis
  have nonzero : divisor ≠ 0 := by
    intro zero
    have cleared := chart.normalizedCoordinate_mul other.axis
    change divisor * normal chart.axis = normal other.axis at cleared
    rw [zero, Fraction.Field.zero_mul_direct] at cleared
    exact other.apart cleared.symm
  apply Fraction.Field.mul_right_cancel_of_ne chart.apart
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  have divisorEq : divisor * normal chart.axis = normal other.axis := chart.normalizedCoordinate_mul other.axis
  change (other.normalizedCoordinate index * normal chart.axis) * divisor =
    (chart.normalizedCoordinate index / divisor * normal chart.axis) * divisor
  calc
    _ = other.normalizedCoordinate index * (divisor * normal chart.axis) := by ring1
    _ = normal index := by rw [divisorEq, other.normalizedCoordinate_mul]
    _ = chart.normalizedCoordinate index * normal chart.axis := (chart.normalizedCoordinate_mul index).symm
    _ = _ := by
      rw [show (chart.normalizedCoordinate index / divisor * normal chart.axis) * divisor =
        (chart.normalizedCoordinate index / divisor * divisor) * normal chart.axis by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]

/-- The dominant normal's two chart representations have equal coordinate magnitudes. -/
public theorem normalizedCoordinate_abs_eq (chart other : DominantChart normal) (index : Fin 3) :
    ratAbs (chart.normalizedCoordinate index) = ratAbs (other.normalizedCoordinate index) := by
  have same := Basic.le_antisymm _ _ (other.dominates chart.axis) (chart.dominates other.axis)
  apply Fraction.Field.mul_right_cancel_of_ne (Bounds.Abs.abs_ne_zero_direct chart.apart)
  calc
    _ = ratAbs (normal index) := abs_ratio_mul (chart.normalizedCoordinate_mul index)
    _ = ratAbs (other.normalizedCoordinate index) * ratAbs (normal other.axis) :=
      (abs_ratio_mul (other.normalizedCoordinate_mul index)).symm
    _ = _ := congrArg (fun pivot => ratAbs (other.normalizedCoordinate index) * pivot) same.symm

/-- The pivot change between dominant charts is exactly a unit signed scaling.

The other pivot has the same absolute magnitude as the current one. It
therefore reads one or negative one in the current projective chart.
-/
public theorem transitionPivot_signed (chart other : DominantChart normal) :
    chart.normalizedCoordinate other.axis = 1 ∨ chart.normalizedCoordinate other.axis = -1 := by
  let pivot := chart.normalizedCoordinate other.axis
  have magnitude := chart.normalizedCoordinate_abs_eq other other.axis
  rw [other.normalizedCoordinate_axis] at magnitude
  have one : ratAbs (1 : Rational) = 1 := by decide +kernel
  have unit : ratAbs pivot = 1 := magnitude.trans one
  if nonnegative : 0 ≤ pivot then
    exact Or.inl ((Bounds.Abs.abs_of_nonnegative nonnegative).symm.trans unit)
  else
    have negative := Arithmetic.lt_of_not_ge_direct nonnegative
    have same := (Bounds.Abs.abs_of_nonpositive negative.le).symm.trans unit
    exact Or.inr ((show pivot = -(-pivot) by ring1).trans (congrArg Neg.neg same))

/-- The projective quadrance sums all three actual normalized ambient coordinates. -/
private theorem projectiveQuadrance_eq_coordinates (chart : DominantChart normal) :
    projectiveQuadrance chart.point = chart.normalizedCoordinate 0 ^ 2 +
      chart.normalizedCoordinate 1 ^ 2 + chart.normalizedCoordinate 2 ^ 2 := by
  rw [projectiveQuadrance_eq, chart.point_x_eq, chart.point_y_eq]
  let read := chart.normalizedCoordinate
  rcases three chart.axis with first | second | last
  · have unit : read 0 = 1 := first ▸ chart.normalizedCoordinate_axis
    rw [first]
    change 1 + read 1 ^ 2 + read 2 ^ 2 = read 0 ^ 2 + read 1 ^ 2 + read 2 ^ 2
    rw [unit]
    ring1
  · have unit : read 1 = 1 := second ▸ chart.normalizedCoordinate_axis
    rw [second]
    change 1 + read 2 ^ 2 + read 0 ^ 2 = read 0 ^ 2 + read 1 ^ 2 + read 2 ^ 2
    rw [unit]
    ring1
  · have unit : read 2 = 1 := last ▸ chart.normalizedCoordinate_axis
    rw [last]
    change 1 + read 0 ^ 2 + read 1 ^ 2 = read 0 ^ 2 + read 1 ^ 2 + read 2 ^ 2
    rw [unit]
    ring1

/-- A shared chart edge or corner has the same projective norm in either dominant chart. -/
public theorem projectiveQuadrance_eq_of_overlap (chart other : DominantChart normal) :
    projectiveQuadrance chart.point = projectiveQuadrance other.point := by
  have square (index : Fin 3) : chart.normalizedCoordinate index ^ 2 = other.normalizedCoordinate index ^ 2 :=
    (Bounds.Abs.abs_sq_direct _).symm.trans
      ((congrArg (fun value : Rational => value ^ 2) (chart.normalizedCoordinate_abs_eq other index)).trans
        (Bounds.Abs.abs_sq_direct _))
  rw [chart.projectiveQuadrance_eq_coordinates, other.projectiveQuadrance_eq_coordinates, square 0, square 1, square 2]

/-- Both chart presentations give the same scalar area slice at every original auxiliary time. -/
public theorem projectiveAreaSlice_eq_of_overlap (chart other : DominantChart normal) (time : Rational) :
    projectiveAreaSlice chart.point time = projectiveAreaSlice other.point time := by
  rw [projectiveAreaSlice_eq_kernel, projectiveAreaSlice_eq_kernel, chart.projectiveQuadrance_eq_of_overlap other]

end DominantChart

end Purelib.Geometry.Surfaces.Implicit.GaussMap
