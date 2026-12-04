module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.CrossingStrip
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates
import Purelib.Data.Rat.Interval.ConvexCombination

/-! # Original tetrahedral realizations of the exact section strip ports -/

namespace Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing.Strip

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- An actual port in the ordered original affine section, with exact chart and seam readback. -/
public structure LocatedPort (coordinate : Canonical) (values seam : Fin 4 → Rational) where
  /-- The four original barycentric weights of the affine section crossing. -/
  point : Barycentric
  /-- Both original complementary groups have positive total weight. -/
  mixed : point.Mixed labels
  /-- The retained original point is an actual zero of the original sampled interpolant. -/
  zero : point.affine values = 0
  /-- The retained original point is on its own original affine seam. -/
  onSeam : point.affine seam = 0
  /-- The normalized coordinates read the exact original selected port. -/
  chart : (point.fiber labels mixed).first.weight 1 = coordinate.re ∧
    (point.fiber labels mixed).last.weight 3 = coordinate.im

namespace LocatedPort

/-- Two negative original endpoint values stay negative over their whole original edge. -/
private theorem negativeEdge {first last t : Rational}
    (firstNegative : first < 0) (lastNegative : last < 0) (inside : 0 ≤ t ∧ t ≤ 1) :
    first + t * (last - first) < 0 := by
  have bound := Box.coordinate_between (lower := min first last) (upper := max first last)
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩ ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ inside
  apply bound.2.trans_lt
  by_cases ordered : first ≤ last
  · exact (Basic.max_eq_right ordered).symm ▸ lastNegative
  · exact (Basic.max_eq_left (Arithmetic.lt_of_not_ge_direct ordered).le).symm ▸ firstNegative

/-- Two positive original endpoint values stay positive over their whole original edge. -/
private theorem positiveEdge {first last t : Rational}
    (firstPositive : 0 < first) (lastPositive : 0 < last) (inside : 0 ≤ t ∧ t ≤ 1) :
    0 < first + t * (last - first) :=
  let bound := Box.coordinate_between (lower := min first last) (upper := max first last)
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩ ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ inside
  (Basic.lt_min firstPositive lastPositive).trans_le bound.1

/-- Realize the exact retained trace port in its original quadrilateral.

The two chart coordinates construct the same original oriented fiber.
The affine zero clock supplies the actual original crossing, which
retains both the section equation and the seam equation.
-/
public def ofChart {values : Fin 4 → Rational} (cut : Quadrilateral values)
    (seam : Fin 4 → Rational) (coordinate : Canonical) (inside : Box.unit.Contains coordinate)
    (zero : (Trace.ofAffine values seam).level coordinate.re coordinate.im = 0) :
    LocatedPort coordinate values seam := by
  let firstUnit : 0 ≤ coordinate.re ∧ coordinate.re ≤ 1 := ⟨inside.1, inside.2.1⟩
  let lastUnit : 0 ≤ coordinate.im ∧ coordinate.im ≤ 1 := inside.2.2
  let fiber := fiberAt coordinate.re coordinate.im firstUnit lastUnit
  have reads := fiberAt_coordinates coordinate.re coordinate.im firstUnit lastUnit
  have negative : fiber.first.affine values < 0 := by
    rw [first_affine fiber values, reads.1]
    exact negativeEdge cut.negativeZero cut.negativeOne firstUnit
  have positive : 0 < fiber.last.affine values := by
    rw [last_affine fiber values, reads.2]
    exact positiveEdge cut.positiveTwo cut.positiveThree lastUnit
  let time := fiber.affineZero values
  have proper := fiber.affineZero_inside values negative positive
  let root := fiber.atTime time proper.1.le proper.2.le
  have sectionZero : root.affine values = 0 := fiber.affineZero_eval values negative positive
  let mixed := fiber.atTime_mixed proper.1 proper.2
  have seamZero : root.affine seam = 0 := by
    apply (Trace.level_zero_iff fiber values seam negative positive time proper.1.le proper.2.le sectionZero).mp
    rw [reads.1, reads.2]
    exact zero
  refine ⟨root, mixed, sectionZero, seamZero, ?_, ?_⟩
  · exact (fiber.atTime_fiber_weight proper.1 proper.2 1).1.trans reads.1
  · exact (fiber.atTime_fiber_weight proper.1 proper.2 3).2.trans reads.2

/-- A complementary mass is the affine reading of the corresponding original vertex indicator. -/
private theorem mass_affine (point : Barycentric) (label : Fin 4 → Bool) (side : Bool) :
    point.mass label side = point.affine (fun slot => if label slot = side then 1 else 0) := by
  apply sumFin_congr
  intro slot
  change (if label slot = side then point.weight slot else 0) =
    point.weight slot * (if label slot = side then 1 else 0)
  by_cases same : label slot = side
  · rw [ite_eq_left same, ite_eq_left same, mul_one]
  · rw [ite_eq_right same, ite_eq_right same, mul_zero]

/-- Undo the checked sign order before passing this port to an original tetrahedron's common face.

The exact original weights retain their two sign masses, their affine
section equation and their seam equation under the same original order.
-/
public def restore {coordinate : Canonical} {values seam : Fin 4 → Rational}
    (saved : LocatedPort coordinate values seam) (order : Bijection 4 4) :
    { original : Barycentric // original.Mixed (fun slot => labels (order.backward slot)) ∧
      original.affine (fun slot => values (order.backward slot)) = 0 ∧
      original.affine (fun slot => seam (order.backward slot)) = 0 } := by
  let original := saved.point.reindex order.reverse
  have affine (reading : Fin 4 → Rational) :
      original.affine (fun slot => reading (order.backward slot)) = saved.point.affine reading := by
    rw [saved.point.affine_restore order]
    apply sumFin_congr
    intro slot
    dsimp only
    rw [order.backward_forward]
  have mass (side : Bool) : original.mass (fun slot => labels (order.backward slot)) side =
      saved.point.mass labels side := by
    rw [mass_affine, mass_affine]
    exact affine (fun slot => if labels slot = side then 1 else 0)
  refine ⟨original, ⟨?_, ?_⟩, (affine values).trans saved.zero, (affine seam).trans saved.onSeam⟩
  · exact (mass false).symm ▸ saved.mixed.1
  · exact (mass true).symm ▸ saved.mixed.2

/-- Restoring the original order preserves the exact spatial position of the strip port. -/
public theorem restore_position {coordinate : Canonical} {values seam : Fin 4 → Rational}
    (saved : LocatedPort coordinate values seam) (order : Bijection 4 4) (vertices : Fin 4 → Vector3 Rational) :
    (saved.restore order).val.position vertices = saved.point.position (fun slot => vertices (order.forward slot)) :=
  saved.point.position_restore order vertices

end LocatedPort

variable {extent : Bounds} {depth : Nat}

/-- Read the exact original left port or retain a proof that it escapes the original unit chart. -/
public def inspectLeft {values : Fin 4 → Rational} (cut : Quadrilateral values) (seam : Fin 4 → Rational)
    {right : Trace} {crossing : Crossing (Trace.ofAffine values seam) right extent}
    (strip : Strip crossing depth) (upper : Bool) :
    Except (PLift (¬ Box.unit.Contains (strip.leftPort upper))) (LocatedPort (strip.leftPort upper) values seam) :=
  let point := strip.leftPort upper
  if inside : Box.unit.Contains point then
    .ok (LocatedPort.ofChart cut seam point inside (strip.leftPort_zero upper))
  else .error ⟨inside⟩

/-- Read the exact original right port or retain a proof that it escapes the original unit chart. -/
public def inspectRight {values : Fin 4 → Rational} (cut : Quadrilateral values) (seam : Fin 4 → Rational)
    {left : Trace} {crossing : Crossing left (Trace.ofAffine values seam) extent}
    (strip : Strip crossing depth) (upper : Bool) :
    Except (PLift (¬ Box.unit.Contains (strip.rightPort upper))) (LocatedPort (strip.rightPort upper) values seam) :=
  let point := strip.rightPort upper
  if inside : Box.unit.Contains point then
    .ok (LocatedPort.ofChart cut seam point inside (strip.rightPort_zero upper))
  else .error ⟨inside⟩

end Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing.Strip
