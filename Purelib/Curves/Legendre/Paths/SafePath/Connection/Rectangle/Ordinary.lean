module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Boundary.Orientation
public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement.Multiple
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Gaussian.Norm.Successive

/-! # Comparison with the actual ordinary safe-path preparation of a rectangle boundary -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft upperRight)
open Purelib.LinearAlgebra.Gaussian

/-- The ordinary original path retains the two exact boundary axes and their supplied clearances. -/
@[expose] def boundaryPath (box : Box) (horizontalFirst : Bool)
    (leading : AxisSegment.Safe (boundaryAxis box horizontalFirst false))
    (trailing : AxisSegment.Safe (boundaryAxis box horizontalFirst true)) :
    SafePath (lowerLeft box) (upperRight box) :=
  .cons (boundaryAxis box horizontalFirst false) leading
    (.cons (boundaryAxis box horizontalFirst true) trailing (.nil (upperRight box)))

namespace Orientation

/-- The actual signed ordinary path endpoint is the retained endpoint of its actual trailing axis. -/
private theorem boundaryPath_value {orientation : Orientation} {box : Box} {horizontalFirst : Bool}
    {leading : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst false)}
    {trailing : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst true)}
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (ordinary : (orientation.boundaryPath box horizontalFirst leading trailing).ConnectionPreparation
      refinement positive initial) : ordinary.value = ordinary.tail.head.value :=
  (ConnectionPreparation.cons_value ordinary).trans
    ((ConnectionPreparation.cons_value ordinary.tail).trans (ConnectionPreparation.nil_value ordinary.tail.tail))

/-- An original signed boundary compares with the terminal cache of its other preparation.

Both preparations keep their original axes, grids and clearances. The
first axis refinement comparison supplies the entering error paid by the
matched trailing grid.
-/
theorem ordinary_to_preparations_le {box : Box} {orientation : Orientation} {horizontalFirst : Bool}
    {leadingSafe : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst false)}
    {trailingSafe : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst true)}
    {refinement firstRefinement lastRefinement : Nat} {positive : 0 < refinement}
    {initial : Vec Canonical 2}
    (ordinary : (orientation.boundaryPath box horizontalFirst leadingSafe trailingSafe).ConnectionPreparation
      refinement positive initial)
    (leading : leadingSafe.ConnectionPreparation firstRefinement initial)
    (trailing : trailingSafe.ConnectionPreparation lastRefinement leading.value)
    (firstPositive : 0 < firstRefinement) (lastPositive : 0 < lastRefinement) :
    let firstScale := Euler.endpointScale ordinary.head.coarse ordinary.head.refinementFactor
    let lastScale := Euler.endpointScale ordinary.tail.head.coarse ordinary.tail.head.refinementFactor
    Norm.vector (zipWith (· - ·) ordinary.value trailing.value) ≤
      2 * (2 * (lastScale / (refinement : Rational) + lastScale / (lastRefinement : Rational)) +
        trailing.amplification * (2 * (firstScale / (refinement : Rational) +
          firstScale / (firstRefinement : Rational)))) := by
  let replaced := trailingSafe.prepareConnectionFromCoarse ⟨trailing.coarse, trailing.coarse_eq⟩
    lastRefinement lastPositive ordinary.head.value
  have coarse : replaced.coarse = trailing.coarse := replaced.coarse_eq.trans trailing.coarse_eq.symm
  have growth : replaced.amplification = trailing.amplification := by
    unfold AxisSegment.Safe.ConnectionPreparation.amplification
    rw [coarse]
  have headPaid := ordinary.head.value_difference_le positive leading firstPositive
  have tailPaid := ordinary.tail.head.value_difference_le positive replaced lastPositive
  have transported := replaced.difference_le_amplification lastPositive trailing
  rw [growth] at transported
  have propagated := transported.trans (mul_le_mul_of_nonneg_left_direct headPaid trailing.amplification_nonnegative)
  rw [boundaryPath_value ordinary]
  exact (Norm.vector_sub_le_via ordinary.tail.head.value replaced.value trailing.value).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct tailPaid propagated) (by decide +kernel))

end Orientation

/-- The actual ordinary path endpoint is the retained endpoint of its actual trailing axis. -/
theorem boundaryPath_value {box : Box} {horizontalFirst : Bool}
    {leading : AxisSegment.Safe (boundaryAxis box horizontalFirst false)}
    {trailing : AxisSegment.Safe (boundaryAxis box horizontalFirst true)}
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (ordinary : (boundaryPath box horizontalFirst leading trailing).ConnectionPreparation
      refinement positive initial) : ordinary.value = ordinary.tail.head.value :=
  Orientation.boundaryPath_value (orientation := Orientation.increasing) ordinary

/-- The increasing boundary on its matched square grid obeys the ordinary refinement bound. -/
theorem ordinary_value_difference_le {box : Box} {horizontalFirst : Bool}
    {leadingSafe : AxisSegment.Safe (boundaryAxis box horizontalFirst false)}
    {trailingSafe : AxisSegment.Safe (boundaryAxis box horizontalFirst true)}
    {refinement count firstRefinement lastRefinement : Nat} {positive : 0 < refinement}
    {initial : Vec Canonical 2}
    (ordinary : (boundaryPath box horizontalFirst leadingSafe trailingSafe).ConnectionPreparation
      refinement positive initial)
    (leading : leadingSafe.ConnectionPreparation firstRefinement initial)
    (trailing : trailingSafe.ConnectionPreparation lastRefinement leading.value)
    (firstPositive : 0 < firstRefinement) (lastPositive : 0 < lastRefinement)
    (firstCount : leading.count = count) (lastCount : trailing.count = count) :
    let firstScale := Euler.endpointScale ordinary.head.coarse ordinary.head.refinementFactor
    let lastScale := Euler.endpointScale ordinary.tail.head.coarse ordinary.tail.head.refinementFactor
    Norm.vector (zipWith (· - ·) ordinary.value (endpoint box (boundaryRoute count horizontalFirst) initial)) ≤
      2 * (2 * (lastScale / (refinement : Rational) + lastScale / (lastRefinement : Rational)) +
        trailing.amplification * (2 * (firstScale / (refinement : Rational) +
          firstScale / (firstRefinement : Rational)))) := by
  have rectangleCountPositive := firstCount ▸ leading.count_positive
  rw [boundaryEndpoint_eq_preparations rectangleCountPositive horizontalFirst initial
    leading trailing firstCount lastCount]
  exact Orientation.ordinary_to_preparations_le (orientation := Orientation.increasing)
    ordinary leading trailing firstPositive lastPositive

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
