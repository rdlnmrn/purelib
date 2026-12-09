module

public import Purelib.Polynomial.Geometry.Grid.Punctures
public import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Tactic.Ring

/-!
# Exact boundary accounting of an ordered punctured grid

The original cell spine retains every ordinary-face and branch-hole
occurrence. Their signed scalar boundary sums read back the same full
grid perimeter through its exact adjacent-edge cancellation.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.Punctures.Split

open Purelib.Data
open Purelib.Polynomial

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Purelib.Geometry.Rational.Box} {Regular Hole : Type}
  {regularCell : Regular → ClearGrid.Cell polynomial ambient}
  {holeCell : Hole → ClearGrid.Cell polynomial ambient}

/-- The retained ordinary-face and hole sums account for every original cell occurrence with its exact value. -/
theorem sum_eq (value : ClearGrid.Cell polynomial ambient → Gaussian.Basic.Canonical) :
    ∀ {cells : List (ClearGrid.Cell polynomial ambient)} (split : Split regularCell holeCell cells),
    CellBoundary.sumValues (fun face => value (regularCell face)) split.regulars +
      CellBoundary.sumValues (fun hole => value (holeCell hole)) split.holes = CellBoundary.sumValues value cells
  | _, .nil => by change (0 : Gaussian.Basic.Canonical) + 0 = 0; ring1
  | _, .regular face tail => by
      change (value (regularCell face) + CellBoundary.sumValues (fun face => value (regularCell face)) tail.regulars) +
        CellBoundary.sumValues (fun hole => value (holeCell hole)) tail.holes =
          value (regularCell face) + CellBoundary.sumValues value _
      rw [add_assoc, sum_eq value tail]
  | _, .hole face tail => by
      change CellBoundary.sumValues (fun face => value (regularCell face)) tail.regulars +
        (value (holeCell face) + CellBoundary.sumValues (fun hole => value (holeCell hole)) tail.holes) =
          value (holeCell face) + CellBoundary.sumValues value _
      rw [← sum_eq value tail]
      ring1

/-- The complete original ordinary and removed cell boundaries together read the same retained grid perimeter. -/
theorem boundary_balance {grid : ClearGrid polynomial ambient}
    (split : Split regularCell holeCell grid.cells) (values : CellBoundary.EdgeValues) :
    CellBoundary.sumValues (fun face => values.cellBoundary (regularCell face)) split.regulars +
      CellBoundary.sumValues (fun hole => values.cellBoundary (holeCell hole)) split.holes = values.perimeter grid :=
  (sum_eq values.cellBoundary split).trans (values.sum_cells_eq_perimeter grid)

end Purelib.Polynomial.Geometry.Grid.Punctures.Split
