module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison

/-! Ordinary-import checks of the independently requested reachable source banks. -/

namespace TestPurelib.Geometry.MappedBoxSourceAreaRefinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison.Refined

private def first (cell : Fin 2) := request cell (initial cell) 1 (by decide)

private def later (cell : Fin 2) := request cell (first cell).last (1 / 2) (by decide)

example (cell : Fin 2) : (first cell).first = initial cell := (first cell).first_original

example (cell : Fin 2) : (later cell).first = (first cell).last := (later cell).first_original

example (cell : Fin 2) : (later cell).last.val.bank.bound.width < (1 / 2 : Rational) :=
  (later cell).accurate

example (cell : Fin 2) := table_original cell (later cell).last (1 / 3) (by decide)

example (cell : Fin 2) := model_payment cell (later cell).last (1 / 3) (by decide)

example (cell : Fin 2) := physical_payment cell (later cell).last

example (cell : Fin 2) := moment_residuals cell (later cell).last (1 / 3) (by decide)

example (cell : Fin 2) := prepared_sample_moments cell (later cell).last (1 / 3) (by decide)

example (cell : Fin 2) := reading_sample_moments cell (later cell).last (1 / 3) (1 / 5) (by decide) (by decide)

example (cell : Fin 2) := reading_residuals cell (later cell).last (1 / 3) (1 / 5) (by decide) (by decide)

example (cell : Fin 2) := reading_signed_error cell (later cell).last (1 / 3) (1 / 5) (by decide) (by decide)

example (cell : Fin 2) := output_signed_error cell (later cell).last (1 / 3) (1 / 5) (by decide) (by decide)

example (cell : Fin 2) : (preparation cell (later cell).last (1 / 3) (by decide)).radiusSq < (1 / 3 : Rational) :=
  preparation_accurate cell (later cell).last (1 / 3) (by decide)

example (cell : Fin 2) : (outputBall cell (1 / 5) (by decide)).radiusSq < (1 / 5 : Rational) :=
  outputBall_accurate cell (1 / 5) (by decide)

private def observed (cell : Fin 2) :=
  requested cell (later cell).last (1 / 4) (1 / 3) (1 / 5) (by decide) (by decide) (by decide)

example (cell : Fin 2) : (observed cell).1.first = (later cell).last := (observed cell).1.first_original

example (cell : Fin 2) : (observed cell).1.last.val.bank.bound.width < (1 / 4 : Rational) :=
  requested_width cell (later cell).last (1 / 4) (1 / 3) (1 / 5) (by decide) (by decide) (by decide)

example (cell : Fin 2) :=
  requested_signed_error cell (later cell).last (1 / 4) (1 / 3) (1 / 5) (by decide) (by decide) (by decide)

end TestPurelib.Geometry.MappedBoxSourceAreaRefinement
