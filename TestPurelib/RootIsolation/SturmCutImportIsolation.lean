module

import Purelib.RootIsolation.Winding.BoxCut
import Purelib.Dynamics.Rational.PeriodicCuts
import Purelib.Polynomial.Piecewise

/-! Check the transitive imports of the finite cut, sign-table complex-box and periodic-point interfaces. -/

namespace TestPurelib.RootIsolation.SturmCutImportIsolation

run_cmd do
  let forbidden := ["Approximation", "Integration", "CCL", "Calculus", "CoherentRoot"]
  for mod in (← Lean.getEnv).allImportedModuleNames do
    let parts := mod.toString.splitOn "."
    if parts.head? == some "Purelib" && parts.any forbidden.contains then
      throwError "Finite root cuts import {mod}"

open Purelib.RootIsolation.Sturm Purelib.RootIsolation.Winding.BoxCut Purelib.Dynamics.Rational.PeriodicCuts in
private theorem interfaces : True := by
  let _ := @Cut.compare
  let _ := @Cut.compare_swap
  let _ := @Cut.SingletonCut.sameCut_of_refines
  let _ := @Cut.SingletonCut.atRational_multiplicity
  let _ := @buildSignTable
  let _ := @SignTable.covers_unique
  let _ := @SignTable.cuts_empty_iff
  let _ := @strict_rational_iff
  let _ := @build
  let _ := @Inventory.covers
  let _ := @toCoordinateCuts
  let _ := @SingletonBox.refineTo
  let _ := @SingletonBox.sameBoxDecide
  let _ := @SingletonBox.sameBox_iff_approaches
  let _ := @SingletonBox.sameBox_of_refines
  let _ := @SingletonBox.isZeroAt_self
  let _ := @SingletonBox.ofGaussian_isZeroAt_iff
  let _ := @SingletonBox.isZeroAt_spec.{0}
  let _ := @Purelib.Polynomial.Piecewise.morse_euler_piece
  let _ := @Purelib.Polynomial.Piecewise.PiecewisePoly.decideNonneg
  let _ := @Purelib.Polynomial.Piecewise.PiecewisePoly.brouwerDegree
  let _ := @Purelib.Polynomial.Piecewise.closedRayCrossingWinding
  trivial

end TestPurelib.RootIsolation.SturmCutImportIsolation
