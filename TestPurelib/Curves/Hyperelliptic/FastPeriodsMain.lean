module

import Purelib.Examples.Curves.Hyperelliptic.Periods.Computational
import TestPurelib.Curves.Hyperelliptic.FastPeriods
import Init.Prelude
import Init.System.IO
import Init.System.IOError

open Purelib.Examples.Curves.Hyperelliptic.Periods.Computational
open TestPurelib.Curves.Hyperelliptic.FastPeriods

public section

/-- Run one named check mode for the fast Riemann period regression. -/
private def runMode : String → IO Unit
  | "obstructions" =>
      if !compiledObstructionChecksPassed then
        throw (IO.userError "compiled fast Riemann period obstruction checks failed")
      else pure ()
  | "quartic" =>
      if !quarticCheckPassed () then
        throw (IO.userError "compiled fast Riemann period regression failed on quartic")
      else pure ()
  | "quintic" =>
      if !quinticCheckPassed () then
        throw (IO.userError "compiled fast Riemann period regression failed on quintic")
      else pure ()
  | "sextic" =>
      if !sexticCheckPassed () then
        throw (IO.userError "compiled fast Riemann period regression failed on sextic")
      else pure ()
  | "septic" =>
      if !septicCheckPassed () then
        throw (IO.userError "compiled fast Riemann period regression failed on septic")
      else pure ()
  | _ =>
      throw (IO.userError "expected no arguments or one of: obstructions, quartic, quintic, sextic, septic")

/-- Run one named curve/obstruction check or all checks when no arguments are supplied. -/
def run : List String → IO Unit
  | [] => do
      runMode "obstructions"
      runMode "quartic"
      runMode "quintic"
      runMode "sextic"
      runMode "septic"
  | [mode] => runMode mode
  | _ =>
      throw (IO.userError "expected no arguments or one of: obstructions, quartic, quintic, sextic, septic")

/-- Execute compiled obstruction checks and certified fast Riemann period computations with exact
cyclotomic cross-checks for quartic, quintic, sextic, and septic hyperelliptic curves. -/
def main (arguments : List String) : IO Unit :=
  run arguments
