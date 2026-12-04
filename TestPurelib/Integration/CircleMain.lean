module

import Init.System.IOError
import TestPurelib.Integration.Circle

/-- Execute the retained circle comparison or the bounded dyadic parameter readback. -/
public def main (arguments : List String) : IO Unit :=
  match arguments with
  | [] => TestPurelib.Integration.Circle.checkClosedPrimitive
  | ["--dyadic-prefix"] => TestPurelib.Integration.Circle.checkDyadicPrefix
  | _ => throw (IO.userError "usage: circle_integration_harness [--dyadic-prefix]")
