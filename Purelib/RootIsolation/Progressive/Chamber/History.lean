module

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.RootIsolation.Progressive.Chamber.Basic
import Purelib.RootIsolation.Progressive.Chamber.State
public import Purelib.RootIsolation.Progressive.Chamber.State.Refinement
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! Finite continuation histories on certified simple-root chambers. -/

public section

open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Progressive.Chamber.History

open Purelib.Data.Gaussian

set_option genInjectivity false in
/-- A finite request history is the small-universe operational state exposed
to the generic CCL process.  Replaying it deterministically reconstructs the
proof-rich chamber state; the coefficient channels themselves remain fixed
parameters rather than data stored inside the process state. -/
inductive ChamberRequestHistory : Type
  /-- The initial chamber request, before any positive-width refinement. -/ | initial
  /-- Append a positive-width request to the exact preceding chamber history. -/ | refine (previous :
    ChamberRequestHistory) (epsilon : Fraction.Rational)
      (positive : 0 < epsilon)

constructive_injectivity ChamberRequestHistory

end Purelib.RootIsolation.Progressive.Chamber.History

namespace Purelib.RootIsolation.Progressive.Chamber.Basic.SimpleRootChamber

open Purelib.Data.Gaussian

/-- Deterministically replay a finite request history through the certified
controller. -/
@[expose] def run
    {reference : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable} (chamber :
      Progressive.Chamber.Basic.SimpleRootChamber reference) :
    Progressive.Chamber.History.ChamberRequestHistory → Progressive.Chamber.State.ChamberContinuationState chamber
  | .initial => Progressive.Chamber.State.ChamberContinuationState.initial chamber
  | .refine previous epsilon positive =>
      (chamber.run previous).next epsilon positive

end Purelib.RootIsolation.Progressive.Chamber.Basic.SimpleRootChamber

end
