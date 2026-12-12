module

import TestPurelib.Polynomial.Winding.Circle
import TestPurelib.Polynomial.Laurent.Circle
import TestPurelib.Polynomial.Laurent.Circle.Product
import TestPurelib.Polynomial.Laurent.Circle.Deformation
import TestPurelib.Polynomial.Laurent.Circle.Transport
import TestPurelib.Polynomial.Laurent.Toeplitz
import TestPurelib.Polynomial.Laurent.Toeplitz.Product
import TestPurelib.Polynomial.Laurent.Toeplitz.Transport
import TestPurelib.Polynomial.Laurent.Toeplitz.Deformation
import TestPurelib.Polynomial.Laurent.Toeplitz.Shift
import TestPurelib.Polynomial.Laurent.Toeplitz.SmallMargin
import TestPurelib.Polynomial.Laurent.Toeplitz.Recovery
import TestPurelib.Polynomial.Recurrence.Mode.Inverse
import TestPurelib.LinearAlgebra.Matrix.Reading
import TestPurelib.Roots.Multiplicity.Circle
import TestPurelib.Roots.Multiplicity.Circle.Checkpoint
import TestPurelib.Roots.Multiplicity.Circle.Radial.Owners
import TestPurelib.Roots.Multiplicity.Circle.Radial.Boundary
import TestPurelib.Roots.Multiplicity.Circle.Radial.Reading.Factor
import TestPurelib.Roots.Multiplicity.Circle.Radial.Reading.Family
import TestPurelib.Roots.Multiplicity.Circle.Radial.Reading.Bank
import TestPurelib.Roots.Multiplicity.Circle.Radial.Recurrence
import TestPurelib.Roots.Multiplicity.Circle.Radial.Recurrence.Combination
import TestPurelib.Roots.Multiplicity.Circle.Radial.Recurrence.Selection
import TestPurelib.RationalFunctions.Winding.Circle
import TestPurelib.Polynomial.Dense.Gaussian.Multiplicity.Roots.Stages
import TestPurelib.Polynomial.Dense.Gaussian.Multiplicity.Roots.Stages.Reading
import TestPurelib.Polynomial.Dense.Gaussian.Multiplicity.Roots.Stages.Source
import TestPurelib.Polynomial.Dense.Roots.Tower.Leading
import TestPurelib.Polynomial.Dense.Cyclic.Observation

/-!
# Linked complete rational-circle regression groups

The default run executes every circle boundary, radial inventory, quotient,
original Laurent winding/deformation, exact factor-bank and checked higher-degree construction group.
Individual selectors allow one completed group to be retained without repeating
another group while checking the same executable.
-/

open TestPurelib.Roots.Multiplicity
open TestPurelib.Polynomial

/-- Execute one independent complete rational-circle regression group. -/
private def runCase (inputControl : WindingCheckpoint.Control IO) (name : String) : IO Unit :=
  match name with
  | "polynomial" => Winding.Circle.run
  | "inventory" => Circle.run
  | "quotient" => TestPurelib.RationalFunctions.Winding.Circle.run
  | "laurent" => Laurent.Circle.run
  | "laurent-product" => Laurent.Circle.Product.run
  | "laurent-transport" => Laurent.Circle.Transport.run
  | "toeplitz" => Laurent.Toeplitz.run
  | "toeplitz-product" => Laurent.Toeplitz.Product.run
  | "toeplitz-transport" => Laurent.Toeplitz.Transport.run
  | "toeplitz-deformation" => Laurent.Toeplitz.Deformation.run
  | "toeplitz-shift" => Laurent.Toeplitz.Shift.run
  | "toeplitz-small-margin" => Laurent.Toeplitz.SmallMargin.run
  | "toeplitz-recovery" => Laurent.Toeplitz.Recovery.run
  | "factor-bank" => Dense.Gaussian.Multiplicity.Roots.Stages.run
  | "stages-reading" => Dense.Gaussian.Multiplicity.Roots.Stages.Reading.run
  | "stages-source" => Dense.Gaussian.Multiplicity.Roots.Stages.Source.run
  | "tower-leading" => Dense.Roots.Tower.Leading.run
  | "generator-cache" => Dense.Cyclic.Observation.run
  | "owners" => Circle.Radial.Owners.run
  | "boundary" => Circle.Radial.Boundary.run
  | "factor-reading" => Circle.Radial.Reading.Factor.run
  | "family-reading" => Circle.Radial.Reading.Family.run
  | "bank-reading" => Circle.Radial.Reading.Bank.run
  | "positive-recurrence" => Circle.Radial.Recurrence.run
  | "combination" => Circle.Radial.Recurrence.Combination.run
  | "selection" => Circle.Radial.Recurrence.Selection.run
  | "inverse-mode" => Recurrence.Mode.Inverse.run
  | "matrix-reading" => TestPurelib.LinearAlgebra.Matrix.Reading.run
  | "laurent-deformation" => Laurent.Circle.Deformation.run
  | "higher" => Circle.Checkpoint.run inputControl ".lake/circle-inventory-checkpoints/default"
  | _ => throw (IO.userError "unknown complete rational-circle regression group")

/-- Execute all retained complete-boundary and independent-winding groups. -/
private def runAll (inputControl : WindingCheckpoint.Control IO) : IO Unit := do
  runCase inputControl "polynomial"
  runCase inputControl "inventory"
  runCase inputControl "quotient"
  runCase inputControl "laurent"
  runCase inputControl "laurent-product"
  runCase inputControl "laurent-transport"
  runCase inputControl "toeplitz"
  runCase inputControl "toeplitz-product"
  runCase inputControl "toeplitz-transport"
  runCase inputControl "toeplitz-deformation"
  runCase inputControl "toeplitz-shift"
  runCase inputControl "toeplitz-small-margin"
  runCase inputControl "toeplitz-recovery"
  runCase inputControl "factor-bank"
  runCase inputControl "stages-reading"
  runCase inputControl "stages-source"
  runCase inputControl "tower-leading"
  runCase inputControl "generator-cache"
  runCase inputControl "owners"
  runCase inputControl "boundary"
  runCase inputControl "factor-reading"
  runCase inputControl "family-reading"
  runCase inputControl "bank-reading"
  runCase inputControl "positive-recurrence"
  runCase inputControl "combination"
  runCase inputControl "selection"
  runCase inputControl "inverse-mode"
  runCase inputControl "matrix-reading"
  runCase inputControl "laurent-deformation"
  runCase inputControl "higher"

/-- Run every linked circle regression or one explicitly selected independent group. -/
public unsafe def main (arguments : List String) : IO Unit :=
  match arguments with
  | [] => runAll (WindingCheckpoint.Control.standardIO false (pure ()) none)
  | ["--case", name] => runCase (WindingCheckpoint.Control.standardIO false (pure ()) none) name
  | ["--checkpoint", directory, mode] =>
      Circle.Checkpoint.run (WindingCheckpoint.Control.standardIO false (pure ()) none) directory mode
  | _ => throw (IO.userError
      "expected --case polynomial|inventory|quotient|laurent|laurent-product|laurent-transport|\
        toeplitz|toeplitz-product|toeplitz-transport|toeplitz-deformation|toeplitz-shift|toeplitz-small-margin|\
        toeplitz-recovery|\
        factor-bank|stages-reading|stages-source|tower-leading|generator-cache|owners|boundary|\
        factor-reading|family-reading|bank-reading|positive-recurrence|combination|selection|\
        inverse-mode|matrix-reading|\
        laurent-deformation|higher, \
        --checkpoint DIR MODE, or no arguments")
