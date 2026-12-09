module

import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment
import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.Inspection

/-! # Native physical crop and original-programme comparison -/

namespace TestPurelib.Curves.Legendre.Degeneration.PhysicalPaymentMain

open Purelib.Examples.Curves.Legendre.Degeneration

/-- Execute one retained site-zero circuit-gap comparison. -/
public def run : IO Unit :=
  PhysicalPayment.run 0

/-- Execute the checked third row on the original site-zero grid. -/
public def runThirdRow : IO Unit :=
  PhysicalPayment.inspectThirdRow

/-- Check the first original edge's coarser dyadic movement condition. -/
public def runFirstEdgeFit : IO Unit :=
  PhysicalPayment.inspectFirstEdgeFit

/-- Attempt and classify the original first edge. -/
public def runFirstEdgeRow : IO Unit :=
  PhysicalPayment.inspectFirstEdgeRow

/-- Advance the first child at the original edge's certified full safety depth. -/
public def runFirstSafeChild : IO Unit :=
  PhysicalPayment.inspectFirstSafeChild

/-- Retain two consecutive children at the original edge's full safety depth. -/
public def runFirstTwoSafeChildren : IO Unit :=
  PhysicalPayment.inspectFirstTwoSafeChildren

/-- Check the first movement-depth request after the retained two-step continuation. -/
public def runFirstCoarseAfterTwo : IO Unit :=
  PhysicalPayment.inspectFirstCoarseAfterTwo

end TestPurelib.Curves.Legendre.Degeneration.PhysicalPaymentMain
