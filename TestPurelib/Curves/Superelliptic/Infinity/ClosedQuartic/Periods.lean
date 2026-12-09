module

-- The original fixture and cut bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cut
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cycles
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Periods
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

/-! # Both signed periods of one retained closed quartic observation -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)

/-- The same selected quartic cut reads both original handle rows at one observation.

The sample retains the original finite and infinity corner banks. All
saved pivot positions use the same sample, with the A sign built into the
first chain.
-/
private theorem closed_quartic_observed_periods
    {finiteValues : Fin capped.attachment.1.val.2.2.2.attachment.triangles.length → PrimitiveValues 3}
    {diskValues : (component : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get component).1.length → PrimitiveValues 3}
    (sample : CachedSample closedCut.2.patch (closed.2.val.cornerValues finiteValues diskValues))
    (index : Fin selectedCycles.2.1.2.pivots.length) :
    (sample.sampleClosedCutPeriods selectedCycles).val index =
      (((selectedCycles.2.2.handle index).1.increment sample.energyValues).right,
        ((selectedCycles.2.2.handle index).2.increment sample.energyValues).right) :=
  (sample.sampleClosedCutPeriods selectedCycles).property index

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
