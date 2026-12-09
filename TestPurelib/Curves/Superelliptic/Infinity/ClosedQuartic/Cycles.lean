module

public import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word.Cycles
public import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
public import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cut

/-! # Normalized signed cycle rows of the original quartic cut -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

/-- Prepare the normalized cycle rows on the same retained quartic cut. -/
@[expose] public def selectedCycles := perimeter.prepareCutCycles closed fineCoordinates closedCut.2

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
