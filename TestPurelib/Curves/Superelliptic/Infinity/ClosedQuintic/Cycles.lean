module

public import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word.Cycles
public import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Fixture
public import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Cut

/-! # Normalized signed cycle rows of the original quintic cut -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic

/-- Prepare the normalized cycle rows on the same retained quintic cut. -/
@[expose] public def selectedCycles := perimeter.prepareCutCycles closed fineCoordinates closedCut.2

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic
