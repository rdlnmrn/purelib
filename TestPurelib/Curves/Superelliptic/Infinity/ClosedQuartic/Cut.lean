module

public import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
public import Purelib.Curves.Superelliptic.Branches.Attachment.Cut
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend

/-! # The original finite and closed cuts of the retained quartic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars

/-- The original finite quartic cut consumes the same coordinates and both actual contact banks. -/
@[expose] public def finiteCut :=
  Caps.prepareCut capped.attachment.1.val fineCoordinates fineInternal fineLocations fineContacts

/-- The retained closed quartic cut appends its actual infinity disk to the same finite cut. -/
@[expose] public def closedCut := perimeter.prepareClosedCut closed fineCoordinates finiteCut.2

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
