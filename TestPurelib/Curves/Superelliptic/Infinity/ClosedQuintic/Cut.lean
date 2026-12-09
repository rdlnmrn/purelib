module

public import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Fixture
public import Purelib.Curves.Superelliptic.Branches.Attachment.Cut
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend

/-! # The original finite and closed cuts of the retained quintic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars

/-- The original finite quintic cut consumes the same coordinates and both actual contact banks. -/
@[expose] public def finiteCut :=
  Caps.prepareCut capped.attachment.1.val fineCoordinates fineInternal fineLocations fineContacts

/-- The retained closed quintic cut appends its actual infinity disk to the same finite cut. -/
@[expose] public def closedCut := perimeter.prepareClosedCut closed fineCoordinates finiteCut.2

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic
