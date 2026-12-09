module

import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Rim.Parameters
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # Read both original closed cubic rim clocks at a native stage -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

/-- Both original signed clock readings lie in their one retained primitive Model at the requested stage. -/
private def cubicDiskRimStage (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) (stage : Nat) :
    {value : Canonical // (reciprocal.seed (attachedMatch.val.forward component)).domain.Contains value} ×
      {value : Canonical // (reciprocal.seed (attachedMatch.val.forward component)).domain.Contains value} :=
  let original := cubicRimParameters component position
  ⟨original.2.2.2.1.read stage, original.2.2.2.2.read stage⟩

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
