module

public import Purelib.Integration.Cell.Process
public import Purelib.Approximation.Bound.CCL
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.Rat.Interval.Basic

/-! # Persistent real-axis CCL readings of integration frontiers -/

namespace Purelib.Integration.IntegrationProcess

open Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic (ChannelCursor)
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat

variable {α : Type} (process : IntegrationProcess α)
    (bounds : process.State → Interval)
    (original : ∀ state, bounds state = integralBound (process.frontier state))

/-- Read the cached integration bounds as a real CCL channel rooted at the original frontier state.

The supplied bounds are used directly at each request. Overlap is certified on the mathematical frontiers
and transferred through their cache equations. -/
@[expose] public def cursorOfBounds (overlap : process.toBoundProcess.Coherent) (state : process.State) :
    ChannelCursor :=
  let cachedOverlap (left right : process.State) : (bounds left).Overlaps (bounds right) := by
    rw [original left, original right]
    exact overlap left right
  (process.toBoundProcessOfBounds bounds original).toChannelCursor cachedOverlap state

/-- A Gaussian accuracy request on the cached channel refines the exact original integration frontier
and pays the selected rational width on that resulting state. -/
public theorem cursorOfBounds_refines (overlap : process.toBoundProcess.Coherent) (state : process.State)
    (target : Fraction.Rational) (positive : 0 < target) :
    let channel := (process.cursorOfBounds bounds original overlap state).channel.name.process
    let next := channel.refine state target positive
    IntegrationFrontierRefines (process.frontier next) (process.frontier state) ∧
      (bounds next).width < Square.gapTarget target := by
  exact ⟨process.request_refines state _ (Square.gapTarget_pos positive),
    (process.toBoundProcessOfBounds bounds original).accurate state _ (Square.gapTarget_pos positive)⟩

end Purelib.Integration.IntegrationProcess
