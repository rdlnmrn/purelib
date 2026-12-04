module

import Purelib.Curves.Legendre.Paths.AffineLeg
import Purelib.Curves.Legendre.Paths.AffineLeg.Projection
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic

/-! # Exact whole-leg Legendre clearance, collision and projected crossing regressions -/

namespace TestPurelib.Curves.Legendre.Paths.AffineLeg

open Purelib.Curves.Legendre
open Paths.AffineLeg.Projection (Events)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Execute whole-leg clearance, collision and projected crossing checks on fixed original Legendre inputs. -/
public def run : IO Unit := do
  let origin : Canonical := ⟨0, 0⟩
  let diagonal : Canonical := ⟨2, 2⟩
  match Paths.AffineLeg.check origin diagonal with
  | .inr (.inl hit) =>
    unless decide (hit.val = 0) do throw (IO.userError "original zero endpoint was not retained")
  | _ => throw (IO.userError "singular affine endpoint was admitted")
  match Paths.AffineLeg.check ⟨-1, -1⟩ ⟨1, 1⟩ with
  | .inr (.inl hit) =>
    unless decide (hit.val = 1 / 2) do throw (IO.userError "wrong interior zero collision")
  | _ => throw (IO.userError "interior zero collision was not retained")
  match Paths.AffineLeg.check ⟨0, -1⟩ ⟨2, 1⟩ with
  | .inr (.inr hit) =>
    unless decide (hit.val = 1 / 2) do throw (IO.userError "wrong interior one collision")
  | _ => throw (IO.userError "interior one collision was not retained")
  match Paths.AffineLeg.check ⟨-1, -1⟩ ⟨2, 3⟩ with
  | .inl safe =>
    unless decide (safe.1.val.parameter = 7 / 25 ∧ safe.1.val.distanceSq = 1 / 25 ∧
        safe.2.val.parameter = 2 / 5 ∧ safe.2.val.distanceSq = 1) do
      throw (IO.userError "wrong positive clearance for the original diagonal")
  | _ => throw (IO.userError "regular diagonal was rejected")
  match Paths.AffineLeg.check ⟨2, 3⟩ ⟨-1, -1⟩ with
  | .inl safe =>
    unless decide (safe.1.val.parameter = 18 / 25 ∧ safe.1.val.distanceSq = 1 / 25) do
      throw (IO.userError "reversal failed to retain complementary parameter and distance")
  | _ => throw (IO.userError "regular reverse diagonal was rejected")
  match Paths.AffineLeg.check ⟨-1, -1⟩ ⟨2, 1⟩ with
  | .inl safe =>
    let projected := Events.ofSafe safe
    unless decide (projected.1 = 7) do throw (IO.userError "wrong common diagonal chart")
    match projected.2 with
    | (.inl zero, .inl one) =>
      unless decide (zero.time = 8 / 17 ∧ one.time = 9 / 17) do
        throw (IO.userError "wrong original affine crossing times")
      let signedWord := (projected.2.word safe).map (fun crossing => (crossing.index.val, crossing.sign.weight))
      unless decide (signedWord = [(0, 1), (1, -1)]) do
        throw (IO.userError "wrong ordered signed affine crossings")
    | _ => throw (IO.userError "a fixed diagonal crossing was discarded")
  | _ => throw (IO.userError "regular crossing diagonal was rejected")
  match Paths.AffineLeg.check ⟨0, 1⟩ ⟨0, 1⟩ with
  | .inl safe =>
    unless decide (safe.1.val.parameter = 0 ∧ safe.1.val.distanceSq = 1 ∧ safe.2.val.distanceSq = 2) do
      throw (IO.userError "wrong stationary clearance")
    let projected := Events.ofSafe safe
    unless decide (projected.1 = 3) do throw (IO.userError "stationary vertex tie was not resolved")
    match projected.2 with
    | (.inr zero, .inr one) =>
      unless decide (zero.val = 3 ∧ one.val = 2 ∧ (projected.2.word safe).isEmpty = true) do
        throw (IO.userError "wrong stationary projection gaps")
    | _ => throw (IO.userError "stationary projection produced a false crossing")
  | _ => throw (IO.userError "regular stationary leg was rejected")

end TestPurelib.Curves.Legendre.Paths.AffineLeg
