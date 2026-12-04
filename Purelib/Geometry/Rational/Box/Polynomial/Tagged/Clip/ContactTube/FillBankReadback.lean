module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
public import Purelib.Data.Fin.Check
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Read the original ready dyadic fill windows and cancel their internal cuts -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (ofFn_succ)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock} {depth : Nat}

/-- A finite filling retains the original area clock in either admitted length case. -/
@[expose] public def FillingCheck.clock? {clockDepth : Nat} :
    FillingCheck piece clockDepth rootDepth → Option (PLift piece.Clock)
  | .ready clock _ | .stationary clock _ => some ⟨clock⟩
  | .orderUnresolved _ | .extentUnresolved _ => none

/-- The original finite attempt retained a filled window at its own actual size and knot checks. -/
public def WindowCheck.Ready {window : Bounds} : WindowCheck piece window rootDepth → Prop
  | .ready _ => True
  | .unresolvedFirst .. | .unresolvedLast .. => False

/-- Inspect only the original finite window outcome to decide whether it retained a filled chart. -/
private def WindowCheck.readyDecidable {window : Bounds} (observed : WindowCheck piece window rootDepth) :
    Decidable observed.Ready :=
  match observed with
  | .ready _ => isTrue True.intro
  | .unresolvedFirst .. | .unresolvedLast .. => isFalse (fun rejected => rejected)

namespace WindowBank

variable (bank : WindowBank piece clock depth rootDepth)

/-- Check all original windows in finite order and retain the bounded index of any unresolved one. -/
public def checkReady : Check (fun index => (bank.windows.get index).Ready) :=
  @Check.check _ (fun index => (bank.windows.get index).Ready) (fun index => (bank.windows.get index).readyDecidable)

/-- Read a complete window back from its certified original bank outcome, with no reconstruction. -/
public def windowAt (index : Fin (2 ^ depth)) (ready : (bank.windows.get index).Ready) :
    {saved : FilledWindow piece (ClockCell.dyadicPart (clock.span piece) depth index) rootDepth //
      bank.windows.get index = .ready saved} :=
  match bank.windows.get index, ready with
  | .ready saved, _ => ⟨saved, rfl⟩
  | .unresolvedFirst .., absent | .unresolvedLast .., absent => False.elim absent

/-- Opposite successive original readings leave only the first entrance and last exit. -/
private theorem cut_telescope : ∀ count : Nat, ∀ entry exit : Fin (count + 1) → Rational,
    (∀ index : Fin count, exit index.castSucc + entry index.succ = 0) →
    (List.ofFn fun index => entry index + exit index).sum = entry 0 + exit (Fin.last count)
  | 0, entry, exit, _ => by
    rw [ofFn_succ]
    change entry 0 + exit 0 + 0 = entry 0 + exit (Fin.last 0)
    have last : Fin.last 0 = 0 := Fin.ext rfl
    rw [last]
    ring1
  | count + 1, entry, exit, adjacent => by
    rw [ofFn_succ]
    change (entry 0 + exit 0) + (List.ofFn fun index => entry index.succ + exit index.succ).sum = _
    have tail := cut_telescope count (fun index => entry index.succ) (fun index => exit index.succ) (fun index => by
      have near := adjacent index.succ
      have first : index.castSucc.succ = index.succ.castSucc := Fin.ext rfl
      rw [first]
      exact near)
    rw [tail]
    have initial := adjacent 0
    change exit 0 + entry (0 : Fin (count + 1)).succ = 0 at initial
    have final : (Fin.last count).succ = Fin.last (count + 1) := rfl
    rw [final]
    calc
      _ = entry 0 + exit (Fin.last (count + 1)) + (exit 0 + entry (0 : Fin (count + 1)).succ) := by ring1
      _ = _ := by rw [initial]; ring1

/-- Cancel exactly all internal cuts between the original filled dyadic windows.

Both incident terms read the same original pivot and the same increasing
physical tags. Only the original first entrance cut and final outward
cut remain, at the original finite indices.
-/
public theorem cutReading_eq (ready : ∀ index, (bank.windows.get index).Ready)
    (sideDepth : Nat) (coefficient : Canonical → Rational) :
    let count := 2 ^ depth
    let positive : 0 < count := Nat.pow_pos (by decide)
    let first : Fin count := ⟨0, positive⟩
    let last : Fin count := ⟨count - 1, Nat.sub_lt positive (by decide)⟩
    (List.ofFn fun index =>
      let saved := (bank.windowAt index (ready index)).val
      saved.entryCut piece sideDepth coefficient + saved.exitCut piece sideDepth coefficient).sum =
        (bank.windowAt first (ready first)).val.entryCut piece sideDepth coefficient +
          (bank.windowAt last (ready last)).val.exitCut piece sideDepth coefficient := by
  let count := 2 ^ depth
  let entry (i : Fin count) := (bank.windowAt i (ready i)).val.entryCut piece sideDepth coefficient
  let exit (i : Fin count) := (bank.windowAt i (ready i)).val.exitCut piece sideDepth coefficient
  have linked (index : Fin count) (next : index.val + 1 < count) : exit index + entry ⟨index.val + 1, next⟩ = 0 :=
    FilledWindow.dyadic_adjacent_cancel piece (clock.span piece) depth index next
      (bank.windowAt index (ready index)).val (bank.windowAt ⟨index.val + 1, next⟩ (ready ⟨index.val + 1, next⟩)).val
      sideDepth coefficient
  change (List.ofFn fun i => entry i + exit i).sum = entry ⟨0, _⟩ + exit ⟨count - 1, _⟩
  have finite : ∀ n : Nat, ∀ positive : 0 < n, ∀ a b : Fin n → Rational,
      (∀ (i : Fin n) (next : i.val + 1 < n), b i + a ⟨i.val + 1, next⟩ = 0) →
        (List.ofFn fun i => a i + b i).sum = a ⟨0, positive⟩ + b ⟨n - 1, Nat.sub_lt positive (by decide)⟩ := by
    intro n positive a b mate
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ positive)
    | succ n =>
      exact cut_telescope n a b (fun i => mate i.castSucc i.succ.isLt)
  exact finite count (Nat.pow_pos (by decide)) entry exit linked

end WindowBank
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
