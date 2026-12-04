module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Locating rational parameters in the original checked piece list. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic

set_option genInjectivity false in
/-- A location retains the original list position and its two interval inequalities. -/
inductive Location {n : Nat} : List (RawPiece n) → Rational → Type where
  /-- The parameter lies in the first original piece. -/
  | here {piece tail t} (lower : piece.start ≤ t) (upper : t ≤ piece.stop) :
      Location (piece :: tail) t
  /-- The parameter is located in the original tail. -/
  | later {piece tail t} (location : Location tail t) : Location (piece :: tail) t

constructive_injectivity Location

/-- Recover the bounded original list index of a retained location. -/
@[expose] def Location.index {n : Nat} : {pieces : List (RawPiece n)} → {t : Rational} →
    Location pieces t → Fin pieces.length
  | _, _, .here _ _ => ⟨0, Nat.zero_lt_succ _⟩
  | _, _, .later location => location.index.succ

/-- The indexed original piece contains the retained parameter. -/
theorem Location.bounds {n : Nat} {pieces : List (RawPiece n)} {t : Rational}
    (location : Location pieces t) :
    (pieces.get location.index).start ≤ t ∧ t ≤ (pieces.get location.index).stop := by
  induction location with
  | here lower upper => exact ⟨lower, upper⟩
  | later _ inductionHypothesis => exact inductionHypothesis

/-- Locate a rational parameter between the original chain's endpoint bounds.

At a join this procedure selects the earlier piece; every recursive step retains
its original list position and an exact interval witness. -/
@[expose] def Chain.locate {n : Nat} : {piece : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (piece :: tail)) → (t : Rational) →
    piece.start ≤ t → t ≤ chain.lastPiece.stop → Location (piece :: tail) t
  | _, _, .single _ _, _, lower, upper => .here lower upper
  | piece, _, .cons _ _ bounds _ rest, t, lower, upper =>
    if inHead : t ≤ piece.stop then .here lower inHead
    else
      .later (Chain.locate rest t (by
        rw [← bounds]
        exact le_of_lt_direct (lt_of_not_ge_direct inHead)) upper)

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
