module

public import Purelib.Geometry.CCL.Prefix.RealInterval
public import Purelib.Data.CCL.Name.Boxed.Unary
import Purelib.Data.List.Append
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite searches for canonical interval prefixes whose whole affine cylinder lies in a target box. -/

public section
namespace Purelib.Geometry.CCL.Prefix.RealInterval

open Purelib.Data
open Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.CCL.Name.Boxed
open Purelib.Geometry.Rational (Box)

variable {range : Rat.Interval.Bounds}

/-- A search retains the first enclosed word, the spent budget, or the reason the interval cannot advance. -/
inductive BoxOutcome (s : RealInterval range) (box : Box) (spent : Prop) where
  /-- Every affine interpretation of the saved word lies in the requested box. -/
  | enclosed (cover : Cover s.sample.word box)
  /-- The last phase or boundary comparison remains unpaid after all requested bits. -/
  | exhausted (debt : Unary.Debt s.sample box) (all : spent)
  /-- The current comparison remains unpaid and the interval stopped issuing common bits. -/
  | stopped (debt : Unary.Debt s.sample box) (why : Stop s)

constructive_injectivity BoxOutcome

/-- A bounded box search preserves the interval cursor and records exactly which new bits were consumed. -/
structure BoxReading (s : RealInterval range) (box : Box) (budget : Nat) where
  /-- The last inspected common prefix, including its inverse decoder. -/
  last : RealInterval range
  /-- Bits consumed after the original cursor, in emission order. -/
  suffix : List Bool
  /-- The last word extends the original word by the recorded bits. -/
  word_eq : last.sample.word = s.sample.word ++ suffix
  /-- The number of consumed bits fits the original budget. -/
  within : suffix.length ≤ budget
  /-- The cylinder certificate or the reason the target remains unresolved. -/
  outcome : BoxOutcome last box (suffix.length = budget)

constructive_injectivity BoxReading

/-- Inspect the current cylinder before issuing a bit and stop as soon as its unary tail pays the target gap. -/
def acquireBox (s : RealInterval range) (box : Box) (inside : box.StrictContains (realPoint range.lower))
    (budget : Nat) : BoxReading s box budget :=
  match Unary.check s.sample s.valid box (s.point_eq.symm ▸ inside) with
  | .ok cover => ⟨s, [], (List.Append.append_nil _).symm, Nat.zero_le _, .enclosed cover⟩
  | .error debt =>
    match budget with
    | 0 => ⟨s, [], (List.Append.append_nil _).symm, Nat.zero_le _, .exhausted debt rfl⟩
    | budget + 1 =>
      match s.step with
      | .error why => ⟨s, [], (List.Append.append_nil _).symm, Nat.zero_le _, .stopped debt why⟩
      | .ok advance =>
        let rest := advance.next.acquireBox box inside budget
        ⟨rest.last, advance.step.bit :: rest.suffix, rest.word_eq.trans
          ((congrArg (· ++ rest.suffix) advance.step.wordEq).trans (List.Append.append_assoc _ _ _)),
          Nat.succ_le_succ rest.within, match rest.outcome with
            | .enclosed cover => .enclosed cover
            | .exhausted unpaid all => .exhausted unpaid (congrArg Nat.succ all)
            | .stopped unpaid why => .stopped unpaid why⟩
termination_by structural budget

end Purelib.Geometry.CCL.Prefix.RealInterval
end
