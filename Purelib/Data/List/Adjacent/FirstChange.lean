module

meta import Purelib.Elab.ConstructiveInjectivity

/-!
# First unequal-label neighbors

The finite scan retains the exact original list split. Membership proofs only
establish that the executable scan must find a change; no data is extracted
from those proofs.
-/

public section
namespace Purelib.Data.List.Adjacent

universe u
variable {Alpha : Type u}

set_option genInjectivity false in
/-- The first adjacent pair with different labels in an original finite list.

Every entry before the left endpoint has its label, so the displayed pair is
the first change. The split retains the original occurrence positions even
when distinct occurrences have equal payloads.
-/
structure FirstChange (label : Alpha → Bool) (entries : List Alpha) where
  /-- The exact occurrences before the selected pair. -/
  before : List Alpha
  /-- The first endpoint of the selected pair. -/
  left : Alpha
  /-- The second endpoint of the selected pair. -/
  right : Alpha
  /-- The exact occurrences after the selected pair. -/
  after : List Alpha
  /-- The selected endpoints are consecutive occurrences in the input. -/
  split : entries = before ++ left :: right :: after
  /-- Every earlier occurrence has the same label as the left endpoint. -/
  earlier : ∀ entry, entry ∈ before → label entry = label left
  /-- The selected neighboring labels differ. -/
  different : label left ≠ label right

constructive_injectivity FirstChange

set_option genInjectivity false in
/-- The result of scanning a nonempty list for its first change. -/
inductive ChangeScan (label : Alpha → Bool) (first : Alpha) (tail : List Alpha) where
  /-- Every occurrence has the first occurrence's label. -/
  | uniform (same : ∀ entry, entry ∈ first :: tail → label entry = label first)
  /-- The first unequal neighboring labels and their original split. -/
  | changed (selected : FirstChange label (first :: tail))
      (leftSame : label selected.left = label first)

constructive_injectivity ChangeScan

/-- Scan the original entries once, recording the first unequal neighboring labels. -/
def scanChange (label : Alpha → Bool) (first : Alpha) :
    (tail : List Alpha) → ChangeScan label first tail
  | [] => .uniform (fun entry member => by
      cases member with
      | head => rfl
      | tail _ impossible => nomatch impossible)
  | next :: tail =>
    if same : label first = label next then
      match scanChange label next tail with
      | .uniform uniform =>
        .uniform (fun entry member => by
          cases member with
          | head => rfl
          | tail _ member => exact (uniform entry member).trans same.symm)
      | .changed selected leftSame =>
        .changed
          ⟨first :: selected.before, selected.left, selected.right, selected.after,
            congrArg (List.cons first) selected.split,
            (fun entry member => by
              cases member with
              | head => exact (leftSame.trans same.symm).symm
              | tail _ member => exact selected.earlier entry member), selected.different⟩
          (leftSame.trans same.symm)
    else
      .changed ⟨[], first, next, tail, rfl, (fun _ impossible => nomatch impossible), same⟩ rfl

/-- Find the first change from known oppositely labelled occurrences.

The two supplied membership proofs establish totality, while the split and
endpoints come solely from scanning the actual list. Either label orientation
and repeated equal payloads are allowed.
-/
def firstChange (label : Alpha → Bool) (entries : List Alpha)
    (falseEntry trueEntry : Alpha) (falseMember : falseEntry ∈ entries)
    (trueMember : trueEntry ∈ entries) (falseLabel : label falseEntry = false)
    (trueLabel : label trueEntry = true) : FirstChange label entries := by
  cases entries with
  | nil => nomatch falseMember
  | cons first tail =>
    cases scanChange label first tail with
    | changed selected _ => exact selected
    | uniform same =>
      have equalLabels : label falseEntry = label trueEntry :=
        (same falseEntry falseMember).trans (same trueEntry trueMember).symm
      have impossible : false = true := falseLabel.symm.trans (equalLabels.trans trueLabel)
      nomatch impossible

end Purelib.Data.List.Adjacent
end
