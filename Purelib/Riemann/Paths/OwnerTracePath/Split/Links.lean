module

public import Purelib.Riemann.Paths.OwnerTracePath.Split
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Riemann.Paths.OwnerTracePath
import Purelib.Riemann.Paths.OwnerTraceReadings

/-! # Bounded links of one original owner path

The two complete original split suffixes fix each link's source and target
Owners. Lookup follows the supplied constructor spine and never reconstructs
an Owner or infers its identity from a base coordinate.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner)

variable {polynomial : CoefficientPolynomial}

/-- The original link type at two consecutive complete split suffixes of the SAME retained path. -/
@[expose] def LinkAt {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (index : Fin path.vertices.length) : Type :=
  OwnerLink polynomial (path.splitAt index.val).point (path.splitAt index.succ.val).point
    (path.splitAt index.val).owner (path.splitAt index.succ.val).owner

/-- Read the actual original bounded link, retaining both complete nominal suffix Owners. -/
@[expose] def linkAt : {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (index : Fin path.vertices.length) → LinkAt path index
  | _, _, _, _, .nil _ _, index => Fin.elim0 index
  | _, _, _, _, .cons link tail, index =>
      Fin.cases (motive := fun index => LinkAt (.cons link tail) index) link
        (fun remaining => linkAt tail remaining) index
termination_by structural _ _ _ _ path _ => path

/-- The original first bounded link is the literal retained head, including its complete tails and thresholds. -/
theorem linkAt_zero {start middle finish : Canonical} {first : Owner (polynomial.eval start)}
    {center : Owner (polynomial.eval middle)} {last : Owner (polynomial.eval finish)}
    (link : OwnerLink polynomial start middle first center) (tail : OwnerPath polynomial middle center finish last) :
    linkAt (.cons link tail) ⟨0, Nat.zero_lt_succ _⟩ = link := by rfl

/-- A successor link lookup follows the SAME literal tail with no change to its owned data. -/
theorem linkAt_succ {start middle finish : Canonical} {first : Owner (polynomial.eval start)}
    {center : Owner (polynomial.eval middle)} {last : Owner (polynomial.eval finish)}
    (link : OwnerLink polynomial start middle first center) (tail : OwnerPath polynomial middle center finish last)
    (index : Fin tail.vertices.length) :
    HEq (linkAt (.cons link tail) index.succ) (linkAt tail index) := by rfl

/-- Every exact split point is its original bounded entry in the complete ordered base-vertex word. -/
theorem splitAt_point : {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (index : Fin (path.vertices.length + 1)) →
      (path.splitAt index.val).point = (start :: path.vertices)[index.val]'index.isLt
  | _, _, _, _, .nil point owner, index =>
      Fin.cases (motive := fun index =>
          ((OwnerPath.nil point owner).splitAt index.val).point = (point :: [])[index.val]'index.isLt) rfl
        (fun impossible => Fin.elim0 impossible) index
  | start, _, _, _, .cons link tail, index =>
      Fin.cases (motive := fun index =>
          ((OwnerPath.cons link tail).splitAt index.val).point =
            (start :: (OwnerPath.cons link tail).vertices)[index.val]'index.isLt)
        rfl (fun remaining => splitAt_point tail remaining) index
termination_by structural _ _ _ _ path _ => path

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

end
