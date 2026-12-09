module

import Purelib.Algebra.Box
import Purelib.Algebra.Ring.Int
import Purelib.Data.Int.Arithmetic

/-!
# Regressions for Wildberger's recursive Box Arithmetic

Verifies canonical hereditary signed multisets (`Box`), multi-level nesting (`0`, `[0]`, `[[0]]`,
`[[[0]]]`), box/anti-box cancellation, lifted operations (`mul := liftOp add`,
`caret := liftOp mul`), generic geometric annihilation (`antiBox_geom_annihilate`), and `evalBox`.
-/

namespace TestPurelib.Algebra.Box

open Purelib.Algebra
open Purelib.Algebra.Box

/-- Distinct nesting depths `0`, `[0]`, `[[0]]`, `[[[0]]]` are pairwise unequal canonical boxes. -/
theorem regression_nesting_levels_distinct :
    (0 : Box) ≠ Box.one ∧ Box.one ≠ Box.caretOne ∧ Box.caretOne ≠ Box.wrap Box.caretOne := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc : (0 : Box).coeff 0 = Box.one.coeff 0 := congrArg (fun x => x.coeff 0) h
    have h0 : (0 : Box).coeff 0 = 0 := by decide +kernel
    have h1 : Box.one.coeff 0 = 1 := by decide +kernel
    rw [h0, h1] at hc
    exact absurd hc (by decide)
  · intro h
    have hc : Box.one.coeff 0 = Box.caretOne.coeff 0 := congrArg (fun x => x.coeff 0) h
    have h1 : Box.one.coeff 0 = 1 := by decide +kernel
    have h2 : Box.caretOne.coeff 0 = 0 := by decide +kernel
    rw [h1, h2] at hc
    exact absurd hc (by decide)
  · intro h
    have hc : Box.caretOne.coeff Box.one = (Box.wrap Box.caretOne).coeff Box.one :=
      congrArg (fun x => x.coeff Box.one) h
    have h1 : Box.caretOne.coeff Box.one = 1 := by decide +kernel
    have h2 : (Box.wrap Box.caretOne).coeff Box.one = 0 := by decide +kernel
    rw [h1, h2] at hc
    exact absurd hc (by decide)

/-- Box and anti-box cancel literally to `0` at arbitrary nesting depth. -/
theorem regression_antibox_cancellation :
    let b := Box.wrap (Box.wrap (Box.ofNat 3))
    b + (-b) = 0 := by
  intro b
  exact Box.add_neg_cancel b

/-- `Box.ofNat` preserves addition and multiplication as literal equalities. -/
theorem regression_ofNat_hom :
    Box.ofNat 3 + Box.ofNat 4 = Box.ofNat 7 ∧
      Box.ofNat 3 * Box.ofNat 4 = Box.ofNat 12 :=
  ⟨(Box.ofNat_add 3 4).symm, (Box.ofNat_mul 3 4).symm⟩

/-- Level-2 lifted multiplication `caret` multiplies inner boxes: `[2] ^ [3] = [6]`. -/
theorem regression_caret_mul_inner :
    Box.caret (Box.wrap (Box.ofNat 2)) (Box.wrap (Box.ofNat 3)) = Box.wrap (Box.ofNat 6) := by
  change Box.caret (Box.singleton (Box.ofNat 2) 1) (Box.singleton (Box.ofNat 3) 1) = _
  rw [Box.caret_singleton, Purelib.Data.Int.Arithmetic.mul_one, ← Box.ofNat_mul]
  rfl

/-- Generic `antiBox_geom_annihilate` holds for `caret` on `Box.ofNat 2` at `K = 4`, requiring
only the left-unit law `Box.one_mul` (no commutativity or associativity). -/
theorem regression_antiBox_geom_annihilate_caret :
    Box.caret (Box.wrap Box.one - Box.wrap (Box.ofNat 2))
      (Box.geomBox Box.mul Box.one (Box.ofNat 2) 4) =
    Box.wrap Box.one - Box.wrap (Box.iterOp Box.mul Box.one (Box.ofNat 2) 5) :=
  Box.antiBox_geom_annihilate Box.mul Box.one (Box.ofNat 2) Box.one_mul 4

/-- `evalBox` sends `caret` of two wrapped boxes to the product of evaluations under a
multiplicative homomorphism. -/
theorem regression_evalBox_caret_concrete :
    let φ : Box → Int := fun b => b.coeff 0
    Box.evalBox φ (Box.caret (Box.wrap (Box.ofNat 3)) (Box.wrap (Box.ofNat 5))) =
      Box.evalBox φ (Box.wrap (Box.ofNat 3)) * Box.evalBox φ (Box.wrap (Box.ofNat 5)) := by
  decide +kernel

end TestPurelib.Algebra.Box
