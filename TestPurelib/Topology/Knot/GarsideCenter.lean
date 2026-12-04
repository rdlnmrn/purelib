module

import Purelib.Topology.Knot.Braid.Artin
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Garside
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Topology.Knot.Braid.Word.Writhe
import Purelib.Topology.Knot.Braid.WordProblem

/-!
# Regression checks for the Garside fundamental braid `Δ_n` and full-twist centrality

Verifies the general zero-axiom theorems from `Purelib.Topology.Knot.Braid.Garside` (`halfTwist_conj`,
`fullTwist_central`, `halfTwist_permutation`, `fullTwist_isPure`, `fullTwist_writhe`) across
`n = 2, 3, 4, 5, 6` and cross-checks concrete instances against Dehornoy handle reduction.
-/

namespace TestPurelib.Topology.Knot.GarsideCenter

open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Garside
open Purelib.Topology.Knot.Braid.WordProblem

/-! ## General family theorems instantiated on `B_2` through `B_6` -/

private theorem fullTwist_central_all_n (n : Nat) (w : Word n) :
    Artin.Equivalent (fullTwist n ++ w) (w ++ fullTwist n) :=
  fullTwist_central w

private theorem halfTwist_conj_b5 (g : Generator 5) :
    Artin.Equivalent (halfTwist 5 ++ [g]) ([garsideFlip g] ++ halfTwist 5) :=
  halfTwist_conj g

private theorem fullTwist_central_b6 (w : Word 6) :
    Artin.Equivalent (fullTwist 6 ++ w) (w ++ fullTwist 6) :=
  fullTwist_central w

private theorem halfTwist_perm_reverses_b5 (i : Fin 5) :
    ((halfTwist 5).permutation.forward i).val + i.val + 1 = 5 :=
  halfTwist_permutation i

private theorem fullTwist_pure_b6 (i : Fin 6) :
    (fullTwist 6).permutation.forward i = i :=
  fullTwist_isPure i

/-! ## Concrete writhe, length, and Dehornoy handle-reduction cross-checks -/

private theorem writhe_and_length_checks :
    (halfTwist 2).length = 1 ∧ Word.writhe (fullTwist 2) = 2 ∧
    (halfTwist 3).length = 3 ∧ Word.writhe (fullTwist 3) = 6 ∧
    (halfTwist 4).length = 6 ∧ Word.writhe (fullTwist 4) = 12 ∧
    (halfTwist 5).length = 10 ∧ Word.writhe (fullTwist 5) = 20 ∧
    (halfTwist 6).length = 15 ∧ Word.writhe (fullTwist 6) = 30 := by
  decide +kernel

private theorem fullTwist_writhe_formula_checks :
    Word.writhe (fullTwist 7) = 42 ∧ Word.writhe (fullTwist 8) = 56 :=
  ⟨fullTwist_writhe 7, fullTwist_writhe 8⟩

private theorem halfTwist_dehornoy_cross_check_b3 :
    let g0 : Generator 3 := ⟨⟨0, by decide⟩, .positive⟩
    let g1 : Generator 3 := ⟨⟨1, by decide⟩, .negative⟩
    handleReduce 40 (halfTwist 3 ++ [g0] ++ Word.inverse ([garsideFlip g0] ++ halfTwist 3)) = [] ∧
    handleReduce 40 (halfTwist 3 ++ [g1] ++ Word.inverse ([garsideFlip g1] ++ halfTwist 3)) = [] := by
  decide +kernel

private theorem fullTwist_dehornoy_cross_check_b4 :
    let w : Word 4 := [⟨⟨0, by decide⟩, .positive⟩, ⟨⟨2, by decide⟩, .negative⟩,
      ⟨⟨1, by decide⟩, .positive⟩]
    handleReduce 250 (fullTwist 4 ++ w ++ Word.inverse (w ++ fullTwist 4)) = [] := by
  decide +kernel

end TestPurelib.Topology.Knot.GarsideCenter
