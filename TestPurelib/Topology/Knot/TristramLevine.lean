module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Invariants.Signature
import Purelib.Topology.Knot.Invariants.SliceObstructions
import Purelib.Topology.Knot.Invariants.TristramLevine

/-!
# Regressions for purely rational Tristram–Levine signatures over `S¹(ℚ)`
-/

namespace TestPurelib.Topology.Knot.TristramLevine

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Invariants.Signature
open Purelib.Topology.Knot.Invariants.SliceObstructions
open Purelib.Topology.Knot.Invariants.TristramLevine

private abbrev trefoil : Closure := rightTrefoil
private abbrev knot52 : Closure := knot5_2
private abbrev knot62 : Closure := knot6_2
private abbrev knot63 : Closure := knot6_3
private abbrev knot71 : Closure := knot7_1

/-! ## Signature jump profiles across rational points `[a : b]` -/

theorem trefoil_jump_profile :
    tristramLevineSignature 1 0 trefoil = -2 ∧
    tristramLevineSignature 1 1 trefoil = -2 ∧
    tristramLevineSignature 1 2 trefoil = 0 ∧
    tristramLevineNullity 1 1 trefoil = 0 := by
  decide

theorem figureEight_vanishes :
    tristramLevineSignature 1 0 figureEight = 0 ∧
    tristramLevineSignature 2 1 figureEight = 0 ∧
    tristramLevineSignature 1 1 figureEight = 0 ∧
    tristramLevineSignature 1 2 figureEight = 0 := by
  decide

theorem cinquefoil_jump_profile :
    tristramLevineSignature 1 0 cinquefoil = -4 ∧
    tristramLevineSignature 2 1 cinquefoil = -4 ∧
    tristramLevineSignature 1 1 cinquefoil = -2 ∧
    tristramLevineSignature 1 3 cinquefoil = -2 ∧
    tristramLevineSignature 1 5 cinquefoil = 0 := by
  decide

private theorem knot52_1_0 : tristramLevineSignature 1 0 knot52 = -2 := by decide +kernel
private theorem knot52_1_2 : tristramLevineSignature 1 2 knot52 = -2 := by decide +kernel
private theorem knot52_1_3 : tristramLevineSignature 1 3 knot52 = 0 := by decide +kernel
private theorem knot62_1_0 : tristramLevineSignature 1 0 knot62 = -2 := by decide +kernel
private theorem knot62_1_1 : tristramLevineSignature 1 1 knot62 = -2 := by decide +kernel
private theorem knot62_1_2 : tristramLevineSignature 1 2 knot62 = 0 := by decide +kernel
private theorem knot63_1_0 : tristramLevineSignature 1 0 knot63 = 0 := by decide +kernel
private theorem knot63_1_1 : tristramLevineSignature 1 1 knot63 = 0 := by decide +kernel
private theorem knot63_1_2 : tristramLevineSignature 1 2 knot63 = 0 := by decide +kernel

theorem knot52_and_62_and_63_profiles :
    tristramLevineSignature 1 0 knot52 = -2 ∧
    tristramLevineSignature 1 2 knot52 = -2 ∧
    tristramLevineSignature 1 3 knot52 = 0 ∧
    tristramLevineSignature 1 0 knot62 = -2 ∧
    tristramLevineSignature 1 1 knot62 = -2 ∧
    tristramLevineSignature 1 2 knot62 = 0 ∧
    tristramLevineSignature 1 0 knot63 = 0 ∧
    tristramLevineSignature 1 1 knot63 = 0 ∧
    tristramLevineSignature 1 2 knot63 = 0 :=
  ⟨knot52_1_0, knot52_1_2, knot52_1_3,
   knot62_1_0, knot62_1_1, knot62_1_2,
   knot63_1_0, knot63_1_1, knot63_1_2⟩

private theorem knot71_1_0 : tristramLevineSignature 1 0 knot71 = -6 := by decide +kernel
private theorem knot71_1_1 : tristramLevineSignature 1 1 knot71 = -4 := by decide +kernel
private theorem knot71_1_2 : tristramLevineSignature 1 2 knot71 = -2 := by decide +kernel
private theorem torus34_1_0 : tristramLevineSignature 1 0 torus34 = -6 := by decide +kernel
private theorem torus34_2_1 : tristramLevineSignature 2 1 torus34 = -4 := by decide +kernel
private theorem torus34_1_1 : tristramLevineSignature 1 1 torus34 = -4 := by decide +kernel
private theorem torus34_1_2 : tristramLevineSignature 1 2 torus34 = -2 := by decide +kernel
private theorem torus35_1_0 : tristramLevineSignature 1 0 torus35 = -8 := by decide +kernel
private theorem torus35_2_1 : tristramLevineSignature 2 1 torus35 = -6 := by decide +kernel
private theorem torus35_1_1 : tristramLevineSignature 1 1 torus35 = -4 := by decide +kernel
private theorem torus35_1_3 : tristramLevineSignature 1 3 torus35 = -2 := by decide +kernel

theorem knot71_and_torus34_35_profiles :
    tristramLevineSignature 1 0 knot71 = -6 ∧
    tristramLevineSignature 1 1 knot71 = -4 ∧
    tristramLevineSignature 1 2 knot71 = -2 ∧
    tristramLevineSignature 1 0 torus34 = -6 ∧
    tristramLevineSignature 2 1 torus34 = -4 ∧
    tristramLevineSignature 1 2 torus34 = -2 ∧
    tristramLevineSignature 1 0 torus35 = -8 ∧
    tristramLevineSignature 2 1 torus35 = -6 ∧
    tristramLevineSignature 1 1 torus35 = -4 ∧
    tristramLevineSignature 1 3 torus35 = -2 :=
  ⟨knot71_1_0, knot71_1_1, knot71_1_2,
   torus34_1_0, torus34_2_1, torus34_1_2,
   torus35_1_0, torus35_2_1, torus35_1_1, torus35_1_3⟩

/-! ## Structural laws and slice-genus bounds -/

theorem structural_laws_smoke :
    tristramLevineSignature 1 0 trefoil = knotSignature trefoil ∧
    tristramLevineSignature (-2) 3 torus34 = tristramLevineSignature 2 3 torus34 ∧
    tristramLevineSignature 6 9 torus34 = tristramLevineSignature 2 3 torus34 ∧
    tristramLevineSignature 2 3 (Markov.mirror torus34) = -tristramLevineSignature 2 3 torus34 ∧
    tristramLevineNullity 2 3 (Markov.mirror torus34) = tristramLevineNullity 2 3 torus34 :=
  ⟨(tristramLevine_at_negOne trefoil).1,
   (tristramLevine_conj_symm 2 3 torus34).1,
   (tristramLevine_scale_inv (k := 3) (by decide) 2 3 torus34).1,
   (tristramLevine_mirror 2 3 torus34).1,
   (tristramLevine_mirror 2 3 torus34).2⟩

private theorem passes_unknot_slice :
    passesRationalSliceObstructions [(1, 0), (2, 1), (1, 1), (1, 2)] ⟨1, []⟩ = true := by
  decide +kernel

private theorem fails_trefoil_slice :
    passesRationalSliceObstructions [(1, 0), (2, 1), (1, 1), (1, 2)] trefoil = false := by
  decide +kernel

theorem multiPoint_slice_bounds :
    tristramLevineSliceBound [(1, 0), (2, 1), (1, 1)] torus34 = 3 ∧
    tristramLevineSliceBound [(1, 0), (1, 1), (1, 2)] figureEight = 0 ∧
    passesRationalSliceObstructions [(1, 0), (2, 1), (1, 1), (1, 2)] ⟨1, []⟩ = true ∧
    passesRationalSliceObstructions [(1, 0), (2, 1), (1, 1), (1, 2)] trefoil = false := by
  refine ⟨?_, ?_, passes_unknot_slice, fails_trefoil_slice⟩
  · simp only [tristramLevineSliceBound, torus34_1_0, torus34_2_1, torus34_1_1]
    decide
  · simp only [tristramLevineSliceBound, figureEight_vanishes.1,
      figureEight_vanishes.2.2.1, figureEight_vanishes.2.2.2]
    decide

end TestPurelib.Topology.Knot.TristramLevine
