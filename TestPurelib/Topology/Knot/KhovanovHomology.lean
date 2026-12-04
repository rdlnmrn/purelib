module

import Purelib.Data.List.All
import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.BivariateInt
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Topology.Knot.Homology.Khovanov
import Purelib.Topology.Knot.Homology.Khovanov.ChainComplex

/-!
# Regression checks for constructive rational Khovanov homology

Kernel-checks (`decide +kernel`) `d² = 0` (`checkDSquaredZero`), exact Bar-Natan bigraded
Khovanov Poincaré polynomials (`khovanovPoly`), total ranks (`khovanovTotalRank`),
graded Euler-characteristic categorification (`qToA (khovanovEulerQ D) = unnormalizedJones D`),
mirror duality (`Kh(D.mirror)(t, q) = Kh(D)(t⁻¹, q⁻¹)`), and invariance under Reidemeister
stabilization and braid cancellation across `0_1`, `2-unlink`, `Hopf+`, `Hopf-`, `3_1`, `3_1*`,
and `4_1`.
-/

namespace TestPurelib.Topology.Knot.KhovanovHomology

open Purelib.Data.List
open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Homology.Khovanov
open Purelib.Topology.Knot.Homology.Khovanov.ChainComplex

private def dUnknot : LinkDiagram := LinkDiagram.unknot
private def dUnknotTwistPos : LinkDiagram := ofBraidClosure ⟨2, [s0 (by decide) .positive]⟩
private def dUnknotTwistNeg : LinkDiagram := ofBraidClosure ⟨2, [s0 (by decide) .negative]⟩
private def dUnlink2 : LinkDiagram := ofBraidClosure unlink2
private def dUnlink2R2 : LinkDiagram :=
  ofBraidClosure ⟨2, [s0 (by decide) .positive, s0 (by decide) .negative]⟩
private def dHopfPos : LinkDiagram := ofBraidClosure hopfPos
private def dHopfNeg : LinkDiagram := dHopfPos.mirror
private def dRightTrefoil : LinkDiagram := ofBraidClosure rightTrefoil
private def dLeftTrefoil : LinkDiagram := dRightTrefoil.mirror
private def dFigureEight : LinkDiagram := ofBraidClosure figureEight

/-! ## Exact `d² = 0` verification across all benchmark diagrams -/

private theorem khovanov_d_squared_zero_all :
    [dUnknot, dUnknotTwistPos, dUnknotTwistNeg, dUnlink2, dUnlink2R2,
     dHopfPos, dHopfNeg, dRightTrefoil, dLeftTrefoil, dFigureEight].all
      checkDSquaredZero = true := by
  decide +kernel

/-! ## Exact Bar-Natan bigraded Khovanov Poincaré polynomials -/

private theorem khovanov_unlink2 :
    khovanovPoly dUnlink2 = BivariateInt.ofPairs [((0, -2), 1), ((0, 0), 2), ((0, 2), 1)] := by
  decide +kernel

private theorem khovanov_hopfPos :
    khovanovPoly dHopfPos = BivariateInt.ofPairs [((0, 0), 1), ((0, 2), 1), ((2, 4), 1), ((2, 6), 1)] := by
  decide +kernel

private theorem khovanov_hopfNeg :
    khovanovPoly dHopfNeg = BivariateInt.ofPairs [((-2, -6), 1), ((-2, -4), 1), ((0, -2), 1), ((0, 0), 1)] := by
  decide +kernel

private theorem khovanov_rightTrefoil :
    khovanovPoly dRightTrefoil = BivariateInt.ofPairs [((0, 1), 1), ((0, 3), 1), ((2, 5), 1), ((3, 9), 1)] := by
  decide +kernel

private theorem khovanov_leftTrefoil :
    khovanovPoly dLeftTrefoil =
      BivariateInt.ofPairs [((-3, -9), 1), ((-2, -5), 1), ((0, -3), 1), ((0, -1), 1)] := by
  decide +kernel

private theorem khovanov_figureEight :
    khovanovPoly dFigureEight =
      BivariateInt.ofPairs [((-2, -5), 1), ((-1, -1), 1), ((0, -1), 1), ((0, 1), 1), ((1, 1), 1), ((2, 5), 1)] := by
  decide +kernel

private theorem khovanov_totalRanks :
    [dUnknot, dUnlink2, dHopfPos, dRightTrefoil, dLeftTrefoil, dFigureEight].map
      khovanovTotalRank = [2, 4, 4, 4, 4, 6] := by
  change [khovanovTotalRank dUnknot, khovanovTotalRank dUnlink2, khovanovTotalRank dHopfPos,
          khovanovTotalRank dRightTrefoil, khovanovTotalRank dLeftTrefoil,
          khovanovTotalRank dFigureEight] = [2, 4, 4, 4, 4, 6]
  unfold khovanovTotalRank dUnknot
  rw [khovanov_unknot.2.1, khovanov_unlink2, khovanov_hopfPos, khovanov_rightTrefoil,
      khovanov_leftTrefoil, khovanov_figureEight]
  decide +kernel

/-! ## Categorification of the Jones polynomial, mirror duality, and Reidemeister invariance -/

/-- Graded Euler characteristic `Kh_D(-1, q)` under `q = -A⁻²` equals the unnormalized Jones
polynomial `(-A² - A⁻²) · jones D` across all benchmark diagrams, proved directly via the
general categorification theorem `qToA_khovanovEulerQ_of_dSquaredZero` from
`khovanov_d_squared_zero_all` without expanding `khovanovPoly` or `unnormalizedJones`. -/
private theorem khovanov_categorifies_jones_all :
    qToA (khovanovEulerQ dUnknot) = unnormalizedJones dUnknot ∧
    qToA (khovanovEulerQ dUnlink2) = unnormalizedJones dUnlink2 ∧
    qToA (khovanovEulerQ dHopfPos) = unnormalizedJones dHopfPos ∧
    qToA (khovanovEulerQ dHopfNeg) = unnormalizedJones dHopfNeg ∧
    qToA (khovanovEulerQ dRightTrefoil) = unnormalizedJones dRightTrefoil ∧
    qToA (khovanovEulerQ dLeftTrefoil) = unnormalizedJones dLeftTrefoil ∧
    qToA (khovanovEulerQ dFigureEight) = unnormalizedJones dFigureEight := by
  have hAll := All.all_eq_true.mp khovanov_d_squared_zero_all
  exact ⟨qToA_khovanovEulerQ_of_dSquaredZero dUnknot (Or.inr (by decide))
           (hAll _ List.mem_cons_self),
         qToA_khovanovEulerQ_of_dSquaredZero dUnlink2 (Or.inr (by decide))
           (hAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
         qToA_khovanovEulerQ_of_dSquaredZero dHopfPos (Or.inl (by decide))
           (hAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))),
         qToA_khovanovEulerQ_of_dSquaredZero dHopfNeg (Or.inl (by decide))
           (hAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))),
         qToA_khovanovEulerQ_of_dSquaredZero dRightTrefoil (Or.inl (by decide))
           (hAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
               (List.mem_cons_of_mem _ List.mem_cons_self)))))))),
         qToA_khovanovEulerQ_of_dSquaredZero dLeftTrefoil (Or.inl (by decide))
           (hAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
               (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))),
         qToA_khovanovEulerQ_of_dSquaredZero dFigureEight (Or.inl (by decide))
           (hAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
               (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                 (List.mem_cons_of_mem _ List.mem_cons_self))))))))))⟩

/-- Mirror duality: `Kh_{D^*}(t, q) = Kh_D(t⁻¹, q⁻¹)`. -/
private theorem khovanov_mirror_duality :
    khovanovPoly dLeftTrefoil = BivariateInt.invertBoth (khovanovPoly dRightTrefoil) ∧
    khovanovPoly dHopfNeg = BivariateInt.invertBoth (khovanovPoly dHopfPos) ∧
    khovanovPoly dFigureEight = BivariateInt.invertBoth (khovanovPoly dFigureEight) := by
  rw [khovanov_leftTrefoil, khovanov_rightTrefoil, khovanov_hopfNeg, khovanov_hopfPos,
      khovanov_figureEight]
  decide +kernel

/-- Reidemeister I (positive/negative stabilization of the unknot) and Reidemeister II
(adjacent braid cancellation on the 2-unlink) preserve the entire bigraded Khovanov homology. -/
private theorem khovanov_reidemeister_checks :
    khovanovPoly dUnknotTwistPos = khovanovPoly dUnknot ∧
    khovanovPoly dUnknotTwistNeg = khovanovPoly dUnknot ∧
    khovanovPoly dUnlink2R2 = khovanovPoly dUnlink2 := by
  unfold dUnknot
  rw [khovanov_unknot.2.1, khovanov_unlink2]
  decide +kernel

/-- General theorem instantiation: `qToA_chainEulerQ`, `stateCircleCount_eq_totalCircles`,
`diffBasis_homDeg`, and `diffBasis_bidegree` apply uniformly to any classical link diagram. -/
private theorem khovanov_bidegree_and_circles_check (D : LinkDiagram)
    (hNonEmpty : 0 < D.crossings ∨ 0 < D.trivialCircles) (hClass : IsClassicalCube D)
    (b b' : ChainBasis) (sgn : Int)
    (hLt : b.state < 2 ^ D.crossings) (hMem : (b', sgn) ∈ diffBasis D b) :
    qToA (chainEulerQ D) = unnormalizedJones D ∧
    stateCircleCount D b.state =
      Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic.totalCircles D (maskToState b.state) ∧
    homDeg D b'.state = homDeg D b.state + 1 ∧
    quantDeg D b'.state b'.labelMask = quantDeg D b.state b.labelMask :=
  let hBi := diffBasis_bidegree D hClass b b' sgn hLt hMem
  ⟨qToA_chainEulerQ D hNonEmpty, stateCircleCount_eq_totalCircles D b.state, hBi.1, hBi.2⟩

end TestPurelib.Topology.Knot.KhovanovHomology
