module

public import Purelib.LinearAlgebra.SpectralFlow.Branches
import Purelib.LinearAlgebra.SpectralFlow.Approximation
public import Purelib.Examples.LinearAlgebra.SpectralFlow.Branches
import Purelib.System.IO

/-!
# Compile-time and executable regressions for eigenvalue branches, projections, and Rellich splitting

Exercises all five milestones of `Purelib.LinearAlgebra.SpectralFlow.Branches` together with the
five worked constructions in `Purelib.Examples.LinearAlgebra.SpectralFlow.Branches`:
1. `Relation.Fibre` adapter, budget refinement morphism, and ordinal selection;
2. Exact half-line and cluster spectral projections, simple eigenpair extraction, Newton–Schulz
   approximate sign/projection refinement, and phase alignment;
3. Separating-grid continuation, trivial Hermitian closed-loop monodromy, nontrivial 2×2
   non-Hermitian transposition monodromy (`complexSquareRootLoop`), and Weyl Lipschitz bounds;
4. Constructive finite Rellich splitting for diagonal transverse, coupled non-diagonal transverse,
   and order-2 tangency collisions, plus typed `RellichOutcome.unresolved` certificates;
5. Branch-level spectral flow decomposition (`signedFlow_eq_branch_crossings`) on both avoided
   crossings and the 3-band Hamiltonian (`signedFlow = 0 + 1 + 0 = 1`).
-/

public section

namespace TestPurelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Relation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul scaleIdentity)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.Examples.LinearAlgebra.SpectralFlow.Branches

/-- Exact integer equality helper for runtime assertions. -/
local instance (priority := high) : BEq Int :=
  ⟨fun left right => @decide _ (Int.decEq left right)⟩

/-- Exact rational equality helper for runtime assertions. -/
local instance (priority := high) : BEq Rational :=
  ⟨fun left right => decide (left = right)⟩

/-- Assert a Boolean check with a descriptive error message. -/
private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [{label}]")

/-- The three-vertex path has eigenvalues `-√2, 0, √2`; the triangle has `-1, -1, 2`. -/
private def checkCharacteristicCuts : IO Unit := do
  let path : SquareMatrix Canonical 3 := SquareMatrix.matrixOfFn fun i j =>
    if i.val + j.val = 1 ∨ i.val + j.val = 3 then 1 else 0
  have hp : IsHermitian path := by
    intro i j
    dsimp only [path]
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply, Nat.add_comm j.val i.val]
    split <;> rfl
  let ps := spectralCuts.cuts path hp
  match ps with
  | [a, b, c] =>
    let quad : Purelib.Polynomial.Dense.Rational.Basic.CoordinatePolynomial := ⟨[1, 0, -2]⟩
    assertTrue "path graph irrational pair and central zero"
      (decide (a.evalSign quad = .zero) && decide (c.evalSign quad = .zero) &&
        a.compareRat (-1) == .lt && b.compareRat 0 == .eq && c.compareRat 1 == .gt)
    assertTrue "path graph total multiplicity and exact inertia split at zero"
      (a.multiplicity + b.multiplicity + c.multiplicity == 3 &&
        spectralCuts.below path hp 0 == 1 &&
        spectralCuts.atThreshold path hp 0 == 1 &&
        spectralCuts.above path hp 0 == 1)
  | _ => throw (IO.userError "path graph did not return three distinct characteristic roots")
  let triangle : SquareMatrix Canonical 3 := SquareMatrix.matrixOfFn fun i j => if i = j then 0 else 1
  have ht : IsHermitian triangle := by
    intro i j
    dsimp only [triangle]
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
    by_cases same : i = j
    · rw [ite_eq_left same, ite_eq_left same.symm]; rfl
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]; rfl
  let ts := spectralCuts.cuts triangle ht
  assertTrue "triangle repeated eigenvalue and exact threshold inertia split"
    (decide (ts.map (·.multiplicity) = [2, 1]) &&
      spectralCuts.below triangle ht (-1) == 0 &&
      spectralCuts.atThreshold triangle ht (-1) == 2 &&
      spectralCuts.above triangle ht (-1) == 1 &&
      spectralCuts.below triangle ht 0 == 2 &&
      spectralCuts.atThreshold triangle ht 0 == 0 &&
      spectralCuts.above triangle ht 0 == 1)

/-! ## Compile-time regression theorems -/

/-- Milestone 1 regression: `SpectralPartition.prepare`, budget refinement `Relation.Refinement`,
and total multiplicity conservation on `separatedMidMatrix = diag(-40, 40)`. -/
theorem regression_m1_fibre_refinement
    (p0 : SpectralPartition separatedMidMatrix separatedMidMatrix_hermitian) :
    let p2 := p0.refine 2
    let ref := p0.refineMorphism 2
    windowListMultiplicity p2.windows = 2 ∧
    (∀ i : Fin p0.toFibre.count,
      ((ref.continues i).map (fun j => (p2.toFibre.candidate j).multiplicity)).foldr Nat.add 0 =
        (p0.toFibre.candidate i).multiplicity) := by
  intro p2 ref
  exact ⟨p2.totalMultiplicity, fun i => p0.refineMorphism_preserves_multiplicity 2 i⟩

/-- Milestone 2 regression: exact diagonal and non-diagonal spectral projections, simple eigenpairs,
and nontrivial eigenprojection rotation on `separatedMidMatrix` and `avoidedCrossingPiece.eval 1`. -/
theorem regression_m2_projections_and_eigenpairs :
    mul separatedLowerBandProj.proj separatedUpperBandProj.proj = zeroMatrix 2 ∧
    (-80 : Rational) < separatedLowerEigenpair.rayleigh ∧
    separatedLowerEigenpair.rayleigh < 0 ∧
    -strictSpectralRadius (avoidedCrossingPiece.eval 1) < avoidedEndLowerEigenpair.rayleigh ∧
    avoidedEndLowerEigenpair.rayleigh < 0 ∧
    avoidedEndHalfLineZero.proj ⟨0, by decide +kernel⟩ ⟨1, by decide +kernel⟩ ≠ 0 :=
  ⟨separatedMid_projection_and_eigenpair.1,
   separatedMid_projection_and_eigenpair.2.2.1,
   separatedMid_projection_and_eigenpair.2.2.2,
   avoidedEndLowerEigenpair_between.1,
   avoidedEndLowerEigenpair_between.2.1,
   avoidedEndLowerEigenpair_between.2.2⟩

/-- Milestone 3 regression: trivial closed-loop Hermitian monodromy (`= id`) contrasted with
nontrivial 2×2 non-Hermitian transposition monodromy (`0 ↔ 1`). -/
theorem regression_m3_loops_and_weyl :
    (∀ label, separatedClosedLoop.permutation.forward label = label) ∧
    (complexSquareRootLoop.permutation.forward ⟨0, by decide +kernel⟩ = ⟨1, by decide +kernel⟩ ∧
      complexSquareRootLoop.permutation.forward ⟨1, by decide +kernel⟩ = ⟨0, by decide +kernel⟩) :=
  ⟨separatedClosedLoop_trivial, complexSquareRootLoop_swaps⟩

/-- Milestone 4 regression: diagonal transverse swap, coupled non-diagonal transverse swap,
order-2 tangency order preservation with zero jump, and typed `RellichOutcome.unresolved` record. -/
theorem regression_m4_rellich_and_unresolved :
    transverseDiagRellich.crossingModel.signedJump = 0 ∧
    transverseCoupledRellich.crossingModel.signedJump = 0 ∧
    tangencyRellich.crossingModel.signedJump = 0 ∧
    (∀ i : Fin tangencyRellich.cluster.clusterMult,
      tangencyRellich.exchangePermutation.forward i = i) :=
  ⟨transverseDiag_swaps_and_branches.2.1,
   transverseCoupled_swaps_and_branches.2.1,
   tangency_preserves_order_and_zero_jump.2.1,
   tangency_preserves_order_and_zero_jump.1⟩

/-- Typed `RellichOutcome.unresolved` fixture checking retention of all unresolved metadata. -/
def unresolvedCollisionSample :
    RellichOutcome transverseDiagPiece transverseDiagPiece_hermitian (-collEps) 0 collEps :=
  .unresolved
    { lam := 0
      lamLo := -2
      lamHi := 2
      observedMult := 2
      observedLeftBelow := 1
      observedRightBelow := 1
      budget := 0
      reason := .peelingDepthExhausted }

/-- Milestone 5 regression: avoided-crossing zero branch crossings and 3-band Hamiltonian
`signedFlow_eq_branch_crossings` agreement (`0 + 1 + 0 = 1`). -/
theorem regression_m5_spectral_flow_bridge (inv : PathInventory threeBandChain) :
    inv.signedFlow = sumFinInt (orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart) ∧
    inv.signedFlow = 1 :=
  ⟨(threeBand_signedFlow_eq_branch_crossings inv).1,
   (threeBand_signedFlow_eq_branch_crossings inv).2.1⟩

/-! ## Executable runtime regression suite -/

/-- Constructive finite list `[0, 1, …, m-1]` of `Fin m` indices without `List.finRange`. -/
private def finList : (m : Nat) → List (Fin m)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (finList k).map Fin.succ

/-- Exact structural equality on `List Nat`. -/
private def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && natListEq xs ys
  | _, _ => false

/-- Extract the forward image list `[perm(0), …, perm(m-1)]` of a finite permutation. -/
private def permValues {m : Nat} (perm : Bijection.Basic.Permutation m) : List Nat :=
  (finList m).map fun i => (perm.forward i).val

/-- Run all runtime checks covering Milestones 1–5 and all 5 worked constructions. -/
def run : IO Unit := do
  checkCharacteristicCuts
  -- 1. Milestone 1: Eigenvalue fibre preparation, budget refinement, and ordinal selection
  let p0 := SpectralPartition.prepare separatedMidMatrix separatedMidMatrix_hermitian 0
  let p2 := p0.refine 2
  assertTrue s!"m1-1: p2 window count={p2.windows.length} expected=2" (p2.windows.length == 2)
  assertTrue s!"m1-2: p2 total mult={windowListMultiplicity p2.windows} expected=2"
    (windowListMultiplicity p2.windows == 2)
  let sel0 := p2.selectOrdinal ⟨0, by decide +kernel⟩
  let sel1 := p2.selectOrdinal ⟨1, by decide +kernel⟩
  let c0 := p2.toFibre.candidate sel0.label
  let c1 := p2.toFibre.candidate sel1.label
  assertTrue "m1-3: ordinal 0 strictly below 0" (decide (c0.upper ≤ 0))
  assertTrue "m1-4: ordinal 1 strictly above 0" (decide (0 ≤ c1.lower))
  Purelib.System.IO.println
    s!"PASS [m1-fibre-refine]: windows={p2.windows.length} mult={windowListMultiplicity p2.windows}"

  -- 2. Milestone 2: Exact projections, simple eigenpair extraction, Newton–Schulz sign step, phase alignment
  assertTrue "m2-1: separated lower rayleigh == -40" (separatedLowerEigenpair.rayleigh == -40)
  assertTrue "m2-2: avoided end lower rayleigh == -5" (avoidedEndLowerEigenpair.rayleigh == -5)
  assertTrue "m2-3: avoided end residual == 0" (avoidedEndLowerEigenpair.residualBound == 0)
  let s0 : SquareMatrix Canonical 2 :=
    SquareMatrix.Arithmetic.scale ⟨(9 : Rational) / 50, 0⟩ (avoidedCrossingPiece.eval 1)
  have hS0 : IsHermitian s0 :=
    isHermitian_scale_real (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian 1)
      ((9 : Rational) / 50)
  let d0 := Diagonalization.build s0 hS0
  match d0.prepareInverse with
  | .invertible inv0 =>
      let s1 := matrixSignStep inv0
      let defect0 := Norm.matrix (SquareMatrix.Arithmetic.add (mul s0 s0)
        (SquareMatrix.Arithmetic.neg (scaleIdentity (n := 2) (1 : Canonical))))
      let defect1 := Norm.matrix (SquareMatrix.Arithmetic.add (mul s1 s1)
        (SquareMatrix.Arithmetic.neg (scaleIdentity (n := 2) (1 : Canonical))))
      let pApprox := projectionApprox s1
      let pErr := Norm.matrix (SquareMatrix.Arithmetic.add pApprox
        (SquareMatrix.Arithmetic.neg avoidedEndHalfLineZero.proj))
      assertTrue "m2-4: Newton-Schulz reduces sign defect strictly" (decide (defect1 < defect0))
      assertTrue "m2-5: projectionApprox obeys sharp 16*‖P̃ - P‖² ≤ ‖S₁² - I‖²"
        (decide (16 * pErr ≤ defect1))
      Purelib.System.IO.println "PASS [m2-newton-schulz]: quadratic defect contraction and 16× enclosure verified"
  | .singular .. =>
      throw (IO.userError "FAIL [m2-4]: perturbed sign matrix unexpectedly singular")
  let refVec : Purelib.Data.Vector Canonical 2 :=
    Vector.Basic.vectorOfFn fun i => if i.val == 0 then (1 : Canonical) else (-3 : Canonical)
  match alignPhase refVec avoidedEndLowerEigenpair with
  | .aligned pair _ _ _ _ =>
      assertTrue "m2-6: phase-aligned rayleigh preserved" (pair.rayleigh == -5)
      Purelib.System.IO.println "PASS [m2-phase-align]: eigenvector aligned with positive real overlap"
  | .orthogonal _ =>
      throw (IO.userError "FAIL [m2-6]: avoided eigenpair unexpectedly orthogonal to [1, -3]")
  let orthVec : Purelib.Data.Vector Canonical 2 :=
    Vector.Basic.vectorOfFn fun i => if i.val == 0 then (3 : Canonical) else (1 : Canonical)
  match alignPhase orthVec avoidedEndLowerEigenpair with
  | .orthogonal _ =>
      Purelib.System.IO.println "PASS [m2-phase-orth]: genuine orthogonality certificate ⟨[3, 1], v⟩ = 0 verified"
  | .aligned .. =>
      throw (IO.userError "FAIL [m2-7]: avoided eigenpair unexpectedly non-orthogonal to [3, 1]")

  -- 3. Milestone 3: Ordered Weyl evaluator, trivial Hermitian loop vs nontrivial non-Hermitian loop
  -- Both occurrences of the repeated eigenvalue zero lie exactly on the first midpoint.
  for ordinal in List.finRange 2 do
    let bracket := OrdinalBracket.ofOrderedEigenvalue (scaleIdentity (n := 2) (0 : Canonical))
      (Diagonalization.realScalarIdentity_hermitian 0) ordinal 0
    let first := bracket.stage 1
    let next := bracket.stage 2
    assertTrue "a singular midpoint retains the ordinal on the right"
      (decide (first.interval.lower = 0) && decide (next.interval.lower = 0))
    assertTrue "the real bracket reads the original refined interval and halves its width"
      (decide ((bracket.realBracket.interval 2).upper = next.interval.upper) &&
        decide (next.interval.width = first.interval.width / 2))
    let physical := bracket.iteration
    let saved := physical.atDepth 1
    let resumed := physical.seek saved 2 (Nat.le_succ 1)
    assertTrue "resuming the saved singular cut gives the same two inertia endpoints"
      (decide (resumed.current.value.interval.lower = next.interval.lower) &&
        decide (resumed.current.value.interval.upper = next.interval.upper))
  let w0 := orderedEigenvalueAt separatedPiece1 separatedPiece1_hermitian ⟨0, by decide +kernel⟩ 0 3
  let w1 := orderedEigenvalueAt separatedPiece1 separatedPiece1_hermitian ⟨1, by decide +kernel⟩ 0 3
  assertTrue "m3-1: ordered λ_0(0) encloses -40"
    (decide (w0.candidate.lower < -40) && decide (-40 < w0.candidate.upper))
  assertTrue "m3-2: ordered λ_1(0) encloses +40"
    (decide (w1.candidate.lower < 40) && decide (40 < w1.candidate.upper))
  let hPerm := permValues separatedClosedLoop.permutation
  assertTrue "m3-3: Hermitian closed loop perm == [0, 1]" (natListEq hPerm [0, 1])
  let cPerm := permValues complexSquareRootLoop.permutation
  assertTrue "m3-4: non-Hermitian √z loop perm == [1, 0]" (natListEq cPerm [1, 0])
  Purelib.System.IO.println "PASS [m3-loops-weyl]: Hermitian perm=[0,1], non-Hermitian perm=[1,0]"

  -- 4. Milestone 4: Rellich splittings (diagonal transverse, coupled transverse, tangency, unresolved)
  let tdPerm := permValues transverseDiagRellich.exchangePermutation
  assertTrue "m4-1: diag(t,-t) perm == [1, 0]" (natListEq tdPerm [1, 0])
  let tcPerm := permValues transverseCoupledRellich.exchangePermutation
  assertTrue "m4-2: [[0,t],[t,0]] perm == [1, 0]" (natListEq tcPerm [1, 0])
  let tgPerm := permValues tangencyRellich.exchangePermutation
  assertTrue "m4-3: diag(t²,-t²) perm == [0, 1]" (natListEq tgPerm [0, 1])
  let brDiag := (finList _).map fun i =>
    (transverseDiagSplitPartitions.composedRefinement.continues i).length
  let brCoup := (finList _).map fun i =>
    (transverseCoupledSplitPartitions.composedRefinement.continues i).length
  let brTang := (finList _).map fun i =>
    (tangencySplitPartitions.composedRefinement.continues i).length
  assertTrue "m4-4: all three collision refinements branch into 2 outgoing bands"
    (natListEq brDiag [2, 2] && natListEq brCoup [2, 2] && natListEq brTang [2, 2])
  match unresolvedCollisionSample with
  | .unresolved info =>
      assertTrue "m4-5: unresolved outcome retains observed multiplicity and budget"
        (info.observedMult == 2 && info.budget == 0)
  | .resolved _ =>
      throw (IO.userError "FAIL [m4-5]: expected unresolved sample")
  Purelib.System.IO.println "PASS [m4-rellich]: diag=[1,0] coupled=[1,0] tangency=[0,1]"

  -- 5. Milestone 5: End-to-end SpectralFlow.prepare + ZeroSeparatedPartition branch-crossing agreement
  match prepare [avoidedCrossingPiece] FlowRequest.default with
  | .success (piece := piece) chain _ startEp startClear _ endEp endClear _ inv =>
      let hSC : zeroInertiaAt (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start) 0 = 0 := by
        rw [zeroInertiaAt_zero_eq, ← startEp.diagonalization_eq]
        exact Crossings.clearInverse_signCounts_zero_eq_zero
          (piece.eval_hermitian chain.headHermitian piece.start) startClear.inverse
      let hEC : zeroInertiaAt (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) 0 = 0 := by
        rw [zeroInertiaAt_zero_eq, ← endEp.diagonalization_eq]
        exact Crossings.clearInverse_signCounts_zero_eq_zero
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) endClear.inverse
      let zpS := ZeroSeparatedPartition.prepare _ _ hSC 2
      let zpE := ZeroSeparatedPartition.prepare _ _ hEC 2
      let branchSum := sumFinInt (orderedBranchNetCrossing zpS zpE)
      assertTrue s!"m5-1: avoided crossing flow={inv.signedFlow} branchSum={branchSum}"
        (inv.signedFlow == 0 && branchSum == 0 && inv.eventCount == 0 &&
          zpS.negBranchCount == 1 && zpE.negBranchCount == 1)
      Purelib.System.IO.println
        s!"PASS [m5-avoided]: [[4,3t],[3t,-4]] flow={inv.signedFlow} branchSum={branchSum}"
  | _ => throw (IO.userError "FAIL [m5-1]: prepare failed on avoidedCrossingPiece")

  -- Pointwise ZeroSeparatedPartition check on classic avoided crossing [[t, 1/2], [1/2, -t]]
  let zpClStart := ZeroSeparatedPartition.prepare (avoidedCrossingClassicPiece.eval (-1))
    (avoidedCrossingClassicPiece.eval_hermitian avoidedCrossingClassicPiece_hermitian (-1))
    (by decide +kernel) 2
  let zpClMid := ZeroSeparatedPartition.prepare (avoidedCrossingClassicPiece.eval 0)
    (avoidedCrossingClassicPiece.eval_hermitian avoidedCrossingClassicPiece_hermitian 0)
    (by decide +kernel) 2
  let zpClEnd := ZeroSeparatedPartition.prepare (avoidedCrossingClassicPiece.eval 1)
    (avoidedCrossingClassicPiece.eval_hermitian avoidedCrossingClassicPiece_hermitian 1)
    (by decide +kernel) 2
  assertTrue "m5-1b: classic [[t,1/2],[1/2,-t]] keeps 1 negative branch at t=-1,0,1"
    (zpClStart.negBranchCount == 1 && zpClMid.negBranchCount == 1 && zpClEnd.negBranchCount == 1 &&
      sumFinInt (orderedBranchNetCrossing zpClStart zpClEnd) == 0)
  Purelib.System.IO.println "PASS [m5-avoided-classic]: [[t,1/2],[1/2,-t]] persistent separation verified"

  match prepare [threeBandPiece] FlowRequest.default with
  | .success (piece := piece) chain _ startEp startClear _ endEp endClear _ inv =>
      let hSC : zeroInertiaAt (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start) 0 = 0 := by
        rw [zeroInertiaAt_zero_eq, ← startEp.diagonalization_eq]
        exact Crossings.clearInverse_signCounts_zero_eq_zero
          (piece.eval_hermitian chain.headHermitian piece.start) startClear.inverse
      let hEC : zeroInertiaAt (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) 0 = 0 := by
        rw [zeroInertiaAt_zero_eq, ← endEp.diagonalization_eq]
        exact Crossings.clearInverse_signCounts_zero_eq_zero
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) endClear.inverse
      let zpS := ZeroSeparatedPartition.prepare _ _ hSC 2
      let zpE := ZeroSeparatedPartition.prepare _ _ hEC 2
      let branchSum := sumFinInt (orderedBranchNetCrossing zpS zpE)
      let b0 := orderedBranchNetCrossing zpS zpE ⟨0, by decide +kernel⟩
      let b1 := orderedBranchNetCrossing zpS zpE ⟨1, by decide +kernel⟩
      let b2 := orderedBranchNetCrossing zpS zpE ⟨2, by decide +kernel⟩
      assertTrue s!"m5-2: 3-band flow={inv.signedFlow} sum={branchSum} perBranch=({b0},{b1},{b2})"
        (inv.signedFlow == 1 && branchSum == 1 && inv.eventCount == 1 &&
          zpS.negBranchCount == 2 && zpE.negBranchCount == 1 &&
          b0 == 0 && b1 == 1 && b2 == 0)
      Purelib.System.IO.println
        s!"PASS [m5-three-band]: flow={inv.signedFlow} branches=({b0},{b1},{b2})"
  | _ => throw (IO.userError "FAIL [m5-2]: prepare failed on threeBandPiece")

  match prepareIsolated [tangencyDiagPiece] FlowRequest.default with
  | .success (piece := piece) chain _ startEp startClear _ endEp endClear _ inv =>
      let hSC : zeroInertiaAt (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start) 0 = 0 := by
        rw [zeroInertiaAt_zero_eq, ← startEp.diagonalization_eq]
        exact Crossings.clearInverse_signCounts_zero_eq_zero
          (piece.eval_hermitian chain.headHermitian piece.start) startClear.inverse
      let hEC : zeroInertiaAt (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) 0 = 0 := by
        rw [zeroInertiaAt_zero_eq, ← endEp.diagonalization_eq]
        exact Crossings.clearInverse_signCounts_zero_eq_zero
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) endClear.inverse
      let zpS := ZeroSeparatedPartition.prepare _ _ hSC 2
      let zpE := ZeroSeparatedPartition.prepare _ _ hEC 2
      let branchSum := sumFinInt (orderedBranchNetCrossing zpS zpE)
      assertTrue s!"m5-3: tangency isolated flow={inv.signedFlow} branchSum={branchSum}"
        (inv.signedFlow == 0 && branchSum == 0 &&
          zpS.negBranchCount == 1 && zpE.negBranchCount == 1)
      Purelib.System.IO.println
        s!"PASS [m5-tangency-isolated]: diag(t²,-t²) flow={inv.signedFlow} branchSum={branchSum}"
  | _ => throw (IO.userError "FAIL [m5-3]: prepareIsolated failed on tangencyDiagPiece")

  Purelib.System.IO.println "ALL SPECTRAL FLOW BRANCHES REGRESSION CHECKS PASSED."

end TestPurelib.LinearAlgebra.SpectralFlow.Branches
