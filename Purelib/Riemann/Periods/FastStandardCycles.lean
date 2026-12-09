module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.Field.ExplicitField
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
public import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
public import Purelib.Curves.Hyperelliptic.Branches.Cuts
public import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BoundaryCounts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Square
import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Gaussian.QuadraticForm.Perturbation
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Rational.Budget
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Compute
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Polynomial.Clearance.Box.Boundary.RootRadius
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.Polynomial.Geometry.Grid.RowCircuitOrder
public import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.Polynomial.Geometry.Grid.WindowBoundary
public import Purelib.Riemann.Meshes.FramedPuncturedGrid
public import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Meshes.PuncturedGridFaces
public import Purelib.Riemann.Periods.FastTaylorPrimitive
import Purelib.Riemann.RootContinuation.FastOwnerFrame
import Purelib.RootIsolation.Grid.Branch.Location
import Purelib.Tactic.Ring

/-!
# Fast certified evaluation on the exact standard hyperelliptic cycles

Extracts the exact standard branch order, consecutive pairs, terminal reference,
and based single-branch grid tours directly from a `FramedPuncturedGrid` without
building `RootEdgeBank` or `LiftedPuncturedGrid` at runtime, proves exact walk
equality with `PairedPeriodBank` / `PeriodPrograms.Prepared`, and evaluates
certified rational ball enclosures for `(A, B, Ω = A⁻¹ B)` via adaptive
`TaylorChain` antiderivatives and scaled matrix inversion.
-/

namespace Purelib.Riemann.Periods.FastStandardCycles

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.FramedBranchCellBank
  (BasedBranchLoop)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank
  (CircuitPartition)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs (LabelPairs)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
  (GaussianMatrix RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm.Perturbation
  (imaginaryQuadraticForm_sub_automaticBudget_le)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Rational.Budget (automaticBudget totalBudget)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Geometry.Grid.Walks (Walk Edge)
open Purelib.Riemann.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Riemann.Periods.FastTaylorPrimitive
  (TaylorChain TaylorSubsegmentCert certifySegment natToRatFast subsegmentHalfVec unitIntervalBound)
open Purelib.Riemann.RootContinuation.FastOwnerFrame (approxSqrt)
open Purelib.RootIsolation.Grid.Branch.Location (BranchBudget BranchLocation)

/-! ## Part 1: One-pass `FramedPuncturedGrid` for strictly interior branch boxes -/

/-- Construct a `FramedBranchCellBank` in one coarse grid pass when every initial branch box is
strictly interior to `Cuts.Ambient curve`. -/
public def framedBankOnePass {g : Nat} (curve : HyperellipticCurve (g + 1))
    (branches : BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree)
    (interior : ∀ i : BranchIsolation.Data.Index branches,
      (branches.track higher i).initial.box.StrictInterior (Cuts.Ambient curve)) :
    FramedBranchCellBank curve branches higher :=
  let baseGrid := BranchGrid.branchGrid curve branches higher 0
  let clearance := Purelib.Polynomial.Clearance.Box.Boundary.RootRadius.largeSquare_boundaryClearance
    (BranchIsolation.degreePositive curve)
  let ext := Purelib.Polynomial.Geometry.Grid.FramedClearGrid.FramedExtension.build baseGrid clearance []
  let budget := BranchBudget.ofGrid ext.grid
  let rows : Purelib.Data.Vector (BranchCellBank.BranchCellRow ext.grid) branches.siteCount :=
    vectorOfFn fun index =>
      let current := Cuts.refinedState branches higher index 0
      let member := BranchGrid.refinedState_mem_branchStates curve branches higher 0 index
      let x := Purelib.Polynomial.Geometry.Grid.FromStates.ofStates_x_bounds _ member
      let y := Purelib.Polynomial.Geometry.Grid.FromStates.ofStates_y_bounds _ member
      let loc := BranchLocation.acquire budget
        (BranchIsolation.degreePositive curve) (branches.track higher index) current
        (ext.originalIncluded.vertical _ x.1) (ext.originalIncluded.vertical _ x.2)
        (ext.originalIncluded.horizontal _ y.1) (ext.originalIncluded.horizontal _ y.2)
      ⟨current, loc⟩
  { grid := ext.grid
    baseIncluded := ext.originalIncluded
    budget := budget
    rows := rows
    original_eq := fun index => by rw [vectorOfFn_apply]
    frame := ext.frame
    holesInterior := fun index => by
      change ((rows index).location.cell).box.StrictInterior (Cuts.Ambient curve)
      rw [vectorOfFn_apply]
      dsimp only
      exact Box.Refinement.StrictInterior.of_refines (interior index)
        (BranchLocation.acquire budget
          (BranchIsolation.degreePositive curve) (branches.track higher index)
          (Cuts.refinedState branches higher index 0) _ _ _ _).cell_refines }

/-- Construct a `FramedPuncturedGrid` in one coarse pass when all initial branch boxes are strictly
interior to `Cuts.Ambient curve`. -/
public def framedPuncturedGridFast {g : Nat} (curve : HyperellipticCurve (g + 1))
    (branches : BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree)
    (interior : ∀ i : BranchIsolation.Data.Index branches,
      (branches.track higher i).initial.box.StrictInterior (Cuts.Ambient curve)) :
    FramedPuncturedGrid curve branches higher :=
  let bank := framedBankOnePass curve branches higher interior
  { bank := bank, faces := Purelib.Riemann.Meshes.PuncturedGridFaces.PuncturedFaces.build bank.toBranchCellBank }

/-! ## Part 2: Exact base-grid standard cycles (zero `LiftedPuncturedGrid` / `RootEdgeBank`) -/

set_option genInjectivity false in
/-- Purely base-grid extraction of the exact standard branch order, consecutive A-pairs, terminal
reference branch, and based single-branch loops on `base : FramedPuncturedGrid`. -/
public structure BaseStandardCycles {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    (base : FramedPuncturedGrid curve branches higher) where
  /-- The full ambient grid window of the framed bank. -/
  window : Purelib.Polynomial.Geometry.Grid.WindowBoundary.Window base.bank.grid (Cuts.Ambient curve)
  /-- The regular/hole classification of the canonical window circuit tree. -/
  partition : CircuitPartition base.faces window.circuits
  /-- The ordered branch labels read from `partition`. -/
  labels : List (BranchIsolation.Data.Index branches)
  /-- Exact equality `labels = partition.labels`. -/
  labels_eq : labels = partition.labels
  /-- The exact split of `labels` into `genus` consecutive pairs plus terminal reference. -/
  split : LabelPairs genus labels
  /-- Cached based single-branch loops for every branch index. -/
  loops : Purelib.Data.Vector.DependentVector
    (fun index : BranchIsolation.Data.Index branches => BasedBranchLoop base.bank index)

constructive_injectivity BaseStandardCycles

namespace BaseStandardCycles

variable {genus : Nat} {curve : HyperellipticCurve genus}
  {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}

/-- Build `BaseStandardCycles` directly from `base : FramedPuncturedGrid` without lifting edges. -/
public def build (base : FramedPuncturedGrid curve branches higher) : BaseStandardCycles base := by
  let window := base.bank.frame.window
  let partition := CircuitPartition.build base.faces window.circuits
  let labels := partition.labels
  have hUnique : labels.Nodup := partition.labels_unique window.circuits_unique
  have hComplete : ∀ index : BranchIsolation.Data.Index branches, index ∈ labels := by
    intro index
    exact (partition.labels_exact index).mpr
      (window.circuits_member.mpr ⟨base.bank.cell_mem index, (base.bank.cell index).box_refines⟩)
  have hLen : labels.length = branches.siteCount := by
    let all := List.ofFn (fun index : BranchIsolation.Data.Index branches => index)
    have hAllUnique : all.Nodup := BoundaryCounts.nodup_ofFn_injective _ (fun _ _ h => h)
    have hEq : labels.length = all.length := Nat.le_antisymm
      (Purelib.Data.List.Nodup.nodup_length_le_of_mem hUnique hAllUnique
        (fun index _ => Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩))
      (Purelib.Data.List.Nodup.nodup_length_le_of_mem hAllUnique hUnique
        (fun index _ => hComplete index))
    exact hEq.trans Purelib.Data.List.OfFn.Basic.length_ofFn
  have hShape : labels.length = 2 * genus + 1 ∨ labels.length = 2 * genus + 2 := by
    have hDeg := hLen.trans branches.count_eq
    cases curve.degreeShape with
    | odd h => exact Or.inl (hDeg.trans h)
    | even h => exact Or.inr (hDeg.trans h)
  let split := LabelPairs.build genus labels hShape
  let loops := Purelib.Data.Vector.DependentVector.ofFn (BasedBranchLoop.build base.bank)
  exact ⟨window, partition, labels, rfl, split, loops⟩

/-- The `(left, right)` branch-index pair of standard cycle `index : Fin genus`. -/
@[expose] public def pairAt {base : FramedPuncturedGrid curve branches higher}
    (cycles : BaseStandardCycles base) (index : Fin genus) :
    BranchIsolation.Data.Index branches × BranchIsolation.Data.Index branches :=
  cycles.split.pairs.get (Fin.cast cycles.split.count_eq.symm index)

/-- The terminal reference branch index shared by all standard B-cycles. -/
@[expose] public def referenceBranch {base : FramedPuncturedGrid curve branches higher}
    (cycles : BaseStandardCycles base) : BranchIsolation.Data.Index branches :=
  cycles.split.ending.reference

/-- The based single-branch grid walk around branch `b`. -/
@[expose] public def loopWalk {base : FramedPuncturedGrid curve branches higher}
    (cycles : BaseStandardCycles base) (b : BranchIsolation.Data.Index branches) :
    Walk base.bank.grid (Cuts.Ambient curve).anchor (Cuts.Ambient curve).anchor :=
  (cycles.loops.get b).reference.walk

/-- The exact base-grid walk of standard cycle `A_i`: `loopWalk l_i` followed by `loopWalk r_i`. -/
@[expose] public def aWalk {base : FramedPuncturedGrid curve branches higher}
    (cycles : BaseStandardCycles base) (index : Fin genus) :
    Walk base.bank.grid (Cuts.Ambient curve).anchor (Cuts.Ambient curve).anchor :=
  let pr := cycles.pairAt index
  (cycles.loopWalk pr.1).append (cycles.loopWalk pr.2)

/-- Concatenation of the earlier standard A-walks `A_0 · ... · A_{k-1}`. -/
@[expose] public def priorAWalk {base : FramedPuncturedGrid curve branches higher}
    (cycles : BaseStandardCycles base) : (k : Nat) → k ≤ genus →
    Walk base.bank.grid (Cuts.Ambient curve).anchor (Cuts.Ambient curve).anchor
  | 0, _ => Walk.nil (Cuts.Ambient curve).anchor
  | k + 1, hk =>
      (cycles.priorAWalk k (Nat.le_of_succ_le hk)).append
        (cycles.aWalk ⟨k, hk⟩)

/-- The exact base-grid walk of standard cycle `B_i`:
`loopWalk l_i`, followed by `loopWalk ref`, followed by `A_0 · ... · A_{i-1}`. -/
@[expose] public def bWalk {base : FramedPuncturedGrid curve branches higher}
    (cycles : BaseStandardCycles base) (index : Fin genus) :
    Walk base.bank.grid (Cuts.Ambient curve).anchor (Cuts.Ambient curve).anchor :=
  let pr := cycles.pairAt index
  ((cycles.loopWalk pr.1).append (cycles.loopWalk cycles.referenceBranch)).append
    (cycles.priorAWalk index.val (Nat.le_of_lt index.isLt))

/-- `CircuitPartition.build` preserves its label list along equality of the underlying circuit tree. -/
private theorem circuitPartition_build_labels_eq
    {base : FramedPuncturedGrid curve branches higher}
    {pt : Canonical}
    {t1 t2 : Purelib.Polynomial.Geometry.Grid.RowCircuitOrder.CellCircuits base.bank.grid pt}
    (h : t1 = t2) :
    (CircuitPartition.build base.faces t1).labels =
      (CircuitPartition.build base.faces t2).labels := by
  cases h
  rfl

/-- Readback: `(BaseStandardCycles.build base).loopWalk b` equals
`(BasedBranchLoop.build base.bank b).reference.walk`. -/
public theorem build_loopWalk (base : FramedPuncturedGrid curve branches higher)
    (b : BranchIsolation.Data.Index branches) :
    (BaseStandardCycles.build base).loopWalk b =
      (BasedBranchLoop.build base.bank b).reference.walk := by
  unfold BaseStandardCycles.build BaseStandardCycles.loopWalk
  dsimp only
  rw [Purelib.Data.Vector.DependentVector.ofFn_get]

/-- Readback: `(BaseStandardCycles.build base).split` is built by `LabelPairs.build` on its labels. -/
public theorem build_split_eq (base : FramedPuncturedGrid curve branches higher) :
    ∃ hShape : (BaseStandardCycles.build base).labels.length = 2 * genus + 1 ∨
        (BaseStandardCycles.build base).labels.length = 2 * genus + 2,
      (BaseStandardCycles.build base).split =
        LabelPairs.build genus (BaseStandardCycles.build base).labels hShape :=
  ⟨_, rfl⟩

/-- Exact branch-order equality: `BaseStandardCycles.build base` produces the identical ordered
branch list as `BasedBranchBank.ordered` on ANY `LiftedPuncturedGrid base`. -/
public theorem labels_eq_ordered {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (sheet : Fin 2) :
    let bank := BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    (BaseStandardCycles.build base).labels = ordered.prepared.labels := by
  intro bank ordered
  change (CircuitPartition.build base.faces base.bank.frame.window.circuits).labels =
    (CircuitPartition.build base.faces ordered.prepared.ordered.tree).labels
  exact circuitPartition_build_labels_eq ordered.prepared.ordered.tree_eq.symm

end BaseStandardCycles

/-! ## Part 3: Certified `TaylorChain` integration along grid walks and single-branch tours -/

/-- Purely algebraic sheet-independent pointwise inverse-root error bound:
if `y^2 = f(z)`, `normSq (f(z) * h^2 - 1) ≤ delta`, and `1/2 < (y * h).re`, then
`normSq (h - y⁻¹) ≤ (16 / 9) * normSq h * delta` (no lower bound on `f(z)` required). -/
public theorem normSq_inv_sub_le_self {fz y h : Canonical} {delta : Rational}
    (hsq : y * y = fz) (hne : y ≠ 0)
    (hres : normSq (fz * (h * h) - 1) ≤ delta)
    (hsheet : 1 / 2 < (y * h).re) :
    normSq (h - Canonical.inv y) ≤ (16 / 9) * normSq h * delta := by
  have hBase := FastTaylorPrimitive.normSq_inv_sub_le hsq hne hres hsheet
  have hyNormPos : 0 < normSq y := Norm.Basic.normSq_pos hne
  have hDeltaNonneg : 0 ≤ delta := le_trans (Norm.Basic.normSq_nonneg _) hres
  have hwNorm : (1 / 4 : Rational) < normSq (y * h) := by
    have hwRePos : 0 < (y * h).re := lt_trans (by decide) hsheet
    have hSq1 : (1 / 2 : Rational) * (1 / 2) < (1 / 2) * (y * h).re :=
      Arithmetic.mul_lt_mul_of_pos_left_direct (by decide) hsheet
    have hSq2 : (1 / 2 : Rational) * (y * h).re < (y * h).re * (y * h).re :=
      Arithmetic.mul_lt_mul_of_pos_right_direct hsheet hwRePos
    have hSq : (1 / 2 : Rational) * (1 / 2) < (y * h).re * (y * h).re := lt_trans hSq1 hSq2
    have h14 : (1 / 2 : Rational) * (1 / 2) = 1 / 4 := by decide
    rw [h14] at hSq
    have hGe : (y * h).re * (y * h).re ≤ normSq (y * h) := by
      rw [Norm.Basic.normSq_eq_canonical]
      have hIm : 0 ≤ (y * h).im * (y * h).im := Square.mul_self_nonneg (y * h).im
      have hAdd := Arithmetic.add_le_add_direct (le_refl ((y * h).re * (y * h).re)) hIm
      have hz : (y * h).re * (y * h).re + 0 = (y * h).re * (y * h).re := by ring1
      rw [hz] at hAdd
      exact hAdd
    exact lt_of_lt_of_le hSq hGe
  have hMul : (1 : Rational) ≤ 4 * (normSq y * normSq h) := by
    rw [Norm.Basic.normSq_mul] at hwNorm
    have h4 := Arithmetic.mul_le_mul_of_nonneg_left_direct hwNorm.le (by decide : (0 : Rational) ≤ 4)
    have h41 : (4 : Rational) * (1 / 4) = 1 := by decide
    rwa [h41] at h4
  have hDiv : delta / normSq y ≤ 4 * normSq h * delta := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hInvPos : 0 < (normSq y)⁻¹ := Field.inv_pos_direct hyNormPos
    have hStep := Arithmetic.mul_le_mul_of_nonneg_right_direct hMul hInvPos.le
    have hCancel : normSq y * (normSq y)⁻¹ = 1 :=
      Purelib.Algebra.Field.ExplicitField.mul_inv_cancel (normSq y) (ne_of_gt hyNormPos)
    have hR : 4 * (normSq y * normSq h) * (normSq y)⁻¹ = 4 * normSq h := by
      calc
        4 * (normSq y * normSq h) * (normSq y)⁻¹ =
            4 * normSq h * (normSq y * (normSq y)⁻¹) := by ring1
        _ = 4 * normSq h * 1 := by rw [hCancel]
        _ = 4 * normSq h := by ring1
    have hL : (1 : Rational) * (normSq y)⁻¹ = (normSq y)⁻¹ := by ring1
    rw [hL, hR] at hStep
    have hStep2 := Arithmetic.mul_le_mul_of_nonneg_right_direct hStep hDeltaNonneg
    have hL2 : (normSq y)⁻¹ * delta = delta * (normSq y)⁻¹ := by ring1
    rwa [hL2] at hStep2
  have hScale := Arithmetic.mul_le_mul_of_nonneg_left_direct hDiv (by decide : (0 : Rational) ≤ 4 / 9)
  have hConst : (4 / 9 : Rational) * 4 = 16 / 9 := by decide
  have hR2 : (4 / 9 : Rational) * (4 * normSq h * delta) = (16 / 9) * normSq h * delta := by
    calc
      (4 / 9 : Rational) * (4 * normSq h * delta) = ((4 / 9 : Rational) * 4) * normSq h * delta := by ring1
      _ = (16 / 9) * normSq h * delta := by rw [hConst]
  rw [hR2] at hScale
  exact le_trans hBase hScale

/-- Conservative squared-error bound for one `TaylorSubsegmentCert` integrating `x^k dx / y`:
`(64 / 9) * unitIntervalBound(integrandPoly k) * delta`. -/
@[expose] public def subsegmentErrorSq {f : CoefficientPolynomial} {a b : Canonical} {delta : Rational}
    (cert : TaylorSubsegmentCert f a b delta) (k : Nat) : Rational :=
  (64 / 9) * unitIntervalBound (cert.integrandPoly k) * delta

/-- Sum of per-subsegment error bounds along a `TaylorChain`. -/
@[expose] public def chainErrorSum {f : CoefficientPolynomial} {delta : Rational} (k : Nat) :
    {a b : Canonical} → TaylorChain f delta a b → Rational
  | _, _, .single cert => subsegmentErrorSq cert k
  | _, _, .cons head tail => subsegmentErrorSq head k + chainErrorSum k tail

set_option genInjectivity false in
/-- A certified list of `TaylorChain`s matching every edge of a grid walk `walk`, with verified
sheet alignment across every edge junction. -/
public inductive WalkTaylorCert {f : CoefficientPolynomial} {ambient : Box}
    {grid : ClearGrid f ambient} (delta : Rational) :
    {u v : Canonical} → Walk grid u v → Type where
  /-- Empty walk at `point` with initial root approximation `rootApprox`. -/
  | nil (point rootApprox : Canonical) : WalkTaylorCert delta (Walk.nil point)
  /-- One certified grid edge followed by a certified tail walk. -/
  | cons {u m v : Canonical} {edge : Edge grid u m} {tail : Walk grid m v}
      (chain : TaylorChain f delta u m)
      (rest : WalkTaylorCert delta tail) :
      WalkTaylorCert delta (Walk.cons edge tail)

constructive_injectivity WalkTaylorCert

namespace WalkTaylorCert

variable {f : CoefficientPolynomial} {ambient : Box}
  {grid : ClearGrid f ambient} {delta : Rational}

/-- Fast certified integral of `x^k dx / y` along the walk. -/
@[expose] public def integral (k : Nat) : {u v : Canonical} → {w : Walk grid u v} →
    WalkTaylorCert delta w → Canonical
  | _, _, _, .nil _ _ => 0
  | _, _, _, .cons chain rest => chain.integral k + rest.integral k

/-- Total number of certified Taylor subsegments across the walk. -/
@[expose] public def subsegments : {u v : Canonical} → {w : Walk grid u v} →
    WalkTaylorCert delta w → Nat
  | _, _, _, .nil _ _ => 0
  | _, _, _, .cons chain rest => chain.length + rest.subsegments

/-- Sum of per-subsegment squared error bounds across the walk. -/
@[expose] public def rawErrorSum (k : Nat) : {u v : Canonical} → {w : Walk grid u v} →
    WalkTaylorCert delta w → Rational
  | _, _, _, .nil _ _ => 0
  | _, _, _, .cons chain rest => chainErrorSum k chain + rest.rawErrorSum k

/-- Cauchy–Schwarz total squared-error bound `subsegments * rawErrorSum k` for the walk integral. -/
@[expose] public def errorBoundSq (k : Nat) {u v : Canonical} {w : Walk grid u v}
    (cert : WalkTaylorCert delta w) : Rational :=
  natToRatFast cert.subsegments * cert.rawErrorSum k

/-- Ending square-root approximation carried out of the walk. -/
@[expose] public def endApprox : {u v : Canonical} → {w : Walk grid u v} →
    WalkTaylorCert delta w → Canonical
  | _, _, _, .nil _ r => r
  | _, _, _, .cons chain (.nil _ _) => chain.endApprox
  | _, _, _, .cons _ rest@(.cons _ _) => rest.endApprox

end WalkTaylorCert

/-- Certify a grid walk edge-by-edge via `FastTaylorPrimitive.certifySegment`, chaining the ending
square-root approximation across every vertex. -/
public def certifyWalk {f : CoefficientPolynomial} {ambient : Box}
    {grid : ClearGrid f ambient}
    (delta : Rational) (order bits maxDepth : Nat) :
    {u v : Canonical} → (walk : Walk grid u v) → (startApprox : Canonical) →
    Option (WalkTaylorCert delta walk)
  | _, _, .nil pt, startApprox => some (.nil pt startApprox)
  | u, _, .cons (middle := m) _edge tail, startApprox =>
      match certifySegment f u m startApprox delta order bits maxDepth with
      | none => none
      | some chain =>
          match certifyWalk delta order bits maxDepth tail chain.endApprox with
          | none => none
          | some rest => some (.cons chain rest)

set_option genInjectivity false in
/-- One certified grid edge stored in the undirected segment cache together with its precomputed
endpoint `invRoot` evaluations, subsegment count, and `(integral, rawErrorSum)` pairs for all
`dim` holomorphic differentials `x^k dx / y`. -/
private structure CachedEdge (f : CoefficientPolynomial) (delta : Rational) (dim : Nat) where
  /-- Starting endpoint of the cached segment. -/
  start : Canonical
  /-- Ending endpoint of the cached segment. -/
  finish : Canonical
  /-- Certified Taylor chain covering `[start, finish]`. -/
  chain : TaylorChain f delta start finish
  /-- Cached `chain.headStartInvRoot`. -/
  startInv : Canonical
  /-- Cached `chain.tailEndInvRoot`. -/
  endInv : Canonical
  /-- Cached `chain.length`. -/
  subCount : Nat
  /-- Cached `(integral k, chainErrorSum k)` for every `k : Fin dim`. -/
  data : Purelib.Data.Vector (Canonical × Rational) dim

/-- Negate the integral components of a cached `(integral, errSum)` vector. -/
private def negateEdgeData {dim : Nat} (data : Purelib.Data.Vector (Canonical × Rational) dim) :
    Purelib.Data.Vector (Canonical × Rational) dim :=
  vectorOfFn fun k =>
    let pr := data.get k
    (-pr.1, pr.2)

/-- Add two per-differential `(integral, errSum)` vectors entrywise. -/
private def addEdgeData {dim : Nat}
    (a b : Purelib.Data.Vector (Canonical × Rational) dim) :
    Purelib.Data.Vector (Canonical × Rational) dim :=
  vectorOfFn fun k =>
    let pa := a.get k
    let pb := b.get k
    (pa.1 + pb.1, pa.2 + pb.2)

/-- Zero `(integral, errSum)` vector for an empty walk. -/
private def zeroEdgeData (dim : Nat) : Purelib.Data.Vector (Canonical × Rational) dim :=
  vectorOfFn fun _ => (0, 0)

/-- Build a `CachedEdge` once from a freshly certified `TaylorChain`. -/
private def mkCachedEdge {f : CoefficientPolynomial} {delta : Rational} (dim : Nat)
    (u m : Canonical) (chain : TaylorChain f delta u m) : CachedEdge f delta dim where
  start := u
  finish := m
  chain := chain
  startInv := chain.headStartInvRoot
  endInv := chain.tailEndInvRoot
  subCount := chain.length
  data := vectorOfFn fun k => chain.integralAndErrorSum k.val

/-- Match a cached forward chain against `startApprox` using cached `startInv` (no polynomial eval). -/
private def alignForwardChain {f : CoefficientPolynomial} {delta : Rational} {dim : Nat}
    {u m : Canonical} (chain : TaylorChain f delta u m) (startInv : Canonical)
    (subCount : Nat) (data : Purelib.Data.Vector (Canonical × Rational) dim)
    (startApprox : Canonical) :
    Option (TaylorChain f delta u m × Nat × Purelib.Data.Vector (Canonical × Rational) dim) :=
  if 1 / 2 < (startApprox * startInv).re then
    if hCheck : 1 / 2 < (startApprox * chain.headStartInvRoot).re then
      some (chain.realignStart startApprox hCheck, subCount, data)
    else none
  else if 1 / 2 < (startApprox * (-startInv)).re then
    let negChain := chain.negate
    if hOpp : 1 / 2 < (startApprox * negChain.headStartInvRoot).re then
      some (negChain.realignStart startApprox hOpp, subCount, negateEdgeData data)
    else none
  else none

/-- Match a cached reversed chain against `startApprox` using cached `endInv` (checking opposite
sheet first, since return legs negate both `dx` and `y` so integrals stay `+data`). -/
private def alignReverseChain {f : CoefficientPolynomial} {delta : Rational} {dim : Nat}
    {u m : Canonical} (chain : TaylorChain f delta m u) (endInv : Canonical)
    (subCount : Nat) (data : Purelib.Data.Vector (Canonical × Rational) dim)
    (startApprox : Canonical) :
    Option (TaylorChain f delta u m × Nat × Purelib.Data.Vector (Canonical × Rational) dim) :=
  if 1 / 2 < (startApprox * (-endInv)).re then
    let revNeg := chain.reverse.negate
    if hOpp : 1 / 2 < (startApprox * revNeg.headStartInvRoot).re then
      some (revNeg.realignStart startApprox hOpp, subCount, data)
    else none
  else if 1 / 2 < (startApprox * endInv).re then
    let revChain := chain.reverse
    if hSame : 1 / 2 < (startApprox * revChain.headStartInvRoot).re then
      some (revChain.realignStart startApprox hSame, subCount, negateEdgeData data)
    else none
  else none

/-- Look up an undirected grid edge `(u, m)` in `cache`, reusing forward or reversed chains and
precomputed `(integral, errSum)` vectors on either square-root sheet. -/
private def lookupEdge {f : CoefficientPolynomial} {delta : Rational} {dim : Nat}
    (u m startApprox : Canonical) : List (CachedEdge f delta dim) →
    Option (TaylorChain f delta u m × Nat × Purelib.Data.Vector (Canonical × Rational) dim)
  | [] => none
  | entry :: rest =>
      if hFwd : entry.start = u ∧ entry.finish = m then
        let chain : TaylorChain f delta u m := hFwd.1 ▸ hFwd.2 ▸ entry.chain
        match alignForwardChain chain entry.startInv entry.subCount entry.data startApprox with
        | some hit => some hit
        | none => lookupEdge u m startApprox rest
      else if hRev : entry.start = m ∧ entry.finish = u then
        let chain : TaylorChain f delta m u := hRev.1 ▸ hRev.2 ▸ entry.chain
        match alignReverseChain chain entry.endInv entry.subCount entry.data startApprox with
        | some hit => some hit
        | none => lookupEdge u m startApprox rest
      else lookupEdge u m startApprox rest

set_option genInjectivity false in
/-- Certified walk together with its pre-accumulated subsegment count and per-differential
`(integral, rawErrorSum)` vector. -/
private structure CachedWalkResult {f : CoefficientPolynomial} {ambient : Box}
    {grid : ClearGrid f ambient} (delta : Rational) (dim : Nat)
    {u v : Canonical} (walk : Walk grid u v) where
  /-- Certified edge-by-edge Taylor chains for `walk`. -/
  cert : WalkTaylorCert delta walk
  /-- Total certified subsegments across `walk`. -/
  subCount : Nat
  /-- Accumulated `(integral k, rawErrorSum k)` for each `k : Fin dim`. -/
  data : Purelib.Data.Vector (Canonical × Rational) dim

/-- Certify a grid walk edge-by-edge while caching every newly certified undirected edge and
accumulating `(integral, rawErrorSum)` directly from cached edge summaries. -/
private def certifyWalkCached {f : CoefficientPolynomial} {ambient : Box}
    {grid : ClearGrid f ambient}
    (delta : Rational) (dim order bits maxDepth : Nat) :
    {u v : Canonical} → (walk : Walk grid u v) → (startApprox : Canonical) →
    List (CachedEdge f delta dim) →
    Option (CachedWalkResult delta dim walk × List (CachedEdge f delta dim))
  | _, _, .nil pt, startApprox, cache =>
      some (⟨.nil pt startApprox, 0, zeroEdgeData dim⟩, cache)
  | u, _, .cons (middle := m) _edge tail, startApprox, cache =>
      match lookupEdge u m startApprox cache with
      | some (chain, edgeSubs, edgeData) =>
          match certifyWalkCached delta dim order bits maxDepth tail chain.endApprox cache with
          | none => none
          | some (rest, cache') =>
              some (⟨.cons chain rest.cert, edgeSubs + rest.subCount, addEdgeData edgeData rest.data⟩, cache')
      | none =>
          match certifySegment f u m startApprox delta order bits maxDepth with
          | none => none
          | some chain =>
              let entry := mkCachedEdge dim u m chain
              let cache1 := entry :: cache
              match certifyWalkCached delta dim order bits maxDepth tail chain.endApprox cache1 with
              | none => none
              | some (rest, cache2) =>
                  some (⟨.cons chain rest.cert, entry.subCount + rest.subCount,
                    addEdgeData entry.data rest.data⟩, cache2)

/-- Structural-recursion helper certifying tours `0 .. k-1` while threading the shared edge cache. -/
private def certifyToursCachedGo {f : CoefficientPolynomial} {ambient : Box}
    {grid : ClearGrid f ambient} {n : Nat} {u v : Canonical}
    (walks : Fin n → Walk grid u v) (anchorApprox : Canonical)
    (delta : Rational) (dim order bits maxDepth : Nat) :
    (k : Nat) → (hk : k ≤ n) → List (CachedEdge f delta dim) →
    Option ((∀ i : Fin n, i.val < k → CachedWalkResult delta dim (walks i)) × List (CachedEdge f delta dim))
  | 0, _, cache => some (fun i hi => (Nat.not_lt_zero i.val hi).elim, cache)
  | k + 1, hk, cache =>
      match certifyToursCachedGo walks anchorApprox delta dim order bits maxDepth k (Nat.le_of_succ_le hk) cache with
      | none => none
      | some (prev, cache1) =>
          match certifyWalkCached delta dim order bits maxDepth (walks ⟨k, hk⟩) anchorApprox cache1 with
          | none => none
          | some (res, cache2) =>
              some (fun i hi =>
                if hlt : i.val < k then prev i hlt
                else
                  have heq : i = ⟨k, hk⟩ :=
                    Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt))
                  heq ▸ res, cache2)

/-- Certify all single-branch tours sharing one undirected edge and integral cache. -/
private def certifyToursCached {f : CoefficientPolynomial} {ambient : Box}
    {grid : ClearGrid f ambient} {n : Nat} {u v : Canonical}
    (walks : Fin n → Walk grid u v) (anchorApprox : Canonical)
    (delta : Rational) (dim order bits maxDepth : Nat) :
    Option (Purelib.Data.Vector.DependentVector (fun i : Fin n => CachedWalkResult delta dim (walks i))) :=
  match certifyToursCachedGo walks anchorApprox delta dim order bits maxDepth n (Nat.le_refl n) [] with
  | none => none
  | some (all, _) => some (Purelib.Data.Vector.DependentVector.ofFn (fun i => all i i.isLt))

set_option genInjectivity false in
/-- Certified single-branch tour bank on `base : FramedPuncturedGrid`: retains the starting root
approximation at `anchor`, certified `WalkTaylorCert`s for every single-branch loop (with opposite-
sheet return verified), and the exact `OrderedBranchPairs` standard period matrices `(centerA, centerB)`
with certified entrywise squared-error bounds. -/
public structure TourBankCert {g : Nat} {curve : HyperellipticCurve (g + 1)}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    (base : FramedPuncturedGrid curve branches higher) (delta : Rational) where
  /-- Exact base-grid standard cycles extracted from `base`. -/
  cycles : BaseStandardCycles base
  /-- Starting square-root approximation at `(Cuts.Ambient curve).anchor` (sheet 0). -/
  anchorApprox : Canonical
  /-- Certified Taylor chains for every single-branch loop `loopWalk b`. -/
  tourCerts : Purelib.Data.Vector.DependentVector
    (fun b : BranchIsolation.Data.Index branches => WalkTaylorCert delta (cycles.loopWalk b))
  /-- Every single-branch loop returns to the opposite sheet `-anchorApprox` at `anchor`. -/
  sheetFlip : ∀ b : BranchIsolation.Data.Index branches,
    normSq ((tourCerts.get b).endApprox + anchorApprox) < normSq anchorApprox / 4
  /-- Cached standard A-period matrix center computed by `A_{k,i} = I_k(l_i) - I_k(r_i)`. -/
  centerA : GaussianMatrix (g + 1)
  /-- Cached standard B-period matrix center computed by `B_{k,i} = (I_k(l_i) - I_k(ref)) + ∑_{j<i} A_{k,j}`. -/
  centerB : GaussianMatrix (g + 1)
  /-- Certified entrywise squared-error upper bound for `centerA` (uniform across entries). -/
  errSqA : Rational
  /-- Certified entrywise squared-error upper bound for `centerB` (uniform across entries). -/
  errSqB : Rational
  /-- Total certified subsegments across all single-branch tours. -/
  totalSubsegments : Nat

constructive_injectivity TourBankCert

/-- Helper: check `sheetFlip` for all indices `0 .. n-1` via structural recursion. -/
private def checkAllSheetFlips {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (k : Nat) → (hk : k ≤ n) → Option (PLift (∀ i : Fin n, i.val < k → p i))
  | 0, _ => some ⟨fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  | k + 1, hk =>
      match checkAllSheetFlips p k (Nat.le_of_succ_le hk) with
      | none => none
      | some prev =>
          if hcur : p ⟨k, hk⟩ then
            some ⟨fun i hi => by
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
              | inl hlt => exact prev.down i hlt
              | inr heq =>
                  have hFin : i = ⟨k, hk⟩ := Fin.ext heq
                  rw [hFin]
                  exact hcur⟩
          else none

/-- Structural-recursion helper for `maxFinRat`. -/
private def maxFinRatGo {n : Nat} (f : Fin n → Rational) : (k : Nat) → k ≤ n → Rational
  | 0, _ => 0
  | k + 1, hk => max (maxFinRatGo f k (Nat.le_of_succ_le hk)) (f ⟨k, hk⟩)

/-- Maximum of a finite `Fin n → Rational` table (floored at `0`). -/
private def maxFinRat {n : Nat} (f : Fin n → Rational) : Rational :=
  maxFinRatGo f n (Nat.le_refl n)

/-- Partial sum `∑_{j < k} f j` over `Fin n`. -/
private def partialSumFin {n : Nat} (f : Fin n → Canonical) : (k : Nat) → k ≤ n → Canonical
  | 0, _ => 0
  | k + 1, hk => partialSumFin f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Structural-recursion helper for `sumFinNat`. -/
private def sumFinNatGo {n : Nat} (f : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => sumFinNatGo f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Sum of `Fin n → Nat` values. -/
private def sumFinNat {n : Nat} (f : Fin n → Nat) : Nat :=
  sumFinNatGo f n (Nat.le_refl n)

/-- Certify all single-branch tours on `base : FramedPuncturedGrid` and assemble the exact
standard period matrices `(centerA, centerB)` and certified error bounds. -/
public def certifyTourBank {g : Nat} {curve : HyperellipticCurve (g + 1)}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    (base : FramedPuncturedGrid curve branches higher)
    (delta : Rational) (order bits maxDepth : Nat) :
    Option (TourBankCert base delta) :=
  let cycles := BaseStandardCycles.build base
  let anchor := (Cuts.Ambient curve).anchor
  let fAnchor := curve.polynomial.eval anchor
  let anchorApprox := approxSqrt fAnchor
  match certifyToursCached (fun b : BranchIsolation.Data.Index branches => cycles.loopWalk b)
      anchorApprox delta (g + 1) order bits maxDepth with
  | none => none
  | some tourResults =>
      let tourCerts : Purelib.Data.Vector.DependentVector
          (fun b : BranchIsolation.Data.Index branches => WalkTaylorCert delta (cycles.loopWalk b)) :=
        Purelib.Data.Vector.DependentVector.ofFn (fun b => (tourResults.get b).cert)
      match checkAllSheetFlips
          (fun b : BranchIsolation.Data.Index branches =>
            normSq ((tourCerts.get b).endApprox + anchorApprox) < normSq anchorApprox / 4)
          branches.siteCount (Nat.le_refl _) with
      | none => none
      | some hFlipsAll =>
          let hFlip : ∀ b, normSq ((tourCerts.get b).endApprox + anchorApprox) < normSq anchorApprox / 4 :=
            fun b => hFlipsAll.down b b.isLt
          -- Read pre-accumulated per-tour integrals and error bounds directly in O(1)
          let tourVal : BranchIsolation.Data.Index branches → Fin (g + 1) → Canonical :=
            fun b k => ((tourResults.get b).data.get k).1
          let tourErr : BranchIsolation.Data.Index branches → Fin (g + 1) → Rational :=
            fun b k =>
              let res := tourResults.get b
              natToRatFast res.subCount * (res.data.get k).2
          let centerA : GaussianMatrix (g + 1) := matrixOfFn fun k i =>
            let pr := cycles.pairAt i
            tourVal pr.1 k - tourVal pr.2 k
          let centerB : GaussianMatrix (g + 1) := matrixOfFn fun k i =>
            let pr := cycles.pairAt i
            let raw := tourVal pr.1 k - tourVal cycles.referenceBranch k
            raw + partialSumFin (fun j => centerA k j) i.val (Nat.le_of_lt i.isLt)
          let errAEntry : Fin (g + 1) → Fin (g + 1) → Rational := fun k i =>
            let pr := cycles.pairAt i
            2 * (tourErr pr.1 k + tourErr pr.2 k)
          let errSqA : Rational := maxFinRat fun k => maxFinRat fun i => errAEntry k i
          -- B_i combines (l_i, ref) plus i earlier A_j terms: at most 2 * (g + 1) tours total
          let maxTourErr : Rational := maxFinRat fun b => maxFinRat fun k => tourErr b k
          let factorB : Rational := natToRatFast (2 * (g + 1))
          let errSqB : Rational := factorB * factorB * maxTourErr
          let totalSubs : Nat := sumFinNat fun b => (tourResults.get b).subCount
          some
            { cycles := cycles
              anchorApprox := anchorApprox
              tourCerts := tourCerts
              sheetFlip := hFlip
              centerA := centerA
              centerB := centerB
              errSqA := errSqA
              errSqB := errSqB
              totalSubsegments := totalSubs }

/-! ## Part 4: Certified rational-ball matrix inversion, symmetry check, and positivity -/

set_option genInjectivity false in
/-- Certified rational ball enclosure for the normalized period matrix `Ω = A⁻¹ B`, computed from
approximate `(centerA, centerB)` with entrywise squared-error bounds `(errSqA, errSqB)`. -/
public structure CertifiedOmegaBall {n : Nat}
    (centerA centerB : GaussianMatrix n) (errSqA errSqB : Rational) where
  /-- Exact normalized two-sided inverse of `centerA`. -/
  invA : Basic.ScaledInverse centerA
  /-- The normalized inverse has scalar `1`. -/
  invA_unit : invA.scalar = 1
  /-- Certified center of `Ω = invA * centerB`. -/
  centerOmega : GaussianMatrix n
  /-- Exact readback `centerOmega = invA.inverse * centerB`. -/
  centerOmega_eq : centerOmega = Purelib.LinearAlgebra.Matrix.Multiplication.mul invA.inverse centerB
  /-- Certified strictly positive entrywise error radius `radOmega > 0` for `Ω`. -/
  radOmega : Rational
  /-- Positivity of `radOmega`. -/
  radOmega_pos : 0 < radOmega
  /-- Small-perturbation condition ensuring invertibility of every `A_true` in the ball. -/
  perturbation_small :
    4 * (natToRatFast n * (natToRatFast (n * n) * errSqA)) ≤ invA.actionMajorant⁻¹
  /-- Certified upper bound on `normSq (Ω_true r c - centerOmega r c)` from `perturbation_action_lower`. -/
  omega_err_bound :
    8 * invA.actionMajorant *
      (natToRatFast n * errSqB +
        natToRatFast n * (natToRatFast (n * n) * errSqA) *
          Purelib.LinearAlgebra.Gaussian.Norm.matrix centerOmega) <
      radOmega ^ 2
  /-- Maximum entrywise symmetry residual `normSq (centerOmega r c - centerOmega c r)`. -/
  maxSymmetryResidualSq : Rational

constructive_injectivity CertifiedOmegaBall

/-- Structural-recursion helper for `upperSqrtRat`. -/
private def shrinkSqrtUpper (bound : Rational) : Nat → (r : Rational) → 0 < r → bound < r ^ 2 →
    { s : Rational // 0 < s ∧ bound < s ^ 2 }
  | 0, r, hr, hlt => ⟨r, hr, hlt⟩
  | k + 1, r, hr, hlt =>
      let half := r / 2
      have hhalf : 0 < half := Field.div_pos_direct hr (by decide)
      if hcheck : bound < half ^ 2 then
        shrinkSqrtUpper bound k half hhalf hcheck
      else ⟨r, hr, hlt⟩

/-- Simple positive rational upper bound `r` with `bound < r^2`, found by dyadic scaling. -/
private def upperSqrtRat (bound : Rational) : { r : Rational // 0 < r ∧ bound < r ^ 2 } :=
  if hle : bound ≤ 0 then
    ⟨1, by decide, lt_of_le_of_lt hle (by decide)⟩
  else
    let hpos : 0 < bound := lt_of_not_ge hle
    let b1 : Rational := bound + 1
    have hb1Pos : 0 < b1 := lt_trans hpos (by
      have h := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) bound
      have hz : bound + 0 = bound := by ring1
      rwa [hz] at h)
    have hInit : bound < b1 ^ 2 := by
      have hSq : b1 ^ 2 = bound * bound + 2 * bound + 1 := by
        dsimp only [b1]
        ring1
      rw [hSq]
      have h1 : 0 ≤ bound * bound := Square.mul_self_nonneg bound
      have h2 : 0 < bound + 1 := hb1Pos
      have h3 : bound < bound + (bound * bound + (bound + 1)) := by
        have hsum : 0 < bound * bound + (bound + 1) :=
          lt_of_le_of_lt h1 (by
            have h := Arithmetic.add_lt_add_left_direct h2 (bound * bound)
            have hz : bound * bound + 0 = bound * bound := by ring1
            rwa [hz] at h)
        have h := Arithmetic.add_lt_add_left_direct hsum bound
        have hz : bound + 0 = bound := by ring1
        rwa [hz] at h
      have hEq : bound + (bound * bound + (bound + 1)) = bound * bound + 2 * bound + 1 := by ring1
      rwa [hEq] at h3
    shrinkSqrtUpper bound 64 b1 hb1Pos hInit

/-- Invert `centerA` via `Scaled.Compute.scaledInverse` + `ScaledInverse.normalize`, verify
perturbation invertibility, and compute a certified rational ball enclosure `CertifiedOmegaBall`
for `Ω = A⁻¹ B`. -/
public def certifyOmegaFromAB {n : Nat}
    (centerA centerB : GaussianMatrix n) (errSqA errSqB : Rational) :
    Option (CertifiedOmegaBall centerA centerB errSqA errSqB) :=
  let rawInv := Compute.scaledInverse centerA
  if hScalar : rawInv.scalar = 0 then
    none
  else
    let invA := rawInv.normalize hScalar
    have hUnit : invA.scalar = 1 := rawInv.normalize_scalar hScalar
    let centerOmega := Purelib.LinearAlgebra.Matrix.Multiplication.mul invA.inverse centerB
    let frobA : Rational := natToRatFast (n * n) * errSqA
    let nRat : Rational := natToRatFast n
    if hSmall : 4 * (nRat * frobA) ≤ invA.actionMajorant⁻¹ then
      let errBound := 8 * invA.actionMajorant *
        (nRat * errSqB + nRat * frobA * Purelib.LinearAlgebra.Gaussian.Norm.matrix centerOmega)
      let rad := upperSqrtRat errBound
      let maxSym := maxFinRat fun r => maxFinRat fun c => normSq (centerOmega r c - centerOmega c r)
      some
        { invA := invA
          invA_unit := hUnit
          centerOmega := centerOmega
          centerOmega_eq := rfl
          radOmega := rad.val
          radOmega_pos := rad.property.1
          perturbation_small := hSmall
          omega_err_bound := rad.property.2
          maxSymmetryResidualSq := maxSym }
    else none

/-! ## Direct rational-ball positivity certificate for any approximate matrix `Ω̃` -/

set_option genInjectivity false in
/-- Direct finite rational positivity certificate for an approximate Gaussian matrix `center`
with entrywise radius `radius > 0` and nonzero test vector `vector`.

Verifies purely in `ℚ` that
`epsilon + totalBudget (automaticBudget vector (constMatrix radius)) < Im(v^T center v)`,
certifying `epsilon < Im(v^T candidate v)` for every complex matrix `candidate` within `radius`
of `center`. -/
public structure DirectPositivityCert {genus : Nat}
    (center : GaussianMatrix genus) (radius : Rational)
    (vector : RationalVector genus) where
  /-- Strictly positive entrywise perturbation radius. -/
  radius_pos : 0 < radius
  /-- Certified strictly positive lower margin for `Im(v^T candidate v)`. -/
  epsilon : Rational
  /-- The retained lower margin is strictly positive. -/
  epsilon_pos : 0 < epsilon
  /-- Center quadratic form exceeds margin plus automatic entrywise error budget. -/
  center_margin :
    epsilon + totalBudget (automaticBudget vector (matrixOfFn fun _ _ => radius)) <
      imaginaryQuadraticForm vector center

constructive_injectivity DirectPositivityCert

/-- Any Gaussian matrix within `radius` of `center` satisfies `cert.epsilon < Im(v^T candidate v)`. -/
public theorem DirectPositivityCert.positive_of_close {genus : Nat}
    {center : GaussianMatrix genus} {radius : Rational}
    {vector : RationalVector genus}
    (cert : DirectPositivityCert center radius vector)
    {candidate : GaussianMatrix genus}
    (hClose : ∀ row column, normSq (candidate row column - center row column) < radius ^ 2) :
    cert.epsilon < imaginaryQuadraticForm vector candidate := by
  let radMat := matrixOfFn (n := genus) fun _ _ => radius
  have hRadPos : ∀ row column, 0 < radMat row column := fun row column => by
    dsimp only [radMat]
    rw [matrixOfFn_apply]
    exact cert.radius_pos
  have hCloseMat : ∀ row column,
      normSq (candidate row column - center row column) < (radMat row column) ^ 2 := fun row column => by
    dsimp only [radMat]
    rw [matrixOfFn_apply]
    exact hClose row column
  have hSub := imaginaryQuadraticForm_sub_automaticBudget_le vector center candidate
    radMat hRadPos hCloseMat
  have hEps : cert.epsilon <
      imaginaryQuadraticForm vector center -
        totalBudget (automaticBudget vector radMat) := by
    have h := Arithmetic.add_lt_add_right_direct cert.center_margin
      (-totalBudget (automaticBudget vector radMat))
    have hL : cert.epsilon + totalBudget (automaticBudget vector radMat) +
        -totalBudget (automaticBudget vector radMat) = cert.epsilon := by
      ring1
    have hR : imaginaryQuadraticForm vector center +
        -totalBudget (automaticBudget vector radMat) =
        imaginaryQuadraticForm vector center -
          totalBudget (automaticBudget vector radMat) := by
      ring1
    rw [hL, hR] at h
    exact h
  exact lt_of_lt_of_le hEps hSub

/-- Executable rational checker constructing a `DirectPositivityCert` at margin `epsilon` if valid. -/
public def checkDirectPositivity {genus : Nat}
    (center : GaussianMatrix genus) (radius : Rational)
    (vector : RationalVector genus) :
    Option (DirectPositivityCert center radius vector) :=
  if hrad : 0 < radius then
    let budget := totalBudget (automaticBudget vector (matrixOfFn fun _ _ => radius))
    let qVal := imaginaryQuadraticForm vector center
    let slack := qVal - budget
    if hslack : 0 < slack then
      let eps := slack / 2
      have heps : 0 < eps := Field.div_pos_direct hslack (by decide)
      have hmargin : eps + budget < qVal := by
        have hlt : eps < slack := by
          dsimp only [eps]
          have h2 : slack / 2 + slack / 2 = slack := by
            have hinv : (2 : Rational)⁻¹ * 2 = 1 := by decide
            simp only [Fraction.Field.div_eq_mul_inv_direct]
            calc
              slack * (2 : Rational)⁻¹ + slack * (2 : Rational)⁻¹ =
                  ((2 : Rational)⁻¹ * 2) * slack := by ring1
              _ = 1 * slack := by rw [hinv]
              _ = slack := by ring1
          have hadd := Arithmetic.add_lt_add_left_direct heps (slack / 2)
          have hz : slack / 2 + 0 = slack / 2 := by ring1
          rw [hz, h2] at hadd
          exact hadd
        have hadd := Arithmetic.add_lt_add_right_direct hlt budget
        have hsub : slack + budget = qVal := by
          dsimp only [slack]
          ring1
        rwa [hsub] at hadd
      some ⟨hrad, eps, heps, hmargin⟩
    else none
  else none

/-- Check `DirectPositivityCert` on a `CertifiedOmegaBall` for any nonzero test vector `v`. -/
public def CertifiedOmegaBall.checkPositivity {n : Nat}
    {centerA centerB : GaussianMatrix n} {errSqA errSqB : Rational}
    (ball : CertifiedOmegaBall centerA centerB errSqA errSqB)
    (vector : RationalVector n) :
    Option (DirectPositivityCert ball.centerOmega ball.radOmega vector) :=
  checkDirectPositivity ball.centerOmega ball.radOmega vector

end Purelib.Riemann.Periods.FastStandardCycles
