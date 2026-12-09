module

public import Purelib.Data.Relation.Refinement
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Continuation
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive finite Rellich splitting at isolated eigenvalue collisions

Models an isolated eigenvalue collision `(t_*, λ_*)` of a Hermitian polynomial
piece separated from the rest of the spectrum by `IntervalClearance` at
`λ_* ± δ`, links it to the exact polynomial Schur-peeling certificates of
`Crossings.HigherOrder`, constructs the genuine two-step merge/split
`Purelib.Data.Relation.Refinement` across the collision (without
pretending a collision is a permutation), proves the exact ordered-label
exchange law (order reversal for odd-order crossings, identity for even-order
tangencies), and provides a typed `.unresolved` outcome when finite budgets
are exhausted.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Relation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 1. Isolated collision cluster with certified collar clearances -/

set_option genInjectivity false in
/-- Parameter ordering, collar-level ordering and cluster-multiplicity laws for a collision cluster. -/
structure CollisionClusterLaws {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (tLeft tColl tRight lamLo lam lamHi : Rational) (clusterMult : Nat) : Prop where
  /-- Left parameter precedes collision parameter. -/
  left_le_coll : tLeft ≤ tColl
  /-- Collision parameter precedes right parameter. -/
  coll_le_right : tColl ≤ tRight
  /-- Strict ordering `lamLo < lam`. -/
  lo_lt_lam : lamLo < lam
  /-- Strict ordering `lam < lamHi`. -/
  lam_lt_hi : lam < lamHi
  /-- Positivity of `clusterMult`. -/
  clusterMult_pos : 0 < clusterMult
  /-- Exact inertia jump across `(lamLo, lamHi)` at `tLeft` (hence throughout `[tLeft, tRight]`). -/
  clusterMult_eq :
    negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) lamHi -
      negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) lamLo = clusterMult

set_option genInjectivity false in
/-- An isolated eigenvalue collision cluster `(lamLo, lamHi)` around `lam` on `[tLeft, tRight]`
whose upper and lower collar thresholds carry `IntervalClearance`, guaranteeing constant cluster
multiplicity `m ≥ 1` throughout `[tLeft, tRight]`. -/
structure CollisionCluster {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (tLeft tColl tRight : Rational) : Type where
  /-- Lower collar threshold `λ_* - δ_1`. -/
  lamLo : Rational
  /-- Collision eigenvalue level `λ_*`. -/
  lam : Rational
  /-- Upper collar threshold `λ_* + δ_2`. -/
  lamHi : Rational
  /-- Number of eigenvalues in the colliding cluster (positive). -/
  clusterMult : Nat
  /-- Parameter ordering, collar ordering and cluster-multiplicity laws. -/
  laws : CollisionClusterLaws piece hermitian tLeft tColl tRight lamLo lam lamHi clusterMult
  /-- Certified clearance at the lower collar `H(t) - lamLo I` across `[tLeft, tRight]`. -/
  lowerClear : IntervalClearance (shiftScalarPiece piece lamLo)
    (shiftScalarPiece_hermitian hermitian lamLo) tLeft tRight (laws.left_le_coll.trans laws.coll_le_right)
  /-- Certified clearance at the upper collar `H(t) - lamHi I` across `[tLeft, tRight]`. -/
  upperClear : IntervalClearance (shiftScalarPiece piece lamHi)
    (shiftScalarPiece_hermitian hermitian lamHi) tLeft tRight (laws.left_le_coll.trans laws.coll_le_right)

constructive_injectivity CollisionCluster

namespace CollisionCluster

/-- Left parameter precedes collision parameter. -/
theorem left_le_coll {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    tLeft ≤ tColl :=
  cl.laws.left_le_coll

/-- Collision parameter precedes right parameter. -/
theorem coll_le_right {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    tColl ≤ tRight :=
  cl.laws.coll_le_right

/-- Strict ordering `lamLo < lam`. -/
theorem lo_lt_lam {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    cl.lamLo < cl.lam :=
  cl.laws.lo_lt_lam

/-- Strict ordering `lam < lamHi`. -/
theorem lam_lt_hi {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    cl.lam < cl.lamHi :=
  cl.laws.lam_lt_hi

/-- Positivity of `clusterMult`. -/
theorem clusterMult_pos {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    0 < cl.clusterMult :=
  cl.laws.clusterMult_pos

/-- Exact inertia jump across `(lamLo, lamHi)` at `tLeft` (hence throughout `[tLeft, tRight]`). -/
theorem clusterMult_eq {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lamHi -
      negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lamLo = cl.clusterMult :=
  cl.laws.clusterMult_eq

/-- Interval ordering `tLeft ≤ tRight`. -/
theorem ordered {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    tLeft ≤ tRight :=
  cl.left_le_coll.trans cl.coll_le_right

/-- Constant number of eigenvalues strictly below `lamLo` throughout `[tLeft, tRight]`. -/
@[expose] def belowCount {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) : Nat :=
  negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lamLo

/-- Constant cluster multiplicity at every parameter `t ∈ [tLeft, tRight]`. -/
theorem multiplicity_const {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight)
    (t : Rational) (inside : tLeft ≤ t ∧ t ≤ tRight) :
    negInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t) cl.lamHi -
      negInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t) cl.lamLo = cl.clusterMult := by
  rw [negInertiaAt_const_of_clearance (hermitian := hermitian) cl.upperClear t inside,
    negInertiaAt_const_of_clearance (hermitian := hermitian) cl.lowerClear t inside]
  exact cl.clusterMult_eq

/-- Number of cluster eigenvalues strictly below `lam` at `tLeft`. -/
@[expose] def leftBelow {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) : Nat :=
  negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lam - cl.belowCount

/-- Number of cluster eigenvalues strictly above `lam` (or at `lam`) at `tLeft`. -/
@[expose] def leftAbove {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) : Nat :=
  negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lamHi -
    negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lam

/-- Number of cluster eigenvalues strictly below `lam` at `tRight`. -/
@[expose] def rightBelow {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) : Nat :=
  negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lam - cl.belowCount

/-- Number of cluster eigenvalues strictly above `lam` (or at `lam`) at `tRight`. -/
@[expose] def rightAbove {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational} (cl : CollisionCluster piece hermitian tLeft tColl tRight) : Nat :=
  negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lamHi -
    negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lam

/-- Conservation of cluster eigenvalues at `tLeft`: `leftBelow + leftAbove = clusterMult`. -/
theorem leftBelow_add_leftAbove {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    cl.leftBelow + cl.leftAbove = cl.clusterMult := by
  unfold leftBelow leftAbove belowCount
  have h1 := negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lo_lt_lam.le
  have h2 := negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lam_lt_hi.le
  have hM := cl.clusterMult_eq
  omega0

/-- Conservation of cluster eigenvalues at `tRight`: `rightBelow + rightAbove = clusterMult`. -/
theorem rightBelow_add_rightAbove {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    cl.rightBelow + cl.rightAbove = cl.clusterMult := by
  unfold rightBelow rightAbove belowCount
  have hLoEq := negInertiaAt_const_of_clearance (hermitian := hermitian) cl.lowerClear tRight
    ⟨cl.ordered, _root_.le_refl tRight⟩
  have hHiEq := negInertiaAt_const_of_clearance (hermitian := hermitian) cl.upperClear tRight
    ⟨cl.ordered, _root_.le_refl tRight⟩
  have h1 := negInertiaAt_mono (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lo_lt_lam.le
  have h2 := negInertiaAt_mono (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lam_lt_hi.le
  have hM := cl.clusterMult_eq
  omega0

/-- The cluster-local jump `leftBelow - rightBelow` equals the full matrix inertia jump
across `lam` from `tLeft` to `tRight`. -/
theorem cluster_jump_eq_global_jump {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    (cl.leftBelow : Int) - (cl.rightBelow : Int) =
      (negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lam : Int) -
        (negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lam : Int) := by
  unfold leftBelow rightBelow belowCount
  have hLoEq := negInertiaAt_const_of_clearance (hermitian := hermitian) cl.lowerClear tRight
    ⟨cl.ordered, _root_.le_refl tRight⟩
  have h1 := negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lo_lt_lam.le
  have h2 := negInertiaAt_mono (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lo_lt_lam.le
  omega0

/-- The cluster candidate `⟨lamLo, lamHi, clusterMult⟩` at the collision point `tColl`. -/
@[expose] def clusterCandidate {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (cl : CollisionCluster piece hermitian tLeft tColl tRight) : EigenvalueCandidate where
  lower := cl.lamLo
  upper := cl.lamHi
  multiplicity := cl.clusterMult

/-- Certified `CertifiedWindow` for the merged collision cluster at `tColl`. -/
@[expose] def collisionWindow {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (cl : CollisionCluster piece hermitian tLeft tColl tRight) :
    CertifiedWindow (piece.eval tColl) (piece.eval_hermitian hermitian tColl) where
  candidate := cl.clusterCandidate
  witness :=
    { ordered := lt_trans cl.lo_lt_lam cl.lam_lt_hi
      multiplicity_pos := cl.clusterMult_pos
      lowerClear := zeroInertiaAt_eq_zero_of_clearance (hermitian := hermitian)
        cl.lowerClear tColl ⟨cl.left_le_coll, cl.coll_le_right⟩
      upperClear := zeroInertiaAt_eq_zero_of_clearance (hermitian := hermitian)
        cl.upperClear tColl ⟨cl.left_le_coll, cl.coll_le_right⟩
      count_eq := cl.multiplicity_const tColl ⟨cl.left_le_coll, cl.coll_le_right⟩ }

end CollisionCluster

/-! ## 2. Two-step merge/split `Relation.Refinement` across an isolated collision -/

/-- Continuation relation across a collision collar `[cLo, cHi]`: outer bands preserve exact
candidate identity, while sub-windows inside `[cLo, cHi]` are compatible with the merged cluster. -/
@[expose] def BandMerged (cLo cHi : Rational) (a b : EigenvalueCandidate) : Prop :=
  a = b ∨ (cLo ≤ a.lower ∧ a.upper ≤ cHi ∧ cLo ≤ b.lower ∧ b.upper ≤ cHi)

/-- Reflexivity of `BandMerged`. -/
theorem BandMerged.refl (cLo cHi : Rational) (a : EigenvalueCandidate) :
    BandMerged cLo cHi a a := Or.inl rfl

/-- Transitivity of `BandMerged`. -/
theorem BandMerged.trans {cLo cHi : Rational} {a b c : EigenvalueCandidate}
    (h1 : BandMerged cLo cHi a b) (h2 : BandMerged cLo cHi b c) :
    BandMerged cLo cHi a c := by
  cases h1 with
  | inl eq1 => subst eq1; exact h2
  | inr in1 =>
      cases h2 with
      | inl eq2 => subst eq2; exact Or.inr in1
      | inr in2 => exact Or.inr ⟨in1.1, in1.2.1, in2.2.2.1, in2.2.2.2⟩

set_option genInjectivity false in
/-- A strictly positive count of separated cluster sub-windows inside a collision collar. -/
structure PositiveBandCount : Type where
  /-- Number of separated cluster sub-windows. -/
  count : Nat
  /-- Positivity of `count`. -/
  pos : 0 < count

constructive_injectivity PositiveBandCount

set_option genInjectivity false in
/-- Band-count decomposition around an isolated collision collar: outer bands strictly below
`lamLo` and strictly above `lamHi`, together with positive incoming and outgoing cluster
sub-window counts inside `[lamLo, lamHi]`. -/
structure CollisionBandCounts : Type where
  /-- Number of outer bands strictly below `lamLo`. -/
  belowOuter : Nat
  /-- Number of outer bands strictly above `lamHi`. -/
  aboveOuter : Nat
  /-- Incoming cluster sub-window count inside `[lamLo, lamHi]` at `tLeft`. -/
  incoming : PositiveBandCount
  /-- Outgoing cluster sub-window count inside `[lamLo, lamHi]` at `tRight`. -/
  outgoing : PositiveBandCount

constructive_injectivity CollisionBandCounts

set_option genInjectivity false in
/-- Length decompositions, outer-band equalities, and inner-cluster inclusions witnessing that
`leftPart`, `midPart`, and `rightPart` match around the isolated collision collar `cl` according
to `counts`. -/
structure CollisionBandAgreement {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (tLeft tColl tRight : Rational)
    (cl : CollisionCluster piece hermitian tLeft tColl tRight)
    (leftPart : SpectralPartition (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft))
    (midPart : SpectralPartition (piece.eval tColl) (piece.eval_hermitian hermitian tColl))
    (rightPart : SpectralPartition (piece.eval tRight) (piece.eval_hermitian hermitian tRight))
    (counts : CollisionBandCounts) : Prop where
  /-- Length decomposition of `leftPart`. -/
  leftLen : leftPart.windows.length = counts.belowOuter + counts.incoming.count + counts.aboveOuter
  /-- Length decomposition of `midPart`. -/
  midLen : midPart.windows.length = counts.belowOuter + 1 + counts.aboveOuter
  /-- Length decomposition of `rightPart`. -/
  rightLen :
    rightPart.windows.length = counts.belowOuter + counts.outgoing.count + counts.aboveOuter
  /-- Lower outer bands match across `leftPart` and `midPart`. -/
  lowerOuter_left_mid : ∀ (i : Nat) (hi : i < counts.belowOuter),
    (leftPart.windows[i]'(by omega0)).candidate = (midPart.windows[i]'(by omega0)).candidate
  /-- Lower outer bands match across `midPart` and `rightPart`. -/
  lowerOuter_mid_right : ∀ (i : Nat) (hi : i < counts.belowOuter),
    (midPart.windows[i]'(by omega0)).candidate = (rightPart.windows[i]'(by omega0)).candidate
  /-- Upper outer bands match across `leftPart` and `midPart`. -/
  upperOuter_left_mid : ∀ (j : Nat) (hj : j < counts.aboveOuter),
    (leftPart.windows[counts.belowOuter + counts.incoming.count + j]'(by omega0)).candidate =
      (midPart.windows[counts.belowOuter + 1 + j]'(by omega0)).candidate
  /-- Upper outer bands match across `midPart` and `rightPart`. -/
  upperOuter_mid_right : ∀ (j : Nat) (hj : j < counts.aboveOuter),
    (midPart.windows[counts.belowOuter + 1 + j]'(by omega0)).candidate =
      (rightPart.windows[counts.belowOuter + counts.outgoing.count + j]'(by omega0)).candidate
  /-- The collision window at `tColl` sits at index `belowOuter` and equals `cl.clusterCandidate`. -/
  midCluster_eq :
    (midPart.windows[counts.belowOuter]'(by omega0)).candidate = cl.clusterCandidate
  /-- Every incoming cluster sub-window at `tLeft` lies inside `[lamLo, lamHi]`. -/
  leftCluster_inside : ∀ (k : Nat) (hk : k < counts.incoming.count),
    cl.lamLo ≤ (leftPart.windows[counts.belowOuter + k]'(by omega0)).candidate.lower ∧
      (leftPart.windows[counts.belowOuter + k]'(by omega0)).candidate.upper ≤ cl.lamHi
  /-- Every outgoing cluster sub-window at `tRight` lies inside `[lamLo, lamHi]`. -/
  rightCluster_inside : ∀ (k : Nat) (hk : k < counts.outgoing.count),
    cl.lamLo ≤ (rightPart.windows[counts.belowOuter + k]'(by omega0)).candidate.lower ∧
      (rightPart.windows[counts.belowOuter + k]'(by omega0)).candidate.upper ≤ cl.lamHi

set_option genInjectivity false in
/-- Matched spectral partitions at `tLeft`, `tColl`, and `tRight` around an isolated collision collar
`[lamLo, lamHi]`: outer bands outside the collar match identically, `midPart` merges the colliding
eigenvalues into one cluster window at index `counts.belowOuter`, and `leftPart`/`rightPart` display
the separated sub-windows on either side. -/
structure CollisionSplitPartitions {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (tLeft tColl tRight : Rational)
    (cl : CollisionCluster piece hermitian tLeft tColl tRight) : Type where
  /-- Partition at `tLeft` displaying the incoming sub-windows. -/
  leftPart : SpectralPartition (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft)
  /-- Partition at `tColl` displaying the single merged collision cluster at index `counts.belowOuter`. -/
  midPart : SpectralPartition (piece.eval tColl) (piece.eval_hermitian hermitian tColl)
  /-- Partition at `tRight` displaying the outgoing sub-windows. -/
  rightPart : SpectralPartition (piece.eval tRight) (piece.eval_hermitian hermitian tRight)
  /-- Outer and cluster window counts across the three partitions. -/
  counts : CollisionBandCounts
  /-- Length decompositions, outer-band equalities, and inner-cluster inclusions. -/
  agreement : CollisionBandAgreement piece hermitian tLeft tColl tRight cl
    leftPart midPart rightPart counts

constructive_injectivity CollisionSplitPartitions

namespace CollisionSplitPartitions

/-- Step 1 of the collision transition: merge all incoming cluster sub-windows at `tLeft` into
the single merged collision cluster at `tColl` (`Relation.Refinement`). -/
@[expose] def mergeRefinement {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    {cl : CollisionCluster piece hermitian tLeft tColl tRight}
    (sp : CollisionSplitPartitions piece hermitian tLeft tColl tRight cl) :
    Refinement sp.leftPart.toPathFibre sp.midPart.toPathFibre (BandMerged cl.lamLo cl.lamHi) where
  continues oldIdx :=
    if hLo : oldIdx.val < sp.counts.belowOuter then
      [⟨oldIdx.val, by
        have hM := sp.agreement.midLen
        change oldIdx.val < sp.midPart.windows.length
        omega0⟩]
    else if hCl : oldIdx.val < sp.counts.belowOuter + sp.counts.incoming.count then
      [⟨sp.counts.belowOuter, by
        have hM := sp.agreement.midLen
        change sp.counts.belowOuter < sp.midPart.windows.length
        omega0⟩]
    else
      [⟨oldIdx.val - sp.counts.incoming.count + 1, by
        have hL := sp.agreement.leftLen
        have hM := sp.agreement.midLen
        have ho := oldIdx.isLt
        change oldIdx.val < sp.leftPart.windows.length at ho
        change oldIdx.val - sp.counts.incoming.count + 1 < sp.midPart.windows.length
        omega0⟩]
  covers midIdx :=
    if hLo : midIdx.val < sp.counts.belowOuter then
      ⟨⟨midIdx.val, by
          have hL := sp.agreement.leftLen
          change midIdx.val < sp.leftPart.windows.length
          omega0⟩,
        by
          dsimp only
          rw [dite_eq_left hLo]
          exact List.Mem.head _⟩
    else if hMid : midIdx.val = sp.counts.belowOuter then
      ⟨⟨sp.counts.belowOuter, by
          have hL := sp.agreement.leftLen
          have hP := sp.counts.incoming.pos
          change sp.counts.belowOuter < sp.leftPart.windows.length
          omega0⟩,
        by
          dsimp only
          rw [dite_eq_right (Nat.lt_irrefl sp.counts.belowOuter),
            dite_eq_left (by have hP := sp.counts.incoming.pos; omega0)]
          have hEq : midIdx = ⟨sp.counts.belowOuter, by
              have hM := sp.agreement.midLen
              change sp.counts.belowOuter < sp.midPart.windows.length
              omega0⟩ :=
            Fin.ext hMid
          rw [hEq]
          exact List.Mem.head _⟩
    else
      ⟨⟨midIdx.val - 1 + sp.counts.incoming.count, by
          have hL := sp.agreement.leftLen
          have hM := sp.agreement.midLen
          have hm := midIdx.isLt
          change midIdx.val < sp.midPart.windows.length at hm
          change midIdx.val - 1 + sp.counts.incoming.count < sp.leftPart.windows.length
          omega0⟩,
        by
          dsimp only
          have hGe : sp.counts.belowOuter + 1 ≤ midIdx.val := by omega0
          have hN1 : ¬ midIdx.val - 1 + sp.counts.incoming.count < sp.counts.belowOuter := by
            omega0
          have hN2 :
              ¬ midIdx.val - 1 + sp.counts.incoming.count <
                sp.counts.belowOuter + sp.counts.incoming.count := by
            omega0
          rw [dite_eq_right hN1, dite_eq_right hN2]
          have hEq : midIdx =
              ⟨midIdx.val - 1 + sp.counts.incoming.count - sp.counts.incoming.count + 1, by
                have hL := sp.agreement.leftLen
                have hM := sp.agreement.midLen
                have hm := midIdx.isLt
                change midIdx.val < sp.midPart.windows.length at hm
                change
                  midIdx.val - 1 + sp.counts.incoming.count - sp.counts.incoming.count + 1 <
                    sp.midPart.windows.length
                omega0⟩ :=
            Fin.ext (show midIdx.val =
                midIdx.val - 1 + sp.counts.incoming.count - sp.counts.incoming.count + 1 by
              omega0)
          exact Membership.mem_singleton.mpr hEq⟩
  persists oldIdx midIdx hMem := by
    by_cases hLo : oldIdx.val < sp.counts.belowOuter
    · rw [dite_eq_left hLo] at hMem
      have hEq := Membership.mem_singleton.mp hMem
      subst hEq
      exact Or.inl (sp.agreement.lowerOuter_left_mid oldIdx.val hLo)
    · rw [dite_eq_right hLo] at hMem
      by_cases hCl : oldIdx.val < sp.counts.belowOuter + sp.counts.incoming.count
      · rw [dite_eq_left hCl] at hMem
        have hEq := Membership.mem_singleton.mp hMem
        subst hEq
        have hk : oldIdx.val - sp.counts.belowOuter < sp.counts.incoming.count := by omega0
        have hIn := sp.agreement.leftCluster_inside (oldIdx.val - sp.counts.belowOuter) hk
        have hIdxEq : sp.counts.belowOuter + (oldIdx.val - sp.counts.belowOuter) = oldIdx.val := by
          omega0
        have hCandEq :
            (sp.leftPart.windows[sp.counts.belowOuter + (oldIdx.val - sp.counts.belowOuter)]'(by
              have hL := sp.agreement.leftLen; omega0)).candidate =
            (sp.leftPart.windows[oldIdx.val]'oldIdx.isLt).candidate := by
          congr 1; congr 1
        rw [hCandEq] at hIn
        have hMidEq : (sp.midPart.windows[sp.counts.belowOuter]'(by
              have hM := sp.agreement.midLen; omega0)).candidate = cl.clusterCandidate :=
          sp.agreement.midCluster_eq
        refine Or.inr ⟨hIn.1, hIn.2, ?_, ?_⟩
        · change cl.lamLo ≤ (sp.midPart.windows[sp.counts.belowOuter]'(by
              have hM := sp.agreement.midLen; omega0)).candidate.lower
          rw [hMidEq]; exact _root_.le_refl _
        · change (sp.midPart.windows[sp.counts.belowOuter]'(by
              have hM := sp.agreement.midLen; omega0)).candidate.upper ≤ cl.lamHi
          rw [hMidEq]; exact _root_.le_refl _
      · rw [dite_eq_right hCl] at hMem
        have hEq := Membership.mem_singleton.mp hMem
        subst hEq
        have ho := oldIdx.isLt
        change oldIdx.val < sp.leftPart.windows.length at ho
        have hL := sp.agreement.leftLen
        have hM := sp.agreement.midLen
        have hj :
            oldIdx.val - (sp.counts.belowOuter + sp.counts.incoming.count) <
              sp.counts.aboveOuter := by
          omega0
        have hOut := sp.agreement.upperOuter_left_mid
          (oldIdx.val - (sp.counts.belowOuter + sp.counts.incoming.count)) hj
        have hLIdx :
            sp.counts.belowOuter + sp.counts.incoming.count +
              (oldIdx.val - (sp.counts.belowOuter + sp.counts.incoming.count)) = oldIdx.val := by
          omega0
        have hMIdx :
            sp.counts.belowOuter + 1 +
              (oldIdx.val - (sp.counts.belowOuter + sp.counts.incoming.count)) =
              oldIdx.val - sp.counts.incoming.count + 1 := by
          omega0
        have hLC : (sp.leftPart.windows[sp.counts.belowOuter + sp.counts.incoming.count +
              (oldIdx.val - (sp.counts.belowOuter + sp.counts.incoming.count))]'(by
              omega0)).candidate =
            (sp.leftPart.windows[oldIdx.val]'ho).candidate := by congr 1; congr 1
        have hMC : (sp.midPart.windows[sp.counts.belowOuter + 1 +
              (oldIdx.val - (sp.counts.belowOuter + sp.counts.incoming.count))]'(by
              omega0)).candidate =
            (sp.midPart.windows[oldIdx.val - sp.counts.incoming.count + 1]'(by
              omega0)).candidate := by
          congr 1; congr 1
        rw [hLC, hMC] at hOut
        exact Or.inl hOut

/-- Step 2 of the collision transition: split the merged collision cluster at `tColl` into the
full list of outgoing sub-windows at `tRight` (`Relation.Refinement`). -/
@[expose] def splitRefinement {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    {cl : CollisionCluster piece hermitian tLeft tColl tRight}
    (sp : CollisionSplitPartitions piece hermitian tLeft tColl tRight cl) :
    Refinement sp.midPart.toPathFibre sp.rightPart.toPathFibre (BandMerged cl.lamLo cl.lamHi) where
  continues midIdx :=
    if hLo : midIdx.val < sp.counts.belowOuter then
      [⟨midIdx.val, by
        have hR := sp.agreement.rightLen
        change midIdx.val < sp.rightPart.windows.length
        omega0⟩]
    else if hMid : midIdx.val = sp.counts.belowOuter then
      finRangeSlice sp.rightPart.toPathFibre.count sp.counts.belowOuter
        sp.counts.outgoing.count (by
          have hR := sp.agreement.rightLen
          change sp.counts.belowOuter + sp.counts.outgoing.count ≤ sp.rightPart.windows.length
          omega0)
    else
      [⟨midIdx.val - 1 + sp.counts.outgoing.count, by
        have hM := sp.agreement.midLen
        have hR := sp.agreement.rightLen
        have hm := midIdx.isLt
        change midIdx.val < sp.midPart.windows.length at hm
        change midIdx.val - 1 + sp.counts.outgoing.count < sp.rightPart.windows.length
        omega0⟩]
  covers rightIdx :=
    if hLo : rightIdx.val < sp.counts.belowOuter then
      ⟨⟨rightIdx.val, by
          have hM := sp.agreement.midLen
          change rightIdx.val < sp.midPart.windows.length
          omega0⟩,
        by
          dsimp only
          rw [dite_eq_left hLo]
          exact List.Mem.head _⟩
    else if hCl : rightIdx.val < sp.counts.belowOuter + sp.counts.outgoing.count then
      ⟨⟨sp.counts.belowOuter, by
          have hM := sp.agreement.midLen
          change sp.counts.belowOuter < sp.midPart.windows.length
          omega0⟩,
        by
          dsimp only
          rw [dite_eq_right (Nat.lt_irrefl sp.counts.belowOuter), dite_eq_left rfl]
          exact (mem_finRangeSlice (by
              have hR := sp.agreement.rightLen
              change sp.counts.belowOuter + sp.counts.outgoing.count ≤
                sp.rightPart.windows.length
              omega0)
            rightIdx).mpr ⟨Nat.le_of_not_lt hLo, hCl⟩⟩
    else
      ⟨⟨rightIdx.val - sp.counts.outgoing.count + 1, by
          have hM := sp.agreement.midLen
          have hR := sp.agreement.rightLen
          have hr := rightIdx.isLt
          change rightIdx.val < sp.rightPart.windows.length at hr
          change rightIdx.val - sp.counts.outgoing.count + 1 < sp.midPart.windows.length
          omega0⟩,
        by
          dsimp only
          have hN1 : ¬ rightIdx.val - sp.counts.outgoing.count + 1 < sp.counts.belowOuter := by
            omega0
          have hN2 : rightIdx.val - sp.counts.outgoing.count + 1 ≠ sp.counts.belowOuter := by
            omega0
          rw [dite_eq_right hN1, dite_eq_right hN2]
          have hEq : rightIdx =
              ⟨rightIdx.val - sp.counts.outgoing.count + 1 - 1 + sp.counts.outgoing.count, by
                have hM := sp.agreement.midLen
                have hR := sp.agreement.rightLen
                have hr := rightIdx.isLt
                change rightIdx.val < sp.rightPart.windows.length at hr
                change
                  rightIdx.val - sp.counts.outgoing.count + 1 - 1 + sp.counts.outgoing.count <
                    sp.rightPart.windows.length
                omega0⟩ :=
            Fin.ext (show rightIdx.val =
                rightIdx.val - sp.counts.outgoing.count + 1 - 1 + sp.counts.outgoing.count
              by omega0)
          exact Membership.mem_singleton.mpr hEq⟩
  persists midIdx rightIdx hMem := by
    by_cases hLo : midIdx.val < sp.counts.belowOuter
    · rw [dite_eq_left hLo] at hMem
      have hEq := Membership.mem_singleton.mp hMem
      subst hEq
      exact Or.inl (sp.agreement.lowerOuter_mid_right midIdx.val hLo)
    · rw [dite_eq_right hLo] at hMem
      by_cases hMid : midIdx.val = sp.counts.belowOuter
      · rw [dite_eq_left hMid] at hMem
        have hRange := (mem_finRangeSlice (by
            have hR := sp.agreement.rightLen
            change sp.counts.belowOuter + sp.counts.outgoing.count ≤ sp.rightPart.windows.length
            omega0)
          rightIdx).mp hMem
        have hk : rightIdx.val - sp.counts.belowOuter < sp.counts.outgoing.count := by omega0
        have hIn := sp.agreement.rightCluster_inside (rightIdx.val - sp.counts.belowOuter) hk
        have hIdxEq : sp.counts.belowOuter + (rightIdx.val - sp.counts.belowOuter) = rightIdx.val := by
          omega0
        have hRC :
            (sp.rightPart.windows[sp.counts.belowOuter + (rightIdx.val - sp.counts.belowOuter)]'(by
              have hR := sp.agreement.rightLen; omega0)).candidate =
            (sp.rightPart.windows[rightIdx.val]'rightIdx.isLt).candidate := by
          congr 1; congr 1
        rw [hRC] at hIn
        have hMC : (sp.midPart.windows[midIdx.val]'midIdx.isLt).candidate = cl.clusterCandidate := by
          have h1 : (sp.midPart.windows[midIdx.val]'midIdx.isLt).candidate =
              (sp.midPart.windows[sp.counts.belowOuter]'(by
                have hM := sp.agreement.midLen; omega0)).candidate := by
            congr 1; congr 1
          exact h1.trans sp.agreement.midCluster_eq
        refine Or.inr ⟨?_, ?_, hIn.1, hIn.2⟩
        · change cl.lamLo ≤ (sp.midPart.windows[midIdx.val]'midIdx.isLt).candidate.lower
          rw [hMC]; exact _root_.le_refl _
        · change (sp.midPart.windows[midIdx.val]'midIdx.isLt).candidate.upper ≤ cl.lamHi
          rw [hMC]; exact _root_.le_refl _
      · rw [dite_eq_right hMid] at hMem
        have hEq := Membership.mem_singleton.mp hMem
        subst hEq
        have hm := midIdx.isLt
        change midIdx.val < sp.midPart.windows.length at hm
        have hM := sp.agreement.midLen
        have hR := sp.agreement.rightLen
        have hj : midIdx.val - (sp.counts.belowOuter + 1) < sp.counts.aboveOuter := by omega0
        have hOut := sp.agreement.upperOuter_mid_right (midIdx.val - (sp.counts.belowOuter + 1)) hj
        have hMIdx :
            sp.counts.belowOuter + 1 + (midIdx.val - (sp.counts.belowOuter + 1)) = midIdx.val := by
          omega0
        have hRIdx :
            sp.counts.belowOuter + sp.counts.outgoing.count +
              (midIdx.val - (sp.counts.belowOuter + 1)) =
              midIdx.val - 1 + sp.counts.outgoing.count := by
          omega0
        have hMC :
            (sp.midPart.windows[sp.counts.belowOuter + 1 +
              (midIdx.val - (sp.counts.belowOuter + 1))]'(by omega0)).candidate =
            (sp.midPart.windows[midIdx.val]'hm).candidate := by congr 1; congr 1
        have hRC : (sp.rightPart.windows[sp.counts.belowOuter + sp.counts.outgoing.count +
              (midIdx.val - (sp.counts.belowOuter + 1))]'(by omega0)).candidate =
            (sp.rightPart.windows[midIdx.val - 1 + sp.counts.outgoing.count]'(by
              omega0)).candidate := by
          congr 1; congr 1
        rw [hMC, hRC] at hOut
        exact Or.inl hOut

/-- Composed two-step merge/split `Relation.Refinement` from `tLeft` to `tRight` through the
collision at `tColl`. Every colliding incoming label branches to the full outgoing cluster list,
while outer labels remain singleton-tracked. -/
@[expose] def composedRefinement {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    {cl : CollisionCluster piece hermitian tLeft tColl tRight}
    (sp : CollisionSplitPartitions piece hermitian tLeft tColl tRight cl) :
    Refinement sp.leftPart.toPathFibre sp.rightPart.toPathFibre (BandMerged cl.lamLo cl.lamHi) :=
  Refinement.compose sp.mergeRefinement sp.splitRefinement BandMerged.trans

/-- Every incoming cluster label branches multivaluedly to all `counts.outgoing.count` outgoing
cluster labels under `sp.composedRefinement`. -/
theorem composedRefinement_cluster_branch {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    {cl : CollisionCluster piece hermitian tLeft tColl tRight}
    (sp : CollisionSplitPartitions piece hermitian tLeft tColl tRight cl)
    (i : Fin sp.leftPart.toPathFibre.count)
    (hGe : sp.counts.belowOuter ≤ i.val)
    (hLt : i.val < sp.counts.belowOuter + sp.counts.incoming.count) :
    sp.composedRefinement.continues i =
      finRangeSlice sp.rightPart.toPathFibre.count sp.counts.belowOuter
        sp.counts.outgoing.count (by
          have hR := sp.agreement.rightLen
          change sp.counts.belowOuter + sp.counts.outgoing.count ≤ sp.rightPart.windows.length
          omega0) := by
  change (sp.mergeRefinement.continues i).flatMap sp.splitRefinement.continues = _
  have hMerge : sp.mergeRefinement.continues i =
      [⟨sp.counts.belowOuter, by
        have hM := sp.agreement.midLen
        change sp.counts.belowOuter < sp.midPart.windows.length
        omega0⟩] := by
    change (if hLo : i.val < sp.counts.belowOuter then _
      else if hCl : i.val < sp.counts.belowOuter + sp.counts.incoming.count then _ else _) = _
    rw [dite_eq_right (Nat.not_lt.mpr hGe), dite_eq_left hLt]
  rw [hMerge]
  change sp.splitRefinement.continues ⟨sp.counts.belowOuter, _⟩ ++ [] = _
  rw [Append.append_nil]
  change (if hLo : sp.counts.belowOuter < sp.counts.belowOuter then _
    else if hMid : sp.counts.belowOuter = sp.counts.belowOuter then _ else _) = _
  rw [dite_eq_right (Nat.lt_irrefl sp.counts.belowOuter), dite_eq_left rfl]

end CollisionSplitPartitions

/-! ## 3. Local Rellich branch splitting, order/parity law, and label permutation -/

set_option genInjectivity false in
/-- Local Rellich leading-term descriptor `(order, rising)` for one analytic eigenvalue branch
`λ_j(t) - λ_* ∼ c_j (t - t_*)^{order}` inside an isolated collision cluster. -/
structure RellichBranchSpec where
  /-- Leading vanishing order `k_j ≥ 1` of `λ_j(t) - λ_*` at `t_*`. -/
  order : Nat
  /-- Positivity of `order`. -/
  order_pos : 0 < order
  /-- Sign of leading coefficient (`true` for `+`, `false` for `-`, relative to `t > t_*`). -/
  rising : Bool

constructive_injectivity RellichBranchSpec

namespace RellichBranchSpec

/-- Side relative to `λ_*` on the right (`t > t_*`): `true` means above `λ_*`, `false` means below. -/
@[expose] def rightAbove (b : RellichBranchSpec) : Bool :=
  b.rising

/-- Side relative to `λ_*` on the left (`t < t_*`): odd orders flip sign across `t_*`, even orders keep sign. -/
@[expose] def leftAbove (b : RellichBranchSpec) : Bool :=
  if b.order % 2 == 1 then !b.rising else b.rising

/-- Individual signed zero-crossing jump of a branch across `λ_*`:
`+1` for odd rising, `-1` for odd falling, `0` for even tangency. -/
@[expose] def signedJump (b : RellichBranchSpec) : Int :=
  if b.order % 2 == 0 then 0
  else if b.rising then 1
  else -1

/-- Indicator (`1` or `0`) of whether the branch lies strictly below `λ_*` at `t < t_*`. -/
@[expose] def leftBelowCount (b : RellichBranchSpec) : Nat :=
  if b.leftAbove then 0 else 1

/-- Indicator (`1` or `0`) of whether the branch lies strictly below `λ_*` at `t > t_*`. -/
@[expose] def rightBelowCount (b : RellichBranchSpec) : Nat :=
  if b.rightAbove then 0 else 1

/-- Exact branch-level jump identity: `leftBelowCount - rightBelowCount = signedJump`. -/
theorem leftBelow_sub_rightBelow_eq_signedJump (b : RellichBranchSpec) :
    (b.leftBelowCount : Int) - (b.rightBelowCount : Int) = b.signedJump := by
  unfold leftBelowCount rightBelowCount leftAbove rightAbove signedJump
  have hMod : b.order % 2 = 0 ∨ b.order % 2 = 1 := by omega0
  rcases hMod with hEven | hOdd
  · have hE : (b.order % 2 == 0) = true := by rw [hEven]; rfl
    have hO : (b.order % 2 == 1) = false := by rw [hEven]; rfl
    rw [hE, hO]
    cases b.rising <;> rfl
  · have hE : (b.order % 2 == 0) = false := by rw [hOdd]; rfl
    have hO : (b.order % 2 == 1) = true := by rw [hOdd]; rfl
    rw [hE, hO]
    cases b.rising <;> rfl

end RellichBranchSpec

/-- Sum an integer-valued family over `Fin m`. -/
@[expose] def sumFinInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinInt (fun i => f i.succ)

/-- Linearity of `sumFinInt` over subtraction of natural-number families. -/
theorem sumFinInt_natSub {m : Nat} (a b : Fin m → Nat) :
    sumFinInt (fun i => (a i : Int) - (b i : Int)) = (sumFinNat a : Int) - (sumFinNat b : Int) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      unfold sumFinInt sumFinNat
      dsimp only
      rw [ih (fun i => a i.succ) (fun i => b i.succ)]
      omega0

/-- Order-reversing finite permutation `i ↦ m - 1 - i` on `Fin m`, realized as an explicit
`Bijection.Basic.Permutation m`. -/
@[expose] def reversalPermutation (m : Nat) : Bijection.Basic.Permutation m where
  forward i := ⟨m - 1 - i.val, by have hi := i.isLt; omega0⟩
  backward i := ⟨m - 1 - i.val, by have hi := i.isLt; omega0⟩
  leftInverse i := Fin.ext (show m - 1 - (m - 1 - i.val) = i.val by have hi := i.isLt; omega0)
  rightInverse i := Fin.ext (show m - 1 - (m - 1 - i.val) = i.val by have hi := i.isLt; omega0)

/-- Identity finite permutation on `Fin m`. -/
@[expose] def idPermutation (m : Nat) : Bijection.Basic.Permutation m where
  forward i := i
  backward i := i
  leftInverse _ := rfl
  rightInverse _ := rfl

/-- On `Fin 2`, `reversalPermutation 2` swaps `0` and `1`. -/
theorem reversalPermutation_two :
    (reversalPermutation 2).forward ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
      (reversalPermutation 2).forward ⟨1, by decide⟩ = ⟨0, by decide⟩ :=
  ⟨rfl, rfl⟩

/-- Induced ordered-label permutation across a uniform-order analytic collision of order `k`:
odd `k` reverses the order of distinct-velocity branches; even `k` preserves the order. -/
@[expose] def uniformOrderExchangePermutation (m order : Nat) : Bijection.Basic.Permutation m :=
  if order % 2 == 1 then reversalPermutation m else idPermutation m

/-- Odd-order uniform collisions reverse the ordered branch labels (`i ↦ m - 1 - i`). -/
theorem uniformOrderExchange_odd (m order : Nat) (hOdd : order % 2 = 1) (i : Fin m) :
    (uniformOrderExchangePermutation m order).forward i = (reversalPermutation m).forward i := by
  unfold uniformOrderExchangePermutation
  have hB : (order % 2 == 1) = true := by rw [hOdd]; rfl
  rw [hB]; rfl

/-- Even-order uniform tangencies preserve the ordered branch labels (`i ↦ i`). -/
theorem uniformOrderExchange_even (m order : Nat) (hEven : order % 2 = 0) (i : Fin m) :
    (uniformOrderExchangePermutation m order).forward i = i := by
  unfold uniformOrderExchangePermutation
  have hB : (order % 2 == 1) = false := by rw [hEven]; rfl
  rw [hB]; rfl

set_option genInjectivity false in
/-- Complete constructive Rellich splitting certificate for an isolated collision cluster:
pairs a `CollisionCluster` with a certified `HigherOrderModel` of `H(t) - λ_* I` on `[tLeft, tRight]`
and explicit local branch descriptors whose counts match the cluster's exact left/right inertias. -/
structure RellichSplit {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (tLeft tColl tRight : Rational) : Type where
  /-- Underlying isolated collision cluster with certified collar clearances. -/
  cluster : CollisionCluster piece hermitian tLeft tColl tRight
  /-- Certified Schur-peeled `HigherOrderModel` of `H(t) - λ_* I` across `[tLeft, tRight]`. -/
  crossingModel : HigherOrderModel (shiftScalarPiece piece cluster.lam)
    (shiftScalarPiece_hermitian hermitian cluster.lam) tLeft tRight cluster.ordered
  /-- The vanishing Schur block dimension matches the cluster multiplicity. -/
  multiplicity_eq : crossingModel.schur.multiplicity = cluster.clusterMult
  /-- Local leading-term branch descriptor for each colliding eigenvalue in the cluster. -/
  branches : Fin cluster.clusterMult → RellichBranchSpec
  /-- Left-endpoint cluster count below `λ_*` matches the branch descriptors. -/
  leftBelow_eq : sumFinNat (fun j => (branches j).leftBelowCount) = cluster.leftBelow
  /-- Right-endpoint cluster count below `λ_*` matches the branch descriptors. -/
  rightBelow_eq : sumFinNat (fun j => (branches j).rightBelowCount) = cluster.rightBelow
  /-- Induced ordered-label permutation across the collision. -/
  exchangePermutation : Bijection.Basic.Permutation cluster.clusterMult
  /-- Exchange law: matches `uniformOrderExchangePermutation` of `crossingModel.order`. -/
  exchange_eq : exchangePermutation =
    uniformOrderExchangePermutation cluster.clusterMult crossingModel.order

constructive_injectivity RellichSplit

namespace RellichSplit

/-- Exact branch-level jump decomposition: the sum of individual `RellichBranchSpec.signedJump`
over all branches in the collision cluster equals `crossingModel.signedJump` and
`cluster.leftBelow - cluster.rightBelow`. -/
theorem sum_branchJump_eq_signedJump {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (split : RellichSplit piece hermitian tLeft tColl tRight) :
    sumFinInt (fun j => (split.branches j).signedJump) = split.crossingModel.signedJump := by
  have hCon : sumFinInt (fun j => (split.branches j).signedJump) =
      sumFinInt (fun j => ((split.branches j).leftBelowCount : Int) -
        ((split.branches j).rightBelowCount : Int)) := by
    have hAux : ∀ {m : Nat} (f g : Fin m → Int), (∀ j, f j = g j) → sumFinInt f = sumFinInt g := by
      intro m f g hfg
      induction m with
      | zero => rfl
      | succ k ih => unfold sumFinInt; rw [hfg 0, ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hfg j.succ)]
    exact hAux _ _ (fun j => (split.branches j).leftBelow_sub_rightBelow_eq_signedJump.symm)
  rw [hCon, sumFinInt_natSub, split.leftBelow_eq, split.rightBelow_eq,
    split.cluster.cluster_jump_eq_global_jump]
  have hJump := split.crossingModel.local_jump
  have hL := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece split.cluster.lam tLeft)
    ((shiftScalarPiece piece split.cluster.lam).eval_hermitian
      (shiftScalarPiece_hermitian hermitian split.cluster.lam) tLeft)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian tLeft) split.cluster.lam)
  have hR := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece split.cluster.lam tRight)
    ((shiftScalarPiece piece split.cluster.lam).eval_hermitian
      (shiftScalarPiece_hermitian hermitian split.cluster.lam) tRight)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian tRight) split.cluster.lam)
  rw [congrArg SignCounts.negative hL, congrArg SignCounts.negative hR] at hJump
  exact hJump

/-- Even-order tangency theorem: for any `RellichSplit` of even order `order % 2 = 0`, the
induced ordered-label permutation is the identity and `crossingModel.signedJump = 0`. -/
theorem evenOrder_preserves_order_and_zero_jump {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (split : RellichSplit piece hermitian tLeft tColl tRight)
    (hEven : split.crossingModel.order % 2 = 0) :
    (∀ i : Fin split.cluster.clusterMult, split.exchangePermutation.forward i = i) ∧
      split.crossingModel.signedJump = 0 := by
  constructor
  · intro i
    rw [split.exchange_eq]
    exact uniformOrderExchange_even split.cluster.clusterMult split.crossingModel.order hEven i
  · unfold HigherOrderModel.signedJump HigherOrderModel.upward HigherOrderModel.downward
    have hB : (split.crossingModel.order % 2 == 0) = true := by rw [hEven]; rfl
    rw [hB, ite_eq_left rfl, ite_eq_left rfl]
    rfl

/-- Odd-order crossing theorem: for any `RellichSplit` of odd order `order % 2 = 1`, the
induced ordered-label permutation reverses the branch order (`i ↦ m - 1 - i`). -/
theorem oddOrder_reverses_order {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (split : RellichSplit piece hermitian tLeft tColl tRight)
    (hOdd : split.crossingModel.order % 2 = 1) (i : Fin split.cluster.clusterMult) :
    split.exchangePermutation.forward i = (reversalPermutation split.cluster.clusterMult).forward i := by
  rw [split.exchange_eq]
  exact uniformOrderExchange_odd split.cluster.clusterMult split.crossingModel.order hOdd i

/-- Helper: build `m` uniform-order `RellichBranchSpec`s with `upCount` rising branches and
`m - upCount` falling branches, matching the reduced Schur block's positive/negative inertia. -/
@[expose] def mkUniformBranches (m order : Nat) (hOrd : 0 < order) (risingCount : Nat) :
    Fin m → RellichBranchSpec :=
  fun j =>
    { order := order
      order_pos := hOrd
      rising := decide (j.val < risingCount) }

/-- Helper: count how many `j : Fin m` satisfy `¬ j.val < c` when `c ≤ m` (equals `m - c`). -/
private theorem sumFinNat_count_ge (m c : Nat) (hc : c ≤ m) :
    sumFinNat (fun j : Fin m => if j.val < c then 0 else 1) = m - c := by
  induction m generalizing c with
  | zero =>
      have hc0 : c = 0 := Nat.eq_zero_of_le_zero hc
      subst hc0; rfl
  | succ k ih =>
      cases c with
      | zero =>
          change (if (0 : Nat) < 0 then 0 else 1) +
              sumFinNat (fun i : Fin k => if i.succ.val < 0 then 0 else 1) = k + 1 - 0
          rw [ite_eq_right (Nat.lt_irrefl 0)]
          have hTail : sumFinNat (fun j : Fin k => if j.succ.val < 0 then 0 else 1) =
              sumFinNat (fun j : Fin k => if j.val < 0 then 0 else 1) :=
            sumFinNat_congr fun j => by
              rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.not_lt_zero _)]
          rw [hTail, ih 0 (Nat.zero_le k)]
          omega0
      | succ c' =>
          change (if (0 : Nat) < c' + 1 then 0 else 1) +
              sumFinNat (fun i : Fin k => if i.succ.val < c' + 1 then 0 else 1) = k + 1 - (c' + 1)
          rw [ite_eq_left (Nat.succ_pos c')]
          have hTail : sumFinNat (fun j : Fin k => if j.succ.val < c' + 1 then 0 else 1) =
              sumFinNat (fun j : Fin k => if j.val < c' then 0 else 1) := by
            apply sumFinNat_congr
            intro j
            match Nat.lt_or_ge j.val c' with
            | Or.inl hlt =>
                have hs : j.succ.val < c' + 1 := by change j.val + 1 < c' + 1; omega0
                rw [ite_eq_left hs, ite_eq_left hlt]
            | Or.inr hge =>
                have hs : ¬ j.succ.val < c' + 1 := by change ¬ j.val + 1 < c' + 1; omega0
                rw [ite_eq_right hs, ite_eq_right (Nat.not_lt.mpr hge)]
          rw [hTail, ih c' (Nat.le_of_succ_le_succ hc)]
          omega0

/-- Construct a `RellichSplit` directly from a `CollisionCluster` and a matching uniform
`HigherOrderModel` on `H(t) - λ_* I`. The upper bound `cl.rightBelow ≤ cl.clusterMult` and the
even-order left/right balance `cl.rightBelow = cl.leftBelow` are proved automatically from `cl`
and `model`; only the odd-order complement check is needed when `model.order % 2 = 1`. -/
@[expose] def ofHigherOrder {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {tLeft tColl tRight : Rational}
    (cl : CollisionCluster piece hermitian tLeft tColl tRight)
    (model : HigherOrderModel (shiftScalarPiece piece cl.lam)
      (shiftScalarPiece_hermitian hermitian cl.lam) tLeft tRight cl.ordered)
    (hMult : model.schur.multiplicity = cl.clusterMult)
    (hOddLeft : model.order % 2 = 1 → cl.clusterMult - cl.rightBelow = cl.leftBelow) :
    RellichSplit piece hermitian tLeft tColl tRight where
  cluster := cl
  crossingModel := model
  multiplicity_eq := hMult
  branches := mkUniformBranches cl.clusterMult model.order model.order_pos (cl.clusterMult - cl.rightBelow)
  leftBelow_eq := by
    have hRightBelow : cl.rightBelow ≤ cl.clusterMult := by
      have h := cl.rightBelow_add_rightAbove
      omega0
    unfold mkUniformBranches RellichBranchSpec.leftBelowCount RellichBranchSpec.leftAbove
    have hSubLe : cl.clusterMult - cl.rightBelow ≤ cl.clusterMult := Nat.sub_le _ _
    have hMod : model.order % 2 = 0 ∨ model.order % 2 = 1 := by omega0
    rcases hMod with hEven | hOdd
    · have hO : (model.order % 2 == 1) = false := by rw [hEven]; rfl
      have hE : (model.order % 2 == 0) = true := by rw [hEven]; rfl
      have hJumpZero : model.signedJump = 0 := by
        unfold HigherOrderModel.signedJump HigherOrderModel.upward HigherOrderModel.downward
        rw [hE]
        rfl
      have hModelJump := model.local_jump
      rw [hJumpZero] at hModelJump
      have hL := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece cl.lam tLeft)
        ((shiftScalarPiece piece cl.lam).eval_hermitian
          (shiftScalarPiece_hermitian hermitian cl.lam) tLeft)
        (isHermitian_shiftHermitian (piece.eval_hermitian hermitian tLeft) cl.lam)
      have hR := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece cl.lam tRight)
        ((shiftScalarPiece piece cl.lam).eval_hermitian
          (shiftScalarPiece_hermitian hermitian cl.lam) tRight)
        (isHermitian_shiftHermitian (piece.eval_hermitian hermitian tRight) cl.lam)
      rw [congrArg SignCounts.negative hL, congrArg SignCounts.negative hR] at hModelJump
      have hClusterJump := cl.cluster_jump_eq_global_jump
      have hLeftEqRight : cl.rightBelow = cl.leftBelow := by
        change ((negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) cl.lam : Int) -
            (negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) cl.lam : Int)) = 0
          at hModelJump
        omega0
      have hEq : sumFinNat (fun j : Fin cl.clusterMult =>
          if (if (model.order % 2 == 1) then !decide (j.val < cl.clusterMult - cl.rightBelow)
              else decide (j.val < cl.clusterMult - cl.rightBelow)) then 0 else 1) =
          sumFinNat (fun j : Fin cl.clusterMult =>
            if j.val < cl.clusterMult - cl.rightBelow then 0 else 1) := by
        apply sumFinNat_congr; intro j; rw [hO]
        match Nat.lt_or_ge j.val (cl.clusterMult - cl.rightBelow) with
        | Or.inl hlt =>
            have hD : decide (j.val < cl.clusterMult - cl.rightBelow) = true := decide_eq_true hlt
            rw [ite_eq_left hlt, hD]; rfl
        | Or.inr hge =>
            have hD : decide (j.val < cl.clusterMult - cl.rightBelow) = false :=
              decide_eq_false (Nat.not_lt.mpr hge)
            rw [ite_eq_right (Nat.not_lt.mpr hge), hD]; rfl
      change sumFinNat (fun j : Fin cl.clusterMult =>
          if (if (model.order % 2 == 1) then !decide (j.val < cl.clusterMult - cl.rightBelow)
              else decide (j.val < cl.clusterMult - cl.rightBelow)) then 0 else 1) = cl.leftBelow
      rw [hEq, sumFinNat_count_ge cl.clusterMult (cl.clusterMult - cl.rightBelow) hSubLe]
      omega0
    · have hO : (model.order % 2 == 1) = true := by rw [hOdd]; rfl
      have hLeftCheck := hOddLeft hOdd
      have hEq : sumFinNat (fun j : Fin cl.clusterMult =>
          if (if (model.order % 2 == 1) then !decide (j.val < cl.clusterMult - cl.rightBelow)
              else decide (j.val < cl.clusterMult - cl.rightBelow)) then 0 else 1) =
          sumFinNat (fun j : Fin cl.clusterMult =>
            if j.val < cl.clusterMult - cl.rightBelow then 1 else 0) := by
        apply sumFinNat_congr; intro j; rw [hO]
        match Nat.lt_or_ge j.val (cl.clusterMult - cl.rightBelow) with
        | Or.inl hlt =>
            have hD : decide (j.val < cl.clusterMult - cl.rightBelow) = true := decide_eq_true hlt
            rw [ite_eq_left hlt, hD]; rfl
        | Or.inr hge =>
            have hD : decide (j.val < cl.clusterMult - cl.rightBelow) = false :=
              decide_eq_false (Nat.not_lt.mpr hge)
            rw [ite_eq_right (Nat.not_lt.mpr hge), hD]; rfl
      change sumFinNat (fun j : Fin cl.clusterMult =>
          if (if (model.order % 2 == 1) then !decide (j.val < cl.clusterMult - cl.rightBelow)
              else decide (j.val < cl.clusterMult - cl.rightBelow)) then 0 else 1) = cl.leftBelow
      rw [hEq, sumFinNat_count_lt cl.clusterMult (cl.clusterMult - cl.rightBelow) hSubLe]
      omega0
  rightBelow_eq := by
    have hRightBelow : cl.rightBelow ≤ cl.clusterMult := by
      have h := cl.rightBelow_add_rightAbove
      omega0
    unfold mkUniformBranches RellichBranchSpec.rightBelowCount RellichBranchSpec.rightAbove
    have hSubLe : cl.clusterMult - cl.rightBelow ≤ cl.clusterMult := Nat.sub_le _ _
    have hEq : sumFinNat (fun j : Fin cl.clusterMult =>
        if decide (j.val < cl.clusterMult - cl.rightBelow) then 0 else 1) =
        sumFinNat (fun j : Fin cl.clusterMult =>
          if j.val < cl.clusterMult - cl.rightBelow then 0 else 1) := by
      apply sumFinNat_congr; intro j
      match Nat.lt_or_ge j.val (cl.clusterMult - cl.rightBelow) with
      | Or.inl hlt => rw [decide_eq_true hlt, ite_eq_left hlt]; rfl
      | Or.inr hge => rw [decide_eq_false (Nat.not_lt.mpr hge), ite_eq_right (Nat.not_lt.mpr hge)]; rfl
    change sumFinNat (fun j : Fin cl.clusterMult =>
        if decide (j.val < cl.clusterMult - cl.rightBelow) then 0 else 1) = cl.rightBelow
    rw [hEq, sumFinNat_count_ge cl.clusterMult (cl.clusterMult - cl.rightBelow) hSubLe]
    omega0
  exchangePermutation := uniformOrderExchangePermutation cl.clusterMult model.order
  exchange_eq := rfl

end RellichSplit

/-! ## 4. Typed unresolved collision outcome when finite budgets are exhausted -/

set_option genInjectivity false in
/-- Stopping reason for an inconclusive finite Rellich collision-splitting attempt. -/
inductive RellichStopReason where
  /-- Collar `IntervalClearance` budget was exhausted before separating the cluster. -/
  | clearanceBudgetExhausted
  /-- Schur peeling depth budget was exhausted before reaching a clear reduced block. -/
  | peelingDepthExhausted
  /-- Cluster remained non-separated at the supplied refinement depth. -/
  | nonSeparatedCluster
deriving @[expose] DecidableEq

constructive_injectivity RellichStopReason

set_option genInjectivity false in
/-- Retained certificate for an inconclusive finite Rellich collision-splitting attempt,
recording all attempted bounds, cluster multiplicity, budget, and stopping reason. -/
structure UnresolvedCollision {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (tLeft tColl tRight : Rational) : Type where
  /-- Attempted collision eigenvalue level `λ_*`. -/
  lam : Rational
  /-- Attempted lower collar threshold. -/
  lamLo : Rational
  /-- Attempted upper collar threshold. -/
  lamHi : Rational
  /-- Observed cluster multiplicity at `tLeft` (`neg(lamHi) - neg(lamLo)`). -/
  observedMult : Nat
  /-- Observed cluster eigenvalues below `lam` at `tLeft`. -/
  observedLeftBelow : Nat
  /-- Observed cluster eigenvalues below `lam` at `tRight`. -/
  observedRightBelow : Nat
  /-- Finite budget attempted before stopping. -/
  budget : Nat
  /-- Typed stopping reason explaining why splitting remained unresolved. -/
  reason : RellichStopReason

constructive_injectivity UnresolvedCollision

set_option genInjectivity false in
/-- Typed public outcome of a finite Rellich collision-splitting attempt: either a fully
certified `RellichSplit` or a retained `UnresolvedCollision` (never a fake permutation). -/
inductive RellichOutcome {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (tLeft tColl tRight : Rational) : Type where
  /-- Collision resolved with certified Schur splitting and ordered-label exchange law. -/
  | resolved (split : RellichSplit piece hermitian tLeft tColl tRight) :
      RellichOutcome piece hermitian tLeft tColl tRight
  /-- Collision remained unresolved within the supplied finite budget. -/
  | unresolved (info : UnresolvedCollision piece hermitian tLeft tColl tRight) :
      RellichOutcome piece hermitian tLeft tColl tRight

constructive_injectivity RellichOutcome

end Purelib.LinearAlgebra.SpectralFlow.Branches
