module
public import Purelib.Data.Fin.Family

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Init.Prelude
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Fin.Family
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_respects
)

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Arithmetic

open Purelib.Approximation.Gaussian.Coherent

open Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Geometric.Coherent

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Data.Fin

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

section
@[expose] public section

/-!
# Finite boundary cancellation for the first Riemann bilinear relation

Cutting the finite surface model produces finitely many oriented edge pairs.
Each reverse edge carries its own persistent integral name and an operational
orientation-reversal certificate.  The boundary sum below cancels these pairs
constructively.  A finite Stokes certificate identifies the antisymmetric
period numerator with that boundary, yielding symmetry without a completed
surface, an infinite chain, or a global integration object.
-/

namespace Purelib.Approximation.Gaussian.Coherent.FiniteSum

/-- Recursive finite sums distribute over pointwise operational addition. -/
def sumNamed_add {count : Nat}
    (left right : Fin count -> Coherent.CoherentNamed) :
    Gaussian.Equivalence.NamedEquivalent
      (sumNamed fun entry =>
        CoherentNamed.add
          (left entry) (right entry)).name
      (CoherentNamed.add
        (sumNamed left) (sumNamed right)).name := by
  induction count with
  | zero =>
      exact NamedEquivalent.symm
        (Add.coherentAdd_zero_right
          (Coherence.exact 0))
  | succ count inductionHypothesis =>
      let leftTail := fun entry : Fin count => left entry.succ
      let rightTail := fun entry : Fin count => right entry.succ
      have replaceTail : Gaussian.Equivalence.NamedEquivalent
          (CoherentNamed.add
            (CoherentNamed.add (left 0) (right 0))
            (sumNamed fun entry : Fin count =>
              CoherentNamed.add
                (leftTail entry) (rightTail entry))).name
          (CoherentNamed.add
            (CoherentNamed.add (left 0) (right 0))
            (CoherentNamed.add
              (sumNamed leftTail) (sumNamed rightTail))).name :=
        Congruence.coherentAdd_respects
          (CoherentNamed.add (left 0) (right 0))
          (CoherentNamed.add (left 0) (right 0))
          (sumNamed fun entry : Fin count =>
            CoherentNamed.add
              (leftTail entry) (rightTail entry))
          (CoherentNamed.add
            (sumNamed leftTail) (sumNamed rightTail))
          (NamedEquivalent.refl _)
          (inductionHypothesis leftTail rightTail)
      exact NamedEquivalent.trans replaceTail
        (Additive.coherentAdd_interchange (left 0) (right 0)
          (sumNamed leftTail) (sumNamed rightTail))

/-- Recursive finite sums commute with actual stateful negation. -/
def sumNamed_neg {count : Nat} (values : Fin count ->
  Coherent.CoherentNamed) :
    Gaussian.Equivalence.NamedEquivalent
      (sumNamed fun entry =>
        CoherentNamed.neg (values entry)).name
      (CoherentNamed.neg
        (sumNamed values)).name := by
  induction count with
  | zero => exact Additive.zero_equivalent_neg_zero
  | succ count inductionHypothesis =>
      let tail := fun entry : Fin count => values entry.succ
      apply NamedEquivalent.trans
      · exact Congruence.coherentAdd_respects
          (CoherentNamed.neg (values 0))
          (CoherentNamed.neg (values 0))
          (sumNamed fun entry : Fin count =>
            CoherentNamed.neg (tail entry))
          (CoherentNamed.neg (sumNamed tail))
          (NamedEquivalent.refl _)
          (inductionHypothesis tail)
      · exact Additive.coherentNeg_add (values 0) (sumNamed tail)

/-- A finite recursive sum vanishes when every displayed coherent summand does. The empty case explicitly bridges the
synchronized geometric zero used by `sumNamed` to the terminating coherent zero. -/
def sumNamed_zero : {count : Nat} ->
    (values : Fin count -> Coherent.CoherentNamed) ->
    (forall index,
      Gaussian.Equivalence.NamedEquivalent (values index).name
        (Coherence.exact 0).name) ->
    Gaussian.Equivalence.NamedEquivalent (sumNamed values).name
      (Coherence.exact 0).name
  | 0, _values, _zero => Comparison.geometricZero_equivalent_exact
  | count + 1, values, zeroValues => by
      let zero := Coherence.exact 0
      let tail := fun index : Fin count => values index.succ
      have replaceBoth : Gaussian.Equivalence.NamedEquivalent
          (CoherentNamed.add
            (values 0) (sumNamed tail)).name
          (CoherentNamed.add zero zero).name :=
        Congruence.coherentAdd_respects
          (values 0) zero (sumNamed tail) zero
          (zeroValues 0)
          (sumNamed_zero tail (fun index => zeroValues index.succ))
      exact NamedEquivalent.trans replaceBoth
        (Add.coherentAdd_zero_right zero)

end Purelib.Approximation.Gaussian.Coherent.FiniteSum

end

public section

namespace Purelib.Approximation.Gaussian.Coherent.FiniteSum

/-- Multiplication on the right distributes over the same original ordered finite named sum.

Each recursive branch retains its original entries and common factor.
The empty branch compares the original synchronized zero with exact zero;
the successor branch uses original stateful distributivity and the same tail.
-/
def sumNamed_mul_right : {count : Nat} → (values : Fin count → CoherentNamed) →
    (factor : CoherentNamed) → NamedEquivalent
      (CoherentNamed.mul (sumNamed values) factor).name
      (sumNamed fun index => CoherentNamed.mul (values index) factor).name
  | 0, _values, factor => by
      let zero := Coherence.exact 0
      let synchronizedZero := geometricNamed
        (Geometric.GeometricApproximation.exact 0)
      let product := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        synchronizedZero zero factor factor Comparison.geometricZero_equivalent_exact
        (NamedEquivalent.refl _)).trans (Mul.coherentMul_zero_left factor)
      change NamedEquivalent (CoherentNamed.mul synchronizedZero factor).name synchronizedZero.name
      exact product.trans Comparison.geometricZero_equivalent_exact.symm
  | count + 1, values, factor => by
      let tail := fun index : Fin count => values index.succ
      let headProduct := CoherentNamed.mul (values 0) factor
      let expanded := Distributive.coherentAdd_mul_right (values 0) (sumNamed tail) factor
      let replaced := Congruence.coherentAdd_respects headProduct headProduct
        (CoherentNamed.mul (sumNamed tail) factor)
        (sumNamed fun index => CoherentNamed.mul (tail index) factor)
        (NamedEquivalent.refl _) (sumNamed_mul_right tail factor)
      exact expanded.trans replaced

/-- Pointwise comparison transports ordered sums across an exact equality of their finite sizes. -/
private def sumNamed_size {leftCount rightCount : Nat} (size : leftCount = rightCount)
    (left : Fin leftCount → CoherentNamed) (right : Fin rightCount → CoherentNamed)
    (entries : ∀ first second, first.val = second.val →
      NamedEquivalent (left first).name (right second).name) :
    NamedEquivalent (sumNamed left).name (sumNamed right).name := by
  cases size
  exact sumNamed_respects left right (fun index => entries index index rfl)

/-- An ordered finite named sum compares with the sum of its original consecutive blocks.

Both blocks read the supplied entries through their original bounded embeddings.
An empty first block contributes the original synchronized geometric zero; the
comparison bridges that zero to exact zero before applying the additive identity.
-/
def sumNamed_append : (left right : Nat) → (values : Fin (left + right) → CoherentNamed) →
    NamedEquivalent (sumNamed values).name
      (CoherentNamed.add
        (sumNamed fun index : Fin left => values (Fin.castAdd right index))
        (sumNamed fun index : Fin right => values (Fin.natAdd left index))).name
  | 0, right, values => by
      let following := fun index : Fin right => values (Fin.natAdd 0 index)
      let empty := sumNamed fun index : Fin 0 => values (Fin.castAdd right index)
      have retain : NamedEquivalent (sumNamed values).name
          (sumNamed following).name :=
        sumNamed_size (Nat.zero_add right) values following (by
          intro first second coordinates
          have same : first = Fin.natAdd 0 second := by
            apply Fin.ext
            exact coordinates.trans (Nat.zero_add second.val).symm
          change NamedEquivalent (values first).name (values (Fin.natAdd 0 second)).name
          rw [same]
          exact NamedEquivalent.refl _)
      have removeEmpty : NamedEquivalent
          (CoherentNamed.add empty (sumNamed following)).name
          (sumNamed following).name :=
        (Congruence.coherentAdd_respects empty (Coherence.exact 0)
          (sumNamed following) (sumNamed following)
          Comparison.geometricZero_equivalent_exact (NamedEquivalent.refl _)).trans
            (Add.coherentAdd_zero_left (sumNamed following))
      exact retain.trans removeEmpty.symm
  | left + 1, right, values => by
      let shifted := fun index : Fin ((left + right) + 1) =>
        values (Fin.cast (Nat.succ_add left right).symm index)
      let head := shifted 0
      let tail := fun index : Fin (left + right) => shifted index.succ
      let first := fun index : Fin left => tail (Fin.castAdd right index)
      let last := fun index : Fin right => tail (Fin.natAdd left index)
      let firstBlock := fun index : Fin (left + 1) => values (Fin.castAdd right index)
      let lastBlock := fun index : Fin right => values (Fin.natAdd (left + 1) index)
      have uncons : NamedEquivalent (sumNamed values).name
          (CoherentNamed.add head (sumNamed tail)).name :=
        sumNamed_size (Nat.succ_add left right) values shifted (by
          intro first second coordinates
          have same : first = Fin.cast (Nat.succ_add left right).symm second :=
            Fin.ext coordinates
          change NamedEquivalent (values first).name
            (values (Fin.cast (Nat.succ_add left right).symm second)).name
          rw [same]
          exact NamedEquivalent.refl _)
      have firstHead : NamedEquivalent head.name (firstBlock 0).name := by
        have same : Fin.cast (Nat.succ_add left right).symm
            (0 : Fin ((left + right) + 1)) =
            Fin.castAdd right (0 : Fin (left + 1)) := by
          apply Fin.ext
          rfl
        change NamedEquivalent
          (values (Fin.cast (Nat.succ_add left right).symm 0)).name
          (values (Fin.castAdd right 0)).name
        rw [same]
        exact NamedEquivalent.refl _
      have firstTail : NamedEquivalent (sumNamed first).name
          (sumNamed fun index : Fin left => firstBlock index.succ).name :=
        sumNamed_respects first (fun index => firstBlock index.succ) (by
          intro index
          have same : Fin.cast (Nat.succ_add left right).symm (Fin.castAdd right index).succ =
              Fin.castAdd right index.succ := by
            apply Fin.ext
            rfl
          change NamedEquivalent
            (values (Fin.cast (Nat.succ_add left right).symm (Fin.castAdd right index).succ)).name
            (values (Fin.castAdd right index.succ)).name
          rw [same]
          exact NamedEquivalent.refl _)
      have firstBlockEq : NamedEquivalent
          (CoherentNamed.add head (sumNamed first)).name
          (sumNamed firstBlock).name :=
        Congruence.coherentAdd_respects head (firstBlock 0)
          (sumNamed first)
          (sumNamed fun index : Fin left => firstBlock index.succ)
          firstHead firstTail
      have lastBlockEq : NamedEquivalent (sumNamed last).name
          (sumNamed lastBlock).name :=
        sumNamed_respects last lastBlock (by
          intro index
          have same : Fin.cast (Nat.succ_add left right).symm (Fin.natAdd left index).succ =
              Fin.natAdd (left + 1) index := by
            apply Fin.ext
            change left + index.val + 1 = (left + 1) + index.val
            omega0
          change NamedEquivalent
            (values (Fin.cast (Nat.succ_add left right).symm (Fin.natAdd left index).succ)).name
            (values (Fin.natAdd (left + 1) index)).name
          rw [same]
          exact NamedEquivalent.refl _)
      have splitTail := Congruence.coherentAdd_respects head head
        (sumNamed tail)
        (CoherentNamed.add (sumNamed first) (sumNamed last))
        (NamedEquivalent.refl _) (sumNamed_append left right tail)
      have reassociate := (Add.coherentAdd_assoc head
        (sumNamed first) (sumNamed last)).symm
      have retainBlocks := Congruence.coherentAdd_respects
        (CoherentNamed.add head (sumNamed first)) (sumNamed firstBlock)
        (sumNamed last) (sumNamed lastBlock) firstBlockEq lastBlockEq
      exact uncons.trans (splitTail.trans (reassociate.trans retainBlocks))

/-- Consecutive named sums regroup into their original ordered finite families.

Every displayed row reads the same supplied entry through the original family
encoder. Empty rows retain their zero sums, and a zero family count retains the
original empty sum. No row or coefficient occurrence is reordered or removed.
-/
def sumNamed_family : (count : Nat) → (sizes : Nat → Nat) →
    (values : Fin (Family.total count sizes) → CoherentNamed) →
    NamedEquivalent (sumNamed values).name
      (sumNamed fun family : Fin count =>
        sumNamed fun entry : Fin (sizes family.val) =>
          values (Family.encode count sizes ⟨family, entry⟩)).name
  | 0, _sizes, _values => NamedEquivalent.refl _
  | count + 1, sizes, values => by
      let followingSizes := fun family => sizes (family + 1)
      let first := fun entry : Fin (sizes 0) =>
        values (Fin.castAdd (Family.total count followingSizes) entry)
      let following := fun index : Fin (Family.total count followingSizes) =>
        values (Fin.natAdd (sizes 0) index)
      let firstRow := fun entry : Fin (sizes 0) =>
        values (Family.encode (count + 1) sizes ⟨0, entry⟩)
      let followingRows := fun family : Fin count =>
        sumNamed fun entry : Fin (sizes (family.val + 1)) =>
          values (Family.encode (count + 1) sizes ⟨family.succ, entry⟩)
      have split := sumNamed_append (sizes 0)
        (Family.total count followingSizes) values
      have firstEq : NamedEquivalent (sumNamed first).name
          (sumNamed firstRow).name :=
        sumNamed_respects first firstRow (by
          intro entry
          change NamedEquivalent
            (values (Fin.castAdd (Family.total count followingSizes) entry)).name
            (values (Family.encode (count + 1) sizes ⟨0, entry⟩)).name
          have same := congrArg (fun position => (values position).name)
            (Family.encode_first count sizes entry)
          exact Eq.mpr (congrArg (fun right => NamedEquivalent
            (values (Fin.castAdd (Family.total count followingSizes) entry)).name right) same)
            (NamedEquivalent.refl _))
      have followingEq : NamedEquivalent
          (sumNamed fun family : Fin count =>
            sumNamed fun entry : Fin (sizes (family.val + 1)) =>
              following (Family.encode count followingSizes ⟨family, entry⟩)).name
          (sumNamed followingRows).name :=
        sumNamed_respects _ _ (by
          intro family
          exact sumNamed_respects _ _ (by
            intro entry
            change NamedEquivalent
              (values (Fin.natAdd (sizes 0)
                (Family.encode count followingSizes ⟨family, entry⟩))).name
              (values (Family.encode (count + 1) sizes ⟨family.succ, entry⟩)).name
            have same := congrArg (fun position => (values position).name)
              (Family.encode_succ count sizes family entry)
            exact Eq.mpr (congrArg (fun right => NamedEquivalent
              (values (Fin.natAdd (sizes 0)
                (Family.encode count followingSizes ⟨family, entry⟩))).name right) same)
              (NamedEquivalent.refl _)))
      exact split.trans (Congruence.coherentAdd_respects
        (sumNamed first) (sumNamed firstRow)
        (sumNamed following) (sumNamed followingRows)
        firstEq ((sumNamed_family count followingSizes following).trans followingEq))

/-- Decoding an ordered named table and regrouping its rows preserves its operational sum.

The original decoder and encoder recover the same bounded row and entry. The
comparison therefore retains every supplied coherent channel at its original
occurrence, including families of width zero.
-/
def sumNamed_decode (count : Nat) (sizes : Nat → Nat)
    (entries : (family : Fin count) → Fin (sizes family.val) → CoherentNamed) :
    NamedEquivalent
      (sumNamed fun index : Fin (Family.total count sizes) =>
        entries (Family.decode count sizes index).1
          (Family.decode count sizes index).2).name
      (sumNamed fun family : Fin count => sumNamed (entries family)).name := by
  let values := fun index : Fin (Family.total count sizes) =>
    entries (Family.decode count sizes index).1
      (Family.decode count sizes index).2
  have retain := sumNamed_respects
    (fun family : Fin count => sumNamed fun entry : Fin (sizes family.val) =>
      values (Family.encode count sizes ⟨family, entry⟩))
    (fun family : Fin count => sumNamed (entries family)) (by
      intro family
      exact sumNamed_respects _ _ (by
        intro entry
        have same := congrArg
          (fun coordinate : Family.Coordinate count sizes =>
            entries coordinate.1 coordinate.2)
          (Family.decode_encode count sizes ⟨family, entry⟩)
        change NamedEquivalent
          (entries (Family.decode count sizes
            (Family.encode count sizes ⟨family, entry⟩)).1
              (Family.decode count sizes
                (Family.encode count sizes ⟨family, entry⟩)).2).name
          (entries family entry).name
        rw [same]
        exact NamedEquivalent.refl _))
  exact (sumNamed_family count sizes values).trans retain

open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib.Algebra.FiniteSum.Fin

/-- The ordered sum of exact Gaussian channels agrees with the exact same scalar finite sum.

Every coefficient is retained at its original finite index. The empty
branch bridges synchronized geometric zero to exact zero, and each
successor uses the original exact addition comparison and scalar sum law.
-/
def sumNamed_exact : {count : Nat} → (values : Fin count → Canonical) →
    NamedEquivalent (sumNamed fun index => Coherence.exact (values index)).name
      (Coherence.exact (sumFin values)).name
  | 0, _values => Comparison.geometricZero_equivalent_exact
  | count + 1, values => by
      let tail := fun index : Fin count => values index.succ
      have replaceTail := Congruence.coherentAdd_respects
        (Coherence.exact (values 0)) (Coherence.exact (values 0))
        (sumNamed fun index => Coherence.exact (tail index))
        (Coherence.exact (sumFin tail))
        (NamedEquivalent.refl _) (sumNamed_exact tail)
      have added := Name.Coherent.Exact.Arithmetic.exact_add (values 0) (sumFin tail)
      have same := congrArg (fun value => (Coherence.exact value).name)
        (sumFin_succ values).symm
      exact (replaceTail.trans added).transport rfl same

end Purelib.Approximation.Gaussian.Coherent.FiniteSum
