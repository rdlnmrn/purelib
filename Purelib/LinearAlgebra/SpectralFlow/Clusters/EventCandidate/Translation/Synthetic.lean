module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation
import Purelib.Polynomial.Dense.Division.Synthetic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Division.Prepared.Factor
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.GetD
import Purelib.Data.List.Replicate
import Purelib.Data.List.Range.Nodup
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.Gaussian.Natural
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.List.Append

/-! Synthetic division of the retained coherent coefficient readings. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters.CoherentSynthetic

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical gaussian_eq_of_sub_eq_zero)
open Purelib.Data.List
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Division.Synthetic

universe u

/-- Enumerate distinct exact Gaussian nodes from the initial natural range. -/
@[expose] def nodeBank (count : Nat) : List Canonical :=
  (List.range count).map Purelib.Data.Gaussian.Natural.naturalGaussian

/-- The node bank contains the requested number of original positions. -/
theorem nodeBank_length (count : Nat) : (nodeBank count).length = count := by
  rw [nodeBank, Purelib.Data.List.Map.length_map, Purelib.Data.List.Range.Basic.length_range]

/-- The node bank's original exact Gaussian entries are pairwise distinct. -/
theorem nodeBank_nodup (count : Nat) : (nodeBank count).Nodup := by
  apply Purelib.Data.List.Nodup.nodup_map_of_injective
  · intro left right equal
    have realEqual := congrArg Purelib.Data.Gaussian.Basic.re equal
    change (left : Purelib.Data.Rat.Fraction.Rational) = (right : Purelib.Data.Rat.Fraction.Rational) at realEqual
    exact Purelib.Data.Rat.Fraction.Cast.Compatibility.natCast_injective_direct realEqual
  · exact Purelib.Data.List.Range.Nodup.range_nodup count

/-- Evaluate the displayed descending readings by the original finite Horner order. -/
@[expose] def evaluate (point : Reading) (coefficients : List Reading) : Reading :=
  coefficients.foldl (fun accumulator coefficient => (accumulator.mul point).add coefficient) (Reading.exact 0)

private theorem fold_sample (point : Reading) (sample : Nat) : ∀ (coefficients : List Reading) (initial : Reading),
    (coefficients.foldl (fun accumulator coefficient => (accumulator.mul point).add coefficient) initial).source.sample
        sample =
      (coefficients.map fun coefficient => coefficient.source.sample sample).foldl
        (fun accumulator coefficient => accumulator * point.source.sample sample + coefficient)
        (initial.source.sample sample)
  | [], _ => rfl
  | first :: rest, initial => by
    change (rest.foldl _ ((initial.mul point).add first)).source.sample sample = _
    rw [fold_sample point sample rest]
    change _ = (rest.map fun coefficient => coefficient.source.sample sample).foldl _ _
    rw [show ((initial.mul point).add first).source.sample sample = _ from by
      change ((initial.source.mul point.source).add first.source).sample sample = _
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]]

/-- Each evaluation sample is the exact dense Horner evaluation of the same coefficient samples. -/
theorem evaluate_sample (point : Reading) (coefficients : List Reading) (sample : Nat) :
    (evaluate point coefficients).source.sample sample =
      DensePolynomial.evalCoeffs (point.source.sample sample)
        (coefficients.map fun coefficient => coefficient.source.sample sample) := by
  rw [evaluate, fold_sample]
  change _ = (coefficients.map fun coefficient => coefficient.source.sample sample).foldl _ 0
  rfl

/-- Compute the descending synthetic quotient and remainder using the original reading operations. -/
@[expose] def divideAux (root leading : Reading) : List Reading → List Reading × Reading
  | [] => ([], leading)
  | coefficient :: remaining =>
    let result := divideAux root ((leading.mul root).add coefficient) remaining
    (leading :: result.1, result.2)

private theorem divideAux_samples (root leading : Reading) (sample : Nat) : ∀ remaining : List Reading,
    ((divideAux root leading remaining).1.map fun reading => reading.source.sample sample,
      (divideAux root leading remaining).2.source.sample sample) =
      syntheticAux (root.source.sample sample) (leading.source.sample sample)
        (remaining.map fun reading => reading.source.sample sample)
  | [] => rfl
  | coefficient :: remaining => by
    have next := divideAux_samples root ((leading.mul root).add coefficient) sample remaining
    rw [show ((leading.mul root).add coefficient).source.sample sample = _ from by
      change ((leading.source.mul root.source).add coefficient.source).sample sample = _
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]] at next
    exact congrArg (fun result : List Canonical × Canonical =>
      (leading.source.sample sample :: result.1, result.2)) next

/-- The retained quotient has exactly the original tail's number of coefficients. -/
theorem divideAux_length (root leading : Reading) : ∀ remaining : List Reading,
    (divideAux root leading remaining).1.length = remaining.length
  | [] => rfl
  | coefficient :: remaining => congrArg Nat.succ (divideAux_length root ((leading.mul root).add coefficient) remaining)

/-- The synthetic remainder agrees with evaluation of the original displayed coefficients at the same root. -/
def remainder (root leading : Reading) (remaining : List Reading) : Equivalence.NamedEquivalent
    (divideAux root leading remaining).2.channel.name (evaluate root (leading :: remaining)).channel.name := by
  let left := (divideAux root leading remaining).2
  let right := evaluate root (leading :: remaining)
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq left.source.toApproximation
    right.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [left, right]
      rw [evaluate_sample]
      have readings := congrArg Prod.snd (divideAux_samples root leading sample remaining)
      have spec := syntheticAux_spec (root.source.sample sample) (leading.source.sample sample)
        (remaining.map fun reading => reading.source.sample sample)
      exact readings.trans spec.2.1)
  exact left.agreement.trans (same.toNamed.trans right.agreement.symm)

/-- The same original quotient and remainder recover evaluation at every coherent point. -/
def factor (root leading : Reading) (remaining : List Reading) (point : Reading) : Equivalence.NamedEquivalent
    (evaluate point (leading :: remaining)).channel.name
      (((point.add root.neg).mul (evaluate point (divideAux root leading remaining).1)).add
        (divideAux root leading remaining).2).channel.name := by
  let left := evaluate point (leading :: remaining)
  let right := ((point.add root.neg).mul (evaluate point (divideAux root leading remaining).1)).add
    (divideAux root leading remaining).2
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq left.source.toApproximation
    right.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [left, right]
      rw [evaluate_sample]
      change _ = (((point.source.add root.source.neg).mul
        (evaluate point (divideAux root leading remaining).1).source).add
        (divideAux root leading remaining).2.source).sample sample
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.add_sample, GeometricApproximation.neg_sample, evaluate_sample]
      have readings := divideAux_samples root leading sample remaining
      have quotient := congrArg Prod.fst readings
      have remainder := congrArg Prod.snd readings
      change (divideAux root leading remaining).1.map (fun reading => reading.source.sample sample) = _ at quotient
      change (divideAux root leading remaining).2.source.sample sample = _ at remainder
      rw [quotient, remainder]
      have spec := syntheticAux_spec (root.source.sample sample) (leading.source.sample sample)
        (remaining.map fun reading => reading.source.sample sample)
      exact spec.2.2 (point.source.sample sample))
  exact left.agreement.trans (same.toNamed.trans right.agreement.symm)

/-- Two distinct exact root readings transfer original zeros to the same retained quotient.

The first zero applies to the synthetic remainder. The second zero and the
linear-factor identity give a zero product; apartness of the exact nonzero
node difference cancels that same factor without choosing a limit or root. -/
def quotientZeroAt (root node : Canonical) (leading : Reading)
    (remaining : List Reading) (different : node ≠ root)
    (rootZero : Equivalence.Zero.ZeroIdentity (evaluate (Reading.exact root) (leading :: remaining)).channel)
    (nodeZero : Equivalence.Zero.ZeroIdentity (evaluate (Reading.exact node) (leading :: remaining)).channel) :
    Equivalence.Zero.ZeroIdentity
      (evaluate (Reading.exact node) (divideAux (Reading.exact root) leading remaining).1).channel := by
  let rootReading := Reading.exact root
  let point := Reading.exact node
  let quotient := evaluate point (divideAux rootReading leading remaining).1
  let rem := (divideAux rootReading leading remaining).2
  let scalar := Reading.exact (node - root)
  let product := scalar.mul quotient
  let original := ((point.add rootReading.neg).mul quotient).add rem
  let replaced := product.add rem
  have remZero : Equivalence.Zero.ZeroIdentity rem.channel :=
    rootZero.transport (remainder rootReading leading remaining).symm
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq original.source.toApproximation
    replaced.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [original, replaced, product, scalar, point, rootReading]
      change (((((GeometricApproximation.exact node).add (GeometricApproximation.exact root).neg).mul
        quotient.source).add rem.source).sample sample) =
          ((((GeometricApproximation.exact (node - root)).mul quotient.source).add rem.source).sample sample)
      rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample]
      rfl)
  have originalToReplaced := original.agreement.trans (same.toNamed.trans replaced.agreement.symm)
  have nodeToProduct := (factor rootReading leading remaining point).trans
    (originalToReplaced.trans (Arithmetic.Add.addRightZero product.channel rem.channel remZero))
  have productZero : Equivalence.Zero.ZeroIdentity product.channel := nodeZero.transport nodeToProduct
  have differenceNonzero : node - root ≠ 0 := fun equal =>
    different (gaussian_eq_of_sub_eq_zero equal)
  let prepared : Division.Prepared scalar.channel :=
    ⟨scalar.channel, Name.Apart.Exact.exactApart (node - root) differenceNonzero,
      Equivalence.NamedEquivalent.refl _⟩
  exact prepared.zero_other_factor quotient.channel productZero

private def productZero (left right : Reading) (zero : Equivalence.Zero.ZeroIdentity left.channel) :
    Equivalence.Zero.ZeroIdentity (left.mul right).channel :=
  (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    left.channel (Name.Coherent.CoherentNamed.Coherence.exact 0) right.channel right.channel
    zero (Equivalence.NamedEquivalent.refl _)).trans (Arithmetic.Mul.coherentMul_zero_left right.channel)

/-- Reconstruct zeros of every original coefficient from the same quotient and remainder.

The bounded positions refer to the original displayed coefficient lists. The
recursion follows the retained synthetic scan and never chooses a represented
scalar or replaces the quotient by another polynomial. -/
def coefficientZeros (root : Reading) : (leading : Reading) → (remaining : List Reading) →
    Equivalence.Zero.ZeroIdentity (divideAux root leading remaining).2.channel →
    ((index : Fin (divideAux root leading remaining).1.length) →
      Equivalence.Zero.ZeroIdentity ((divideAux root leading remaining).1.get index).channel) →
    (index : Fin (leading :: remaining).length) →
      Equivalence.Zero.ZeroIdentity ((leading :: remaining).get index).channel
  | leading, [], remZero, _, ⟨0, _⟩ => remZero
  | _, [], _, _, ⟨index + 1, bound⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ bound))
  | leading, coefficient :: remaining, remZero, quotientZeros, index => by
    let next := (leading.mul root).add coefficient
    have leadingZero : Equivalence.Zero.ZeroIdentity leading.channel := quotientZeros ⟨0, Nat.zero_lt_succ _⟩
    have restZeros : (position : Fin (divideAux root next remaining).1.length) →
        Equivalence.Zero.ZeroIdentity ((divideAux root next remaining).1.get position).channel := by
      intro position
      exact quotientZeros position.succ
    have nextZeros := coefficientZeros root next remaining remZero restZeros
    cases index with
    | mk position bound =>
      cases position with
      | zero => exact leadingZero
      | succ position =>
        cases position with
        | zero =>
          have nextZero : Equivalence.Zero.ZeroIdentity next.channel := nextZeros ⟨0, Nat.zero_lt_succ _⟩
          exact nextZero.transport (Arithmetic.Add.addLeftZero (leading.mul root).channel coefficient.channel
            (productZero leading root leadingZero))
        | succ position =>
          exact nextZeros ⟨position + 1, Nat.lt_of_succ_lt_succ bound⟩

/-- Zeros at a coefficient-sized bank of distinct exact nodes determine every original coefficient.

Each recursive step reuses the original synthetic quotient. The current node
certifies its remainder, and exact cancellation transfers the remaining node
zeros to that quotient. No equality decision on coherent channels is used. -/
def coefficientZerosFromNodes : (nodes : List Canonical) →
    (coefficients : List Reading) → (length : nodes.length = coefficients.length) → nodes.Nodup →
    ((index : Fin nodes.length) → Equivalence.Zero.ZeroIdentity
      (evaluate (Reading.exact (nodes.get index)) coefficients).channel) →
    (index : Fin coefficients.length) → Equivalence.Zero.ZeroIdentity (coefficients.get index).channel
  | _, [], _, _, _, index => Fin.elim0 index
  | [], _ :: _, length, _, _, _ => by cases length
  | root :: nodes, leading :: remaining, length, distinct, zeros, index => by
    let rootReading := Reading.exact root
    let quotient := (divideAux rootReading leading remaining).1
    have lengths : nodes.length = quotient.length := by
      have tails : nodes.length = remaining.length := Nat.succ.inj length
      exact tails.trans (divideAux_length rootReading leading remaining).symm
    have separated := List.pairwise_cons.mp distinct
    have rootZero := zeros ⟨0, Nat.zero_lt_succ _⟩
    have remZero : Equivalence.Zero.ZeroIdentity (divideAux rootReading leading remaining).2.channel :=
      rootZero.transport (remainder rootReading leading remaining).symm
    have quotientAtNodes : (position : Fin nodes.length) → Equivalence.Zero.ZeroIdentity
        (evaluate (Reading.exact (nodes.get position)) quotient).channel := by
      intro position
      have different : nodes.get position ≠ root := fun equal =>
        separated.1 _ (List.get_mem nodes position) equal.symm
      exact quotientZeroAt root (nodes.get position) leading remaining different rootZero (zeros position.succ)
    have quotientZeros := coefficientZerosFromNodes nodes quotient lengths separated.2 quotientAtNodes
    exact coefficientZeros rootReading leading remaining remZero quotientZeros index

/-- Form pairwise differences of two descending coefficient lists. -/
@[expose] def difference : List Reading → List Reading → List Reading
  | left :: lefts, right :: rights => (left.add right.neg) :: difference lefts rights
  | _, _ => []

private theorem difference_length : ∀ (left right : List Reading), left.length = right.length →
    (difference left right).length = left.length
  | [], [], _ => rfl
  | [], _ :: _, impossible => by cases impossible
  | _ :: _, [], impossible => by cases impossible
  | _ :: left, _ :: right, length => congrArg Nat.succ (difference_length left right (Nat.succ.inj length))

private theorem difference_samples (sample : Nat) : ∀ (left right : List Reading),
    (difference left right).map (fun coefficient => coefficient.source.sample sample) =
      List.zipWith (fun a b => a + -b) (left.map (fun coefficient => coefficient.source.sample sample))
        (right.map (fun coefficient => coefficient.source.sample sample))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | first :: left, second :: right => by
    change ((first.source.add second.source.neg).sample sample) :: _ = _
    rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
      difference_samples sample left right]
    rfl

private theorem foldDifference (point : Canonical) : ∀ (left right : List Canonical) (a b : Canonical),
    left.length = right.length →
      (List.zipWith (fun x y => x + -y) left right).foldl (fun x y => x * point + y) (a + -b) =
        left.foldl (fun x y => x * point + y) a + -right.foldl (fun x y => x * point + y) b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, impossible => by cases impossible
  | _ :: _, [], _, _, impossible => by cases impossible
  | first :: left, second :: right, a, b, length => by
    change (List.zipWith _ left right).foldl _ ((a + -b) * point + (first + -second)) = _
    have step : (a + -b) * point + (first + -second) =
        (a * point + first) + -(b * point + second) := by
      rw [add_mul, neg_mul, neg_add_rev]
      rw [add_assoc, ← add_assoc (-(b * point)), add_comm (-(b * point)) first,
        add_assoc first, ← add_assoc (a * point) first, add_comm (-(b * point)) (-second)]
    rw [step]
    exact foldDifference point left right _ _ (Nat.succ.inj length)

/-- The finite coefficient difference evaluates to the difference of the original evaluations. -/
def evaluateDifference (point : Reading) (left right : List Reading) (length : left.length = right.length) :
    Equivalence.NamedEquivalent (evaluate point (difference left right)).channel.name
      ((evaluate point left).add (evaluate point right).neg).channel.name := by
  let delta := evaluate point (difference left right)
  let compared := (evaluate point left).add (evaluate point right).neg
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq delta.source.toApproximation
    compared.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [delta, compared]
      rw [evaluate_sample, difference_samples]
      change _ = ((evaluate point left).source.add (evaluate point right).source.neg).sample sample
      rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample, evaluate_sample, evaluate_sample]
      have lengths : (left.map (fun coefficient => coefficient.source.sample sample)).length =
          (right.map (fun coefficient => coefficient.source.sample sample)).length := by
        rw [Purelib.Data.List.Map.length_map, Purelib.Data.List.Map.length_map, length]
      have identity := foldDifference (point.source.sample sample)
        (left.map fun coefficient => coefficient.source.sample sample)
        (right.map fun coefficient => coefficient.source.sample sample) 0 0 lengths
      change _ = _ at identity
      rw [neg_zero, add_zero] at identity
      exact identity)
  exact delta.agreement.trans (same.toNamed.trans compared.agreement.symm)

private def coefficientsEqual : (left right : List Reading) → (length : left.length = right.length) →
    ((index : Fin (difference left right).length) →
      Equivalence.Zero.ZeroIdentity ((difference left right).get index).channel) →
    (index : Fin left.length) → Equivalence.NamedEquivalent (left.get index).channel.name
      (right.get ⟨index.val, length ▸ index.isLt⟩).channel.name
  | [], _, _, _, index => Fin.elim0 index
  | _ :: _, [], impossible, _, _ => by cases impossible
  | first :: left, second :: right, length, zeros, index => by
    cases index with
    | mk position bound =>
      cases position with
      | zero =>
        exact Coherent.Additive.equivalent_of_sub_zero first.channel second.channel
          (zeros ⟨0, Nat.zero_lt_succ _⟩)
      | succ position =>
        have tailZeros : (index : Fin (difference left right).length) →
            Equivalence.Zero.ZeroIdentity ((difference left right).get index).channel := by
          intro index
          exact zeros index.succ
        exact coefficientsEqual left right (Nat.succ.inj length) tailZeros
          ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- Equal evaluations at enough distinct exact nodes identify the original paired coefficients.

Both coefficient lists retain their displayed positions. Their finite difference
is reflected using the same nodes, and each resulting zero difference is
cancelled operationally without selecting a represented scalar. -/
def coefficientsEqualFromNodes (nodes : List Canonical) (left right : List Reading)
    (length : left.length = right.length) (nodeLength : nodes.length = left.length) (distinct : nodes.Nodup)
    (equal : (index : Fin nodes.length) → Equivalence.NamedEquivalent
      (evaluate (Reading.exact (nodes.get index)) left).channel.name
      (evaluate (Reading.exact (nodes.get index)) right).channel.name)
    (index : Fin left.length) : Equivalence.NamedEquivalent (left.get index).channel.name
      (right.get ⟨index.val, length ▸ index.isLt⟩).channel.name := by
  have differenceLength : nodes.length = (difference left right).length :=
    nodeLength.trans (difference_length left right length).symm
  have nodeZeros : (position : Fin nodes.length) → Equivalence.Zero.ZeroIdentity
      (evaluate (Reading.exact (nodes.get position)) (difference left right)).channel := by
    intro position
    let point := Reading.exact (nodes.get position)
    let lhs := evaluate point left
    let rhs := evaluate point right
    have compared : Equivalence.Zero.ZeroIdentity (lhs.add rhs.neg).channel :=
      Name.Coherent.Difference.difference_zero_of_equivalent rhs.channel lhs.channel (equal position)
    exact compared.transport (evaluateDifference point left right length).symm
  exact coefficientsEqual left right length
    (coefficientZerosFromNodes nodes _ differenceLength distinct nodeZeros) index

/-- The position of an original bounded entry in the reversed finite list. -/
@[expose] def reverseIndex {α : Type u} (entries : List α) (index : Fin entries.length) : Fin entries.reverse.length :=
  ⟨entries.length - 1 - index.val, by
    rw [Reverse.length_reverse]
    omega0⟩

private theorem getD_of_index {α : Type u} (fallback : α) : (entries : List α) →
    (index : Fin entries.length) → Purelib.Data.List.getD entries index.val fallback = entries.get index
  | [], index => Fin.elim0 index
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: tail, ⟨position + 1, bound⟩ =>
    getD_of_index fallback tail ⟨position, Nat.lt_of_succ_lt_succ bound⟩

private theorem getD_append_before {α : Type u} (fallback : α) :
    (left right : List α) → (position : Nat) → position < left.length →
      Purelib.Data.List.getD (left ++ right) position fallback = Purelib.Data.List.getD left position fallback
  | [], _, _, impossible => (Nat.not_lt_zero _ impossible).elim
  | _ :: _, _, 0, _ => rfl
  | _ :: tail, right, position + 1, bound =>
    getD_append_before fallback tail right position (Nat.lt_of_succ_lt_succ bound)

private theorem reverse_getD {α : Type u} (fallback : α) (entries : List α) (index : Fin entries.length) :
    Purelib.Data.List.getD entries.reverse (entries.length - 1 - index.val) fallback = entries.get index := by
  induction entries with
  | nil => exact Fin.elim0 index
  | cons head tail inductionHypothesis =>
    rcases index with ⟨position, bound⟩
    cases position with
    | zero =>
      have arithmetic : (head :: tail).length - 1 - 0 = tail.length := by
        change (tail.length + 1) - 1 - 0 = tail.length
        omega0
      rw [arithmetic]
      exact Purelib.Data.List.reverse_getD_last head tail fallback
    | succ position =>
      have tailBound : position < tail.length := Nat.lt_of_succ_lt_succ bound
      have arithmetic : (head :: tail).length - 1 - (position + 1) = tail.length - 1 - position := by
        change (tail.length + 1) - 1 - (position + 1) = tail.length - 1 - position
        omega0
      have reverseBound : tail.length - 1 - position < tail.reverse.length := by
        rw [Reverse.length_reverse]
        omega0
      have retained := inductionHypothesis ⟨position, tailBound⟩
      rw [Reverse.reverse_cons, arithmetic]
      exact (getD_append_before fallback tail.reverse [head] _ reverseBound).trans retained

/-- Reversal reads the same original entry at its computed opposite position. -/
theorem reverseIndex_get {α : Type u} (entries : List α) (index : Fin entries.length) :
    entries.reverse.get (reverseIndex entries index) = entries.get index := by
  exact (getD_of_index (entries.get index) entries.reverse (reverseIndex entries index)).symm.trans
    (reverse_getD (entries.get index) entries index)

/-- Pad an ascending coefficient table with exact zero readings up to the requested length. -/
@[expose] def padAscending (size : Nat) (entries : List Reading) : List Reading :=
  entries ++ List.replicate (size - entries.length) (Reading.exact 0)

/-- Sufficient padding gives the displayed common coefficient count. -/
theorem padAscending_length (size : Nat) (entries : List Reading) (fits : entries.length ≤ size) :
    (padAscending size entries).length = size := by
  rw [padAscending, Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate]
  omega0

/-- Padding retains each original bounded coefficient occurrence. -/
theorem padAscending_get (size : Nat) (entries : List Reading) (index : Fin entries.length)
    (bound : index.val < (padAscending size entries).length) :
    (padAscending size entries).get ⟨index.val, bound⟩ = entries.get index :=
  Purelib.Data.List.Append.getElem_append_left entries _ index.val index.isLt bound

private theorem getD_zeroPrefix (zero : Reading) : ∀ (count position : Nat) (tail : List Reading),
    position < count → Purelib.Data.List.getD (List.replicate count zero ++ tail) position zero = zero
  | 0, _, _, impossible => (Nat.not_lt_zero _ impossible).elim
  | _ + 1, 0, _, _ => rfl
  | count + 1, position + 1, tail, bound =>
    getD_zeroPrefix zero count position tail (Nat.lt_of_succ_lt_succ bound)

/-- A padded shifted table retains its exact zero at every coordinate below the shift. -/
theorem padAscending_shift_get (size higher : Nat) (residual : List Reading) (position : Nat)
    (strict : position < higher)
    (bound : position < (padAscending size (List.replicate higher (Reading.exact 0) ++ residual)).length) :
    (padAscending size (List.replicate higher (Reading.exact 0) ++ residual)).get ⟨position, bound⟩ =
      Reading.exact 0 := by
  let padded := padAscending size (List.replicate higher (Reading.exact 0) ++ residual)
  have readback := getD_of_index (Reading.exact 0) padded ⟨position, bound⟩
  apply readback.symm.trans
  dsimp only [padded, padAscending]
  rw [Purelib.Data.List.Append.append_assoc]
  exact getD_zeroPrefix (Reading.exact 0) higher position _ strict

private theorem zeroPrefixEvaluation (point : Canonical) : ∀ (count : Nat) (coefficients : List Canonical),
    DensePolynomial.evalCoeffs point (List.replicate count 0 ++ coefficients) =
      DensePolynomial.evalCoeffs point coefficients
  | 0, _ => rfl
  | count + 1, coefficients => by
    change (List.replicate count 0 ++ coefficients).foldl (fun value coefficient => value * point + coefficient)
      (0 * point + 0) = _
    rw [zero_mul, zero_add]
    exact zeroPrefixEvaluation point count coefficients

/-- Trailing ascending zero padding preserves the evaluated coherent polynomial. -/
def evaluatePadAscending (point : Reading) (size : Nat) (entries : List Reading) :
    Equivalence.NamedEquivalent
      (evaluate point (padAscending size entries).reverse).channel.name
      (evaluate point entries.reverse).channel.name := by
  let padded := evaluate point (padAscending size entries).reverse
  let original := evaluate point entries.reverse
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq padded.source.toApproximation
    original.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [padded, original]
      rw [evaluate_sample, evaluate_sample, padAscending, Reverse.reverse_append,
        Reverse.reverse_replicate, Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Replicate.map_replicate]
      rw [show (Reading.exact 0).source.sample sample = 0 from GeometricApproximation.exact_sample 0 sample]
      exact zeroPrefixEvaluation (point.source.sample sample) _ _)
  exact padded.agreement.trans (same.toNamed.trans original.agreement.symm)

private theorem spectralPowerSample (point residual : Reading) (sample : Nat) : ∀ count : Nat,
    (spectralPowerProduct point count residual).source.sample sample =
      point.source.sample sample ^ count * residual.source.sample sample
  | 0 => by rw [pow_zero, one_mul]; rfl
  | count + 1 => by
    change (point.source.mul (spectralPowerProduct point count residual).source).sample sample = _
    rw [GeometricApproximation.mul_sample, spectralPowerSample point residual sample count, pow_succ]
    rw [← mul_assoc, mul_comm (point.source.sample sample) (point.source.sample sample ^ count)]

/-- Prepending an ascending zero block evaluates as the retained coordinate power times the residual. -/
def evaluateShift (point : Reading) (count : Nat) (residual : List Reading) : Equivalence.NamedEquivalent
    (evaluate point (List.replicate count (Reading.exact 0) ++ residual).reverse).channel.name
      (spectralPowerProduct point count (evaluate point residual.reverse)).channel.name := by
  let shifted := evaluate point (List.replicate count (Reading.exact 0) ++ residual).reverse
  let product := spectralPowerProduct point count (evaluate point residual.reverse)
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq shifted.source.toApproximation
    product.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [shifted, product]
      rw [evaluate_sample, Reverse.reverse_append, Reverse.reverse_replicate,
        Purelib.Data.List.Map.map_append, Purelib.Data.List.Replicate.map_replicate]
      rw [show (Reading.exact 0).source.sample sample = 0 from GeometricApproximation.exact_sample 0 sample]
      rw [DensePolynomial.evalCoeffs_append_replicate_zero, spectralPowerSample, evaluate_sample]
      exact mul_comm _ _)
  exact shifted.agreement.trans (same.toNamed.trans product.agreement.symm)

private theorem foldAppendOne (point initial : Reading) : ∀ (coefficients : List Reading) (last : Reading),
    ((coefficients ++ [last]).foldl (fun accumulator coefficient => (accumulator.mul point).add coefficient) initial) =
      ((coefficients.foldl (fun accumulator coefficient => (accumulator.mul point).add coefficient) initial).mul
        point).add last
  | [], _ => rfl
  | first :: rest, last => foldAppendOne point ((initial.mul point).add first) rest last

private theorem translatedSample (point : Reading) (sample : Nat) : ∀ coefficients : List AlgebraicReading,
    (evaluate point (coefficients.map (fun coefficient => coefficient.1)).reverse).source.sample sample =
      (evaluateTranslated point coefficients).source.sample sample
  | [] => rfl
  | first :: rest => by
    rw [List.map_cons, Reverse.reverse_cons]
    rw [show evaluate point ((rest.map (fun coefficient => coefficient.1)).reverse ++ [first.1]) =
        ((evaluate point (rest.map (fun coefficient => coefficient.1)).reverse).mul point).add first.1 from
      foldAppendOne point (Reading.exact 0) _ _]
    change (((evaluate point (rest.map (fun coefficient => coefficient.1)).reverse).source.mul point.source).add
      first.1.source).sample sample =
        (first.1.source.add (point.source.mul (evaluateTranslated point rest).source)).sample sample
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.add_sample, GeometricApproximation.mul_sample, translatedSample point sample rest]
    exact (add_comm _ _).trans (congrArg (fun value => first.1.source.sample sample + value) (mul_comm _ _))

/-- Descending synthetic evaluation retains the same ascending translated coefficient readings. -/
def translatedReadback (point : Reading) (coefficients : List AlgebraicReading) : Equivalence.NamedEquivalent
    (evaluate point (coefficients.map (fun coefficient => coefficient.1)).reverse).channel.name
      (evaluateTranslated point coefficients).channel.name := by
  let descending := evaluate point (coefficients.map (fun coefficient => coefficient.1)).reverse
  let ascending := evaluateTranslated point coefficients
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq descending.source.toApproximation
    ascending.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      exact translatedSample point sample coefficients)
  exact descending.agreement.trans (same.toNamed.trans ascending.agreement.symm)

/-- Reflect distinct-node zeros of the original translated fibre into its retained coefficient readings. -/
def translatedCoefficientZeros (nodes : List Canonical)
    (coefficients : List AlgebraicReading)
    (length : nodes.length = (coefficients.map (fun coefficient => coefficient.1)).reverse.length)
    (distinct : nodes.Nodup)
    (zeros : (index : Fin nodes.length) → Equivalence.Zero.ZeroIdentity
      (evaluateTranslated (Reading.exact (nodes.get index)) coefficients).channel)
    (index : Fin (coefficients.map (fun coefficient => coefficient.1)).reverse.length) :
    Equivalence.Zero.ZeroIdentity
      (((coefficients.map (fun coefficient : AlgebraicReading => coefficient.1)).reverse).get index).channel :=
  coefficientZerosFromNodes nodes _ length distinct
    (fun position => (zeros position).transport (translatedReadback _ coefficients).symm) index

end Purelib.LinearAlgebra.SpectralFlow.Clusters.CoherentSynthetic
