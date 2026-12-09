module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Roots
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
public import Purelib.RootIsolation.Track.Refinement
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rational.Box.Point
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact characteristic spectra and their original factor and box indices. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot
open Purelib.Riemann.RootContinuation.CoherentRoot.StateCache (read read_eq)
set_option genInjectivity false in
/-- An original exact or degree-indexed root of one actual returned factor.

The branch equation retains the exact returned factor result. A higher root
uses the original degree index, which the output converts to its track index. -/
inductive FactorRoot (boxed : FTA.Multiplicity.Basic.BoxFactor) : Type where
  /-- The single exact root retained by a linear factor. -/
  | linear (root : Purelib.Polynomial.Dense.Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
      (degree : boxed.entry.part.polynomial.natDegree = 1) (observed : boxed.result = .linear root degree)
  /-- A degree-indexed track retained by a higher factor. -/
  | higher (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
      (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
      (index : Fin boxed.entry.part.polynomial.natDegree)

constructive_injectivity FactorRoot

namespace FactorRoot

/-- Enumerate an actual factor's original roots in its degree-sized order. -/
@[expose] def ofFin (boxed : FTA.Multiplicity.Basic.BoxFactor) (index : Fin boxed.entry.part.polynomial.natDegree) :
    FactorRoot boxed := by
  cases observed : boxed.result with
  | linear root degree => exact .linear root degree observed
  | higher boxes degree => exact .higher boxes degree observed index

/-- Read the original degree index of an actual returned factor root. -/
@[expose] def toFin {boxed : FTA.Multiplicity.Basic.BoxFactor} (root : FactorRoot boxed) :
    Fin boxed.entry.part.polynomial.natDegree := by
  cases root with
  | linear root degree observed => exact ⟨0, by rw [degree]; exact Nat.zero_lt_one⟩
  | higher boxes degree observed index => exact index

/-- Enumerating and reading an original degree position recovers that position. -/
theorem toFin_ofFin (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (index : Fin boxed.entry.part.polynomial.natDegree) : (ofFin boxed index).toFin = index := by
  cases boxed with
  | mk entry result =>
    cases result with
    | linear root degree =>
      apply Fin.ext
      have bound : index.val < 1 := index.isLt.trans_eq degree
      change 0 = index.val
      omega0
    | higher boxes degree => rfl

/-- Every returned root occurs at its original degree position in the enumeration. -/
theorem ofFin_toFin {boxed : FTA.Multiplicity.Basic.BoxFactor} (root : FactorRoot boxed) :
    ofFin boxed root.toFin = root := by
  cases boxed with
  | mk entry result =>
    cases result with
    | linear exactRoot degree =>
      cases root with
      | linear root degree observed =>
        cases observed
        rfl
      | higher boxes degree observed index => cases observed
    | higher boxes degree =>
      cases root with
      | linear root degree observed => cases observed
      | higher other otherDegree observed index =>
        cases observed
        rfl

end FactorRoot

set_option genInjectivity false in
/-- A returned factor index and the original degree index of one of its roots. -/
structure RootIndex (factors : List FTA.Multiplicity.Basic.BoxFactor) where
  /-- The original returned factor-list position. -/
  factor : Fin factors.length
  /-- The degree index in that same returned factor. -/
  root : Fin (factors.get factor).entry.part.polynomial.natDegree

constructive_injectivity RootIndex

namespace RootIndex

/-- Read the actual returned factor root at the retained pair of indices. -/
@[expose] def factorRoot {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) :
    FactorRoot (factors.get index.factor) := FactorRoot.ofFin _ index.root

/-- Reconstructing an index from a returned root reads that same root. -/
theorem factorRoot_ofRoot {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (factor : Fin factors.length) (root : FactorRoot (factors.get factor)) :
    (RootIndex.mk factor root.toFin).factorRoot = root := FactorRoot.ofFin_toFin root

/-- Compare original factor and degree indices without changing their owners. -/
@[expose] def sameIndex {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (left right : RootIndex factors) : Bool :=
  decide (left.factor.val = right.factor.val ∧ left.root.val = right.root.val)

/-- Equal original factor and degree coordinates characterize equality of bounded root indices. -/
theorem eq_of_sameIndex {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {left right : RootIndex factors} : sameIndex left right = true ↔ left = right := by
  constructor
  · intro same
    have coordinates : left.factor.val = right.factor.val ∧ left.root.val = right.root.val := of_decide_eq_true same
    cases left with
    | mk leftFactor leftRoot =>
      cases right with
      | mk rightFactor rightRoot =>
        have factorsEqual : leftFactor = rightFactor := Fin.ext coordinates.1
        cases factorsEqual
        have rootsEqual : leftRoot = rightRoot := Fin.ext coordinates.2
        cases rootsEqual
        rfl
  · rintro rfl
    exact decide_eq_true ⟨rfl, rfl⟩

/-- Enumerate every returned factor and every original degree index in their displayed order. -/
@[expose] def enumerate (factors : List FTA.Multiplicity.Basic.BoxFactor) : List (RootIndex factors) :=
  (List.ofFn fun factor : Fin factors.length => factor).flatMap fun factor =>
    List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree => ⟨factor, root⟩

/-- Every original returned factor/degree index occurs in the nested enumeration. -/
theorem mem_enumerate {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) :
    index ∈ enumerate factors := by
  cases index with
  | mk factor root =>
    apply Purelib.Data.List.Flatten.mem_flatMap.mpr
    exact ⟨factor, OfFn.Basic.mem_ofFn.mpr ⟨factor, rfl⟩,
      OfFn.Basic.mem_ofFn.mpr ⟨root, rfl⟩⟩

private theorem rows_nodup {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (indices : List (Fin factors.length)) (unique : indices.Nodup) :
    (indices.flatMap fun factor =>
      List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
        (⟨factor, root⟩ : RootIndex factors)).Nodup := by
  induction indices with
  | nil => exact List.Pairwise.nil
  | cons head tail previous =>
    obtain ⟨fresh, tailUnique⟩ := List.pairwise_cons.mp unique
    change (List.ofFn (fun root : Fin (factors.get head).entry.part.polynomial.natDegree =>
      (⟨head, root⟩ : RootIndex factors)) ++ tail.flatMap (fun factor =>
        List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
          (⟨factor, root⟩ : RootIndex factors))).Nodup
    refine Purelib.Data.List.Nodup.nodup_append ?_ (previous tailUnique) ?_
    · apply Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective
      intro first second equal
      apply Fin.ext
      exact congrArg (fun index : RootIndex factors => index.root.val) equal
    · intro first firstMember second secondMember equal
      obtain ⟨_, firstEq⟩ := OfFn.Basic.mem_ofFn.mp firstMember
      obtain ⟨factor, factorMember, rootMember⟩ := Purelib.Data.List.Flatten.mem_flatMap.mp secondMember
      obtain ⟨_, secondEq⟩ := OfFn.Basic.mem_ofFn.mp rootMember
      have left : first.factor = head := (congrArg RootIndex.factor firstEq).symm
      have right : second.factor = factor := (congrArg RootIndex.factor secondEq).symm
      exact fresh factor factorMember (left.symm.trans ((congrArg RootIndex.factor equal).trans right))

/-- The nested returned-index enumeration contains no repeated original index. -/
theorem enumerate_nodup (factors : List FTA.Multiplicity.Basic.BoxFactor) :
    (enumerate factors).Nodup := by
  apply rows_nodup
  exact Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)

/-- The original factor multiplicity attached to this actual root occurrence. -/
@[expose] def multiplicity {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) : Nat :=
  (factors.get index.factor).entry.multiplicity

/-- Every retained root occurrence has positive original factor multiplicity. -/
theorem multiplicity_positive {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) :
    0 < index.multiplicity := (factors.get index.factor).entry.multiplicityPositive

private theorem constant_sum (count weight : Nat) :
    (List.ofFn (fun _ : Fin count => weight)).foldr Nat.add 0 = weight * count := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [OfFn.Basic.ofFn_succ]
    change weight + (List.ofFn (fun _ : Fin count => weight)).foldr Nat.add 0 = weight * (count + 1)
    rw [previous, Nat.mul_succ, Nat.add_comm]

private theorem row_weight (factors : List FTA.Multiplicity.Basic.BoxFactor) (factor : Fin factors.length) :
    ((List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
      (⟨factor, root⟩ : RootIndex factors)).map multiplicity).foldr Nat.add 0 =
      (factors.get factor).entry.multiplicity * (factors.get factor).entry.part.polynomial.natDegree := by
  rw [OfFn.Basic.map_ofFn]
  change (List.ofFn (fun _ : Fin (factors.get factor).entry.part.polynomial.natDegree =>
    (factors.get factor).entry.multiplicity)).foldr Nat.add 0 = _
  exact constant_sum _ _

private theorem rows_weight {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (indices : List (Fin factors.length)) :
    (((indices.flatMap fun factor =>
      List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
        (⟨factor, root⟩ : RootIndex factors)).map multiplicity).foldr Nat.add 0) =
      (indices.map fun factor => (factors.get factor).entry.multiplicity *
        (factors.get factor).entry.part.polynomial.natDegree).foldr Nat.add 0 := by
  induction indices with
  | nil => rfl
  | cons head tail previous =>
    change ((List.ofFn (fun root : Fin (factors.get head).entry.part.polynomial.natDegree =>
      (⟨head, root⟩ : RootIndex factors)) ++ tail.flatMap (fun factor =>
        List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
          (⟨factor, root⟩ : RootIndex factors))).map multiplicity).foldr Nat.add 0 = _
    rw [Purelib.Data.List.Map.map_append, Purelib.Data.List.Fold.foldr_add_append, row_weight, previous]
    rfl

private theorem factor_weights (factors : List FTA.Multiplicity.Basic.BoxFactor) :
    (factors.map fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree).foldr Nat.add 0 =
      weightedOwnerCount factors := by
  induction factors with
  | nil => rfl
  | cons head tail previous =>
    change head.entry.multiplicity * head.entry.part.polynomial.natDegree +
      (tail.map fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree).foldr Nat.add 0 =
      head.entry.multiplicity * ownerCount head + weightedOwnerCount tail
    rw [previous, ownerCount_eq_degree]

/-- Summing the original multiplicity at each returned root index equals the retained owner count. -/
theorem enumerate_weighted (factors : List FTA.Multiplicity.Basic.BoxFactor) :
    ((enumerate factors).map multiplicity).foldr Nat.add 0 = weightedOwnerCount factors := by
  unfold enumerate
  rw [rows_weight, OfFn.Basic.map_ofFn]
  have table : List.ofFn (fun factor : Fin factors.length =>
      (factors.get factor).entry.multiplicity * (factors.get factor).entry.part.polynomial.natDegree) =
      factors.map (fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree) :=
    OfFn.Basic.ofFn_map_cast factors rfl (fun boxed =>
      boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree)
  change (List.ofFn (fun factor : Fin factors.length =>
    (factors.get factor).entry.multiplicity * (factors.get factor).entry.part.polynomial.natDegree)).foldr
      Nat.add 0 = _
  rw [table, factor_weights]

end RootIndex

/-- The original factor and root indices of an isolation result. -/
@[expose] def ResultIndex {polynomial : DensePolynomial Canonical} :
    FTA.Multiplicity.Basic.BoxResult polynomial → Type
  | .positive _ factors _ _ => RootIndex factors
  | _ => PEmpty

/-- Enumerate the original indices of the result, with no indices in constant cases. -/
@[expose] def resultIndices {polynomial : DensePolynomial Canonical} :
    (result : FTA.Multiplicity.Basic.BoxResult polynomial) →
      List (ResultIndex result)
  | .positive _ factors _ _ => RootIndex.enumerate factors
  | _ => []

/-- Read the original factor multiplicity at an index of the result. -/
@[expose] def resultMultiplicity {polynomial : DensePolynomial Canonical} :
    (result : FTA.Multiplicity.Basic.BoxResult polynomial) →
      ResultIndex result → Nat
  | .positive _ _ _ _, index => index.multiplicity
  | .zero _, index => nomatch index
  | .constant _ _, index => nomatch index

/-- Transport an original factor/root index along equality of its isolation results. -/
@[expose] def transportResultIndex {firstPolynomial secondPolynomial : DensePolynomial Canonical}
    {first : FTA.Multiplicity.Basic.BoxResult firstPolynomial}
    {second : FTA.Multiplicity.Basic.BoxResult secondPolynomial}
    (polynomialEq : firstPolynomial = secondPolynomial) (same : (polynomialEq ▸ first) = second) :
    ResultIndex first → ResultIndex second := by
  cases polynomialEq
  cases same
  exact id

/-- Reversing result-index transport recovers the original bounded factor/root index. -/
theorem transportResultIndex_inverse {firstPolynomial secondPolynomial : DensePolynomial Canonical}
    {first : FTA.Multiplicity.Basic.BoxResult firstPolynomial}
    {second : FTA.Multiplicity.Basic.BoxResult secondPolynomial}
    (polynomialEq : firstPolynomial = secondPolynomial) (same : (polynomialEq ▸ first) = second)
    (index : ResultIndex first) :
    transportResultIndex polynomialEq.symm (by cases polynomialEq; exact same.symm)
      (transportResultIndex polynomialEq same index) = index := by
  cases polynomialEq
  cases same
  rfl

/-- Result-index transport preserves the original factor multiplicity. -/
theorem transportResultIndex_multiplicity {firstPolynomial secondPolynomial : DensePolynomial Canonical}
    {first : FTA.Multiplicity.Basic.BoxResult firstPolynomial}
    {second : FTA.Multiplicity.Basic.BoxResult secondPolynomial}
    (polynomialEq : firstPolynomial = secondPolynomial) (same : (polynomialEq ▸ first) = second)
    (index : ResultIndex first) :
    resultMultiplicity second (transportResultIndex polynomialEq same index) = resultMultiplicity first index := by
  cases polynomialEq
  cases same
  rfl

/-- Result-index transport preserves the original complete ordered index enumeration. -/
theorem transportResultIndex_indices {firstPolynomial secondPolynomial : DensePolynomial Canonical}
    {first : FTA.Multiplicity.Basic.BoxResult firstPolynomial}
    {second : FTA.Multiplicity.Basic.BoxResult secondPolynomial}
    (polynomialEq : firstPolynomial = secondPolynomial) (same : (polynomialEq ▸ first) = second) :
    (resultIndices first).map (transportResultIndex polynomialEq same) = resultIndices second := by
  cases polynomialEq
  cases same
  exact Purelib.Data.List.Map.map_id _

/-- Read the original positive-branch factor list, or the empty list for other branches. -/
@[expose] def resultFactors {polynomial : DensePolynomial Canonical} :
    FTA.Multiplicity.Basic.BoxResult polynomial → List FTA.Multiplicity.Basic.BoxFactor
  | .positive _ factors _ _ => factors
  | _ => []

/-- Equal retained isolation results have the same original factor list. -/
theorem resultFactors_transport {firstPolynomial secondPolynomial : DensePolynomial Canonical}
    {first : FTA.Multiplicity.Basic.BoxResult firstPolynomial}
    {second : FTA.Multiplicity.Basic.BoxResult secondPolynomial}
    (polynomialEq : firstPolynomial = secondPolynomial) (same : (polynomialEq ▸ first) = second) :
    resultFactors first = resultFactors second := by
  cases polynomialEq
  cases same
  rfl

/-- Transport preserves the original index as a heterogeneous factor/root pair. -/
theorem transportResultIndex_heq {firstPolynomial secondPolynomial : DensePolynomial Canonical}
    {first : FTA.Multiplicity.Basic.BoxResult firstPolynomial}
    {second : FTA.Multiplicity.Basic.BoxResult secondPolynomial}
    (polynomialEq : firstPolynomial = secondPolynomial) (same : (polynomialEq ▸ first) = second)
    (index : ResultIndex first) : HEq (transportResultIndex polynomialEq same index) index := by
  cases polynomialEq
  cases same
  rfl

/-- State cache rows for the original selected squarefree factor. -/
@[expose] def FactorStates {p : DensePolynomial Canonical} : FTA.Positive.Basic.PositiveResult p → Type
  | .linear _ _ => PUnit
  | .higher boxes _ => StateCache.TrackCaches boxes.isolation.tracks

/-- Cache the numerical states of each original higher-factor track once. -/
@[expose] def FactorStates.prepare {p : DensePolynomial Canonical} :
    (result : FTA.Positive.Basic.PositiveResult p) → FactorStates result
  | .linear _ _ => PUnit.unit
  | .higher boxes _ => StateCache.TrackCaches.prepare boxes.isolation.tracks

/-- One state-cache row for each original boxed factor in the returned positive isolation. -/
@[expose] def ResultStates {p : DensePolynomial Canonical} : FTA.Multiplicity.Basic.BoxResult p → Type 1
  | .zero _ => PUnit
  | .constant _ _ => PUnit
  | .positive _ factors _ _ => DependentVector fun index : Fin factors.length =>
      FactorStates (factors.get index).result

/-- Compute state caches on the same ordered factor list as the original isolation. -/
@[expose] def ResultStates.prepare {p : DensePolynomial Canonical} :
    (result : FTA.Multiplicity.Basic.BoxResult p) → ResultStates result
  | .zero _ => PUnit.unit
  | .constant _ _ => PUnit.unit
  | .positive _ factors _ _ => DependentVector.ofFn fun index => FactorStates.prepare (factors.get index).result

set_option genInjectivity false in
/-- The exact box isolation of a characteristic specialization.

The result retains the original matrix piece and parameter. The
equation identifies the result with the actual isolation, including its
constant branch in dimension zero. -/
structure BoxSpectrum {n : Nat} (piece : RawPiece n) (t : Rational) where
  /-- The original isolation result. -/
  result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩)
  /-- The retained result is the actual computed isolation. -/
  result_eq : result = isolate piece.entries ⟨t, 0⟩
  /-- The numerical state cache of each retained isolated root. -/
  states : ResultStates result
  /-- The retained state rows are computed from the same original factor lists. -/
  states_eq : states = ResultStates.prepare result

namespace BoxSpectrum

/-- Compute the original characteristic isolation at the displayed rational parameter. -/
@[expose] def prepare {n : Nat} (piece : RawPiece n) (t : Rational) : BoxSpectrum piece t :=
  let result := isolate piece.entries ⟨t, 0⟩
  ⟨result, rfl, ResultStates.prepare result, rfl⟩

/-- The ordered original indices retained by this spectral reading. -/
@[expose] def indices {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) : List (ResultIndex spectrum.result) :=
  resultIndices spectrum.result

/-- The ordered list includes every original root index in the isolation result. -/
theorem mem_indices {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (index : ResultIndex spectrum.result) :
    index ∈ spectrum.indices := by
  cases spectrum with
  | mk result result_eq states states_eq =>
    cases result with
    | zero _ => exact nomatch index
    | constant _ _ => exact nomatch index
    | positive _ _ _ _ => exact RootIndex.mem_enumerate index

/-- The weighted number of enumerated original roots is the matrix dimension. -/
theorem weighted {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) :
    (spectrum.indices.map (resultMultiplicity spectrum.result)).foldr Nat.add 0 = n := by
  cases spectrum with
  | mk result result_eq states states_eq =>
    have shape := isolate_shape piece.entries ⟨t, 0⟩
    have count := isolate_weightedOwnerCount piece.entries ⟨t, 0⟩
    rw [← result_eq] at shape count
    cases result with
    | zero certificate => exact shape.elim
    | constant _ _ =>
        change (0 : Nat) = n
        exact shape.symm
    | positive preprocessing factors nonempty pairwise =>
        change ((RootIndex.enumerate factors).map RootIndex.multiplicity).foldr Nat.add 0 = n
        exact (RootIndex.enumerate_weighted factors).trans count

/-- Read the original factor's state cache from the retained row. -/
@[expose] def factorStates {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise) (factor : Fin factors.length) :
    FactorStates (factors.get factor).result :=
  let rows : ResultStates (.positive preprocessing factors nonempty pairwise) := observed ▸ spectrum.states
  rows.get factor

end BoxSpectrum

/-- Read the original track's state from its retained numerical cache. -/
@[expose] def FactorStates.stateAt {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (cache : FactorStates boxed.result)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) (stage : Nat) :=
  let rows : FactorStates (.higher boxes degree) := branch ▸ cache
  read (boxes.isolation.trackAt index) stage (rows.get (boxes.isolation.trackIndex index))

/-- The cached numerical state is the same original deterministic state. -/
theorem FactorStates.stateAt_eq {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (cache : FactorStates boxed.result)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) (stage : Nat) :
    cache.stateAt boxes degree branch index stage = state (boxes.isolation.trackAt index) stage :=
  read_eq _ _ _

/-- Read the exact point or shrinking box at the original factor-root index. -/
@[expose] def FactorStates.ownerBox {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (cache : FactorStates boxed.result) : FactorRoot boxed → Nat → Box
  | .linear root _ _, _ => Purelib.Geometry.Rational.Box.Point.pointBox root.point
  | .higher boxes degree branch index, stage => (cache.stateAt boxes degree branch index stage).box

/-- Reuse the pure refinement cache of the original isolated root at its actual factor and root index. -/
@[expose] def BoxSpectrum.ownerBoxes {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (index : ResultIndex spectrum.result) : Nat → Box := by
  rcases spectrum with ⟨result, _, caches, _⟩
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive _ _ _ _ => exact (caches.get index.factor).ownerBox index.factorRoot

/-- A result-indexed box is read from its same original factor cache. -/
theorem BoxSpectrum.ownerBoxes_factor {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (index : RootIndex factors) (stage : Nat) :
    spectrum.ownerBoxes (observed.symm ▸ index) stage =
      (spectrum.factorStates preprocessing factors nonempty pairwise observed index.factor).ownerBox
        index.factorRoot stage := by
  cases spectrum with
  | mk result resultEq caches cachesEq =>
    change result = .positive preprocessing factors nonempty pairwise at observed
    cases observed
    rfl

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

end
