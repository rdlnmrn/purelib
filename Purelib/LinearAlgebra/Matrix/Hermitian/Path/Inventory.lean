module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.RootLocation
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coherent
public import Purelib.LinearAlgebra.Matrix.Determinant.Coherent
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
public import Purelib.RootIsolation.FTA.Multiplicity.Build
public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
public import Purelib.RootIsolation.Multiplicity.Site.Realization
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
import Purelib.Data.List.Search
import Purelib.Data.List.OfFn.Basic
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Decomposition
import Purelib.Polynomial.Approximation.Gaussian.Localization.Selection
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Cofactor
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Approximation.Gaussian.Residual
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Approximation.Gaussian.Geometric.Zero
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Original polynomial root owners read against a checked matrix path. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)
open Purelib.RootIsolation.FTA.Positive
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Multiplicity
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Approximation.Gaussian.Localization (Preparation)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero normSq_mul normSq_nonneg)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg quarterRadius_eq_mul_pow)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.RootContinuation.CoherentRoot.Multiplicity (Realization count)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Geometry
open Purelib.RootIsolation.Multiplicity
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side.PositiveSideInput (FactorObservation)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.RootIsolation.Multiplicity.Observation.CCL (Admission)
open Purelib.RootIsolation.Multiplicity.Observation.CCL.Basic (ObservationCCL)
open Purelib.RootIsolation.Multiplicity.Observation.Index (ObservationIndex)

set_option genInjectivity false in
/-- A structural cache indexed by the original returned factor list. -/
inductive FactorRootCaches : List FTA.Multiplicity.Basic.BoxFactor → Type 1 where
  /-- The empty original list has no root caches. -/
  | nil : FactorRootCaches []
  /-- Retain the original head cache and the cache of the original tail. -/
  | cons {head tail} (first : FactorRoots head) (rest : FactorRootCaches tail) :
      FactorRootCaches (head :: tail)

constructive_injectivity FactorRootCaches

namespace FactorRootCaches

/-- Build each factor's coherent root family once in the original factor order. -/
@[expose] def build : (factors : List FTA.Multiplicity.Basic.BoxFactor) → FactorRootCaches factors
  | [] => .nil
  | head :: tail => .cons (factorRoots head) (build tail)

/-- Read the retained cache at its original factor index. -/
@[expose] def get : {factors : List FTA.Multiplicity.Basic.BoxFactor} → FactorRootCaches factors →
    (index : Fin factors.length) → FactorRoots (factors.get index)
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons first _, ⟨0, _⟩ => first
  | _ :: _, .cons _ rest, ⟨index + 1, bound⟩ => get rest ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end FactorRootCaches

/-- Read one higher root from the original retained factor cache and degree index. -/
@[expose] def FactorRootCaches.higherRoot {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    CertifiedName (boxes.isolation.trackAt index) := by
  unfold FactorRoots at roots
  rw [observed] at roots
  exact roots.get (boxes.isolation.trackIndex index)

/-- The original factor's squarefree input, without a new polynomial owner. -/
@[expose] def FactorRootCaches.input (boxed : FTA.Multiplicity.Basic.BoxFactor) :
    Input.PositiveInput boxed.entry.part.polynomial :=
  ⟨boxed.entry.factor.squarefree, boxed.entry.factor.degreePositive⟩

set_option genInjectivity false in
/-- Exact root position relative to the original checked path. -/
inductive ExactRootPosition {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} (root : ExactRoot polynomial) (chain : Chain (piece :: tail)) where
  /-- The root is off the real parameter axis. -/
  | nonreal (different : root.point.im ≠ 0)
  /-- The real root lies strictly before the original path. -/
  | before (real : root.point.im = 0) (separated : root.point.re < piece.start)
  /-- The real root lies strictly after the original path. -/
  | after (real : root.point.im = 0) (separated : chain.lastPiece.stop < root.point.re)
  /-- The real root belongs to an original piece, with the complete actual join scan. -/
  | inside (real : root.point.im = 0) (location : Location (piece :: tail) root.point.re)
      (joins : ExactRootJoinAttempt root chain) (joins_eq : joins = chain.locateExactRootJoin root)

constructive_injectivity ExactRootPosition

/-- Locate an exact original root, including off-axis and outside-domain roots. -/
@[expose] def Chain.locateExactRoot {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} (chain : Chain (piece :: tail)) (root : ExactRoot polynomial) :
    ExactRootPosition root chain := by
  if real : root.point.im = 0 then
    if lower : piece.start ≤ root.point.re then
      if upper : root.point.re ≤ chain.lastPiece.stop then
        exact .inside real (chain.locate root.point.re lower upper) (chain.locateExactRootJoin root) rfl
      else exact .after real (Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct upper)
    else exact .before real (Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct lower)
  else exact .nonreal real

/-- Optional same-owner real data for a tracked factor root; exact roots need no such data. -/
@[expose] def FactorRootCaches.Source {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed) : Type :=
  match root with
  | .linear _ _ _ => PUnit
  | .higher boxes degree observed index =>
    Option (RootLocation.RealSource (higherRoot roots boxes degree observed index))

/-- Request no real source without asserting that any root is nonreal. -/
@[expose] def FactorRootCaches.noSource {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed) : Source roots root := by
  cases root with
  | linear _ _ _ => exact PUnit.unit
  | higher _ _ _ _ => exact none

/-- The original quadratic inspection for a tracked factor root, or unit for an exact root. -/
@[expose] def FactorRootCaches.QuadraticInspection {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed) (parameter : Rational) (floor : Nat) : Type :=
  match root with
  | .linear _ _ _ => PUnit
  | .higher boxes degree observed index =>
    CertifiedName.QuadraticAttempt (higherRoot roots boxes degree observed index) parameter floor

/-- Inspect the same returned track at the requested original cache stage. -/
@[expose] def FactorRootCaches.inspectQuadratic {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed) (parameter : Rational) (floor : Nat) :
    QuadraticInspection roots root parameter floor := by
  cases root with
  | linear _ _ _ => exact PUnit.unit
  | higher boxes degree observed index =>
    exact (higherRoot roots boxes degree observed index).inspectQuadratic parameter floor

/-- Derive a same-track source from the retained inspection, preserving all failed outcomes in that inspection. -/
@[expose] def FactorRootCaches.sourceOfQuadratic {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed) {parameter : Rational} {floor : Nat}
    (inspection : QuadraticInspection roots root parameter floor) : Source roots root := by
  cases root with
  | linear _ _ _ => exact PUnit.unit
  | higher boxes degree observed index =>
    let tracked := higherRoot roots boxes degree observed index
    cases inspection.outcome with
    | ready region => exact some (RootLocation.RealSource.ofQuadraticRegion tracked region)
    | polynomialMismatch _ => exact none
    | negativeReal _ => exact none
    | unresolvedGap _ => exact none

/-- A position result using the optional real source of the same original owner. -/
@[expose] def FactorRootCaches.PositionWith {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : Source roots root) (chain : Chain (piece :: tail))
    (start budget : Nat) : Type 1 :=
  match root with
  | .linear exactRoot _ _ => ULift (ExactRootPosition exactRoot chain)
  | .higher boxes degree observed index =>
    let tracked := higherRoot roots boxes degree observed index
    (cache : RootLocation.ClassificationCache tracked (input boxed) chain source start budget) ×
      RootLocation.Classification cache

/-- Run the original exact or tracked classification with the supplied same-owner real source. -/
@[expose] def FactorRootCaches.positionWith {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : Source roots root) (chain : Chain (piece :: tail))
    (start budget : Nat) : PositionWith roots root source chain start budget := by
  cases root with
  | linear exactRoot degree observed => exact ⟨chain.locateExactRoot exactRoot⟩
  | higher boxes degree observed index =>
    exact RootLocation.classify (higherRoot roots boxes degree observed index) (input boxed) chain source start budget

/-- A position result without an assumed real source. -/
@[expose] def FactorRootCaches.Position {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (chain : Chain (piece :: tail)) (start budget : Nat) : Type 1 :=
  PositionWith roots root (noSource roots root) chain start budget

/-- Classify the original exact or tracked root without presuming a real source. -/
@[expose] def FactorRootCaches.position {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (chain : Chain (piece :: tail)) (start budget : Nat) :
    Position roots root chain start budget :=
  positionWith roots root (noSource roots root) chain start budget

/-- Read the classified original owner at its factor and degree indices. -/
@[expose] def FactorRootCaches.positionAt {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (index : RootIndex factors) (chain : Chain (piece :: tail)) (start budget : Nat) :
    Position (roots.get index.factor) index.factorRoot chain start budget :=
  position (roots.get index.factor) index.factorRoot chain start budget

set_option genInjectivity false in
/-- Cached position attempts following a displayed list of original factor/root indices.

Each cell retains its actual optional source and result. The tail is indexed
by the original index-list tail, so lookup does not repeat classification. -/
inductive RootPositions {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain (piece :: tail)) (start budget : Nat) : List (RootIndex factors) → Type 1 where
  /-- The empty index list has no position attempts. -/
  | nil : RootPositions roots chain start budget []
  /-- Retain this original index's source, position and the actual tail cache. -/
  | cons {head rest} (source : FactorRootCaches.Source (roots.get head.factor) head.factorRoot)
      (position : FactorRootCaches.PositionWith (roots.get head.factor) head.factorRoot source chain start budget)
      (remaining : RootPositions roots chain start budget rest) : RootPositions roots chain start budget (head :: rest)

constructive_injectivity RootPositions

namespace RootPositions

/-- Compare original factor and degree indices without changing their owners. -/
@[expose] def sameIndex {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (left right : RootIndex factors) : Bool :=
  decide (left.factor.val = right.factor.val ∧ left.root.val = right.root.val)

/-- Equal original factor and degree coordinates identify the same bounded root index. -/
theorem eq_of_sameIndex {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {left right : RootIndex factors} (same : sameIndex left right = true) : left = right := by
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

/-- Search the displayed index list for the exact original factor/root index. -/
@[expose] def findIndex? {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (indices : List (RootIndex factors)) (wanted : RootIndex factors) : Option (Fin indices.length) :=
  (List.ofFn fun index : Fin indices.length => index).find? fun index => sameIndex (indices.get index) wanted

/-- A successful search reads back the same original factor/root index. -/
theorem findIndex?_correct {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {indices : List (RootIndex factors)} {wanted : RootIndex factors} {index : Fin indices.length}
    (found : findIndex? indices wanted = some index) : indices.get index = wanted := by
  apply eq_of_sameIndex
  exact Purelib.Data.List.Search.find?_eq_some_accepts_certificate
    (predicate := fun position : Fin indices.length => sameIndex (indices.get position) wanted)
    (target := index) found

/-- Every member has a computed bounded position in the same displayed list. -/
theorem findIndex?_isSome_of_mem {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {indices : List (RootIndex factors)} {wanted : RootIndex factors} (member : wanted ∈ indices) :
    (findIndex? indices wanted).isSome = true := by
  have table : List.ofFn (fun index : Fin indices.length => indices.get index) = indices :=
    Purelib.Data.List.OfFn.Basic.ofFn_getElem indices
  rw [← table] at member
  obtain ⟨index, equal⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member
  apply Purelib.Data.List.Search.find?_isSome.mpr
  refine ⟨index, Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, ?_⟩
  rw [← equal]
  exact decide_eq_true ⟨rfl, rfl⟩

/-- The exhaustive original enumeration yields a computed position for every original root index. -/
theorem findIndex?_enumerate {factors : List FTA.Multiplicity.Basic.BoxFactor} (wanted : RootIndex factors) :
    (findIndex? (RootIndex.enumerate factors) wanted).isSome = true :=
  findIndex?_isSome_of_mem (RootIndex.mem_enumerate wanted)

/-- Compute one position per supplied original index, retaining each source and result once. -/
@[expose] def build {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain (piece :: tail)) (start budget : Nat)
    (sources : (index : RootIndex factors) → FactorRootCaches.Source (roots.get index.factor) index.factorRoot) :
    (indices : List (RootIndex factors)) → RootPositions roots chain start budget indices
  | [] => .nil
  | head :: rest =>
    let source := sources head
    .cons source (FactorRootCaches.positionWith (roots.get head.factor) head.factorRoot source chain start budget)
      (build roots chain start budget sources rest)

/-- Read a cached source and position at its original bounded index-list position. -/
@[expose] def get {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat} :
    {indices : List (RootIndex factors)} → RootPositions roots chain start budget indices →
    (index : Fin indices.length) →
      (source : FactorRootCaches.Source (roots.get (indices.get index).factor) (indices.get index).factorRoot) ×
        FactorRootCaches.PositionWith (roots.get (indices.get index).factor) (indices.get index).factorRoot
          source chain start budget
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons source position _, ⟨0, _⟩ => ⟨source, position⟩
  | _ :: _, .cons _ _ remaining, ⟨index + 1, bound⟩ =>
    get remaining ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Looking up the head reads the retained result, not a new classification. -/
theorem get_head {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat} {head : RootIndex factors} {rest}
    (source : FactorRootCaches.Source (roots.get head.factor) head.factorRoot)
    (position : FactorRootCaches.PositionWith (roots.get head.factor) head.factorRoot source chain start budget)
    (remaining : RootPositions roots chain start budget rest) :
    (RootPositions.cons source position remaining).get 0 = ⟨source, position⟩ := rfl

/-- Looking up a successor consumes the retained tail cache at the predecessor index. -/
theorem get_tail {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat} {head : RootIndex factors} {rest}
    (source : FactorRootCaches.Source (roots.get head.factor) head.factorRoot)
    (position : FactorRootCaches.PositionWith (roots.get head.factor) head.factorRoot source chain start budget)
    (remaining : RootPositions roots chain start budget rest) (index : Fin rest.length) :
    (RootPositions.cons source position remaining).get index.succ = remaining.get index := rfl

/-- A built cache returns the exact source and execution at every retained list position. -/
theorem get_build {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain (piece :: tail)) (start budget : Nat)
    (sources : (index : RootIndex factors) → FactorRootCaches.Source (roots.get index.factor) index.factorRoot) :
    (indices : List (RootIndex factors)) → (index : Fin indices.length) →
      (build roots chain start budget sources indices).get index =
        ⟨sources (indices.get index),
          FactorRootCaches.positionWith (roots.get (indices.get index).factor) (indices.get index).factorRoot
            (sources (indices.get index)) chain start budget⟩
  | [], index => Fin.elim0 index
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: rest, ⟨index + 1, bound⟩ =>
    get_build roots chain start budget sources rest ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Find a retained position by its original root index without repeating its classification. -/
@[expose] def lookup {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat} {indices : List (RootIndex factors)}
    (positions : RootPositions roots chain start budget indices) (wanted : RootIndex factors) :
    Option ((index : {index : Fin indices.length // indices.get index = wanted}) ×
      (source : FactorRootCaches.Source (roots.get (indices.get index.val).factor)
        (indices.get index.val).factorRoot) ×
      FactorRootCaches.PositionWith (roots.get (indices.get index.val).factor)
        (indices.get index.val).factorRoot source chain start budget) :=
  match found : findIndex? indices wanted with
  | none => none
  | some index =>
    let retained := positions.get index
    some ⟨⟨index, findIndex?_correct found⟩, retained.1, retained.2⟩

/-- Every original root index has a cached lookup in the complete original enumeration. -/
theorem lookup_enumerate_isSome {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat}
    (positions : RootPositions roots chain start budget (RootIndex.enumerate factors))
    (wanted : RootIndex factors) : (positions.lookup wanted).isSome = true := by
  have existsIndex := findIndex?_enumerate wanted
  unfold lookup
  split
  next found => rw [found] at existsIndex; cases existsIndex
  next _ _ => rfl

/-- Read the retained classification for any original index in the complete enumeration.

The bounded list position proves that it reads the requested original index;
the source and classification are taken from the existing cache. -/
@[expose] def lookupComplete {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat}
    (positions : RootPositions roots chain start budget (RootIndex.enumerate factors))
    (wanted : RootIndex factors) :
    (index : {index : Fin (RootIndex.enumerate factors).length //
      (RootIndex.enumerate factors).get index = wanted}) ×
      (source : FactorRootCaches.Source (roots.get ((RootIndex.enumerate factors).get index.val).factor)
        ((RootIndex.enumerate factors).get index.val).factorRoot) ×
      FactorRootCaches.PositionWith (roots.get ((RootIndex.enumerate factors).get index.val).factor)
        ((RootIndex.enumerate factors).get index.val).factorRoot source chain start budget := by
  match found : positions.lookup wanted with
  | some result => exact result
  | none =>
    have complete := positions.lookup_enumerate_isSome wanted
    rw [found] at complete
    contradiction

/-- Complete lookup returns the same value as the original optional cache lookup. -/
theorem lookupComplete_readback {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {start budget : Nat}
    (positions : RootPositions roots chain start budget (RootIndex.enumerate factors))
    (wanted : RootIndex factors) : positions.lookup wanted = some (positions.lookupComplete wanted) := by
  unfold lookupComplete
  split
  · assumption
  · rename_i found
    have complete := positions.lookup_enumerate_isSome wanted
    rw [found] at complete
    contradiction

end RootPositions

set_option genInjectivity false in
/-- One original root index with its retained quadratic inspection and actual classification.

The source is derived from the stored inspection, and the classification
consumes that exact source. The original factor/root index remains the owner. -/
structure QuadraticPosition {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (index : RootIndex factors) (chain : Chain (piece :: tail)) (parameter : Rational)
    (floor start budget : Nat) where
  /-- The actual typed inspection, including its original box and failures. -/
  inspection : FactorRootCaches.QuadraticInspection (roots.get index.factor) index.factorRoot parameter floor
  /-- The inspection is the original execution on the same retained index. -/
  inspection_eq : inspection = FactorRootCaches.inspectQuadratic (roots.get index.factor) index.factorRoot
    parameter floor
  /-- The source computed from that same inspection. -/
  source : FactorRootCaches.Source (roots.get index.factor) index.factorRoot
  /-- The source is derived from the retained inspection. -/
  source_eq : source = FactorRootCaches.sourceOfQuadratic (roots.get index.factor) index.factorRoot inspection
  /-- The cached position computed using that same source. -/
  position : FactorRootCaches.PositionWith (roots.get index.factor) index.factorRoot source chain start budget
  /-- The cached position is the original classification execution. -/
  position_eq : position = FactorRootCaches.positionWith (roots.get index.factor) index.factorRoot source
    chain start budget

constructive_injectivity QuadraticPosition

/-- Inspect and classify one original index, retaining and reusing the inspection and source. -/
@[expose] def QuadraticPosition.prepare {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (index : RootIndex factors) (chain : Chain (piece :: tail)) (parameter : Rational)
    (floor start budget : Nat) : QuadraticPosition roots index chain parameter floor start budget :=
  let factorRoots := roots.get index.factor
  let inspection := FactorRootCaches.inspectQuadratic factorRoots index.factorRoot parameter floor
  let source := FactorRootCaches.sourceOfQuadratic factorRoots index.factorRoot inspection
  ⟨inspection, rfl, source, rfl, FactorRootCaches.positionWith factorRoots index.factorRoot source chain start budget,
    rfl⟩

/-- Read the retained source and classification through the original indexed position cache. -/
@[expose] def QuadraticPosition.positions {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {index : RootIndex factors} {chain : Chain (piece :: tail)} {parameter : Rational} {floor start budget : Nat}
    (prepared : QuadraticPosition roots index chain parameter floor start budget) :
    RootPositions roots chain start budget [index] :=
  .cons prepared.source prepared.position .nil

/-- Reading the original index returns the same retained source and classification. -/
theorem QuadraticPosition.positions_get {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {index : RootIndex factors} {chain : Chain (piece :: tail)} {parameter : Rational} {floor start budget : Nat}
    (prepared : QuadraticPosition roots index chain parameter floor start budget) :
    prepared.positions.get ⟨0, Nat.zero_lt_succ 0⟩ = ⟨prepared.source, prepared.position⟩ := rfl

/-- Classify every original factor/root index in the existing exhaustive order. -/
@[expose] def FactorRootCaches.classifyAll {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain (piece :: tail)) (start budget : Nat)
    (sources : (index : RootIndex factors) → FactorRootCaches.Source (roots.get index.factor) index.factorRoot) :
    RootPositions roots chain start budget (RootIndex.enumerate factors) :=
  RootPositions.build roots chain start budget sources (RootIndex.enumerate factors)

/-- Read the original source and bounded classification at an enumerated root position.

The result uses the original factor and root indices and the same request
parameters supplied to the complete cache. -/
theorem FactorRootCaches.classifyAll_get {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain (piece :: tail)) (start budget : Nat)
    (sources : (index : RootIndex factors) → FactorRootCaches.Source (roots.get index.factor) index.factorRoot)
    (index : Fin (RootIndex.enumerate factors).length) :
    (roots.classifyAll chain start budget sources).get index =
      ⟨sources ((RootIndex.enumerate factors).get index),
        FactorRootCaches.positionWith (roots.get ((RootIndex.enumerate factors).get index).factor)
          ((RootIndex.enumerate factors).get index).factorRoot
          (sources ((RootIndex.enumerate factors).get index)) chain start budget⟩ :=
  RootPositions.get_build roots chain start budget sources (RootIndex.enumerate factors) index

/-- Classify every original index without assuming any tracked root is real. -/
@[expose] def FactorRootCaches.classifyAllWithoutSources {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain (piece :: tail)) (start budget : Nat) :
    RootPositions roots chain start budget (RootIndex.enumerate factors) :=
  roots.classifyAll chain start budget (fun index =>
    FactorRootCaches.noSource (roots.get index.factor) index.factorRoot)

/-- Caches indexed by the exact result of the original polynomial isolator. -/
@[expose] def IsolationRootCaches {polynomial : GaussianPolynomial} :
    FTA.Multiplicity.Basic.BoxResult polynomial → Type 1
  | .positive _ factors _ _ => FactorRootCaches factors
  | _ => PUnit

set_option genInjectivity false in
/-- Retain the original isolation result and its factor caches. -/
structure RootIsolationInventory (polynomial : GaussianPolynomial) where
  /-- The actual result of the original multiplicity-box isolator. -/
  result : FTA.Multiplicity.Basic.BoxResult polynomial
  /-- The result comes from the original isolator on this polynomial. -/
  result_eq : result = FTA.Multiplicity.Build.isolateByBoxes polynomial
  /-- Caches follow the exact returned factor list and its original tracks. -/
  roots : IsolationRootCaches result

constructive_injectivity RootIsolationInventory

/-- Execute the original isolator once and build caches for its returned factor list. -/
@[expose] def RootIsolationInventory.prepare (polynomial : GaussianPolynomial) :
    RootIsolationInventory polynomial := by
  let result := FTA.Multiplicity.Build.isolateByBoxes polynomial
  refine ⟨result, rfl, ?_⟩
  cases result with
  | zero _ => exact PUnit.unit
  | constant _ _ => exact PUnit.unit
  | positive _ factors _ _ => exact FactorRootCaches.build factors

/-- Read the retained factor caches from the original positive result branch. -/
@[expose] def RootIsolationInventory.positiveRoots {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial)
    (preprocessing : Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
      polynomial) (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor))
    (observed : inventory.result = .positive preprocessing factors nonempty pairwise) :
    FactorRootCaches factors := by
  have roots := inventory.roots
  rw [observed] at roots
  exact roots

/-- The actual Laplace determinant polynomial of an original matrix piece. -/
@[expose] def RawPiece.determinant {n : Nat} (piece : RawPiece n) : GaussianPolynomial :=
  PolynomialMatrix.Determinant.determinant n piece.entries

/-- The determinant polynomial evaluates to the determinant of the same original matrix reading. -/
theorem RawPiece.eval_determinant {n : Nat} (piece : RawPiece n) (t : Rational) :
    piece.determinant.eval ⟨t, 0⟩ = Laplace.scalarDeterminant n (piece.eval t) := by
  unfold RawPiece.determinant
  rw [PolynomialMatrix.Determinant.eval_determinant]
  apply Laplace.scalarDeterminant_congr
  intro row column
  rw [Matrix.matrixOfFn_apply, RawPiece.eval, PolynomialMatrix.Evaluation.evalMatrix_apply]

set_option genInjectivity false in
/-- The original matrix piece, its determinant polynomial and the original isolation result. -/
structure PieceDeterminantInventory {n : Nat} (piece : RawPiece n) where
  /-- The computed determinant of the retained piece. -/
  polynomial : GaussianPolynomial
  /-- The polynomial is the original piece's actual Laplace determinant. -/
  polynomial_eq : polynomial = piece.determinant
  /-- The original isolator and its factor caches, for that exact polynomial. -/
  isolation : RootIsolationInventory polynomial

constructive_injectivity PieceDeterminantInventory

/-- Compute the actual determinant once and retain its original isolation and root caches. -/
@[expose] def PieceDeterminantInventory.prepare {n : Nat} (piece : RawPiece n) :
    PieceDeterminantInventory piece :=
  let polynomial := piece.determinant
  ⟨polynomial, rfl, RootIsolationInventory.prepare polynomial⟩

/-- Every evaluation of the retained polynomial is the determinant of the original evaluated matrix. -/
theorem PieceDeterminantInventory.eval {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) (t : Rational) :
    inventory.polynomial.eval ⟨t, 0⟩ = Laplace.scalarDeterminant n (piece.eval t) := by
  rw [inventory.polynomial_eq]
  exact piece.eval_determinant t

/-- Evaluate the original matrix entries on a single retained parameter source and compute their determinant. -/
def RawPiece.coherentDeterminant {n : Nat} (piece : RawPiece n) (parameter : Name.Coherent.CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Coherent.Reading :=
  Coherent.determinant n fun row column =>
    ⟨piece.coherentEntry parameter row column,
      Evaluation.evaluate (piece.entries row column) source,
      CoherentEvaluation.evaluate_agrees
        (piece.entries row column) parameter source agreement⟩

/-- The coherent matrix determinant and the retained polynomial have identical same-source samples. -/
theorem PieceDeterminantInventory.coherentDeterminant_sample {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) (parameter : Name.Coherent.CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) (index : Nat) :
    (piece.coherentDeterminant parameter source agreement).source.sample index =
      inventory.polynomial.eval (source.sample index) := by
  rw [RawPiece.coherentDeterminant, Coherent.determinant_sample, inventory.polynomial_eq,
    RawPiece.determinant, PolynomialMatrix.Determinant.eval_determinant]
  apply Laplace.scalarDeterminant_congr
  intro row column
  rw [Matrix.matrixOfFn_apply, Matrix.matrixOfFn_apply]
  rfl

/-- Compare the retained polynomial evaluation to the determinant of the original coherent matrix entries. -/
def PieceDeterminantInventory.coherentDeterminant_agrees {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) (parameter : Name.Coherent.CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval
        inventory.polynomial parameter).name
      (piece.coherentDeterminant parameter source agreement).channel.name :=
  (CoherentEvaluation.evaluate_agrees
    inventory.polynomial parameter source agreement).trans
    (((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Evaluation.evaluate inventory.polynomial source).toApproximation
      (piece.coherentDeterminant parameter source agreement).source.toApproximation
      (fun index => (inventory.coherentDeterminant_sample parameter source agreement index).symm)).toNamed).trans
        (piece.coherentDeterminant parameter source agreement).agreement.symm)

/-- An identically zero retained determinant vanishes at every original parameter reading. -/
theorem PieceDeterminantInventory.zero_eval {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) (zero : inventory.polynomial.isZero = true) (t : Rational) :
    Laplace.scalarDeterminant n (piece.eval t) = 0 := by
  rw [← inventory.eval t]
  exact Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_eq_zero_of_isZero zero _

/-- A nonzero constant determinant is nonzero at every original parameter reading.

The certificates are exactly the nonzero and degree-zero evidence retained by
the determinant isolation's constant branch. -/
theorem PieceDeterminantInventory.constant_eval_ne_zero {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) (nonzero : inventory.polynomial.isZero = false)
    (degree : inventory.polynomial.natDegree = 0) (t : Rational) :
    Laplace.scalarDeterminant n (piece.eval t) ≠ 0 := by
  rw [← inventory.eval t, ← Basic.DensePolynomial.eval_normalize inventory.polynomial ⟨t, 0⟩,
    Basic.DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degree,
    Basic.DensePolynomial.eval_constant]
  exact Basic.DensePolynomial.leadingCoeff_ne_zero nonzero

/-- A positive isolation retains the original computed factor list and preprocessing result. -/
theorem RootIsolationInventory.original_factors {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial) :
    match inventory.result with
    | .positive preprocessing factors _ _ =>
      factors = preprocessing.decomposition.positiveMultiplicityEntries.map FTA.Multiplicity.Build.isolateBoxFactor ∧
        Compute.preprocess polynomial = .positive preprocessing
    | _ => True := by
  rw [inventory.result_eq]
  unfold FTA.Multiplicity.Build.isolateByBoxes
  cases Compute.preprocess polynomial with
  | zero _ => exact True.intro
  | constant _ _ => exact True.intro
  | positive _ => exact ⟨rfl, rfl⟩

/-- Boxing the original positive entries retains their exact ordered entries. -/
private theorem entries_isolateBoxFactors (entries : List Basis.Positive.PositiveEntry) :
    ((entries.map FTA.Multiplicity.Build.isolateBoxFactor).map fun factor => factor.entry) = entries := by
  induction entries with
  | nil => rfl
  | cons head tail previous =>
    change head :: ((tail.map FTA.Multiplicity.Build.isolateBoxFactor).map fun factor => factor.entry) = head :: tail
    rw [previous]

/-- The returned boxes retain the exact ordered positive multiplicity entries. -/
theorem RootIsolationInventory.positive_entries {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial)
    {preprocessing : Compute.PositivePreprocessing polynomial} {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {nonempty : factors ≠ []} {pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.result = .positive preprocessing factors nonempty pairwise) :
    (factors.map fun factor => factor.entry) = preprocessing.decomposition.positiveMultiplicityEntries := by
  have original := inventory.original_factors
  rw [observed] at original
  rw [original.1]
  exact entries_isolateBoxFactors _

/-- Every returned box is the original isolator applied to its own retained entry. -/
theorem RootIsolationInventory.positive_factor_origin {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial)
    {preprocessing : Compute.PositivePreprocessing polynomial} {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {nonempty : factors ≠ []} {pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.result = .positive preprocessing factors nonempty pairwise) (index : Fin factors.length) :
    factors.get index = FTA.Multiplicity.Build.isolateBoxFactor (factors.get index).entry := by
  have original := inventory.original_factors
  rw [observed] at original
  let entries := preprocessing.decomposition.positiveMultiplicityEntries
  have lengths : factors.length = entries.length := by
    rw [original.1, Purelib.Data.List.Map.length_map]
  let selected : Fin entries.length := Fin.cast lengths index
  have mappedBound : index.val < (entries.map FTA.Multiplicity.Build.isolateBoxFactor).length := by
    rw [← original.1]
    exact index.isLt
  have mapped := Purelib.Data.List.Map.getElem_map FTA.Multiplicity.Build.isolateBoxFactor
    entries index.val selected.isLt mappedBound
  have actual := getElem_congr original.1 (Eq.refl index.val) index.isLt
  have same : factors.get index = FTA.Multiplicity.Build.isolateBoxFactor (entries.get selected) := actual.trans mapped
  rw [same]
  rfl

/-- Transport a selected source occurrence to the same returned boxed-factor index. -/
def RootIsolationInventory.sourceFactorIndex {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial)
    {preprocessing : Compute.PositivePreprocessing polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.result = .positive preprocessing factors nonempty pairwise)
    {source : GeometricApproximation} (preparation : Preparation polynomial source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) : Fin factors.length := by
  have entries : preparation.factors.entries = factors.map (fun factor => factor.entry) :=
    (preparation.factors.entries_eq.trans (congrArg (fun d => d.positiveMultiplicityEntries) same)).trans
      (inventory.positive_entries observed).symm
  have lengths : preparation.factors.entries.length = factors.length := by
    rw [entries, Purelib.Data.List.Map.length_map]
  exact Fin.cast lengths selection.occurrence.factorIndex

/-- The transported index reads the same selected original multiplicity entry. -/
theorem RootIsolationInventory.sourceFactorIndex_entry {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial)
    {preprocessing : Compute.PositivePreprocessing polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.result = .positive preprocessing factors nonempty pairwise)
    {source : GeometricApproximation} (preparation : Preparation polynomial source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) :
    preparation.factors.entries.get selection.occurrence.factorIndex =
      (factors.get (inventory.sourceFactorIndex observed preparation same selection)).entry := by
  have entries : preparation.factors.entries = factors.map (fun factor => factor.entry) :=
    (preparation.factors.entries_eq.trans (congrArg (fun d => d.positiveMultiplicityEntries) same)).trans
      (inventory.positive_entries observed).symm
  let index := selection.occurrence.factorIndex
  let returned := inventory.sourceFactorIndex observed preparation same selection
  have position : returned.val = index.val := rfl
  have mappedBound : index.val < (factors.map (fun factor => factor.entry)).length := by
    rw [← entries]
    exact index.isLt
  have factorBound : index.val < factors.length := by
    rw [← position]
    exact returned.isLt
  have selected := getElem_congr entries (Eq.refl index.val) index.isLt
  have mapped := Purelib.Data.List.Map.getElem_map (fun factor : FTA.Multiplicity.Basic.BoxFactor => factor.entry)
    factors index.val factorBound mappedBound
  exact selected.trans mapped

set_option genInjectivity false in
/-- An original determinant source's computed selection and its returned boxed-factor owner.

The localization preparation and selection are retained separately from the
determinant isolator's factor caches; their selected entries are identified. -/
structure DeterminantSourceFactor {n : Nat} {piece : RawPiece n} (inventory : PieceDeterminantInventory piece)
    (preprocessing : Compute.PositivePreprocessing inventory.polynomial)
    (factors : List FTA.Multiplicity.Basic.BoxFactor) {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (source : GeometricApproximation) (scale : Rational)
    (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq (inventory.polynomial.eval (source.sample index)) ≤ quarterRadius scale index) where
  /-- The original residual preparation using the actual determinant decomposition. -/
  preparation : Preparation inventory.polynomial source
  /-- The preparation is built from the same retained decomposition and source residual. -/
  preparation_eq : preparation = Preparation.ofDecomposition inventory.polynomial preprocessing.decomposition
    source scale nonnegative residual
  /-- The original positive preprocessing supplies the same decomposition. -/
  decomposition_eq : preparation.decomposition = preprocessing.decomposition
  /-- The computed stable selection on that exact retained preparation. -/
  selection : Preparation.Selection preparation
  /-- The selection is computed from that retained preparation. -/
  selection_eq : selection = preparation.select
  /-- The returned factor index preserves the selected occurrence's position. -/
  factorIndex : Fin factors.length
  /-- The factor index is the original transport of that selected occurrence. -/
  factorIndex_eq : factorIndex = inventory.isolation.sourceFactorIndex observed preparation decomposition_eq selection
  /-- Both original factor owners have the same selected entry. -/
  entry_eq : preparation.factors.entries.get selection.occurrence.factorIndex = (factors.get factorIndex).entry

constructive_injectivity DeterminantSourceFactor

/-- Compute a stable source selection and returned factor index from the original determinant residual. -/
def PieceDeterminantInventory.prepareSourceFactor {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (source : GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq (inventory.polynomial.eval (source.sample index)) ≤ quarterRadius scale index) :
    DeterminantSourceFactor inventory preprocessing factors observed source scale nonnegative residual :=
  let preparation := Preparation.ofDecomposition inventory.polynomial preprocessing.decomposition
    source scale nonnegative residual
  let selection := preparation.select
  let same : preparation.decomposition = preprocessing.decomposition := rfl
  let index := inventory.isolation.sourceFactorIndex observed preparation same selection
  ⟨preparation, rfl, same, selection, rfl, index, rfl,
    inventory.isolation.sourceFactorIndex_entry observed preparation same selection⟩

/-- Read a returned factor root's actual exact or same-cache tracked channel. -/
def FactorRootCaches.name {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed) : Name.Basic.Named :=
  match root with
  | .linear exactRoot _ _ => (CoherentNamed.Coherence.exact exactRoot.point).name
  | .higher boxes degree observed index => (higherRoot roots boxes degree observed index).value.name

/-- The cached name of an exact factor root reads its original exact point. -/
theorem FactorRootCaches.name_linear {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : ExactRoot boxed.entry.part.polynomial)
    (degree : boxed.entry.part.polynomial.natDegree = 1) (observed : boxed.result = .linear root degree) :
    name roots (.linear root degree observed) = (CoherentNamed.Coherence.exact root.point).name := by
  unfold name
  rfl

/-- The cached name of a higher factor root reads its same retained track. -/
theorem FactorRootCaches.name_higher {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    name roots (.higher boxes degree observed index) = (higherRoot roots boxes degree observed index).value.name := by
  unfold name
  rfl

/-- Compare an original parameter with the real source of its located tracked root.

The comparison composes the original factor-root ownership with the retained
location agreement; the location keeps its original piece index and bounds. -/
def FactorRootCaches.higherLocationAgreement {n : Nat} {pieces : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) (parameter : Name.Basic.Named)
    (comparison : Equivalence.NamedEquivalent parameter (name roots (.higher boxes degree observed index)))
    (location : RootLocation pieces (higherRoot roots boxes degree observed index)) :
    Equivalence.NamedEquivalent parameter location.source.toApproximation.toNamed :=
  comparison.trans location.agreement

/-- Transport a certified track through equality of its polynomial and ambient box. -/
private def transportTrackRoot {first second : GaussianPolynomial} (same : first = second)
    (track : Track.Basic.WindingOneTrack second (largeSquareBox second)) (root : CertifiedName track) :
    (transported : Track.Basic.WindingOneTrack first (largeSquareBox first)) ×' CertifiedName transported :=
  same.symm ▸ ⟨track, root⟩

/-- Polynomial transport preserves the certified root's original channel. -/
private theorem transportTrackRoot_name {first second : GaussianPolynomial} (same : first = second)
    (track : Track.Basic.WindingOneTrack second (largeSquareBox second)) (root : CertifiedName track) :
    (transportTrackRoot same track root).2.value.name = root.value.name := by
  cases same
  rfl

/-- Assign a retained higher-degree track to the original boxed factor's root cache.

The supplied track already belongs to the boxed polynomial. The original
box result selects its owner, and the returned comparison uses the same
input certificate and cached root rather than a new polynomial localization. -/
def FactorRootCaches.locateTrack {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (origin : boxed = FTA.Multiplicity.Build.isolateBoxFactor boxed.entry)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (track : Track.Basic.WindingOneTrack boxed.entry.part.polynomial
      (largeSquareBox boxed.entry.part.polynomial)) (root : CertifiedName track) :
    (selected : FactorRoot boxed) ×' Equivalence.NamedEquivalent root.value.name (name roots selected) := by
  cases branch : boxed.result with
  | linear exactRoot linearDegree =>
    have impossible : False := by omega0
    exact impossible.elim
  | higher boxes resultDegree =>
    let family : Family boxes.isolation.tracks := by
      unfold FactorRoots at roots
      rw [branch] at roots
      exact roots
    let property : FTA.Multiplicity.Basic.BoxFactor → Prop := fun candidate =>
      ∀ (result : FTA.Squarefree.BoxResult candidate.entry.part.polynomial)
        (bound : 2 ≤ candidate.entry.part.polynomial.natDegree),
        candidate.result = .higher result bound →
          result.isolation.support = largeSquareBox candidate.entry.part.polynomial
    have constructed : property (FTA.Multiplicity.Build.isolateBoxFactor boxed.entry) :=
      fun result bound result_eq => isolateBoxFactor_higher_support boxed.entry result bound result_eq
    have selectedProperty : property boxed := Eq.mpr (congrArg property origin) constructed
    have supported : track.initial.box.Refines boxes.isolation.support := by
      rw [selectedProperty boxes resultDegree branch]
      exact track.initial.refinesAmbient
    let assignment := Assignment.ofSelection ⟨boxed.entry.part.squarefree, resultDegree⟩
      boxes.isolation family root (boxes.ownership track supported)
    let returned := Fin.cast boxes.isolation.tracks_length assignment.selection.owner
    have same : boxes.isolation.trackIndex returned = assignment.selection.owner := Fin.ext (by rfl)
    have equivalent := assignment.equivalent
    rw [← same] at equivalent
    have cached : family.get (boxes.isolation.trackIndex returned) =
        higherRoot roots boxes resultDegree branch returned := by
      unfold family higherRoot
      rfl
    rw [cached] at equivalent
    exact ⟨.higher boxes resultDegree branch returned, equivalent⟩

/-- Compare a selected factor realization with the original returned factor root cache.

The factor's actual constructor equation supplies the support needed for the
existing owner assignment. Independently prepared root families are compared,
not identified. -/
def FactorRootCaches.compareRealization {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (origin : boxed = FTA.Multiplicity.Build.isolateBoxFactor boxed.entry)
    {factor : Residual.Multiplicity.Factor boxed.entry} (realization : Realization factor)
    (rootIndex : Fin (count factor)) :
    (root : FactorRoot boxed) ×'
      Equivalence.NamedEquivalent (realization.channel rootIndex).name (name roots root) := by
  cases factor with
  | linear degree data inverseNorm inverseNorm_eq =>
    cases realization with
    | linear value value_eq geometric geometric_eq =>
      cases branch : boxed.result with
      | linear root resultDegree =>
        have same : root.point = data.point := data.point_eq_of_root root.point root.root
        refine ⟨.linear root resultDegree branch, ?_⟩
        change Equivalence.NamedEquivalent value.name (CoherentNamed.Coherence.exact root.point).name
        rw [value_eq, same]
        exact Equivalence.NamedEquivalent.refl _
      | higher boxes resultDegree =>
        have impossible : False := by omega0
        exact impossible.elim
  | higher degree preparation =>
    cases realization with
    | higher selected =>
      exact locateTrack roots origin degree _ (selected.get rootIndex)

/-- Locate a selected residual source in the original polynomial isolation cache.

The preparation and selection are retained inputs. The returned factor and
root indices use the same boxed factors and cached root realizations. -/
def RootIsolationInventory.locateSourceIndex {polynomial : GaussianPolynomial}
    (inventory : RootIsolationInventory polynomial)
    {preprocessing : Compute.PositivePreprocessing polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.result = .positive preprocessing factors nonempty pairwise)
    {source : GeometricApproximation} (preparation : Preparation polynomial source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) :
    (index : RootIndex factors) ×' Equivalence.NamedEquivalent source.toApproximation.toNamed
      (FactorRootCaches.name ((inventory.positiveRoots preprocessing factors nonempty pairwise observed).get
        index.factor) index.factorRoot) := by
  let factorIndex := inventory.sourceFactorIndex observed preparation same selection
  have entryEq := inventory.sourceFactorIndex_entry observed preparation same selection
  let occurrence := selection.occurrence
  let bundle : FactorBundle (preparation.factors.entries.get occurrence.factorIndex) :=
    ⟨preparation.factors.factors.get occurrence.factorIndex,
      preparation.roots.get occurrence.factorIndex, occurrence.rootIndex⟩
  let moved : FactorBundle (factors.get factorIndex).entry := Eq.mp (congrArg FactorBundle entryEq) bundle
  have nameEq : moved.name = bundle.name := transportedFactorBundle_name entryEq bundle
  have channelEq : selection.channel = (bundle.roots.channel bundle.rootIndex) :=
    preparation.roots.channel_projections occurrence
  have sourceComparison : Equivalence.NamedEquivalent source.toApproximation.toNamed moved.name := by
    rw [nameEq]
    change Equivalence.NamedEquivalent source.toApproximation.toNamed (bundle.roots.channel bundle.rootIndex).name
    rw [← channelEq]
    exact selection.namedEquivalent
  let roots := inventory.positiveRoots preprocessing factors nonempty pairwise observed
  let compared := FactorRootCaches.compareRealization (roots.get factorIndex)
    (inventory.positive_factor_origin observed factorIndex) moved.roots moved.rootIndex
  let index : RootIndex factors := ⟨factorIndex, compared.1.toFin⟩
  have sameRoot : index.factorRoot = compared.1 := RootIndex.factorRoot_ofRoot factorIndex compared.1
  refine ⟨index, ?_⟩
  rw [sameRoot]
  exact sourceComparison.trans compared.2

set_option genInjectivity false in
/-- A source root located in the original determinant factor and root caches. -/
structure DeterminantSourceRoot {n : Nat} {piece : RawPiece n} (inventory : PieceDeterminantInventory piece)
    (preprocessing : Compute.PositivePreprocessing inventory.polynomial)
    (factors : List FTA.Multiplicity.Basic.BoxFactor) {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (source : GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq (inventory.polynomial.eval (source.sample index)) ≤ quarterRadius scale index) where
  /-- The original computed residual preparation, selection and factor transport. -/
  factor : DeterminantSourceFactor inventory preprocessing factors observed source scale nonnegative residual
  /-- The original returned factor and root indices. -/
  index : RootIndex factors
  /-- The returned root belongs to the factor selected by the computed preparation. -/
  factor_eq : index.factor = factor.factorIndex
  /-- The source agrees with the same cached root at the returned index. -/
  equivalent : Equivalence.NamedEquivalent source.toApproximation.toNamed
    (FactorRootCaches.name
      ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
      index.factorRoot)
  /-- The returned index occurs in the original complete finite enumeration. -/
  member : index ∈ RootIndex.enumerate factors

constructive_injectivity DeterminantSourceRoot

/-- Locate a quantitative determinant source in the original returned factor-root caches.

The source selector and the returned box isolation are prepared independently.
Their channels are compared using the returned isolation's original assignment. -/
def PieceDeterminantInventory.locateSource {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (source : GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq (inventory.polynomial.eval (source.sample index)) ≤ quarterRadius scale index) :
    DeterminantSourceRoot inventory preprocessing factors observed source scale nonnegative residual := by
  let factor := inventory.prepareSourceFactor observed source scale nonnegative residual
  let located := inventory.isolation.locateSourceIndex observed factor.preparation
    factor.decomposition_eq factor.selection
  exact ⟨factor, located.1, rfl, located.2, RootIndex.mem_enumerate located.1⟩

/-- Locate a rational singular matrix reading in the original determinant root caches.

The determinant-zero hypothesis concerns the displayed matrix at the given
parameter. Its exact constant source and zero residual are constructed here;
the returned index and channel belong to the same retained positive isolation. -/
def PieceDeterminantInventory.locateRationalSingularity {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (t : Rational) (singular : Laplace.scalarDeterminant n (piece.eval t) = 0) :
    (index : RootIndex factors) ×' Equivalence.NamedEquivalent (CoherentNamed.Coherence.exact ⟨t, 0⟩).name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot) := by
  let residual := Purelib.Polynomial.Approximation.Gaussian.Residual.exact ⟨t, 0⟩
  have zero : inventory.polynomial.eval ⟨t, 0⟩ = 0 := (inventory.eval t).trans singular
  have bound (index : Nat) : normSq (inventory.polynomial.eval (residual.source.sample index)) ≤
      quarterRadius 0 index := by
    change normSq (inventory.polynomial.eval ⟨t, 0⟩) ≤ _
    rw [zero, normSq_zero]
    exact quarterRadius_nonneg (by decide) index
  let located := inventory.locateSource observed residual.source 0 (by decide) bound
  exact ⟨located.index, residual.equivalent.trans located.equivalent⟩

/-- The original determinant track supplies its own geometric residual bound. -/
theorem PieceDeterminantInventory.trackResidual {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) {ambient : Box}
    {track : WindingOneTrack inventory.polynomial ambient} (root : CertifiedName track) (index : Nat) :
    normSq (inventory.polynomial.eval (root.geometric.sample index)) ≤
      quarterRadius (residualScale inventory.polynomial ambient track) index := by
  have bound := root.residual index
  rw [← root.approximation_eq] at bound
  exact bound

/-- Locate a certified determinant track using its retained samples and residual scale.

The returned original factor/root index is selected from the same determinant
inventory; the source geometric view uses the track's original sample sequence. -/
def PieceDeterminantInventory.locateTrack {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {ambient : Box} {track : WindingOneTrack inventory.polynomial ambient} (root : CertifiedName track) :
    DeterminantSourceRoot inventory preprocessing factors observed root.geometric
      (residualScale inventory.polynomial ambient track) (residualScale_nonneg inventory.polynomial ambient track)
      (inventory.trackResidual root) :=
  inventory.locateSource observed root.geometric (residualScale inventory.polynomial ambient track)
    (residualScale_nonneg inventory.polynomial ambient track) (inventory.trackResidual root)

/-- The original determinant track channel agrees with its located cached root. -/
def PieceDeterminantInventory.locateTrack_agrees {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {ambient : Box} {track : WindingOneTrack inventory.polynomial ambient} (root : CertifiedName track) :
    let location := inventory.locateTrack observed root
    Equivalence.NamedEquivalent root.value.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get location.index.factor)
        location.index.factorRoot) :=
  root.geometric_agrees.trans (inventory.locateTrack observed root).equivalent

/-- The original site's cached cofactor bound is nonnegative. -/
theorem PieceDeterminantInventory.siteBound_nonnegative {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) {opposite : GaussianPolynomial}
    {input : Site.Basic.TrackSiteInput inventory.polynomial opposite} (site : Site.Realization input) :
    0 ≤ site.cofactorBound := by
  rw [site.cofactorBound_eq]
  exact (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg site.cofactor input.ambient).1

/-- Lift the focused track residual to the original determinant using the retained cofactor cache. -/
theorem PieceDeterminantInventory.siteResidual {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) {opposite : GaussianPolynomial}
    {input : Site.Basic.TrackSiteInput inventory.polynomial opposite} (site : Site.Realization input)
    (index : Nat) :
    normSq (inventory.polynomial.eval (site.root.geometric.sample index)) ≤
      quarterRadius (site.cofactorBound * residualScale input.context.focus.part.polynomial input.ambient input.track)
        index := by
  have identity (point) : inventory.polynomial.eval point =
      input.context.focus.part.polynomial.eval point * site.cofactor.eval point := by
    rw [site.cofactor_eq]
    exact Gaussian.Factorization.Identity.eval_factorization
      (input.context.focusFactorization input.decomposition rfl) point
  have bound : normSq (site.cofactor.eval (site.root.approximation.sample index)) ≤ site.cofactorBound := by
    rw [site.cofactorBound_eq]
    exact Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound site.cofactor (site.root.sample_inside index)
  have residual := site.root.residual index
  rw [← site.root.approximation_eq] at residual
  change normSq (inventory.polynomial.eval (site.root.approximation.sample index)) ≤ _
  rw [identity, normSq_mul]
  calc
    _ ≤ normSq (input.context.focus.part.polynomial.eval (site.root.approximation.sample index)) *
        site.cofactorBound :=
      Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct bound
        (normSq_nonneg _)
    _ ≤ quarterRadius (residualScale input.context.focus.part.polynomial input.ambient input.track) index *
        site.cofactorBound :=
      Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct residual
        (inventory.siteBound_nonnegative site)
    _ = _ := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      ring1

/-- Locate a retained original determinant multiplicity site in the returned root inventory.

The focused root, complete source decomposition, cofactor and computed bound
remain the supplied site's actual cached data. -/
def PieceDeterminantInventory.locateSite {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {opposite : GaussianPolynomial} {input : Site.Basic.TrackSiteInput inventory.polynomial opposite}
    (site : Site.Realization input) :
    DeterminantSourceRoot inventory preprocessing factors observed site.root.geometric
      (site.cofactorBound * residualScale input.context.focus.part.polynomial input.ambient input.track)
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (inventory.siteBound_nonnegative site)
        (residualScale_nonneg input.context.focus.part.polynomial input.ambient input.track))
      (inventory.siteResidual site) :=
  inventory.locateSource observed site.root.geometric _ _ (inventory.siteResidual site)

/-- The original multiplicity-site channel agrees with its located determinant-cache channel. -/
def PieceDeterminantInventory.locateSite_agrees {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {opposite : GaussianPolynomial} {input : Site.Basic.TrackSiteInput inventory.polynomial opposite}
    (site : Site.Realization input) :
    let location := inventory.locateSite observed site
    Equivalence.NamedEquivalent site.root.value.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get location.index.factor)
        location.index.factorRoot) :=
  site.root.geometric_agrees.trans (inventory.locateSite observed site).equivalent

/-- Lift a retained site residual through the actual reduction multiplier. -/
theorem PieceDeterminantInventory.reducedSiteResidual {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) {source opposite : GaussianPolynomial}
    {input : Site.Basic.TrackSiteInput source opposite} (site : Site.Realization input)
    (multiplier : GaussianPolynomial)
    (identity : ∀ point, inventory.polynomial.eval point = multiplier.eval point * source.eval point)
    (index : Nat) :
    normSq (inventory.polynomial.eval (site.root.geometric.sample index)) ≤
      quarterRadius
        (Gaussian.Bounds.Box.denseEvalNormBound (multiplier * site.cofactor) input.ambient *
          residualScale input.context.focus.part.polynomial input.ambient input.track) index := by
  let cofactor := multiplier * site.cofactor
  let bound := Gaussian.Bounds.Box.denseEvalNormBound cofactor input.ambient
  have nonnegative : 0 ≤ bound := (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg cofactor input.ambient).1
  have bounded : normSq (cofactor.eval (site.root.approximation.sample index)) ≤ bound :=
    Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound cofactor (site.root.sample_inside index)
  have factorization (point) : inventory.polynomial.eval point =
      input.context.focus.part.polynomial.eval point * cofactor.eval point := by
    have original := Gaussian.Factorization.Identity.eval_factorization
      (input.context.focusFactorization input.decomposition rfl) point
    rw [← site.cofactor_eq] at original
    rw [identity point, original, Basic.DensePolynomial.eval_mul]
    exact (Purelib.Data.Gaussian.Basic.mul_assoc _ _ _).symm.trans
      ((congrArg (fun value => value * site.cofactor.eval point)
        (Purelib.Data.Gaussian.Basic.mul_comm _ _)).trans (Purelib.Data.Gaussian.Basic.mul_assoc _ _ _))
  have residual := site.root.residual index
  rw [← site.root.approximation_eq] at residual
  change normSq (inventory.polynomial.eval (site.root.approximation.sample index)) ≤ _
  rw [factorization, normSq_mul]
  calc
    _ ≤ normSq (input.context.focus.part.polynomial.eval (site.root.approximation.sample index)) * bound :=
      mul_le_mul_of_nonneg_left_direct bounded
        (normSq_nonneg _)
    _ ≤ quarterRadius (residualScale input.context.focus.part.polynomial input.ambient input.track) index * bound :=
      mul_le_mul_of_nonneg_right_direct residual nonnegative
    _ = _ := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      ring1

/-- Locate an original exact or higher observation in the retained determinant root cache.

The original observation and bounded admission index remain indices of the
input. The reduction identity is consumed on the same retained source. -/
def PieceDeterminantInventory.locateObservation {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {source opposite : GaussianPolynomial} {input : PositiveSideInput source opposite}
    {context : PositiveContext input.entries} {observation : FactorObservation input context}
    {data : ObservationCCL observation} {originalIndex : ObservationIndex observation}
    (admission : Admission observation data originalIndex) (multiplier : GaussianPolynomial)
    (identity : ∀ point, inventory.polynomial.eval point = multiplier.eval point * source.eval point) :
    (index : RootIndex factors) ×' Equivalence.NamedEquivalent admission.channel.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot) := by
  cases admission.evidence with
  | exact root _ _ _ _ reading same =>
    have zero : inventory.polynomial.eval reading.value = 0 := by
      rw [same, identity root.point, input.exactSourceRoot context root, Purelib.Data.Gaussian.Basic.mul_zero]
    let residual := Purelib.Polynomial.Approximation.Gaussian.Residual.exact reading.value
    have bound (index : Nat) : normSq (inventory.polynomial.eval (residual.source.sample index)) ≤
        quarterRadius 0 index := by
      change normSq (inventory.polynomial.eval reading.value) ≤ _
      rw [zero, normSq_zero]
      exact quarterRadius_nonneg (by decide) index
    let located := inventory.locateSource observed residual.source 0 (by decide) bound
    exact ⟨located.index, reading.equivalent.trans (residual.equivalent.trans located.equivalent)⟩
  | higher _ degree attached original site channelEq =>
    let candidate := (List.ofFn fun index : Fin factors.length => index).find? fun index =>
      decide ((factors.get index).entry.part.polynomial = context.focus.part.polynomial)
    match found : candidate with
    | some factorIndex =>
      have polynomialEq : (factors.get factorIndex).entry.part.polynomial =
          context.focus.part.polynomial := by
        apply of_decide_eq_true
        exact Purelib.Data.List.Search.find?_eq_some_accepts_certificate
          (predicate := fun index : Fin factors.length =>
            decide ((factors.get index).entry.part.polynomial = context.focus.part.polynomial)) found
      let transported := transportTrackRoot polynomialEq
        (input.higherTrackInput context attached.boxes original).track site.root
      have matchingDegree : 2 ≤ (factors.get factorIndex).entry.part.polynomial.natDegree := by
        rw [polynomialEq]
        exact degree
      let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
      let selected := FactorRootCaches.locateTrack (roots.get factorIndex)
        (inventory.isolation.positive_factor_origin observed factorIndex) matchingDegree transported.1 transported.2
      let index : RootIndex factors := ⟨factorIndex, selected.1.toFin⟩
      have rootEq : index.factorRoot = selected.1 := RootIndex.factorRoot_ofRoot factorIndex selected.1
      have comparison : Equivalence.NamedEquivalent site.root.value.name
          (FactorRootCaches.name (roots.get index.factor) index.factorRoot) := by
        rw [rootEq]
        have sameRoot : transported.2.value.name = site.root.value.name :=
          transportTrackRoot_name polynomialEq _ site.root
        rw [← sameRoot]
        exact selected.2
      rw [channelEq]
      exact ⟨index, comparison⟩
    | none =>
      let cofactor := multiplier * site.cofactor
      let bound := Gaussian.Bounds.Box.denseEvalNormBound cofactor
        (input.higherTrackInput context attached.boxes original).ambient
      let scale := bound * residualScale context.focus.part.polynomial
        (input.higherTrackInput context attached.boxes original).ambient
        (input.higherTrackInput context attached.boxes original).track
      have positive : 0 ≤ scale := mul_nonneg_direct
        (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg cofactor _).1
        (residualScale_nonneg _ _ _)
      have normalizedIdentity : ∀ point,
          inventory.polynomial.eval point = multiplier.eval point * source.normalize.eval point := by
        rw [input.sourceNormalized]
        exact identity
      let located := inventory.locateSource observed site.root.geometric scale positive
        (inventory.reducedSiteResidual site multiplier normalizedIdentity)
      rw [channelEq]
      exact ⟨located.index, site.root.geometric_agrees.trans located.equivalent⟩

/-- Locate an original reduced-side admission; a constant side has no admission index. -/
def PieceDeterminantInventory.locateSide {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {source opposite : GaussianPolynomial} {side : Side.Basic.SideResult source opposite}
    {data : Side.CCL.Basic.SideCCL side} {originalIndex : Side.Index.SideIndex side}
    (admission : Side.CCL.Admission side data originalIndex) (multiplier : GaussianPolynomial)
    (identity : ∀ point, inventory.polynomial.eval point = multiplier.eval point * source.eval point) :
    (index : RootIndex factors) ×' Equivalence.NamedEquivalent (Side.CCL.Admission.channel admission).name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot) := by
  cases side with
  | constant => exact nomatch originalIndex
  | positive _ _ => exact inventory.locateObservation observed admission multiplier identity

/-- Locate a coefficient-computed admission of the actual determinant in its returned factor-root caches.

The original nonzero result, its dependent admission index and channel remain
the input owners. Both exact and higher observations use their retained data. -/
def PieceDeterminantInventory.locateAdmission {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {result : CCL.Polynomial.Basic.NonzeroResult inventory.polynomial}
    {originalIndex : CCL.Polynomial.Index.NonzeroResult.RootIndex result}
    (admission : CCL.Polynomial.Admission result originalIndex) :
    (index : RootIndex factors) ×' Equivalence.NamedEquivalent admission.channel.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot) :=
  inventory.locateSide observed admission.site result.rfap.input.reduction.common
    result.rfap.input.reduction.numerator_eval

/-- The located index for an original determinant admission occurs in the returned enumeration. -/
theorem PieceDeterminantInventory.locateAdmission_mem {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {result : CCL.Polynomial.Basic.NonzeroResult inventory.polynomial}
    {originalIndex : CCL.Polynomial.Index.NonzeroResult.RootIndex result}
    (admission : CCL.Polynomial.Admission result originalIndex) :
    (inventory.locateAdmission observed admission).1 ∈ RootIndex.enumerate factors :=
  RootIndex.mem_enumerate _

/-- Locate an operationally singular coherent matrix reading in the original determinant inventory.

The supplied geometric program is compared to the original parameter. Its
polynomial residual bound and the factor/root selection are constructed from
the same original matrix reading, reusing that program's retained samples. A
retained determinant admission may instead supply its already compared owner;
without one the residual-based selection remains available.
-/
def PieceDeterminantInventory.locateCoherentSingularity {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (parameter : Name.Coherent.CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (zero : Equivalence.NamedEquivalent
      (piece.coherentDeterminant parameter source agreement).channel.name
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name)
    (cached : Option ((result : CCL.Polynomial.Basic.NonzeroResult inventory.polynomial) ×'
      (index : CCL.Polynomial.Index.NonzeroResult.RootIndex result) ×'
      (admission : CCL.Polynomial.Admission result index) ×'
        Equivalence.NamedEquivalent parameter.name admission.channel.name) := none) :
    (index : RootIndex factors) × Equivalence.NamedEquivalent parameter.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot) := by
  match cached with
  | some ⟨_, _, admission, same⟩ =>
    let located := inventory.locateAdmission observed admission
    exact ⟨located.1, same.trans located.2⟩
  | none =>
    let evaluated := Evaluation.evaluate inventory.polynomial source
    have polynomialZero := (inventory.coherentDeterminant_agrees parameter source agreement).trans zero
    have sourceZero : Equivalence.NamedEquivalent evaluated.toApproximation.toNamed
        (Name.Coherent.CoherentNamed.Coherence.exact 0).name :=
      (CoherentEvaluation.evaluate_agrees inventory.polynomial parameter source agreement).symm.trans polynomialZero
    let scale := 2 * (evaluated.errorScale + 1)
    have nonnegative : 0 ≤ scale :=
      mul_nonneg_direct (by decide) (add_nonneg evaluated.errorScale_nonneg (by decide))
    have residual (index : Nat) : normSq (inventory.polynomial.eval (source.sample index)) ≤
        quarterRadius scale index := evaluated.geometric_zero_bound sourceZero index
    let located := inventory.locateSource observed source scale nonnegative residual
    exact ⟨located.index, agreement.trans located.equivalent⟩

/-- Locate a singular reading and read its classification from the complete retained cache.

The original comparison and factor/root index are retained together with the
source and bounded classification already stored at that index. Exclusions
and unresolved classifications are returned unchanged. -/
def PieceDeterminantInventory.locateCoherentClassification {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (parameter : Name.Coherent.CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (zero : Equivalence.NamedEquivalent
      (piece.coherentDeterminant parameter source agreement).channel.name
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name)
    (cached : Option ((result : CCL.Polynomial.Basic.NonzeroResult inventory.polynomial) ×'
      (index : CCL.Polynomial.Index.NonzeroResult.RootIndex result) ×'
      (admission : CCL.Polynomial.Admission result index) ×'
        Equivalence.NamedEquivalent parameter.name admission.channel.name))
    {head : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (head :: tail)} {start budget : Nat}
    (positions : RootPositions (inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed)
      chain start budget (RootIndex.enumerate factors)) :
    (located : (index : RootIndex factors) × Equivalence.NamedEquivalent parameter.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot)) ×
      (index : {index : Fin (RootIndex.enumerate factors).length //
        (RootIndex.enumerate factors).get index = located.1}) ×
      (realSource : FactorRootCaches.Source
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get
          ((RootIndex.enumerate factors).get index.val).factor)
        ((RootIndex.enumerate factors).get index.val).factorRoot) ×
      FactorRootCaches.PositionWith
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get
          ((RootIndex.enumerate factors).get index.val).factor)
        ((RootIndex.enumerate factors).get index.val).factorRoot realSource chain start budget :=
  let located := inventory.locateCoherentSingularity observed parameter source agreement zero cached
  ⟨located, positions.lookupComplete located.1⟩

/-- Locate a coherent matrix reading using the canonical sampler of its original parameter name. -/
def PieceDeterminantInventory.locateCanonicalSingularity {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (parameter : Name.Coherent.CoherentNamed)
    (zero : Equivalence.NamedEquivalent
      (piece.coherentDeterminant parameter (GeometricApproximation.ofNamed parameter.name)
        (CoherentEvaluation.named_agrees parameter)).channel.name
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name) :
    (index : RootIndex factors) × Equivalence.NamedEquivalent parameter.name
      (FactorRootCaches.name
        ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get index.factor)
        index.factorRoot) :=
  inventory.locateCoherentSingularity observed parameter (GeometricApproximation.ofNamed parameter.name)
    (CoherentEvaluation.named_agrees parameter) zero

/-- The omitted unit in the original determinant preprocessing is nonzero. -/
theorem PieceDeterminantInventory.positive_unit_ne_zero {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    (preprocessing : Compute.PositivePreprocessing inventory.polynomial) :
    Basis.Positive.unitValue preprocessing.decomposition.multiplicityBasis.entries ≠ 0 :=
  preprocessing.decomposition.multiplicityUnit_ne_zero

/-- The original evaluated matrix determinant is the returned ordered weighted product and its nonzero unit. -/
theorem PieceDeterminantInventory.positive_eval {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {nonempty : factors ≠ []} {pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise) (t : Rational) :
    Laplace.scalarDeterminant n (piece.eval t) =
      Basis.Positive.unitValue preprocessing.decomposition.multiplicityBasis.entries *
        Basis.Positive.positiveValue (factors.map fun factor => factor.entry) ⟨t, 0⟩ := by
  rw [inventory.isolation.positive_entries observed, ← inventory.eval t]
  rw [← Basic.DensePolynomial.eval_normalize inventory.polynomial ⟨t, 0⟩]
  exact preprocessing.decomposition.eval_positiveMultiplicityEntries ⟨t, 0⟩

/-- The retained ordered boxed factors reconstruct the normalized original determinant polynomial. -/
theorem PieceDeterminantInventory.positive_factorization {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {nonempty : factors ≠ []} {pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise) :
    inventory.polynomial.normalize = Basic.DensePolynomial.scale
      (Basis.Positive.unitValue preprocessing.decomposition.multiplicityBasis.entries)
      (Basis.Product.positivePolynomial (factors.map fun factor => factor.entry)) := by
  rw [inventory.isolation.positive_entries observed]
  have factorization := preprocessing.decomposition.positiveMultiplicity_factorization
  rw [Basic.DensePolynomial.normalize_normalize] at factorization
  exact factorization

/-- The actual ordered boxed owners, weighted by multiplicity, have the determinant polynomial's degree. -/
theorem PieceDeterminantInventory.positive_weightedOwnerCount {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {nonempty : factors ≠ []} {pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise) :
    weightedOwnerCount factors = inventory.polynomial.natDegree := by
  have original := inventory.isolation.original_factors
  rw [observed] at original
  rw [original.1, weightedOwnerCount_isolateBoxFactors]
  exact preprocessing.decomposition.positiveMultiplicityDegree.trans
    (Basic.DensePolynomial.natDegree_normalize inventory.polynomial)

/-- Summing original per-root multiplicities gives the determinant polynomial's degree. -/
theorem PieceDeterminantInventory.positive_enumerate_weighted {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {nonempty : factors ≠ []} {pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise) :
    ((RootIndex.enumerate factors).map RootIndex.multiplicity).foldr Nat.add 0 = inventory.polynomial.natDegree :=
  (RootIndex.enumerate_weighted factors).trans (inventory.positive_weightedOwnerCount observed)

/-- Classify all original roots of a positive determinant isolation using its retained factor caches. -/
@[expose] def PieceDeterminantInventory.classifyPositive {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    (preprocessing : Compute.PositivePreprocessing inventory.polynomial)
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor))
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    {head : RawPiece n} {tail : List (RawPiece n)} (chain : Chain (head :: tail)) (start budget : Nat)
    (sources : (index : RootIndex factors) →
      FactorRootCaches.Source ((inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get
        index.factor) index.factorRoot) :
    RootPositions (inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed)
      chain start budget (RootIndex.enumerate factors) :=
  (inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).classifyAll
    chain start budget sources

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
