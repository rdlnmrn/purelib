module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Location
public import Purelib.Riemann.RootContinuation.CoherentRoot
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Comparison
public import Purelib.Polynomial.Dense.Gaussian.Roots.Certificate
public import Purelib.Riemann.RootContinuation.CoherentRoot.PointComparison
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Riemann.RootContinuation.CoherentRoot.Reality
public import Purelib.Data.Gaussian.Components.Projection
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Nat.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Original piece incidence of a retained coherent root reading. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

open Purelib.Approximation.Gaussian
open Purelib.Geometry
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Riemann.RootContinuation.CoherentRoot
open Purelib.RootIsolation.FTA.Positive
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order.Arithmetic

set_option genInjectivity false in
/-- An exact original root at a join in its original checked chain.

The position follows the chain constructors, retaining the root owner and
both incident pieces without selecting one side of the join. -/
inductive ExactRootJoin {n : Nat} {polynomial : GaussianPolynomial}
    (root : ExactRoot polynomial) : {pieces : List (RawPiece n)} → Chain pieces → Type where
  /-- The root is the join of the first two original pieces. -/
  | here {left right tail} {ordered hermitian bounds entries} {rest : Chain (right :: tail)}
      (same : root.point = ⟨left.stop, 0⟩) :
      ExactRootJoin root (Chain.cons (piece := left) ordered hermitian bounds entries rest)
  /-- The root is at a join in the original checked tail. -/
  | later {left right tail} {ordered hermitian bounds entries} {rest : Chain (right :: tail)}
      (location : ExactRootJoin root rest) :
      ExactRootJoin root (Chain.cons (piece := left) ordered hermitian bounds entries rest)

constructive_injectivity ExactRootJoin

/-- The original list index of the piece to the left of the retained join. -/
@[expose] def ExactRootJoin.leftIndex {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial} : {pieces : List (RawPiece n)} → {chain : Chain pieces} →
      ExactRootJoin root chain → Fin pieces.length
  | _, _, .here _ => ⟨0, Nat.zero_lt_succ _⟩
  | _, _, .later location => location.leftIndex.succ

/-- The original list index of the piece to the right of the retained join. -/
@[expose] def ExactRootJoin.rightIndex {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial} : {pieces : List (RawPiece n)} → {chain : Chain pieces} →
      ExactRootJoin root chain → Fin pieces.length
  | _, _, .here _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  | _, _, .later location => location.rightIndex.succ

/-- The two retained original indices are consecutive. -/
theorem ExactRootJoin.indices_consecutive {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial} {pieces : List (RawPiece n)} {chain : Chain pieces}
    (location : ExactRootJoin root chain) : location.rightIndex.val = location.leftIndex.val + 1 := by
  induction location with
  | here => rfl
  | later _ previous => exact congrArg Nat.succ previous

/-- The original chain's coordinate and matrix join equations hold at the two retained indices. -/
theorem ExactRootJoin.join {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial} {pieces : List (RawPiece n)} {chain : Chain pieces}
    (location : ExactRootJoin root chain) :
    (pieces.get location.leftIndex).stop = (pieces.get location.rightIndex).start ∧
      ∀ row column, (pieces.get location.leftIndex).eval (pieces.get location.leftIndex).stop row column =
        (pieces.get location.rightIndex).eval (pieces.get location.rightIndex).start row column := by
  induction location with
  | @here left right tail ordered hermitian bounds entries rest same => exact ⟨bounds, entries⟩
  | later _ previous => exact previous

/-- The retained exact root is the real join coordinate of the original left piece. -/
theorem ExactRootJoin.point_eq {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial} {pieces : List (RawPiece n)} {chain : Chain pieces}
    (location : ExactRootJoin root chain) :
    root.point = ⟨(pieces.get location.leftIndex).stop, 0⟩ := by
  induction location with
  | here same => exact same
  | later _ previous => exact previous

set_option genInjectivity false in
/-- A finite exact-root join scan, retaining each rejected original join. -/
inductive ExactRootJoinAttempt {n : Nat} {polynomial : GaussianPolynomial}
    (root : ExactRoot polynomial) : {pieces : List (RawPiece n)} → Chain pieces → Type where
  /-- The final piece has no further join. -/
  | endOfChain {piece ordered hermitian} :
      ExactRootJoinAttempt root (Chain.single (piece := piece) ordered hermitian)
  /-- The first remaining join equals the actual retained root. -/
  | found {left right tail} {ordered hermitian bounds entries} {rest : Chain (right :: tail)}
      (same : root.point = ⟨left.stop, 0⟩) :
      ExactRootJoinAttempt root (Chain.cons (piece := left) ordered hermitian bounds entries rest)
  /-- This actual join differs from the root; retain the checked tail. -/
  | next {left right tail} {ordered hermitian bounds entries} {rest : Chain (right :: tail)}
      (different : root.point ≠ ⟨left.stop, 0⟩) (tailAttempt : ExactRootJoinAttempt root rest) :
      ExactRootJoinAttempt root (Chain.cons (piece := left) ordered hermitian bounds entries rest)

constructive_injectivity ExactRootJoinAttempt

/-- Check every original join until the retained exact root is found. -/
@[expose] def Chain.locateExactRootJoin {n : Nat} {polynomial : GaussianPolynomial}
    (root : ExactRoot polynomial) : {pieces : List (RawPiece n)} →
      (chain : Chain pieces) → ExactRootJoinAttempt root chain
  | _, .single _ _ => .endOfChain
  | _, .cons (piece := left) _ _ _ _ rest =>
      if same : root.point = ⟨left.stop, 0⟩ then .found same
      else .next same (locateExactRootJoin root rest)

/-- Read the actual two-sided incidence returned by the exact-root scan, if found. -/
@[expose] def ExactRootJoinAttempt.location {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial} : {pieces : List (RawPiece n)} → {chain : Chain pieces} →
      ExactRootJoinAttempt root chain → Option (ExactRootJoin root chain)
  | _, _, .endOfChain => none
  | _, _, .found same => some (.here same)
  | _, _, .next _ rest => rest.location.map ExactRootJoin.later

/-- Compare the original root track with this exact join using the original squarefree coefficients.

The returned comparison retains its actual cofactor and refinement or its
positive separation; the exact root and checked chain remain the same inputs. -/
@[expose] def ExactRootJoin.compareTrack {n : Nat} {polynomial : GaussianPolynomial}
    {candidate : ExactRoot polynomial} {pieces : List (RawPiece n)} {chain : Chain pieces}
    (location : ExactRootJoin candidate chain) {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track)
    (input : Input.PositiveInput polynomial) (start : Nat) :
    PointComparison root ⟨(pieces.get location.leftIndex).stop, 0⟩ start :=
  PointComparison.prepare root input ⟨(pieces.get location.leftIndex).stop, 0⟩ start

set_option genInjectivity false in
/-- Point comparisons for every join of the original checked chain.

Each node retains the actual comparison at that join, including its paid
refinement or separation, and the tail retains all subsequent joins. -/
inductive TrackJoinScan {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) (start : Nat) :
    {pieces : List (RawPiece n)} → Chain pieces → Type 1 where
  /-- A single piece has no joins. -/
  | single {piece ordered hermitian} :
      TrackJoinScan root start (Chain.single (piece := piece) ordered hermitian)
  /-- Retain this join comparison and the complete checked tail. -/
  | cons {left right tail} {ordered hermitian bounds entries} {rest : Chain (right :: tail)}
      (comparison : PointComparison root ⟨left.stop, 0⟩ start)
      (remaining : TrackJoinScan root start rest) :
      TrackJoinScan root start (Chain.cons (piece := left) ordered hermitian bounds entries rest)

constructive_injectivity TrackJoinScan

/-- Compute and retain the original point comparison at every checked join. -/
@[expose] def Chain.scanTrackJoins {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track)
    (input : Input.PositiveInput polynomial) (start : Nat) :
    {pieces : List (RawPiece n)} → (chain : Chain pieces) → TrackJoinScan root start chain
  | _, .single _ _ => .single
  | _, .cons (piece := left) _ _ _ _ rest =>
      .cons (PointComparison.prepare root input ⟨left.stop, 0⟩ start)
        (scanTrackJoins root input start rest)

/-- Count all joins in the original checked chain. -/
@[expose] def Chain.joinCount {n : Nat} : {pieces : List (RawPiece n)} → Chain pieces → Nat
  | _, .single _ _ => 0
  | _, .cons _ _ _ _ rest => rest.joinCount + 1

/-- Count the comparisons retained by the original join scan. -/
@[expose] def TrackJoinScan.count {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat} :
    {pieces : List (RawPiece n)} → {chain : Chain pieces} → TrackJoinScan root start chain → Nat
  | _, _, .single => 0
  | _, _, .cons _ remaining => remaining.count + 1

/-- Every original join has exactly one retained comparison in the scan. -/
theorem TrackJoinScan.count_eq {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Chain pieces} (scan : TrackJoinScan root start chain) :
    scan.count = chain.joinCount := by
  induction scan with
  | single => rfl
  | cons _ _ previous => exact congrArg (fun count => count + 1) previous

set_option genInjectivity false in
/-- A scanned join matched to the original tracked root, retaining both incident indices. -/
structure TrackJoinMatch {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) (start : Nat)
    {pieces : List (RawPiece n)} (chain : Chain pieces) where
  /-- The actual coefficient root at the join. -/
  candidate : ExactRoot polynomial
  /-- Both original path incidences and their checked join. -/
  location : ExactRootJoin candidate chain
  /-- The computed comparison at that same original join. -/
  comparison : PointComparison root ⟨(pieces.get location.leftIndex).stop, 0⟩ start
  /-- The retained comparison actually identifies the original root channel. -/
  equal : comparison.scalar?.isSome = true

constructive_injectivity TrackJoinMatch

/-- Select the first matching join from the retained exhaustive scan.

A rejected comparison remains in the supplied scan; no join is removed from
that original scan when this view returns a match or no match. -/
@[expose] def TrackJoinScan.find? {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat} :
    {pieces : List (RawPiece n)} → {chain : Chain pieces} →
      TrackJoinScan root start chain → Option (TrackJoinMatch root start chain)
  | _, _, .single => none
  | _, _, .cons (left := left) comparison remaining =>
      if zero : polynomial.eval ⟨left.stop, 0⟩ = 0 then
        if same : comparison.scalar?.isSome = true then
          some ⟨⟨⟨left.stop, 0⟩, zero⟩, .here rfl, comparison, same⟩
        else
          remaining.find?.map fun found =>
            ⟨found.candidate, .later found.location, found.comparison, found.equal⟩
      else
        remaining.find?.map fun found =>
          ⟨found.candidate, .later found.location, found.comparison, found.equal⟩

/-- Every retained join comparison rejected the tracked root. -/
def TrackJoinScan.AllRejected {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat} :
    {pieces : List (RawPiece n)} → {chain : Chain pieces} → TrackJoinScan root start chain → Prop
  | _, _, .single => True
  | _, _, .cons comparison remaining => comparison.scalar?.isSome = false ∧ remaining.AllRejected

private theorem cofactor_eval_zero {polynomial : GaussianPolynomial} {point : Gaussian}
    (cofactor : Purelib.Polynomial.Dense.Gaussian.Squarefree.RootCofactor polynomial point) :
    polynomial.eval point = 0 := by
  have identity := Purelib.Polynomial.Dense.Gaussian.Factorization.Identity.eval_factorization
    cofactor.factorization point
  rw [Purelib.Polynomial.Dense.Gaussian.Linear.Translated.translatedCoordinate_eval,
    Purelib.Data.Gaussian.Basic.sub_self, Purelib.Data.Gaussian.Basic.zero_mul] at identity
  exact identity

/-- A scan with no match rejects every original join using its retained comparison. -/
theorem TrackJoinScan.allRejected_of_find_none {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Chain pieces} (scan : TrackJoinScan root start chain)
    (noneFound : scan.find? = none) : scan.AllRejected := by
  induction scan with
  | single => exact True.intro
  | @cons left right tail ordered hermitian bounds entries rest comparison remaining previous =>
    by_cases zero : polynomial.eval ⟨left.stop, 0⟩ = 0
    · by_cases same : comparison.scalar?.isSome = true
      · rw [TrackJoinScan.find?, dite_eq_left zero, dite_eq_left same] at noneFound
        cases noneFound
      · have rejected : comparison.scalar?.isSome = false := by
          cases result : comparison.scalar?.isSome with
          | false => rfl
          | true => exact (same result).elim
        have tailNone : remaining.find? = none := by
          rw [TrackJoinScan.find?, dite_eq_left zero, dite_eq_right same] at noneFound
          cases result : remaining.find? with
          | none => rfl
          | some found => rw [result] at noneFound; cases noneFound
        exact ⟨rejected, previous tailNone⟩
    · have rejected : comparison.scalar?.isSome = false := by
        cases comparison with
        | nonroot _ => rfl
        | root cofactor _ _ _ => exact (zero (cofactor_eval_zero cofactor)).elim
      have tailNone : remaining.find? = none := by
        rw [TrackJoinScan.find?, dite_eq_right zero] at noneFound
        cases result : remaining.find? with
        | none => rfl
        | some found => rw [result] at noneFound; cases noneFound
      exact ⟨rejected, previous tailNone⟩

/-- A retained comparison is either a polynomial nonroot or a separated polynomial root. -/
def TrackJoinScan.RejectedComparison {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {point : Gaussian} {start : Nat}
    (comparison : PointComparison root point start) : Prop :=
  match comparison with
  | .nonroot _ => True
  | .root _ _ _ (.distinct _) => True
  | .root _ _ _ (.equal _) => False

/-- An unsuccessful scalar readback identifies one of the two retained rejection branches. -/
theorem TrackJoinScan.rejectedComparison_of_false {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {point : Gaussian} {start : Nat}
    (comparison : PointComparison root point start) (rejected : comparison.scalar?.isSome = false) :
    RejectedComparison comparison := by
  cases comparison with
  | nonroot _ => exact True.intro
  | root _ _ _ outcome =>
    cases outcome with
    | distinct _ => exact True.intro
    | equal _ => cases rejected

/-- Every join in the original scan retains its actual nonroot or distinct-root branch. -/
def TrackJoinScan.AllSeparated {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat} :
    {pieces : List (RawPiece n)} → {chain : Chain pieces} → TrackJoinScan root start chain → Prop
  | _, _, .single => True
  | _, _, .cons comparison remaining => RejectedComparison comparison ∧ remaining.AllSeparated

/-- Convert every unsuccessful readback into its retained rejection branch. -/
theorem TrackJoinScan.allSeparated_of_allRejected {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Chain pieces} (scan : TrackJoinScan root start chain) :
    scan.AllRejected → scan.AllSeparated := by
  induction scan with
  | single => intro _; exact True.intro
  | cons comparison remaining previous =>
      intro rejected
      exact ⟨rejectedComparison_of_false comparison rejected.1, previous rejected.2⟩

/-- A scan returning no match retains a nonroot or distinct-root comparison at every join. -/
theorem TrackJoinScan.allSeparated_of_find_none {n : Nat} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Chain pieces} (scan : TrackJoinScan root start chain)
    (noneFound : scan.find? = none) : scan.AllSeparated :=
  scan.allSeparated_of_allRejected (scan.allRejected_of_find_none noneFound)

set_option genInjectivity false in
/-- An original root reading located in one piece of the original checked path.

The root certificate remains indexed by its original polynomial, ambient box
and shrinking track. The real geometric program is operationally compared
with that same root name, and every sample lies in the retained piece. -/
structure RootLocation {n : Nat} (pieces : List (RawPiece n))
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) where
  /-- The checked chain retains the original pieces and their joins. -/
  chain : Chain pieces
  /-- The index is into the original piece list. -/
  index : Fin pieces.length
  /-- The actual real sample program representing the retained root. -/
  source : GeometricApproximation
  /-- The original root name and real sample program agree operationally. -/
  agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed
  /-- Every retained sample is real. -/
  real : ∀ stage, (source.sample stage).im = 0
  /-- Every retained sample lies within the indexed original piece. -/
  bounds : ∀ stage, (pieces.get index).start ≤ (source.sample stage).re ∧
    (source.sample stage).re ≤ (pieces.get index).stop

constructive_injectivity RootLocation

/-- Read the original path piece selected by the retained index. -/
@[expose] def RootLocation.piece {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} (location : RootLocation pieces root) : RawPiece n :=
  pieces.get location.index

/-- Construct a root location from its original chain, index and same-root finite observations. -/
@[expose] def RootLocation.ofBounds {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} (chain : Chain pieces) (index : Fin pieces.length)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (bounds : ∀ stage, (pieces.get index).start ≤ (source.sample stage).re ∧
      (source.sample stage).re ≤ (pieces.get index).stop) : RootLocation pieces root :=
  ⟨chain, index, source, agreement, real, bounds⟩

/-- Find the first original piece strictly containing the displayed real box interval.

The bounded scan keeps its index in the original list. A box touching an
unresolved join without fitting either piece returns none. -/
@[expose] def findBoxPiece {n : Nat} : (pieces : List (RawPiece n)) → (box : Box) →
    Option {index : Fin pieces.length //
      (pieces.get index).start < box.xLower ∧ box.xUpper < (pieces.get index).stop}
  | [], _ => none
  | piece :: tail, box =>
      if fit : piece.start < box.xLower ∧ box.xUpper < piece.stop then
        some ⟨⟨0, Nat.zero_lt_succ _⟩, fit⟩
      else
        (findBoxPiece tail box).map fun found => ⟨found.val.succ, found.property⟩

/-- A strictly fitting original piece guarantees that the finite box scan finds a piece. -/
theorem findBoxPiece_complete {n : Nat} : ∀ (pieces : List (RawPiece n)) (box : Box)
    (index : Fin pieces.length),
    (pieces.get index).start < box.xLower → box.xUpper < (pieces.get index).stop →
      (findBoxPiece pieces box).isSome = true
  | [], _, index, _, _ => Fin.elim0 index
  | piece :: tail, box, index, lower, upper => by
      refine Purelib.Data.Fin.cases_induction ?_ (fun next => ?_) index lower upper
      · intro first last
        rw [findBoxPiece, dite_eq_left ⟨first, last⟩]
        rfl
      · intro first last
        by_cases head : piece.start < box.xLower ∧ box.xUpper < piece.stop
        · rw [findBoxPiece, dite_eq_left head]
          rfl
        · rw [findBoxPiece, dite_eq_right head]
          have tailFound := findBoxPiece_complete tail box next first last
          cases found : findBoxPiece tail box with
          | none => rw [found] at tailFound; cases tailFound
          | some candidate => rfl

/-- A cached root box inside a piece locates the original root using the actual selected tail.

The source's real coordinate must be the original cached root coordinate;
the original operational agreement and real-sample evidence are retained. -/
def RootLocation.fromBox {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (floor : Nat) (index : Fin pieces.length)
    (fit : (pieces.get index).start ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ (pieces.get index).stop) : RootLocation pieces root := by
  let stages := fun stage : Nat => floor + stage
  have above : ∀ stage, stage ≤ stages stage := fun stage => Nat.le_add_left stage floor
  let selected := source.selectStages stages above
  refine RootLocation.ofBounds chain index selected
    (agreement.trans (source.selectedStages_equivalent stages above).toNamed)
    (fun stage => by
      change ((source.selectStages stages above).sample stage).im = 0
      rw [GeometricApproximation.selectStages_sample]
      exact real (stages stage)) ?_
  intro stage
  have nested := state_refines_of_le track (Nat.le_add_right floor stage)
  rw [← root.stateAt_eq floor, ← root.stateAt_eq (floor + stage)] at nested
  have inside : (root.stateAt floor).box.Contains (root.approximation.sample (floor + stage)) := by
    rw [root.sample_stateAt (floor + stage)]
    exact nested.contains (root.stateAt (floor + stage)).box.contains_anchor
  change (pieces.get index).start ≤ ((source.selectStages stages above).sample stage).re ∧
    ((source.selectStages stages above).sample stage).re ≤ (pieces.get index).stop
  rw [GeometricApproximation.selectStages_sample, sameReal (floor + stage)]
  exact ⟨fit.1.trans inside.1, inside.2.1.trans fit.2⟩

/-- Read the original selected sample from a box-constructed root location. -/
theorem RootLocation.fromBox_sample {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (floor : Nat) (index : Fin pieces.length)
    (fit : (pieces.get index).start ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ (pieces.get index).stop) (stage : Nat) :
    ((RootLocation.fromBox root chain source agreement real sameReal floor index fit).source.sample stage) =
      source.sample (floor + stage) := by
  exact GeometricApproximation.selectStages_sample _ _ _ _

/-- A box-constructed root location retains the original piece index. -/
theorem RootLocation.fromBox_index {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (floor : Nat) (index : Fin pieces.length)
    (fit : (pieces.get index).start ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ (pieces.get index).stop) :
    (RootLocation.fromBox root chain source agreement real sameReal floor index fit).index = index := by
  unfold RootLocation.fromBox
  rfl

set_option genInjectivity false in
/-- The complete bounded scan of original cached root boxes through the original piece list.

Every failed stage retains its actual cached state and failed box scan. An
exhausted budget is unresolved, including boxes that straddle a join. -/
inductive RootLocation.Attempt {n : Nat} (pieces : List (RawPiece n))
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re) : Nat → Nat → Type where
  /-- No stage remains in the finite request. -/
  | exhausted {start} : Attempt pieces root chain source agreement real sameReal start 0
  /-- A cached stage fits an original piece and yields its actual location. -/
  | found {start budget} (current : WindingOneState polynomial ambient)
      (current_eq : current = root.stateAt start)
      (index : Fin pieces.length)
      (fit : (pieces.get index).start < (root.stateAt start).box.xLower ∧
        (root.stateAt start).box.xUpper < (pieces.get index).stop)
      (selection_eq : findBoxPiece pieces (root.stateAt start).box = some ⟨index, fit⟩)
      (location : RootLocation pieces root)
      (location_eq : location = RootLocation.fromBox root chain source agreement real sameReal start index
        ⟨fit.1.le, fit.2.le⟩) : Attempt pieces root chain source agreement real sameReal start (budget + 1)
  /-- This cached stage has no fitting piece; retain it and the remaining scan. -/
  | next {start budget} (current : WindingOneState polynomial ambient)
      (current_eq : current = root.stateAt start)
      (unresolved : findBoxPiece pieces current.box = none)
      (rest : Attempt pieces root chain source agreement real sameReal (start + 1) budget) :
      Attempt pieces root chain source agreement real sameReal start (budget + 1)

constructive_injectivity RootLocation.Attempt

/-- Execute the bounded original-cache and original-piece scan.

The request spends at most one original cache stage per unit of budget and
never interprets an unseparated or outside box as a successful location. -/
@[expose] def RootLocation.attempt {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re) :
    (start budget : Nat) → RootLocation.Attempt pieces root chain source agreement real sameReal start budget
  | _, 0 => .exhausted
  | start, budget + 1 =>
      let current := root.stateAt start
      match result : findBoxPiece pieces current.box with
      | some selected =>
          .found current rfl selected.val selected.property result
            (RootLocation.fromBox root chain source agreement real sameReal start selected.val
              ⟨selected.property.1.le, selected.property.2.le⟩) rfl
      | none =>
          .next current rfl result (RootLocation.attempt root chain source agreement real sameReal (start + 1) budget)

/-- Read the computed location, if the retained bounded scan found one. -/
@[expose] def RootLocation.Attempt.location {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re} :
    {start budget : Nat} → RootLocation.Attempt pieces root chain source agreement real sameReal start budget →
      Option (RootLocation pieces root)
  | _, _, .exhausted => none
  | _, _, .found _ _ _ _ _ location _ => some location
  | _, _, .next _ _ _ rest => rest.location

/-- Count the actual cache stages inspected by the retained bounded scan. -/
@[expose] def RootLocation.Attempt.spent {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re} :
    {start budget : Nat} → RootLocation.Attempt pieces root chain source agreement real sameReal start budget → Nat
  | _, _, .exhausted => 0
  | _, _, .found _ _ _ _ _ _ _ => 1
  | _, _, .next _ _ _ rest => rest.spent + 1

/-- The retained stage count never exceeds the requested finite budget. -/
theorem RootLocation.Attempt.spent_le {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re}
    {start budget : Nat} (result : RootLocation.Attempt pieces root chain source agreement real sameReal start budget) :
    result.spent ≤ budget := by
  induction result with
  | exhausted => exact Nat.le_refl 0
  | found => exact Nat.succ_le_succ (Nat.zero_le _)
  | next _ _ _ _ inductionHypothesis => exact Nat.succ_le_succ inductionHypothesis

/-- A fitting cached box within the requested stage range yields an actual returned location.

The scan may stop at an earlier fitting box. Its actual option readback is
proved to contain a location without selecting one by choice. -/
theorem RootLocation.Attempt.location_isSome_of_fit {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re}
    {start budget : Nat} (result : RootLocation.Attempt pieces root chain source agreement real sameReal start budget) :
    ∀ (stage : Nat), start ≤ stage → stage < start + budget → (index : Fin pieces.length) →
      (pieces.get index).start < (root.stateAt stage).box.xLower →
      (root.stateAt stage).box.xUpper < (pieces.get index).stop →
      result.location.isSome = true := by
  induction result with
  | exhausted =>
      intro stage lower upper index first last
      omega0
  | found current currentEq index fit selected location locationEq =>
      intro stage lower upper candidate first last
      rfl
  | @next startIndex budget current currentEq unresolved rest inductionHypothesis =>
      intro stage lower upper index first last
      by_cases atStart : stage = startIndex
      · subst stage
        have present := findBoxPiece_complete pieces (root.stateAt startIndex).box index first last
        rw [← currentEq, unresolved] at present
        cases present
      · apply inductionHypothesis stage (by omega0) (by omega0) index first last

/-- Retrieve the actual scan result when a requested cached box fits an original piece.

The returned equality connects the location to the same bounded attempt;
the first fitting stage can precede the displayed sufficient stage. -/
def RootLocation.Attempt.locationOfFit {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re}
    {start budget : Nat} (result : RootLocation.Attempt pieces root chain source agreement real sameReal start budget)
    (stage : Nat) (lower : start ≤ stage) (upper : stage < start + budget)
    (index : Fin pieces.length) (first : (pieces.get index).start < (root.stateAt stage).box.xLower)
    (last : (root.stateAt stage).box.xUpper < (pieces.get index).stop) :
    {location : RootLocation pieces root // result.location = some location} := by
  have available := result.location_isSome_of_fit stage lower upper index first last
  cases reading : result.location with
  | none => rw [reading] at available; cases available
  | some location => exact ⟨location, rfl⟩

/-- A later original cache box excludes any point separated from an earlier cache box. -/
theorem RootLocation.point_outside_of_separation {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track)
    {earlier later : Nat} (order : earlier ≤ later) (point : Gaussian)
    (separation : Rational.Box.SeparationCertificate
      (root.stateAt earlier).box (Rational.Box.Point.pointBox point)) :
    ¬ (root.stateAt later).box.Contains point := by
  intro inside
  have nested := state_refines_of_le track order
  rw [← root.stateAt_eq earlier, ← root.stateAt_eq later] at nested
  have lower := separation.lower (nested.contains inside)
    (Rational.Box.Point.pointBox_contains point)
  rw [Purelib.Data.Gaussian.Basic.sub_self, Purelib.Data.Gaussian.Norm.Basic.normSq_zero] at lower
  exact (not_le_of_gt (Purelib.Data.Rat.Fraction.Order.Arithmetic.pow_pos_direct separation.positive 2) lower)

/-- Two original endpoint separations make a real-axis cache box fit its overlapping piece.

The two separation certificates retain their original paid stages. The same
later cached box must meet the real axis and overlap the displayed piece;
these finite conditions determine the side of each retained separation. -/
theorem RootLocation.fit_of_separations {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (index : Fin pieces.length) {leftStage rightStage stage : Nat}
    (leftOrder : leftStage ≤ stage) (rightOrder : rightStage ≤ stage)
    (left : Rational.Box.SeparationCertificate (root.stateAt leftStage).box
      (Rational.Box.Point.pointBox ⟨(pieces.get index).start, 0⟩))
    (right : Rational.Box.SeparationCertificate (root.stateAt rightStage).box
      (Rational.Box.Point.pointBox ⟨(pieces.get index).stop, 0⟩))
    (axis : (root.stateAt stage).box.yLower ≤ 0 ∧ 0 ≤ (root.stateAt stage).box.yUpper)
    (overlap : (pieces.get index).start ≤ (root.stateAt stage).box.xUpper ∧
      (root.stateAt stage).box.xLower ≤ (pieces.get index).stop) :
    (pieces.get index).start < (root.stateAt stage).box.xLower ∧
      (root.stateAt stage).box.xUpper < (pieces.get index).stop := by
  have leftOutside := RootLocation.point_outside_of_separation root leftOrder ⟨(pieces.get index).start, 0⟩ left
  have rightOutside := RootLocation.point_outside_of_separation root rightOrder ⟨(pieces.get index).stop, 0⟩ right
  constructor
  · apply Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct
    intro opposite
    exact leftOutside ⟨opposite, overlap.1, axis.1, axis.2⟩
  · apply Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct
    intro opposite
    exact rightOutside ⟨overlap.2, opposite, axis.1, axis.2⟩

/-- A bounded attempt succeeds when its request covers the common retained separation stage.

The chosen stage is the maximum of the attempt start and the two original
certificate stages. No failed cache stage is discarded or recomputed. -/
theorem RootLocation.Attempt.location_isSome_of_separations {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re}
    {start budget : Nat} (result : RootLocation.Attempt pieces root chain source agreement real sameReal start budget)
    (index : Fin pieces.length) (leftStage rightStage : Nat)
    (left : Rational.Box.SeparationCertificate (root.stateAt leftStage).box
      (Rational.Box.Point.pointBox ⟨(pieces.get index).start, 0⟩))
    (right : Rational.Box.SeparationCertificate (root.stateAt rightStage).box
      (Rational.Box.Point.pointBox ⟨(pieces.get index).stop, 0⟩))
    (covers : max start (max leftStage rightStage) < start + budget)
    (axis : (root.stateAt (max start (max leftStage rightStage))).box.yLower ≤ 0 ∧
      0 ≤ (root.stateAt (max start (max leftStage rightStage))).box.yUpper)
    (overlap : (pieces.get index).start ≤ (root.stateAt (max start (max leftStage rightStage))).box.xUpper ∧
      (root.stateAt (max start (max leftStage rightStage))).box.xLower ≤ (pieces.get index).stop) :
    result.location.isSome = true := by
  let stage := max start (max leftStage rightStage)
  have leftOrder : leftStage ≤ stage :=
    (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have rightOrder : rightStage ≤ stage :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have fit := RootLocation.fit_of_separations root index leftOrder rightOrder left right axis overlap
  exact result.location_isSome_of_fit stage (Purelib.Data.Nat.Order.le_max_left _ _) covers index fit.1 fit.2

/-- Quantitative agreement with real samples forces every original root box to meet the real axis.

The displayed scale bounds the distance to the same real-coordinate samples.
For a box separated from the axis, a later original cached sample contradicts
the finite quarter-radius search and the nesting of the retained track. -/
theorem RootLocation.meetsAxis_of_realSamples {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track)
    (source : GeometricApproximation) (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (scale : Rational) (nonnegative : 0 ≤ scale)
    (close : ∀ stage, normSq (root.approximation.sample stage - source.sample stage) ≤
      quarterRadius scale stage)
    (floor : Nat) : (root.stateAt floor).box.yLower ≤ 0 ∧ 0 ≤ (root.stateAt floor).box.yUpper := by
  have noHeight (height : Rational) (positive : 0 < height)
      (separated : ∀ z, (root.stateAt floor).box.Contains z → height ≤ z.im ∨ height ≤ -z.im) : False := by
    let index := Purelib.Approximation.Rational.Geometric.Search.firstQuarterBelow scale floor (height ^ 2)
    have order : floor ≤ index :=
      Purelib.Approximation.Rational.Geometric.Search.firstQuarterBelow_ge scale floor (height ^ 2)
    have small := Purelib.Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate
      scale nonnegative floor (height ^ 2) (pow_pos_direct positive 2)
    have inside := root.sample_state_inside floor index order
    have bound := close index
    have projected : normSq (root.approximation.sample index - source.sample index) =
        (root.approximation.sample index).im ^ 2 := by
      change ((root.approximation.sample index).re - (source.sample index).re) ^ 2 +
        ((root.approximation.sample index).im - (source.sample index).im) ^ 2 = _
      rw [sameReal index, real index]
      ring1
    rw [projected] at bound
    have tooSmall : (root.approximation.sample index).im ^ 2 < height ^ 2 := bound.trans_lt small
    cases separated _ inside with
    | inl above => exact not_le_of_gt tooSmall (pow_le_pow_direct positive.le above 2)
    | inr below =>
      have lower := pow_le_pow_direct positive.le below 2
      have same : (-(root.approximation.sample index).im) ^ 2 =
          (root.approximation.sample index).im ^ 2 := by ring1
      rw [same] at lower
      exact not_le_of_gt tooSmall lower
  constructor
  · by_contra notBelow
    have positive : 0 < (root.stateAt floor).box.yLower := lt_of_not_ge_direct notBelow
    exact noHeight _ positive (fun _ inside => Or.inl inside.2.2.1)
  · by_contra notAbove
    have negative : (root.stateAt floor).box.yUpper < 0 := lt_of_not_ge_direct notAbove
    have positive : 0 < -(root.stateAt floor).box.yUpper := by
      have reverse := neg_lt_neg_direct negative
      rw [neg_zero] at reverse
      exact reverse
    exact noHeight _ positive (fun _ inside => Or.inr (neg_le_neg_direct inside.2.2.2))

/-- The actual cached sample places its box across any interval containing that sample. -/
theorem RootLocation.overlaps_of_sample {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (index : Fin pieces.length) (stage : Nat)
    (bounds : (pieces.get index).start ≤ (root.approximation.sample stage).re ∧
      (root.approximation.sample stage).re ≤ (pieces.get index).stop) :
    (pieces.get index).start ≤ (root.stateAt stage).box.xUpper ∧
      (root.stateAt stage).box.xLower ≤ (pieces.get index).stop := by
  have inside := root.sample_state_inside stage stage (Nat.le_refl stage)
  exact ⟨bounds.1.trans inside.2.1, inside.1.trans bounds.2⟩

/-- Retrieve the actual bounded scan result from paid endpoint separations and real-sample bounds.

The range bounds concern the original cached sample at the common paid stage.
The returned equality refers to the original attempt, which may have stopped
earlier; an insufficient request retains the ordinary unresolved outcome. -/
def RootLocation.Attempt.locationOfRealSeparations {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain pieces} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed}
    {real : ∀ stage, (source.sample stage).im = 0}
    {sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re}
    {start budget : Nat} (result : RootLocation.Attempt pieces root chain source agreement real sameReal start budget)
    (index : Fin pieces.length) (leftStage rightStage : Nat)
    (left : Rational.Box.SeparationCertificate (root.stateAt leftStage).box
      (Rational.Box.Point.pointBox ⟨(pieces.get index).start, 0⟩))
    (right : Rational.Box.SeparationCertificate (root.stateAt rightStage).box
      (Rational.Box.Point.pointBox ⟨(pieces.get index).stop, 0⟩))
    (covers : max start (max leftStage rightStage) < start + budget)
    (scale : Rational) (nonnegative : 0 ≤ scale)
    (close : ∀ stage, normSq (root.approximation.sample stage - source.sample stage) ≤
      quarterRadius scale stage)
    (bounds : (pieces.get index).start ≤
      (root.approximation.sample (max start (max leftStage rightStage))).re ∧
      (root.approximation.sample (max start (max leftStage rightStage))).re ≤ (pieces.get index).stop) :
    {location : RootLocation pieces root // result.location = some location} := by
  have success := result.location_isSome_of_separations index leftStage rightStage left right covers
    (RootLocation.meetsAxis_of_realSamples root source real sameReal scale nonnegative close _)
    (RootLocation.overlaps_of_sample root index _ bounds)
  cases reading : result.location with
  | none => rw [reading] at success; cases success
  | some location => exact ⟨location, rfl⟩

set_option genInjectivity false in
/-- The original squarefree track compared with both endpoints of its checked chain.

Each comparison retains its actual equality or separation outcome, including
the cofactor and paid refinement when present. The equations identify the
cached comparisons with the original preparation on the same track and input. -/
structure TrackEndpointComparisons {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (input : Input.PositiveInput polynomial)
    (chain : Chain (piece :: tail)) (start : Nat) where
  /-- The original first-endpoint comparison, prepared when requested. -/
  firstDelayed : Unit → PointComparison root ⟨piece.start, 0⟩ start
  /-- The delayed first comparison uses the original preparation. -/
  firstDelayed_eq : firstDelayed = fun _ => PointComparison.prepare root input ⟨piece.start, 0⟩ start
  /-- The original final-endpoint comparison, prepared when requested. -/
  lastDelayed : Unit → PointComparison root ⟨chain.lastPiece.stop, 0⟩ start
  /-- The delayed last comparison uses the original preparation. -/
  lastDelayed_eq : lastDelayed = fun _ => PointComparison.prepare root input ⟨chain.lastPiece.stop, 0⟩ start

constructive_injectivity TrackEndpointComparisons

/-- Prepare and retain the same original squarefree root comparison at each chain endpoint. -/
@[expose] def Chain.compareTrackEndpoints {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (chain : Chain (piece :: tail)) (root : CertifiedName track)
    (input : Input.PositiveInput polynomial) (start : Nat) :
    TrackEndpointComparisons root input chain start :=
  ⟨fun _ => PointComparison.prepare root input ⟨piece.start, 0⟩ start, rfl,
    fun _ => PointComparison.prepare root input ⟨chain.lastPiece.stop, 0⟩ start, rfl⟩

/-- Read the original first-endpoint comparison. -/
@[expose] def TrackEndpointComparisons.first {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :
    PointComparison root ⟨piece.start, 0⟩ start := comparisons.firstDelayed ()

/-- Read the original last-endpoint comparison. -/
@[expose] def TrackEndpointComparisons.last {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :
    PointComparison root ⟨chain.lastPiece.stop, 0⟩ start := comparisons.lastDelayed ()

/-- The first readback is the original endpoint comparison. -/
theorem TrackEndpointComparisons.first_eq {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :
    comparisons.first = PointComparison.prepare root input ⟨piece.start, 0⟩ start := by
  exact congrFun comparisons.firstDelayed_eq ()

/-- The last readback is the original endpoint comparison. -/
theorem TrackEndpointComparisons.last_eq {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :
    comparisons.last = PointComparison.prepare root input ⟨chain.lastPiece.stop, 0⟩ start := by
  exact congrFun comparisons.lastDelayed_eq ()

/-- Read the first exact scalar, avoiding a quantitative separation for a coefficient nonroot. -/
@[expose] def TrackEndpointComparisons.firstScalar? {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :=
  if polynomial.eval ⟨piece.start, 0⟩ = 0 then comparisons.first.scalar? else none

/-- Read the last exact scalar, avoiding a quantitative separation for a coefficient nonroot. -/
@[expose] def TrackEndpointComparisons.lastScalar? {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :=
  if polynomial.eval ⟨chain.lastPiece.stop, 0⟩ = 0 then comparisons.last.scalar? else none

/-- The fast first readback agrees with the complete original comparison. -/
theorem TrackEndpointComparisons.firstScalar?_eq {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :
    comparisons.firstScalar? = comparisons.first.scalar? := by
  unfold firstScalar?
  split
  · rfl
  · next nonzero =>
      rw [comparisons.first_eq]
      unfold PointComparison.prepare
      rw [dite_eq_right nonzero]
      rfl

/-- The fast last readback agrees with the complete original comparison. -/
theorem TrackEndpointComparisons.lastScalar?_eq {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {start : Nat} (comparisons : TrackEndpointComparisons root input chain start) :
    comparisons.lastScalar? = comparisons.last.scalar? := by
  unfold lastScalar?
  split
  · rfl
  · next nonzero =>
      rw [comparisons.last_eq]
      unfold PointComparison.prepare
      rw [dite_eq_right nonzero]
      rfl

/-- An exact first-endpoint readback retains that original endpoint coordinate. -/
theorem TrackEndpointComparisons.first_value {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial}
    {chain : Chain (piece :: tail)} {start : Nat} (comparisons : TrackEndpointComparisons root input chain start)
    {reading} (same : comparisons.first.scalar? = some reading) : reading.value = ⟨piece.start, 0⟩ := by
  cases comparison : comparisons.first with
  | nonroot _ => rw [comparison] at same; cases same
  | root _ _ _ outcome =>
    cases outcome with
    | distinct _ => rw [comparison] at same; cases same
    | equal _ => rw [comparison] at same; cases same; rfl

/-- An exact last-endpoint readback retains that original endpoint coordinate. -/
theorem TrackEndpointComparisons.last_value {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial}
    {chain : Chain (piece :: tail)} {start : Nat} (comparisons : TrackEndpointComparisons root input chain start)
    {reading} (same : comparisons.last.scalar? = some reading) : reading.value = ⟨chain.lastPiece.stop, 0⟩ := by
  cases comparison : comparisons.last with
  | nonroot _ => rw [comparison] at same; cases same
  | root _ _ _ outcome =>
    cases outcome with
    | distinct _ => rw [comparison] at same; cases same
    | equal _ => rw [comparison] at same; cases same; rfl

set_option genInjectivity false in
/-- The position of one original cached root box relative to the original chain endpoints.

The unresolved branch retains both failed strict comparisons. It includes
boxes touching an endpoint or overlapping the domain, and does not assert
that the root belongs to the domain. -/
inductive RootLocation.DomainCheck {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain (piece :: tail)) (stage : Nat) where
  /-- The original cached box is strictly before the original first endpoint. -/
  | before (current : WindingOneState polynomial ambient) (current_eq : current = root.stateAt stage)
      (separated : current.box.xUpper < piece.start)
  /-- The original cached box is strictly after the original last endpoint. -/
  | after (current : WindingOneState polynomial ambient) (current_eq : current = root.stateAt stage)
      (separated : chain.lastPiece.stop < current.box.xLower)
  /-- Neither strict outside test succeeded at this actual cache stage. -/
  | unresolved (current : WindingOneState polynomial ambient) (current_eq : current = root.stateAt stage)
      (notBefore : ¬ current.box.xUpper < piece.start)
      (notAfter : ¬ chain.lastPiece.stop < current.box.xLower)

constructive_injectivity RootLocation.DomainCheck

/-- Check one original cached box against the retained chain endpoints.

Both comparisons use the same cached state. Failure of either outside test
alone is not interpreted as a root location or an endpoint incidence. -/
@[expose] def RootLocation.checkDomain {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain (piece :: tail)) (stage : Nat) :
    RootLocation.DomainCheck root chain stage :=
  let current := root.stateAt stage
  if before : current.box.xUpper < piece.start then .before current rfl before
  else if after : chain.lastPiece.stop < current.box.xLower then .after current rfl after
  else .unresolved current rfl before after

/-- A before-domain cached box keeps every later original cache box before the chain. -/
theorem RootLocation.before_persists {n : Nat} {piece : RawPiece n}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {stage later : Nat}
    (order : stage ≤ later) (separated : (root.stateAt stage).box.xUpper < piece.start) :
    (root.stateAt later).box.xUpper < piece.start := by
  have nested := state_refines_of_le track order
  rw [← root.stateAt_eq stage, ← root.stateAt_eq later] at nested
  exact nested.2.1.trans_lt separated

/-- An after-domain cached box keeps every later original cache box after the chain. -/
theorem RootLocation.after_persists {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain (piece :: tail)) {stage later : Nat}
    (order : stage ≤ later) (separated : chain.lastPiece.stop < (root.stateAt stage).box.xLower) :
    chain.lastPiece.stop < (root.stateAt later).box.xLower := by
  have nested := state_refines_of_le track order
  rw [← root.stateAt_eq stage, ← root.stateAt_eq later] at nested
  exact separated.trans_le nested.1

/-- A retained before result excludes every later cached sample from the original domain. -/
theorem RootLocation.DomainCheck.before_sample {n : Nat} {piece : RawPiece n}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {stage : Nat}
    {current : WindingOneState polynomial ambient} (current_eq : current = root.stateAt stage)
    (separated : current.box.xUpper < piece.start) (later : Nat) (order : stage ≤ later) :
    (root.approximation.sample later).re < piece.start := by
  rw [current_eq] at separated
  have inside := root.sample_state_inside stage later order
  exact inside.2.1.trans_lt separated

/-- A retained after result excludes every later cached sample from the original domain. -/
theorem RootLocation.DomainCheck.after_sample {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain (piece :: tail)} {stage : Nat}
    {current : WindingOneState polynomial ambient} (current_eq : current = root.stateAt stage)
    (separated : chain.lastPiece.stop < current.box.xLower) (later : Nat) (order : stage ≤ later) :
    chain.lastPiece.stop < (root.approximation.sample later).re := by
  rw [current_eq] at separated
  have inside := root.sample_state_inside stage later order
  exact separated.trans_le inside.1

set_option genInjectivity false in
/-- A real sample program for an original tracked root, before selecting a path piece. -/
structure RootLocation.RealSource {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) where
  /-- The original real sample program. -/
  source : GeometricApproximation
  /-- Its channel agrees with the retained original root. -/
  agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed
  /-- Every displayed sample has zero imaginary coordinate. -/
  real : ∀ stage, (source.sample stage).im = 0
  /-- The real coordinate is read from the original cached sample. -/
  sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re

constructive_injectivity RootLocation.RealSource

/-- Project each original geometric root sample to its own real coordinate. -/
@[expose] def RootLocation.RealSource.projection {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) : GeometricApproximation where
  sample := fun index => Purelib.Data.Gaussian.Components.Projection.realPart (root.geometric.sample index)
  errorScale := root.geometric.errorScale
  errorScale_nonneg := root.geometric.errorScale_nonneg
  later_close := by
    intro earlier later order
    rw [← Purelib.Data.Gaussian.Components.Projection.realPart_sub]
    exact (Purelib.Data.Gaussian.Components.Projection.normSq_realPart_le _).trans (root.geometric.later_close order)
  centerBound := root.geometric.centerBound
  centerBound_nonneg := root.geometric.centerBound_nonneg
  sample_bounded := fun index =>
    (Purelib.Data.Gaussian.Components.Projection.normSq_realPart_le _).trans (root.geometric.sample_bounded index)

/-- Projection displacement is bounded by the same sample's conjugation displacement. -/
private theorem projection_distance_le_conjugate (value : Purelib.Data.Gaussian.Basic.Canonical) :
    normSq (value - Purelib.Data.Gaussian.Components.Projection.realPart value) ≤ normSq (value - value.conj) := by
  have nonnegative : (0 : Rational) ≤ 3 * value.im ^ 2 :=
    mul_nonneg_direct (by decide) (sq_nonneg_direct value.im)
  have bound := add_le_add_direct (le_refl (value.im ^ 2)) nonnegative
  change (value.re - value.re) ^ 2 + (value.im - 0) ^ 2 ≤
    (value.re - value.re) ^ 2 + (value.im - -value.im) ^ 2
  calc
    _ = value.im ^ 2 := by ring1
    _ = value.im ^ 2 + 0 := by ring1
    _ ≤ value.im ^ 2 + 3 * value.im ^ 2 := bound
    _ = _ := by ring1

/-- Build a same-sample real source from a retained positive-gap quadratic region.

The comparison uses only the original track's residual and its selected
finite tail. The returned samples keep the original real coordinate at every
stage, including stages before the retained region's floor. -/
def RootLocation.RealSource.ofQuadraticRegion {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) {parameter : Rational}
    {floor : Nat} {box : Box}
    (region : Purelib.Polynomial.Approximation.Gaussian.Residual.QuadraticRegion
      root.residualCertificate parameter floor box) : RootLocation.RealSource root := by
  let projection := RootLocation.RealSource.projection root
  let stages := fun index : Nat => floor + index
  have stages_ge : ∀ index, index ≤ stages index := fun index => Nat.le_add_left index floor
  have close : ∀ index,
      normSq ((root.geometric.selectStages stages stages_ge).sample index -
        (projection.selectStages stages stages_ge).sample index) ≤
        quarterRadius region.scale index := by
    intro index
    rw [GeometricApproximation.selectStages_sample, GeometricApproximation.selectStages_sample]
    have pointwise := projection_distance_le_conjugate (root.geometric.sample (stages index))
    have residual := region.bound (stages index) (Nat.le_add_right floor index)
    change normSq (root.geometric.sample (stages index) - (root.geometric.sample (stages index)).conj) ≤ _ at residual
    exact pointwise.trans (residual.trans
      (quarterRadius_antitone
        region.scale_nonnegative (stages_ge index)))
  have selected := (root.geometric.selectStages stages stages_ge).equivalentOfSamplesClose
    (projection.selectStages stages stages_ge) region.scale region.scale_nonnegative close
  have equivalent := (root.geometric.selectedStages_equivalent stages stages_ge).trans
    (selected.trans (projection.selectedStages_equivalent stages stages_ge).symm)
  exact ⟨projection, root.geometric_agrees.trans equivalent.toNamed, (fun _ => rfl), (fun _ => rfl)⟩

set_option genInjectivity false in
/-- An original real-source interior scan and its exact execution equation. -/
structure RootLocation.InteriorScan {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (start budget : Nat) where
  /-- The same real source used by the interior attempt. -/
  source : RootLocation.RealSource root
  /-- The retained bounded attempt, including unresolved stages and its budget. -/
  attempt : RootLocation.Attempt pieces root chain source.source source.agreement source.real source.sameReal
    start budget
  /-- The retained attempt is the original execution on the same inputs. -/
  attempt_eq : attempt = RootLocation.attempt root chain source.source source.agreement source.real source.sameReal
    start budget

constructive_injectivity RootLocation.InteriorScan

/-- Execute the original bounded interior attempt for this real source. -/
@[expose] def RootLocation.RealSource.scan {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} (source : RootLocation.RealSource root) (chain : Chain pieces)
    (start budget : Nat) : RootLocation.InteriorScan root chain start budget :=
  ⟨source, RootLocation.attempt root chain source.source source.agreement source.real source.sameReal start budget, rfl⟩

section
variable {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
  {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}

set_option genInjectivity false in
/-- Construction-equation laws for `RootLocation.ClassificationCache`. -/
structure RootLocation.ClassificationCacheLaws
    (root : CertifiedName track) (input : Input.PositiveInput polynomial) (chain : Chain (piece :: tail))
    (source : Option (RootLocation.RealSource root)) (start budget : Nat)
    (endpoints : TrackEndpointComparisons root input chain start)
    (joins : TrackJoinScan root start chain)
    (domain : RootLocation.DomainCheck root chain start)
    (interior : Option (RootLocation.InteriorScan root chain start budget)) : Prop where
  /-- The endpoint pair is the original computed pair. -/
  endpoints_eq : endpoints = chain.compareTrackEndpoints root input start
  /-- The join scan is the original computed scan. -/
  joins_eq : joins = chain.scanTrackJoins root input start
  /-- The domain check is the original computed check. -/
  domain_eq : domain = RootLocation.checkDomain root chain start
  /-- The optional scan consumes exactly the supplied real source. -/
  interior_eq : interior = source.map (fun value => value.scan chain start budget)

set_option genInjectivity false in
/-- Same-owner cached evidence for classifying one tracked root against a checked path.

The optional interior scan is present only when a real sample program was
supplied. Absence does not certify that the root is nonreal. -/
structure RootLocation.ClassificationCache
    (root : CertifiedName track) (input : Input.PositiveInput polynomial) (chain : Chain (piece :: tail))
    (source : Option (RootLocation.RealSource root)) (start budget : Nat) where
  /-- The two actual endpoint comparisons. -/
  endpoints : TrackEndpointComparisons root input chain start
  /-- Every original join comparison. -/
  joins : TrackJoinScan root start chain
  /-- The actual outside-domain check at the original start stage. -/
  domain : RootLocation.DomainCheck root chain start
  /-- The actual bounded interior scan, if a real source was supplied. -/
  interior : Option (RootLocation.InteriorScan root chain start budget)
  /-- Construction-equation laws. -/
  laws : RootLocation.ClassificationCacheLaws root input chain source start budget endpoints joins domain interior

constructive_injectivity RootLocation.ClassificationCache

/-- The endpoint pair is the original computed pair. -/
theorem RootLocation.ClassificationCache.endpoints_eq
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget) :
    cache.endpoints = chain.compareTrackEndpoints root input start :=
  cache.laws.endpoints_eq

/-- The join scan is the original computed scan. -/
theorem RootLocation.ClassificationCache.joins_eq
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget) :
    cache.joins = chain.scanTrackJoins root input start :=
  cache.laws.joins_eq

/-- The domain check is the original computed check. -/
theorem RootLocation.ClassificationCache.domain_eq
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget) :
    cache.domain = RootLocation.checkDomain root chain start :=
  cache.laws.domain_eq

/-- The optional scan consumes exactly the supplied real source. -/
theorem RootLocation.ClassificationCache.interior_eq
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget) :
    cache.interior = source.map (fun value => value.scan chain start budget) :=
  cache.laws.interior_eq

/-- Compute each original classification input once, retaining its exact construction equation. -/
@[expose] def RootLocation.prepareClassification
    (root : CertifiedName track) (input : Input.PositiveInput polynomial) (chain : Chain (piece :: tail))
    (source : Option (RootLocation.RealSource root)) (start budget : Nat) :
    RootLocation.ClassificationCache root input chain source start budget :=
  ⟨chain.compareTrackEndpoints root input start, chain.scanTrackJoins root input start,
    RootLocation.checkDomain root chain start, source.map (fun value => value.scan chain start budget),
    ⟨rfl, rfl, rfl, rfl⟩⟩

end

/-- Read the original cached state retained by any domain-check branch. -/
@[expose] def RootLocation.DomainCheck.current {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain (piece :: tail)} {stage : Nat} :
    RootLocation.DomainCheck root chain stage → WindingOneState polynomial ambient
  | .before current _ _ => current
  | .after current _ _ => current
  | .unresolved current _ _ _ => current

/-- The domain-check state is the same original cached state. -/
theorem RootLocation.DomainCheck.current_eq {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain (piece :: tail)} {stage : Nat}
    (result : RootLocation.DomainCheck root chain stage) : result.current = root.stateAt stage := by
  cases result with
  | before _ same _ => exact same
  | after _ same _ => exact same
  | unresolved _ same _ _ => exact same

/-- Whether a domain check retained an unresolved original box. -/
@[expose] def RootLocation.DomainCheck.IsUnresolved {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {chain : Chain (piece :: tail)} {stage : Nat} :
    RootLocation.DomainCheck root chain stage → Prop
  | .unresolved _ _ _ _ => True
  | _ => False

set_option genInjectivity false in
/-- A classification branch tied to the exact original cached attempts.

Endpoint, join and interior results retain equations to the actual cached
readbacks. A nonreal or outside result uses the same original domain-check
state. An unresolved result retains every cache and its failed selections. -/
inductive RootLocation.Classification {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget) : Type 1 where
  /-- The retained original box lies strictly above the real axis. -/
  | above (separated : 0 < cache.domain.current.box.yLower)
  /-- The retained original box lies strictly below the real axis. -/
  | below (separated : cache.domain.current.box.yUpper < 0)
  /-- The original root channel equals the first endpoint. -/
  | first (reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar root.value)
      (same : cache.endpoints.first.scalar? = some reading)
  /-- The original root channel equals the last endpoint. -/
  | last (reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar root.value)
      (same : cache.endpoints.last.scalar? = some reading)
  /-- The original root channel matches a retained original join. -/
  | join (found : TrackJoinMatch root start chain) (same : cache.joins.find? = some found)
  /-- The original box lies strictly before the chain. -/
  | before (current : WindingOneState polynomial ambient) (same : current = root.stateAt start)
      (separated : current.box.xUpper < piece.start) (selected : cache.domain = .before current same separated)
  /-- The original box lies strictly after the chain. -/
  | after (current : WindingOneState polynomial ambient) (same : current = root.stateAt start)
      (separated : chain.lastPiece.stop < current.box.xLower) (selected : cache.domain = .after current same separated)
  /-- The bounded interior scan returned this actual location. -/
  | interior (scan : RootLocation.InteriorScan root chain start budget) (selected : cache.interior = some scan)
      (location : RootLocation (piece :: tail) root) (found : scan.attempt.location = some location)
  /-- Neither endpoint, join, domain exclusion nor available interior scan resolved the root. -/
  | unresolved (notAbove : ¬ 0 < cache.domain.current.box.yLower)
      (notBelow : ¬ cache.domain.current.box.yUpper < 0)
      (firstNone : cache.endpoints.first.scalar? = none) (lastNone : cache.endpoints.last.scalar? = none)
      (joinNone : cache.joins.find? = none)
      (domainUnresolved : cache.domain.IsUnresolved)
      (interiorNone : cache.interior.bind (fun scan => scan.attempt.location) = none)

constructive_injectivity RootLocation.Classification

/-- Classify the cached original root evidence without discarding any unresolved attempt. -/
@[expose] def RootLocation.ClassificationCache.classify {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget) :
    RootLocation.Classification cache := by
  if above : 0 < cache.domain.current.box.yLower then exact .above above
  else if below : cache.domain.current.box.yUpper < 0 then exact .below below
  else
    match firstFast : cache.endpoints.firstScalar? with
    | some reading => exact .first reading (cache.endpoints.firstScalar?_eq.symm.trans firstFast)
    | none =>
      have first : cache.endpoints.first.scalar? = none := cache.endpoints.firstScalar?_eq.symm.trans firstFast
      match lastFast : cache.endpoints.lastScalar? with
      | some reading => exact .last reading (cache.endpoints.lastScalar?_eq.symm.trans lastFast)
      | none =>
        have last : cache.endpoints.last.scalar? = none := cache.endpoints.lastScalar?_eq.symm.trans lastFast
        match joined : cache.joins.find? with
        | some found => exact .join found joined
        | none =>
          match domain : cache.domain with
          | .before current same separated => exact .before current same separated domain
          | .after current same separated => exact .after current same separated domain
          | .unresolved _ _ _ _ =>
            match inside : cache.interior with
            | none =>
              refine .unresolved above below first last joined ?_ ?_
              · rw [domain]; exact True.intro
              · rw [inside]; rfl
            | some scan =>
              match found : scan.attempt.location with
              | some location => exact .interior scan inside location found
              | none =>
                refine .unresolved above below first last joined ?_ ?_
                · rw [domain]; exact True.intro
                · rw [inside]; exact found

/-- Compute a same-owner classification together with all retained original attempts. -/
@[expose] def RootLocation.classify {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (input : Input.PositiveInput polynomial) (chain : Chain (piece :: tail))
    (source : Option (RootLocation.RealSource root)) (start budget : Nat) :
    (cache : RootLocation.ClassificationCache root input chain source start budget) ×
      RootLocation.Classification cache :=
  let cache := RootLocation.prepareClassification root input chain source start budget
  ⟨cache, cache.classify⟩

/-- A retained above-axis box keeps all later original samples above its positive lower bound. -/
theorem RootLocation.ClassificationCache.above_sample {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (separated : 0 < cache.domain.current.box.yLower) (later : Nat) (order : start ≤ later) :
    0 < (root.approximation.sample later).im := by
  have inside := root.sample_state_inside start later order
  have lower : cache.domain.current.box.yLower ≤ (root.approximation.sample later).im := by
    rw [RootLocation.DomainCheck.current_eq]
    exact inside.2.2.1
  exact separated.trans_le lower

/-- A retained below-axis box keeps all later original samples below its negative upper bound. -/
theorem RootLocation.ClassificationCache.below_sample {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (separated : cache.domain.current.box.yUpper < 0) (later : Nat) (order : start ≤ later) :
    (root.approximation.sample later).im < 0 := by
  have inside := root.sample_state_inside start later order
  have upper : (root.approximation.sample later).im ≤ cache.domain.current.box.yUpper := by
    rw [RootLocation.DomainCheck.current_eq]
    exact inside.2.2.2
  exact upper.trans_lt separated

/-- A strictly above-axis original box selects the actual above-axis branch. -/
theorem RootLocation.ClassificationCache.classify_above {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (separated : 0 < cache.domain.current.box.yLower) : cache.classify = .above separated := by
  unfold RootLocation.ClassificationCache.classify
  rw [dite_eq_left separated]

/-- A strictly below-axis original box selects the actual below-axis branch. -/
theorem RootLocation.ClassificationCache.classify_below {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (notAbove : ¬ 0 < cache.domain.current.box.yLower) (separated : cache.domain.current.box.yUpper < 0) :
    cache.classify = .below separated := by
  unfold RootLocation.ClassificationCache.classify
  rw [dite_eq_right notAbove, dite_eq_left separated]

/-- A first-endpoint match is the actual selected branch when the cached box meets the real axis. -/
theorem RootLocation.ClassificationCache.classify_first {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (notAbove : ¬ 0 < cache.domain.current.box.yLower) (notBelow : ¬ cache.domain.current.box.yUpper < 0)
    (reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar root.value)
    (same : cache.endpoints.first.scalar? = some reading) : cache.classify = .first reading same := by
  unfold RootLocation.ClassificationCache.classify
  simp only [dite_eq_right notAbove, dite_eq_right notBelow]
  split
  next found selected =>
    have selectedOriginal := cache.endpoints.firstScalar?_eq.symm.trans selected
    have equal : found = reading := Option.some.inj (selectedOriginal.symm.trans same)
    cases equal
    rfl
  next selected =>
    have selectedOriginal := cache.endpoints.firstScalar?_eq.symm.trans selected
    rw [selectedOriginal] at same
    cases same

/-- A last-endpoint match is selected after the first endpoint was rejected. -/
theorem RootLocation.ClassificationCache.classify_last {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (notAbove : ¬ 0 < cache.domain.current.box.yLower) (notBelow : ¬ cache.domain.current.box.yUpper < 0)
    (firstNone : cache.endpoints.first.scalar? = none)
    (reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar root.value)
    (same : cache.endpoints.last.scalar? = some reading) : cache.classify = .last reading same := by
  unfold RootLocation.ClassificationCache.classify
  simp only [dite_eq_right notAbove, dite_eq_right notBelow]
  split
  next found selected =>
    have selectedOriginal := cache.endpoints.firstScalar?_eq.symm.trans selected
    rw [selectedOriginal] at firstNone
    cases firstNone
  next selected =>
    split
    next found selectedLast =>
      have selectedOriginal := cache.endpoints.lastScalar?_eq.symm.trans selectedLast
      have equal : found = reading := Option.some.inj (selectedOriginal.symm.trans same)
      cases equal
      rfl
    next selectedLast =>
      have selectedOriginal := cache.endpoints.lastScalar?_eq.symm.trans selectedLast
      rw [selectedOriginal] at same
      cases same

/-- Failed cached selections produce the actual unresolved classification. -/
theorem RootLocation.ClassificationCache.classify_unresolved {n : Nat} {piece : RawPiece n}
    {tail : List (RawPiece n)} {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} {root : CertifiedName track}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {source : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain source start budget)
    (notAbove : ¬ 0 < cache.domain.current.box.yLower) (notBelow : ¬ cache.domain.current.box.yUpper < 0)
    (firstNone : cache.endpoints.first.scalar? = none) (lastNone : cache.endpoints.last.scalar? = none)
    (joinNone : cache.joins.find? = none)
    (domainUnresolved : cache.domain.IsUnresolved)
    (interiorNone : cache.interior.bind (fun scan => scan.attempt.location) = none) :
    cache.classify = .unresolved notAbove notBelow firstNone lastNone joinNone domainUnresolved interiorNone := by
  unfold RootLocation.ClassificationCache.classify
  simp only [dite_eq_right notAbove, dite_eq_right notBelow]
  split
  next found selected =>
    have selectedOriginal := cache.endpoints.firstScalar?_eq.symm.trans selected
    rw [selectedOriginal] at firstNone
    cases firstNone
  next selected =>
    split
    next found selectedLast =>
      have selectedOriginal := cache.endpoints.lastScalar?_eq.symm.trans selectedLast
      rw [selectedOriginal] at lastNone
      cases lastNone
    next selectedLast =>
      split
      next found selectedJoin => rw [selectedJoin] at joinNone; cases joinNone
      next selectedJoin =>
        split
        next current same separated selectedDomain => rw [selectedDomain] at domainUnresolved; cases domainUnresolved
        next current same separated selectedDomain => rw [selectedDomain] at domainUnresolved; cases domainUnresolved
        next current same notBefore notAfter selectedDomain =>
          split
          next selectedInterior => rfl
          next scan selectedInterior =>
            split
            next location selectedLocation =>
              rw [selectedInterior] at interiorNone
              change scan.attempt.location = none at interiorNone
              rw [selectedLocation] at interiorNone
              cases interiorNone
            next selectedLocation => rfl

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
