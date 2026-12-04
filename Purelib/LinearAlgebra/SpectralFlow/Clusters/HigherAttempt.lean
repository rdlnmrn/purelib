module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherInventory
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Cached higher-factor classification and assignment attempts. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : RationalSpectrum piece t)
variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
variable (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
variable (branch : (factors.get factor).result = .higher boxes degree)
variable {target : Box} {count : Nat}
variable (output : Exact.Basic.Output (factors.get factor).entry.part.polynomial target count)
variable (cache : CoherentRoot.Family output.tracks)
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (entries : List (IndexedRectangleAttempt spectrum output.support budget))
variable (actual : entries = rectangleInventory spectrum output.support budget)

/-- One indexed classification for each original root of a higher factor. -/
abbrev HigherFactorRow := List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
  HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
    output cache positive budget entries index)

set_option genInjectivity false in
/-- A higher-factor attempt retains its exact assignment and classification caches.

The equations identify the stored values with the actual finite procedures.
The cached owner-map outcome keeps the same assignment cache on every branch.
-/
structure HigherFactorAttempt where
  /-- The assignments attempted for the original local root family. -/
  attempts : CoherentRoot.Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
    boxes.isolation ((higherReadback spectrum preprocessing factors nonempty pairwise observed factor).higherFamily
      boxes degree branch) positive cache
  /-- The assignments are the actual prepared cache. -/
  attempts_eq : attempts = CoherentRoot.Reambient.AttemptCache.prepare
    ⟨(factors.get factor).entry.part.squarefree, degree⟩ boxes.isolation
    ((higherReadback spectrum preprocessing factors nonempty pairwise observed factor).higherFamily
      boxes degree branch) positive cache
  /-- The complete original-indexed classification row. -/
  row : HigherFactorRow spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
    output cache positive budget entries
  /-- The row is computed from the same retained scans. -/
  row_eq : row = higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch output cache positive budget entries actual
  /-- The owner-map outcome is computed from the retained assignments. -/
  ownerMap : CoherentRoot.Reambient.OwnerMapAttempt attempts
  /-- The retained map is the outcome of the original cache traversal. -/
  ownerMap_eq : ownerMap = CoherentRoot.Reambient.ownerMap attempts

constructive_injectivity HigherFactorAttempt

/-- Assemble a higher-factor attempt from its already retained finite caches. -/
def HigherFactorAttempt.ofCaches
    (attempts : CoherentRoot.Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      boxes.isolation ((higherReadback spectrum preprocessing factors nonempty pairwise observed factor).higherFamily
        boxes degree branch) positive cache)
    (attemptsEq : attempts = CoherentRoot.Reambient.AttemptCache.prepare
      ⟨(factors.get factor).entry.part.squarefree, degree⟩ boxes.isolation
      ((higherReadback spectrum preprocessing factors nonempty pairwise observed factor).higherFamily
        boxes degree branch) positive cache)
    (row : HigherFactorRow spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries)
    (rowEq : row = higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch output cache positive budget entries actual)
    (ownerMap : CoherentRoot.Reambient.OwnerMapAttempt attempts)
    (ownerMapEq : ownerMap = CoherentRoot.Reambient.ownerMap attempts) :
    HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual :=
  ⟨attempts, attemptsEq, row, rowEq, ownerMap, ownerMapEq⟩

/-- Prepare a higher-factor row and map from the supplied original scan and local isolation caches. -/
@[expose] def prepareHigherFactor : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed
    factor boxes degree branch output cache positive budget entries actual := by
  let attempts := CoherentRoot.Reambient.AttemptCache.prepare
    ⟨(factors.get factor).entry.part.squarefree, degree⟩ boxes.isolation
    ((higherReadback spectrum preprocessing factors nonempty pairwise observed factor).higherFamily
      boxes degree branch) positive cache
  let row := higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch output cache positive budget entries actual
  exact ⟨attempts, rfl, row, rfl, CoherentRoot.Reambient.ownerMap attempts, rfl⟩

/-- Read every unresolved original index from the retained higher-factor row. -/
@[expose] def HigherFactorAttempt.unresolved
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual) : List (Fin (factors.get factor).entry.part.polynomial.natDegree) :=
  higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
    output cache positive budget entries attempt.row

/-- Read the inside assignments from the retained higher-factor row. -/
@[expose] def HigherFactorAttempt.inside
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual) :
    List (Fin (factors.get factor).entry.part.polynomial.natDegree × Fin output.tracks.length) :=
  higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
    output cache positive budget entries attempt.row

/-- Read all local indices whose actual cached assignments did not complete. -/
@[expose] def HigherFactorAttempt.unresolvedAssignments
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual) : List (Fin output.tracks.length) :=
  (List.ofFn fun index : Fin output.tracks.length => index).filter fun index =>
    (CoherentRoot.Reambient.assignedOwner (attempt.attempts.get index)).isNone

/-- The unresolved assignment list identifies exactly the failed cached readings. -/
theorem HigherFactorAttempt.mem_unresolvedAssignments
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual) (index : Fin output.tracks.length) :
    index ∈ attempt.unresolvedAssignments ↔
      CoherentRoot.Reambient.assignedOwner (attempt.attempts.get index) = none := by
  constructor
  · intro member
    have selected := (List.Filter.mem_filter.mp member).2
    cases reading : CoherentRoot.Reambient.assignedOwner (attempt.attempts.get index) with
    | none => rfl
    | some value =>
      rw [reading] at selected
      cases selected
  · intro reading
    apply List.Filter.mem_filter.mpr
    constructor
    · exact List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
    · rw [reading]
      rfl

set_option genInjectivity false in
/-- A higher-factor result keeps either a completed map or the actual unresolved evidence. -/
inductive HigherFactorOutcome
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual) where
  /-- Both the cached assignment map and every original scan resolved. -/
  | complete (owner : Fin output.tracks.length → Fin boxes.isolation.tracks.length)
      (readback : ∀ index, CoherentRoot.Reambient.assignedOwner (attempt.attempts.get index) = some (owner index))
      (resolved : attempt.unresolved = [])
  /-- The retained map found a local assignment that did not complete. -/
  | mapUnresolved (index : Fin output.tracks.length)
      (failure : CoherentRoot.Reambient.assignedOwner (attempt.attempts.get index) = none)
  /-- At least one original scan remains unresolved. -/
  | scansUnresolved (failure : attempt.unresolved ≠ [])

constructive_injectivity HigherFactorOutcome

/-- Classify the retained caches without dropping failed assignments or unresolved scans. -/
@[expose] def HigherFactorAttempt.outcome
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual) :
    HigherFactorOutcome spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual attempt := by
  cases result : attempt.ownerMap with
  | unresolved index failure => exact .mapUnresolved index failure
  | complete owner readback =>
    if resolved : attempt.unresolved = [] then exact .complete owner readback resolved
    else exact .scansUnresolved resolved

/-- A completed higher-factor attempt counts the original factor's raw winding.

The region and output retain the same support and computed count. Resolution
concerns the stored row and the stored assignment cache, not a supplied winding equality.
-/
theorem HigherFactorAttempt.winding
    (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output cache positive budget entries actual)
    (initial : Purelib.Polynomial.Clearance.Box.Region.ClearRegion
      (factors.get factor).entry.part.polynomial target)
    (sameCount : count = Exact.Divisibility.regionCount initial) (supportEq : output.support = initial.box)
    (supported : ∀ index, (output.tracks.get index).initial.box.Refines output.support)
    (owner : Fin output.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, CoherentRoot.Reambient.assignedOwner (attempt.attempts.get index) = some (owner index))
    (resolved : attempt.unresolved = []) :
    Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
        (factors.get factor).entry.part.polynomial output.support = 4 * (attempt.inside.length : Int) := by
  have resolvedRow : higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch output cache positive budget entries
      (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        output cache positive budget entries actual) = [] := by
    rw [← attempt.row_eq]
    exact resolved
  have countRow := higherOwnerInside_length spectrum preprocessing factors nonempty pairwise observed factor boxes
    degree branch output cache positive budget entries actual supported attempt.attempts owner readback resolvedRow
  have countEq : Exact.Divisibility.regionCount initial = attempt.inside.length := by
    rw [HigherFactorAttempt.inside, attempt.row_eq, countRow, output.tracks_length]
    exact sameCount.symm
  calc
    _ = Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
        (factors.get factor).entry.part.polynomial initial.box :=
      congrArg (Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
        (factors.get factor).entry.part.polynomial) supportEq
    _ = 4 * (Exact.Divisibility.regionCount initial : Int) :=
      Exact.Divisibility.regionCount_spec degree (factors.get factor).entry.part.squarefree
        (boxes.elimination (Nat.lt_of_lt_of_le (by decide) degree)) initial
    _ = _ := congrArg (fun value : Nat => 4 * (value : Int)) countEq

end Purelib.LinearAlgebra.SpectralFlow.Clusters
