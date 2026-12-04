module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.FactorWinding
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.LinearWinding
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherAttempt
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! Source-cleared factor attempts for spectral cluster counting. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Polynomial
open Dense.Gaussian.Squarefree.Decomposition
open Clearance.Box.Boundary.Basic (BoundaryClearance)

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : RationalSpectrum piece t)
variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (target : Box) (proper : target.Proper)
variable (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target)
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (entries : List (IndexedRectangleAttempt spectrum target budget))
variable (actual : entries = rectangleInventory spectrum target budget)
variable (factor : Fin factors.length)

/-- The original factor's clear region on the source characteristic contour. -/
@[expose] def sourceFactorRegion : Clearance.Box.Region.ClearRegion (factors.get factor).entry.part.polynomial target :=
  ⟨target, Box.refines_refl target, proper,
    spectrumFactorClearance spectrum preprocessing factors nonempty pairwise observed clearance factor⟩

set_option genInjectivity false in
/-- One source-cleared factor attempt with its original index and cached data.

The linear branch retains the actual scan count. The higher branch retains
its clear region, local isolation, root cache, same original scans and the
computed higher-factor attempt. Neither branch assumes a winding equality.
-/
inductive SourceFactorAttempt where
  /-- The unique linear root uses its original retained rectangle scan. -/
  | linear (root : Dense.Gaussian.Roots.Certificate.ExactRoot (factors.get factor).entry.part.polynomial)
      (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
      (branch : (factors.get factor).result = .linear root degree)
      (count : Option Nat)
      (countEq : count = linearInventoryCount spectrum preprocessing factors nonempty pairwise observed factor degree
        target budget entries actual)
  /-- A higher factor uses its original source-clear contour and local isolation. -/
  | higher (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
      (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
      (branch : (factors.get factor).result = .higher boxes degree)
      (region : Clearance.Box.Region.ClearRegion (factors.get factor).entry.part.polynomial target)
      (regionEq : region = sourceFactorRegion spectrum preprocessing factors nonempty pairwise observed
        target proper clearance factor)
      (output : Exact.Basic.Output (factors.get factor).entry.part.polynomial target
        (Exact.Divisibility.regionCount region))
      (outputEq : output = Exact.Divisibility.isolateRegion degree (factors.get factor).entry.part.squarefree
        (boxes.elimination (Nat.lt_of_lt_of_le (by decide) degree)) region)
      (supportEq : output.support = target)
      (cache : CoherentRoot.Family output.tracks)
      (cacheEq : cache = CoherentRoot.Family.ofTracks (Nat.lt_of_lt_of_le (by decide) degree) output.tracks)
      (scans : List (IndexedRectangleAttempt spectrum output.support budget))
      (scansEq : supportEq ▸ scans = entries)
      (scansActual : scans = rectangleInventory spectrum output.support budget)
      (attempt : HigherFactorAttempt spectrum preprocessing factors nonempty pairwise observed factor boxes degree
        branch output cache positive budget scans scansActual)

/-- Construct a factor attempt from the original source clearance and retained scans. -/
@[expose] def prepareSourceFactor : SourceFactorAttempt spectrum preprocessing factors nonempty pairwise observed
    target proper clearance positive budget entries actual factor := by
  cases branch : (factors.get factor).result with
  | linear root degree =>
    exact .linear root degree branch
      (linearInventoryCount spectrum preprocessing factors nonempty pairwise observed factor degree
        target budget entries actual) rfl
  | higher boxes degree =>
    let region := sourceFactorRegion spectrum preprocessing factors nonempty pairwise observed
      target proper clearance factor
    let output := Exact.Divisibility.isolateRegion degree (factors.get factor).entry.part.squarefree
      (boxes.elimination (Nat.lt_of_lt_of_le (by decide) degree)) region
    let cache := CoherentRoot.Family.ofTracks (Nat.lt_of_lt_of_le (by decide) degree) output.tracks
    let attempt := prepareHigherFactor spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch output cache positive budget entries actual
    exact .higher boxes degree branch region rfl output rfl rfl cache rfl entries rfl actual attempt

/-- Read a factor count only when its retained classification and map resolved. -/
@[expose] def SourceFactorAttempt.count :
    SourceFactorAttempt spectrum preprocessing factors nonempty pairwise observed target proper clearance positive
      budget entries actual factor → Option Nat
  | .linear _ _ _ count _ => count
  | .higher _ _ _ _ _ _ _ _ _ _ _ _ _ attempt =>
    match attempt.outcome with
    | .complete _ _ _ => some attempt.inside.length
    | .mapUnresolved _ _ => none
    | .scansUnresolved _ => none

/-- A failed forward assignment remains in the original cache and prevents a factor count.

The assertion reads the computed outcome of this same source-factor attempt;
it does not construct a replacement assignment or rerun the owner search.
-/
theorem SourceFactorAttempt.forwardFailure
    (source : SourceFactorAttempt spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual factor) :
    match source with
    | .linear _ _ _ _ _ => True
    | .higher _ _ _ _ _ _ _ _ _ _ _ _ _ attempt =>
      match attempt.outcome with
      | .mapUnresolved index _ => index ∈ attempt.unresolvedAssignments ∧ source.count = none
      | _ => True := by
  cases source with
  | linear _ _ _ _ _ => trivial
  | higher boxes degree branch region regionEq output outputEq supportEq cache cacheEq scans scansEq scansActual
      higher =>
    dsimp only
    cases outcome : higher.outcome with
    | complete _ _ _ => trivial
    | scansUnresolved _ => trivial
    | mapUnresolved index failure =>
      constructor
      · exact (HigherFactorAttempt.mem_unresolvedAssignments spectrum preprocessing factors nonempty pairwise
          observed factor boxes degree branch output cache positive budget scans scansActual higher index).2 failure
      · simp only [SourceFactorAttempt.count]
        rw [outcome]

/-- A resolved source-cleared factor attempt counts its independent raw winding. -/
theorem SourceFactorAttempt.winding
    (attempt : SourceFactorAttempt spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual factor)
    (count : Nat) (resolved : attempt.count = some count) :
    Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 4 * (count : Int) := by
  cases attempt with
  | linear root degree branch reading readingEq =>
    have same : linearInventoryCount spectrum preprocessing factors nonempty pairwise observed factor degree
        target budget entries actual = some count := readingEq.symm.trans resolved
    exact linearInventory_winding spectrum preprocessing factors nonempty pairwise observed factor root degree branch
      target proper budget entries actual count same
  | higher boxes degree branch region regionEq output outputEq supportEq cache cacheEq scans scansEq scansActual
      higher =>
    cases result : higher.outcome with
    | mapUnresolved index failure =>
      change (match higher.outcome with
        | .complete _ _ _ => some higher.inside.length
        | .mapUnresolved _ _ => none
        | .scansUnresolved _ => none) = some count at resolved
      rw [result] at resolved
      cases resolved
    | scansUnresolved failure =>
      change (match higher.outcome with
        | .complete _ _ _ => some higher.inside.length
        | .mapUnresolved _ _ => none
        | .scansUnresolved _ => none) = some count at resolved
      rw [result] at resolved
      cases resolved
    | complete owner readback resolvedScans =>
      change (match higher.outcome with
        | .complete _ _ _ => some higher.inside.length
        | .mapUnresolved _ _ => none
        | .scansUnresolved _ => none) = some count at resolved
      rw [result] at resolved
      have countEq : higher.inside.length = count := Option.some.inj resolved
      have regionBox : region.box = target := by
        rw [regionEq]
        rfl
      have supported : ∀ index, (output.tracks.get index).initial.box.Refines output.support := by
        intro index
        rw [supportEq]
        exact (output.tracks.get index).initial.refinesAmbient
      have winding := HigherFactorAttempt.winding spectrum preprocessing factors nonempty pairwise observed factor
        boxes degree branch output cache positive budget scans scansActual higher region rfl
        (supportEq.trans regionBox.symm) supported owner readback resolvedScans
      calc
        _ = Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial output.support :=
          congrArg (Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial) supportEq.symm
        _ = 4 * (higher.inside.length : Int) := winding
        _ = _ := congrArg (fun value : Nat => 4 * (value : Int)) countEq

/-- The ordered source-factor attempts retain each original factor index. -/
abbrev SourceFactorRow := List ((index : Fin factors.length) ×
  SourceFactorAttempt spectrum preprocessing factors nonempty pairwise observed target proper clearance positive
    budget entries actual index)

/-- Prepare every original factor on the same retained source contour and scan list. -/
@[expose] def prepareSourceFactors : SourceFactorRow spectrum preprocessing factors nonempty pairwise observed
    target proper clearance positive budget entries actual :=
  List.ofFn fun index => ⟨index, prepareSourceFactor spectrum preprocessing factors nonempty pairwise observed target
    proper clearance positive budget entries actual index⟩

/-- Fold original multiplicities with resolved counts, retaining no count for an unresolved row. -/
@[expose] def sourceFactorRowCount :
    SourceFactorRow spectrum preprocessing factors nonempty pairwise observed target proper clearance positive
      budget entries actual → Option Nat
  | [] => some 0
  | entry :: tail =>
    match entry.2.count, sourceFactorRowCount tail with
    | some count, some rest => some ((factors.get entry.1).entry.multiplicity * count + rest)
    | _, _ => none

/-- The retained source factor row has the original ordered multiplicity entries. -/
theorem prepareSourceFactors_entries :
    (prepareSourceFactors spectrum preprocessing factors nonempty pairwise observed target proper clearance positive
      budget entries actual).map (fun entry => (factors.get entry.1).entry) =
        factors.map (fun factor => factor.entry) := by
  unfold prepareSourceFactors
  rw [List.OfFn.Basic.map_ofFn]
  exact List.OfFn.Basic.ofFn_map_cast factors rfl (fun factor => factor.entry)

/-- A resolved row's original factor windings equal four times its weighted count. -/
theorem sourceFactorRow_winding
    (row : SourceFactorRow spectrum preprocessing factors nonempty pairwise observed target proper clearance positive
      budget entries actual) (total : Nat)
    (resolved : sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual row = some total) :
    factorWindingSum (row.map fun entry => (factors.get entry.1).entry) target = 4 * (total : Int) := by
  induction row generalizing total with
  | nil =>
    cases resolved
    rfl
  | cons head tail ih =>
    cases headReading : head.2.count with
    | none =>
      change (match head.2.count, sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target
          proper clearance positive budget entries actual tail with
        | some count, some rest => some ((factors.get head.1).entry.multiplicity * count + rest)
        | _, _ => none) = some total at resolved
      rw [headReading] at resolved
      cases resolved
    | some count =>
      cases tailReading : sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target
          proper clearance positive budget entries actual tail with
      | none =>
        change (match head.2.count, sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed
            target proper clearance positive budget entries actual tail with
          | some count, some rest => some ((factors.get head.1).entry.multiplicity * count + rest)
          | _, _ => none) = some total at resolved
        rw [headReading, tailReading] at resolved
        cases resolved
      | some rest =>
        change (match head.2.count, sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed
            target proper clearance positive budget entries actual tail with
          | some count, some rest => some ((factors.get head.1).entry.multiplicity * count + rest)
          | _, _ => none) = some total at resolved
        rw [headReading, tailReading] at resolved
        cases resolved
        have first := SourceFactorAttempt.winding spectrum preprocessing factors nonempty pairwise observed target
          proper clearance positive budget entries actual head.1 head.2 count headReading
        have remaining := ih rest tailReading
        change ((factors.get head.1).entry.multiplicity : Int) *
          Winding.Box.Basic.quadrupledBoxWinding (factors.get head.1).entry.part.polynomial target +
          factorWindingSum (tail.map fun entry => (factors.get entry.1).entry) target = _
        rw [first, remaining, Int.natCast_add, Int.natCast_mul]
        ring0

/-- The complete source-factor row counts the original characteristic winding. -/
theorem prepareSourceFactors_winding (total : Nat)
    (resolved : sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual (prepareSourceFactors spectrum preprocessing factors nonempty pairwise observed
        target proper clearance positive budget entries actual) = some total) :
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨t, 0⟩) target = 4 * (total : Int) := by
  have sum := sourceFactorRow_winding spectrum preprocessing factors nonempty pairwise observed target proper clearance
    positive budget entries actual _ total resolved
  rw [prepareSourceFactors_entries] at sum
  have source := spectrumPositiveWinding spectrum preprocessing factors nonempty pairwise observed target proper
    clearance
  exact source.trans sum

end Purelib.LinearAlgebra.SpectralFlow.Clusters
