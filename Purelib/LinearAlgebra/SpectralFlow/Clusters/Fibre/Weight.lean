module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre
public import Purelib.Data.List.CountWhere
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold

/-! Count the original scanned owners in a retained spectral fibre. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Purelib.Data.List.CountWhere
open Purelib.Data.List.Filter
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat)

/-- The stage readback is present exactly when the same scan classifies its owner inside. -/
theorem RectangleAttempt.insideStage_isSome {index : ResultIndex spectrum.result} {start : Nat}
    (attempt : RectangleAttempt spectrum index target start budget) :
    attempt.insideStage.isSome = decide (attempt.status = .inside) := by
  induction attempt with
  | exhausted => rfl
  | inside _ _ _ => rfl
  | outside _ _ _ => rfl
  | next _ _ _ _ _ ih => exact ih

/-- The stage readback is present exactly when the same scan classifies its owner outside. -/
theorem RectangleAttempt.outsideStage_isSome {index : ResultIndex spectrum.result} {start : Nat}
    (attempt : RectangleAttempt spectrum index target start budget) :
    attempt.outsideStage.isSome = decide (attempt.status = .outside) := by
  induction attempt with
  | exhausted => rfl
  | inside _ _ _ => rfl
  | outside _ _ _ => rfl
  | next _ _ _ _ _ ih => exact ih

/-- An accepted occurrence in the actual inventory reads the scan of that original index.

The equality follows from the source membership and accepted index of the
retained occurrence. It does not rerun the scan in an executable construction.
-/
theorem rectangleInventoryLookupScan_eq
    (entries : List (IndexedRectangleAttempt spectrum target budget))
    (actual : entries = rectangleInventory spectrum target budget)
    (wanted : ResultIndex spectrum.result)
    (selected : List.Search.Occurrence (fun entry => entry.1 = wanted) entries) :
    rectangleInventoryLookupScan selected = attemptRectangle spectrum wanted target 0 budget := by
  have member : selected.entry ∈ rectangleInventory spectrum target budget :=
    Eq.mp (congrArg (fun values => selected.entry ∈ values) actual) selected.member
  change selected.entry ∈ spectrum.indices.map (fun index =>
    (⟨index, attemptRectangle spectrum index target 0 budget⟩ :
      IndexedRectangleAttempt spectrum target budget)) at member
  obtain ⟨index, _, entryEq⟩ := List.Map.mem_map.mp member
  have indexEq : index = wanted := (congrArg Sigma.fst entryEq).trans selected.accepted
  cases indexEq
  have same : selected.entry = ⟨wanted, attemptRectangle spectrum wanted target 0 budget⟩ := entryEq.symm
  cases selected with
  | mk position stored =>
    cases stored with
    | mk entry properties =>
      cases entry with
      | mk index scan =>
        change (⟨index, scan⟩ : IndexedRectangleAttempt spectrum target budget) = _ at same
        cases same
        rfl

section Higher

variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
variable (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
variable (branch : (factors.get factor).result = .higher boxes degree)
variable {ambient : Box} {count : Nat}
variable (output : Exact.Basic.Output (factors.get factor).entry.part.polynomial ambient count)
variable {epsilon : Rational} (positive : 0 < epsilon)
variable (entries : List (IndexedRectangleAttempt spectrum output.support budget))
variable (actual : entries = rectangleInventory spectrum output.support budget)

/-- Read whether the retained higher-factor entry classified its original root inside. -/
@[expose] def HigherOwnerEntry.isInside
    {index : Fin (factors.get factor).entry.part.polynomial.natDegree}
    (entry : HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output positive budget entries index) : Bool :=
  match entry with
  | .inside _ _ _ _ _ => true
  | .outside _ _ _ => false
  | .unresolved _ _ _ => false

/-- Read the original stored scan occurrence retained by a higher-factor entry. -/
@[expose] def HigherOwnerEntry.selected
    {index : Fin (factors.get factor).entry.part.polynomial.natDegree}
    (entry : HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output positive budget entries index) :
    HigherOccurrence spectrum preprocessing factors nonempty pairwise observed factor output budget entries index :=
  match entry with
  | .inside selected _ _ _ _ => selected
  | .outside selected _ _ => selected
  | .unresolved selected _ _ => selected

/-- The higher-factor classification agrees with the same original inventory scan. -/
theorem HigherOwnerEntry.isInside_eq_scan
    {index : Fin (factors.get factor).entry.part.polynomial.natDegree}
    (actual : entries = rectangleInventory spectrum output.support budget)
    (entry : HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output positive budget entries index) :
    entry.isInside = decide ((attemptRectangle spectrum
      (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
      output.support 0 budget).status = .inside) := by
  have same := rectangleInventoryLookupScan_eq spectrum output.support budget entries actual
    (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index) entry.selected
  rw [← same]
  cases entry with
  | inside selected stage stageEq assignment assignmentEq =>
    have reading := RectangleAttempt.insideStage_isSome spectrum output.support budget
      (rectangleInventoryLookupScan selected)
    rw [stageEq] at reading
    exact reading
  | outside selected stage stageEq =>
    have reading := RectangleAttempt.outsideStage_isSome spectrum output.support budget
      (rectangleInventoryLookupScan selected)
    rw [stageEq] at reading
    cases status : (rectangleInventoryLookupScan selected).status with
    | inside => rw [status] at reading; cases reading
    | outside =>
      change false = decide ((rectangleInventoryLookupScan selected).status = .inside)
      rw [status]
      rfl
    | unresolved => rw [status] at reading; cases reading
  | unresolved selected noInside noOutside =>
    have reading := RectangleAttempt.insideStage_isSome spectrum output.support budget
      (rectangleInventoryLookupScan selected)
    rw [noInside] at reading
    exact reading

/-- Count the inside assignments in the retained higher-factor row. -/
theorem higherOwnerInside_length_eq_entryCount
    (inventory : HigherFactorRow spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output positive budget entries) :
    (higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output positive budget entries inventory).length =
      listCountWhere inventory (fun entry => entry.2.isInside) := by
  unfold higherOwnerInside
  rw [length_filterMap_eq_count_isSome]
  apply listCountWhere_congr
  intro entry _
  cases entry with
  | mk index entry => cases entry <;> rfl

/-- A higher factor's inside assignment count is the count of its original inside scans.

The factor row and the scanned owner indices use the same original
degree-index order. No completed cross-ambient owner map is needed.
-/
theorem higherOwnerInside_length_eq_scanCount :
    (higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      output positive budget entries (higherOwnerInventory spectrum preprocessing factors nonempty pairwise
        observed factor boxes degree branch output positive budget entries actual)).length =
      listCountWhere (List.ofFn fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index)
        (fun index => decide ((attemptRectangle spectrum
          (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
          output.support 0 budget).status = .inside)) := by
  let row := higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
    output positive budget entries actual
  have counted := higherOwnerInside_length_eq_entryCount spectrum budget preprocessing factors nonempty pairwise
    observed factor boxes degree branch output positive entries row
  have rowEq : row = (List.ofFn fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index).map
      (fun index => ⟨index, higherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes
        degree branch output positive budget entries actual index⟩) := by
    dsimp [row, higherOwnerInventory]
    rw [List.OfFn.Basic.map_ofFn]
    rfl
  rw [counted, rowEq, listCountWhere_map]
  apply listCountWhere_congr
  intro index _
  exact HigherOwnerEntry.isInside_eq_scan spectrum budget preprocessing factors nonempty pairwise observed factor
    boxes degree branch output positive entries actual _

end Higher

section Linear

/-- Counting a Boolean predicate on a one-element finite domain reads its unique index. -/
theorem countWhere_fin_one (size : Nat) (one : size = 1) (predicate : Fin size → Bool) :
    listCountWhere (List.ofFn fun index : Fin size => index) predicate =
      if predicate ⟨0, one.symm ▸ (by decide : 0 < 1)⟩ then 1 else 0 := by
  cases one
  rw [List.OfFn.Basic.ofFn_succ]
  have empty : List.ofFn (fun index : Fin 0 => index.succ) = [] := List.ofFn_zero
  rw [empty]
  unfold listCountWhere
  rw [filter_cons]
  change (if predicate 0 then [0] else []).length = if predicate 0 then 1 else 0
  cases predicate 0 <;> rfl

variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
variable (entries : List (IndexedRectangleAttempt spectrum target budget))
variable (actual : entries = rectangleInventory spectrum target budget)

/-- A resolved linear-factor count equals the number of its original inside scans. -/
theorem linearInventoryCount_eq_scanCount (count : Nat)
    (resolved : linearInventoryCount spectrum preprocessing factors nonempty pairwise observed factor degree
      target budget entries actual = some count) :
    listCountWhere (List.ofFn fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index)
        (fun index => decide ((attemptRectangle spectrum
          (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
          target 0 budget).status = .inside)) = count := by
  let index : Fin (factors.get factor).entry.part.polynomial.natDegree :=
    ⟨0, degree.symm ▸ (by decide : 0 < 1)⟩
  let original := higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index
  let selected := (rectangleInventoryLookup spectrum target budget entries actual original).val
  have same := rectangleInventoryLookupScan_eq spectrum target budget entries actual original selected
  change (rectangleInventoryLookupScan selected).status.insideCount = some count at resolved
  rw [same] at resolved
  rw [countWhere_fin_one _ degree]
  change (if decide ((attemptRectangle spectrum original target 0 budget).status = .inside) then 1 else 0) = count
  cases status : (attemptRectangle spectrum original target 0 budget).status with
  | inside => rw [status] at resolved; cases resolved; rfl
  | outside => rw [status] at resolved; cases resolved; rfl
  | unresolved => rw [status] at resolved; cases resolved

end Linear

section FactorCount

variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (proper : target.Proper)
variable (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target)
variable {epsilon : Rational} (positive : 0 < epsilon)
variable (entries : List (IndexedRectangleAttempt spectrum target budget))
variable (actual : entries = rectangleInventory spectrum target budget)
variable (factor : Fin factors.length)

/-- A resolved source-factor count counts the original inside scans of that factor.

Both branches use the retained factor and scan inventory. A higher-factor
attempt must resolve its own owner map and scans before it returns a count.
-/
theorem SourceFactorAttempt.count_eq_scanCount
    (attempt : SourceFactorAttempt spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual factor) (count : Nat) (resolved : attempt.count = some count) :
    listCountWhere (List.ofFn fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index)
      (fun index => decide ((attemptRectangle spectrum
        (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
        target 0 budget).status = .inside)) = count := by
  cases attempt with
  | linear root degree branch reading readingEq =>
    exact linearInventoryCount_eq_scanCount spectrum target budget preprocessing factors nonempty pairwise observed
      factor degree entries actual count (readingEq.symm.trans resolved)
  | higher boxes degree branch region regionEq output outputEq supportEq scans scansEq scansActual
      higher =>
    simp only [SourceFactorAttempt.count] at resolved
    cases outcome : higher.outcome with
    | mapUnresolved index failure =>
      rw [outcome] at resolved
      cases resolved
    | scansUnresolved failure =>
      rw [outcome] at resolved
      cases resolved
    | complete owner readback resolvedScans =>
      rw [outcome] at resolved
      have countEq : higher.inside.length = count := Option.some.inj resolved
      have scanCount := higherOwnerInside_length_eq_scanCount spectrum budget preprocessing factors nonempty pairwise
        observed factor boxes degree branch output positive scans scansActual
      rw [← higher.row_eq] at scanCount
      change higher.inside.length = _ at scanCount
      rw [← supportEq]
      exact scanCount.symm.trans countEq

/-- A resolved factor row sums the multiplicities of its original inside scans.

The fold retains the order and multiplicity of the original factor indices in
the row. Any unresolved factor prevents the row from returning a count.
-/
theorem sourceFactorRowCount_eq_scanSum
    (row : SourceFactorRow spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual) (total : Nat)
    (resolved : sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual row = some total) :
    (row.map fun entry => (factors.get entry.1).entry.multiplicity *
      listCountWhere (List.ofFn fun index : Fin (factors.get entry.1).entry.part.polynomial.natDegree => index)
        (fun index => decide ((attemptRectangle spectrum
          (higherResultIndex spectrum preprocessing factors nonempty pairwise observed entry.1 index)
          target 0 budget).status = .inside))).foldr Nat.add 0 = total := by
  induction row generalizing total with
  | nil => cases resolved; rfl
  | cons head tail ih =>
    cases first : head.2.count with
    | none =>
      change (match head.2.count, sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed
          target proper clearance positive budget entries actual tail with
        | some count, some rest => some ((factors.get head.1).entry.multiplicity * count + rest)
        | _, _ => none) = some total at resolved
      rw [first] at resolved
      cases resolved
    | some count =>
      cases rest : sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper
          clearance positive budget entries actual tail with
      | none =>
        change (match head.2.count, sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed
            target proper clearance positive budget entries actual tail with
          | some count, some rest => some ((factors.get head.1).entry.multiplicity * count + rest)
          | _, _ => none) = some total at resolved
        rw [first, rest] at resolved
        cases resolved
      | some remainder =>
        change (match head.2.count, sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed
            target proper clearance positive budget entries actual tail with
          | some count, some rest => some ((factors.get head.1).entry.multiplicity * count + rest)
          | _, _ => none) = some total at resolved
        rw [first, rest] at resolved
        cases resolved
        have headCount := SourceFactorAttempt.count_eq_scanCount spectrum target budget preprocessing factors nonempty
          pairwise observed proper clearance positive entries actual head.1 head.2 count first
        have tailCount := ih remainder rest
        change (factors.get head.1).entry.multiplicity * _ + _ = _
        rw [headCount, tailCount]

private theorem selectedRowWeight (factor : Fin factors.length)
    (predicate : RootIndex factors → Bool)
    (roots : List (Fin (factors.get factor).entry.part.polynomial.natDegree)) :
    (((roots.map fun root => (⟨factor, root⟩ : RootIndex factors)).filter predicate).map
      RootIndex.multiplicity).foldr Nat.add 0 =
      (factors.get factor).entry.multiplicity * listCountWhere roots (fun root => predicate ⟨factor, root⟩) := by
  induction roots with
  | nil => rfl
  | cons head tail ih =>
    rw [List.map_cons, List.Filter.filter_cons]
    unfold listCountWhere at ih ⊢
    rw [List.Filter.filter_cons]
    cases selected : predicate ⟨factor, head⟩ with
    | false =>
      exact ih
    | true =>
      change (factors.get factor).entry.multiplicity + _ =
        (factors.get factor).entry.multiplicity * ((tail.filter fun root => predicate ⟨factor, root⟩).length + 1)
      rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem selectedRowsWeight (predicate : RootIndex factors → Bool)
    (indices : List (Fin factors.length)) :
    (((indices.flatMap fun factor =>
      List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
        (⟨factor, root⟩ : RootIndex factors)).filter predicate).map RootIndex.multiplicity).foldr Nat.add 0 =
      (indices.map fun factor => (factors.get factor).entry.multiplicity *
        listCountWhere (List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree => root)
          (fun root => predicate ⟨factor, root⟩)).foldr Nat.add 0 := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change (((List.ofFn (fun root : Fin (factors.get head).entry.part.polynomial.natDegree =>
      (⟨head, root⟩ : RootIndex factors)) ++ tail.flatMap (fun factor =>
        List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
          (⟨factor, root⟩ : RootIndex factors))).filter predicate).map RootIndex.multiplicity).foldr Nat.add 0 = _
    rw [List.Filter.filter_append, List.Map.map_append, List.Fold.foldr_add_append, ih]
    have row := selectedRowWeight factors head predicate
      (List.ofFn fun root : Fin (factors.get head).entry.part.polynomial.natDegree => root)
    rw [List.OfFn.Basic.map_ofFn] at row
    change (((List.ofFn fun root : Fin (factors.get head).entry.part.polynomial.natDegree =>
      (⟨head, root⟩ : RootIndex factors)).filter predicate).map RootIndex.multiplicity).foldr Nat.add 0 = _ at row
    rw [row]
    rfl

/-- Filtering the original root enumeration groups its weight by original factor.

Each factor contributes its retained multiplicity once for every selected
degree index, including repeated roots from the multiplicity decomposition.
-/
theorem selectedEnumerationWeight (predicate : RootIndex factors → Bool) :
    (((RootIndex.enumerate factors).filter predicate).map RootIndex.multiplicity).foldr Nat.add 0 =
      ((List.ofFn fun factor : Fin factors.length => factor).map fun factor =>
        (factors.get factor).entry.multiplicity *
          listCountWhere (List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree => root)
            (fun root => predicate ⟨factor, root⟩)).foldr Nat.add 0 := by
  unfold RootIndex.enumerate
  exact selectedRowsWeight factors predicate _

/-- The prepared source row resolves to the scan sum over the original factor enumeration. -/
theorem prepareSourceFactors_count_eq_scanSum (total : Nat)
    (resolved : sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget entries actual (prepareSourceFactors spectrum preprocessing factors nonempty pairwise observed
        target proper clearance positive budget entries actual) = some total) :
    ((List.ofFn fun factor : Fin factors.length => factor).map fun factor =>
      (factors.get factor).entry.multiplicity *
        listCountWhere (List.ofFn fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index)
          (fun index => decide ((attemptRectangle spectrum
            (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
            target 0 budget).status = .inside))).foldr Nat.add 0 = total := by
  have same := sourceFactorRowCount_eq_scanSum spectrum target budget preprocessing factors nonempty pairwise observed
    proper clearance positive entries actual _ total resolved
  unfold prepareSourceFactors at same
  rw [List.OfFn.Basic.map_ofFn] at same
  rw [List.OfFn.Basic.map_ofFn]
  exact same

private theorem scanInventoryWeight (indices : List (ResultIndex spectrum.result)) :
    (((indices.map fun index =>
      (⟨index, attemptRectangle spectrum index target 0 budget⟩ :
        IndexedRectangleAttempt spectrum target budget)).filter fun entry => decide (entry.2.status = .inside)).foldr
        (fun entry total => resultMultiplicity spectrum.result entry.1 + total) 0) =
      (((indices.filter fun index => decide ((attemptRectangle spectrum index target 0 budget).status = .inside)).map
        (resultMultiplicity spectrum.result)).foldr Nat.add 0) := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    rw [List.map_cons, List.Filter.filter_cons, List.Filter.filter_cons]
    cases selected : decide ((attemptRectangle spectrum head target 0 budget).status = .inside) with
    | false =>
      exact ih
    | true =>
      exact congrArg (Nat.add (resultMultiplicity spectrum.result head)) ih

/-- The inside weight of a positive fibre is the grouped original scan sum. -/
theorem OwnerFibre.insideWeight_eq_scanSum (fibre : OwnerFibre spectrum target budget) :
    fibre.insideWeight =
      ((List.ofFn fun factor : Fin factors.length => factor).map fun factor =>
        (factors.get factor).entry.multiplicity *
          listCountWhere (List.ofFn fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index)
            (fun index => decide ((attemptRectangle spectrum
              (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
              target 0 budget).status = .inside))).foldr Nat.add 0 := by
  unfold OwnerFibre.insideWeight OwnerFibre.inside
  rw [fibre.property]
  unfold rectangleInventory
  rw [scanInventoryWeight]
  rcases spectrum with ⟨result, resultEq, states, statesEq⟩
  cases observed
  change (((RootIndex.enumerate factors).filter fun index =>
    decide ((attemptRectangle ⟨.positive preprocessing factors nonempty pairwise, resultEq, states, statesEq⟩
      index target 0 budget).status = .inside)).map RootIndex.multiplicity).foldr
      Nat.add 0 = _
  exact selectedEnumerationWeight factors _

/-- A resolved slice count is the inside weight of its actual retained fibre.

A constant has an empty fibre. In the positive outcome, the fibre and source
row retain the same original scan inventory.
-/
theorem SliceCountAttempt.count_eq_insideWeight
    (attempt : SliceCountAttempt spectrum target proper clearance positive budget) (total : Nat)
    (resolved : attempt.count = some total) :
    (SliceCountAttempt.fibre proper clearance positive attempt).insideWeight = total := by
  cases attempt with
  | constant nonzero degree observed dimension =>
    change some 0 = some total at resolved
    have totalZero : total = 0 := (Option.some.inj resolved).symm
    subst total
    rfl
  | positive preprocessing factors nonempty pairwise observed dimension scans actual row rowEq =>
    change sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget scans actual row = some total at resolved
    rw [rowEq] at resolved
    let fibre : OwnerFibre spectrum target budget := ⟨scans, actual⟩
    have left := OwnerFibre.insideWeight_eq_scanSum spectrum target budget preprocessing factors nonempty pairwise
      observed fibre
    have right := prepareSourceFactors_count_eq_scanSum spectrum target budget preprocessing factors nonempty pairwise
      observed proper clearance positive scans actual total resolved
    exact left.trans right

end FactorCount

section CellCount

open Purelib.LinearAlgebra.Matrix.Hermitian.Path (CoefficientHermitian)

variable {epsilon : Rational} (positive : 0 < epsilon)
variable {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
variable {left right : Rational} (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (properRectangle : (spectralRectangle left right height ordered heightPositive).Proper)
variable (leftPrepared : BoundaryPreparation piece hermitian cell left)
variable (rightPrepared : BoundaryPreparation piece hermitian cell right)
variable (second : Rational) (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper)

/-- Resolved paid-cell counts are weights of the two fibres retained by that same cell. -/
theorem CellCountOutcome.counts_eq_insideWeights
    (outcome : CellCountOutcome positive budget ordered height heightPositive properRectangle leftPrepared
      rightPrepared second secondInside) (firstCount secondCount : Nat)
    (resolved : outcome.counts = some (firstCount, secondCount)) :
    ∃ (firstFibre : OwnerFibre leftPrepared.spectrum (spectralRectangle left right height ordered heightPositive)
        budget) (secondSpectrum : BoxSpectrum piece second)
      (secondFibre : OwnerFibre secondSpectrum (spectralRectangle left right height ordered heightPositive) budget),
      outcome.ownerFibres = some (firstFibre, ⟨secondSpectrum, secondFibre⟩) ∧
        firstFibre.insideWeight = firstCount ∧ secondFibre.insideWeight = secondCount := by
  cases outcome with
  | leftUnpaid failure => cases resolved
  | rightUnpaid failure => cases resolved
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    simp only [CellCountOutcome.counts] at resolved
    cases firstReading : firstAttempt.count with
    | none => rw [firstReading] at resolved; cases resolved
    | some firstValue =>
      cases secondReading : secondAttempt.count with
      | none => rw [firstReading, secondReading] at resolved; cases resolved
      | some secondValue =>
        rw [firstReading, secondReading] at resolved
        cases resolved
        have firstWeight := SliceCountAttempt.count_eq_insideWeight
          leftPrepared.spectrum _ budget properRectangle _ positive firstAttempt firstCount firstReading
        have secondWeight := SliceCountAttempt.count_eq_insideWeight
          secondSpectrum _ budget properRectangle _ positive secondAttempt secondCount secondReading
        exact ⟨SliceCountAttempt.fibre properRectangle _ positive firstAttempt, secondSpectrum,
          SliceCountAttempt.fibre properRectangle _ positive secondAttempt, rfl, firstWeight, secondWeight⟩

end CellCount

section Corridor

variable {n : Nat} {piece : RawPiece n}
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
variable {left right : Rational} (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)
variable (leftPrepared : BoundaryPreparation piece hermitian cell left)
variable (rightPrepared : BoundaryPreparation piece hermitian cell right)
variable (second : Rational) (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper)

/-- Read the boundary clearance at a cell point from the actual paid outcome.

Unpaid outcomes return none; a paid outcome uses its retained boundary scans
and payments at the supplied point, without preparing either scan again. -/
@[expose] def CellCountOutcome.clearanceAt
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    Option (BoundaryClearance (atParameter piece.entries ⟨value, 0⟩)
      (spectralRectangle left right height ordered heightPositive)) := by
  cases outcome with
  | leftUnpaid _ => exact none
  | rightUnpaid _ => exact none
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    exact some (rectangleClearance ordered height heightPositive
      leftPrepared.toBoundaryWitness leftClear leftPaid
      rightPrepared.toBoundaryWitness rightClear rightPaid value inside)

/-- The retained paid cell uses one common positive boundary margin at all its points. -/
theorem CellCountOutcome.clearanceAt_bound_eq
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (first last : Rational) (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) :
    (outcome.clearanceAt positive budget ordered height heightPositive proper leftPrepared rightPrepared second
      secondInside first firstInside).map BoundaryClearance.bound =
    (outcome.clearanceAt positive budget ordered height heightPositive proper leftPrepared rightPrepared second
      secondInside last lastInside).map BoundaryClearance.bound := by
  cases outcome <;> rfl

/-- A resolved cell count has an actual boundary clearance at every point in its parameter cell. -/
theorem CellCountOutcome.clearanceAt_of_counts
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (firstCount secondCount : Nat)
    (resolved : outcome.counts = some (firstCount, secondCount))
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    ∃ clearance, outcome.clearanceAt positive budget ordered height heightPositive proper leftPrepared
      rightPrepared second secondInside value inside = some clearance := by
  cases outcome with
  | leftUnpaid failure => cases resolved
  | rightUnpaid failure => cases resolved
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    exact ⟨_, rfl⟩

end Corridor

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
