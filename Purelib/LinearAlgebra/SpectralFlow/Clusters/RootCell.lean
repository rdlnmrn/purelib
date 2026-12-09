module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.PathMesh
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Boundary.Coherent
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.RootLocation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Bounded location of an original algebraic root in a retained piece mesh. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial WindingOneTrack CertifiedName)
open Purelib.RootIsolation
open Purelib.RootIsolation.FTA.Positive

/-- Find the first original cell containing the displayed real box interval. -/
@[expose] def findBoxCell {n : Nat} {piece : RawPiece n} :
    (cells : List (ParameterCell piece)) → (box : Box) →
      Option {cell : ParameterCell piece // cell ∈ cells ∧
        cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper}
  | [], _ => none
  | cell :: tail, box =>
    if fit : cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper then
      some ⟨cell, List.Mem.head _, fit⟩
    else
      (findBoxCell tail box).map fun found =>
        ⟨found.val, List.Mem.tail _ found.property.1, found.property.2⟩

/-- The finite lookup succeeds if and only if some original cell in the list contains the box's real interval.

The returned cell may be an earlier fitting member; the list order and the
original box are unchanged. -/
theorem findBoxCell_complete {n : Nat} {piece : RawPiece n} (cells : List (ParameterCell piece))
    (box : Box) :
    (findBoxCell cells box).isSome = true ↔
      ∃ cell ∈ cells, cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper := by
  constructor
  · intro found
    cases read : findBoxCell cells box with
    | none => rw [read] at found; cases found
    | some entry => exact ⟨entry.val, entry.property.1, entry.property.2.1, entry.property.2.2⟩
  · rintro ⟨cell, member, lower, upper⟩
    induction cells with
    | nil => cases member
    | cons head tail ih =>
      cases member with
      | head =>
        rw [findBoxCell, dite_eq_left ⟨lower, upper⟩]
        rfl
      | tail _ member =>
        by_cases fits : head.lower ≤ box.xLower ∧ box.xUpper ≤ head.upper
        · rw [findBoxCell, dite_eq_left fits]
          rfl
        · rw [findBoxCell, dite_eq_right fits]
          have found := ih member
          cases reading : findBoxCell tail box with
          | none => rw [reading] at found; cases found
          | some _ => rfl

/-- Read the original mesh selected by a piece index. -/
@[expose] def PieceMeshes.atIndex {n : Nat} : {pieces : List (RawPiece n)} →
    (meshes : PieceMeshes pieces) → (index : Fin pieces.length) →
    PieceCellMesh (pieces.get index)
  | _, .cons mesh _, ⟨0, _⟩ => mesh
  | _, .cons _ rest, ⟨index + 1, bound⟩ => rest.atIndex ⟨index, Nat.lt_of_succ_lt_succ bound⟩

variable {n : Nat} {pieces : List (RawPiece n)}
variable {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
variable (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
variable (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
variable (real : ∀ stage, (source.sample stage).im = 0)
variable (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
variable (index : Fin pieces.length) (mesh : PieceCellMesh (pieces.get index))

set_option genInjectivity false in
/-- An original mesh cell and root-box stage whose entire real interval fits that cell. -/
structure RootCellLocation where
  /-- The original root's cached stage. -/
  stage : Nat
  /-- The selected cell of the original indexed piece. -/
  cell : ParameterCell (pieces.get index)
  /-- The cell occurs in the actual retained mesh. -/
  member : cell ∈ mesh.cells
  /-- The same original root box fits within that cell. -/
  fit : cell.lower ≤ (root.stateAt stage).box.xLower ∧ (root.stateAt stage).box.xUpper ≤ cell.upper

/-- Construct the original piece location from the retained fitting root box. -/
def RootCellLocation.location
    (located : RootCellLocation root index mesh) : RootLocation pieces root :=
  RootLocation.fromBox root chain source agreement real sameReal located.stage index
    ⟨located.cell.lower_in_piece.trans located.fit.1, located.fit.2.trans located.cell.upper_in_piece⟩

/-- The constructed location keeps the same original piece index. -/
theorem RootCellLocation.location_index
    (located : RootCellLocation root index mesh) :
    (located.location root chain source agreement real sameReal index mesh).index = index :=
  RootLocation.fromBox_index root chain source agreement real sameReal located.stage index _

/-- The location's piece is the original piece selected for this cell. -/
theorem RootCellLocation.piece_eq
    (located : RootCellLocation root index mesh) :
    (located.location root chain source agreement real sameReal index mesh).piece = pieces.get index :=
  congrArg pieces.get (located.location_index root chain source agreement real sameReal index mesh)

/-- Every selected original real sample remains in the same retained cell. -/
theorem RootCellLocation.sample_bounds
    (located : RootCellLocation root index mesh) (stage : Nat) :
    located.cell.lower ≤
        ((located.location root chain source agreement real sameReal index mesh).source.sample stage).re ∧
      ((located.location root chain source agreement real sameReal index mesh).source.sample stage).re ≤
        located.cell.upper := by
  rw [RootCellLocation.location, RootLocation.fromBox_sample, sameReal]
  have inside := root.sample_state_inside located.stage (located.stage + stage) (Nat.le_add_right _ _)
  exact ⟨located.fit.1.trans inside.1, inside.2.1.trans located.fit.2⟩

/-- Transport the retained cell to the actual constructed root location's piece. -/
def RootCellLocation.locationCell (located : RootCellLocation root index mesh) :
    ParameterCell (located.location root chain source agreement real sameReal index mesh).piece :=
  (located.piece_eq root chain source agreement real sameReal index mesh).symm ▸ located.cell

private theorem cell_cast_lower {a b : RawPiece n} (same : a = b) (cell : ParameterCell a) :
    (same ▸ cell).lower = cell.lower := by
  cases same
  rfl

private theorem cell_cast_upper {a b : RawPiece n} (same : a = b) (cell : ParameterCell a) :
    (same ▸ cell).upper = cell.upper := by
  cases same
  rfl

/-- The transported cell contains every sample of the constructed original-root location. -/
theorem RootCellLocation.locationCell_bounds (located : RootCellLocation root index mesh) (stage : Nat) :
    let location := located.location root chain source agreement real sameReal index mesh
    let cell := located.locationCell root chain source agreement real sameReal index mesh
    cell.lower ≤ (location.source.sample stage).re ∧ (location.source.sample stage).re ≤ cell.upper := by
  dsimp only [RootCellLocation.locationCell]
  rw [cell_cast_lower, cell_cast_upper]
  exact located.sample_bounds root chain source agreement real sameReal index mesh stage

/-- A paid boundary preparation excludes zero at the retained algebraic root and cell. -/
theorem RootCellLocation.boundary_slice_not_zero (located : RootCellLocation root index mesh)
    {hermitian : CoefficientHermitian (located.location root chain source agreement real sameReal index mesh).piece}
    {boundary : Rational}
    (prepared : BoundaryWitness (located.location root chain source agreement real sameReal index mesh).piece
      hermitian (located.locationCell root chain source agreement real sameReal index mesh) boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache (located.location root chain source agreement real sameReal index mesh).piece)
    (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical)) :
    ¬ Nonempty (Equivalence.NamedEquivalent (slice.coherent root.value).name
      (CoherentNamed.Coherence.exact 0).name) :=
  prepared.located_slice_not_zero (located.location root chain source agreement real sameReal index mesh)
    clear paid cache slice (located.locationCell_bounds root chain source agreement real sameReal index mesh)

/-- Paid boundaries of the retained cell preparation exclude characteristic zeros at the same root.

Both exclusions use the original indexed piece and the located root's sample
program. Unpaid outcomes do not assert clearance. -/
theorem RootCellLocation.prepared_boundaries_not_zero
    {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
    (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (located : RootCellLocation root index mesh)
    {hermitian : CoefficientHermitian (pieces.get index)}
    (prepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) located.cell)
    (cache : CoefficientCache (pieces.get index))
    (leftSlice : SpectralSlice cache (⟨left, 0⟩ : Canonical))
    (rightSlice : SpectralSlice cache (⟨right, 0⟩ : Canonical)) :
    match prepared.outcome with
    | .paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (¬ Nonempty (Equivalence.NamedEquivalent (leftSlice.coherent root.value).name
        (CoherentNamed.Coherence.exact 0).name)) ∧
      (¬ Nonempty (Equivalence.NamedEquivalent (rightSlice.coherent root.value).name
        (CoherentNamed.Coherence.exact 0).name))
    | _ => True := by
  cases prepared.outcome with
  | leftUnpaid _ => exact True.intro
  | rightUnpaid _ => exact True.intro
  | paid leftClear _ leftPaid _ rightClear _ rightPaid _ _ _ _ _ _ _ =>
    let stages := fun stage : Nat => located.stage + stage
    have above : ∀ stage, stage ≤ stages stage := fun stage => Nat.le_add_left stage located.stage
    let selected := source.selectStages stages above
    have selectedAgreement := agreement.trans (source.selectedStages_equivalent stages above).toNamed
    have selectedReal : ∀ stage, (selected.sample stage).im = 0 := fun stage => by
      change ((source.selectStages stages above).sample stage).im = 0
      rw [GeometricApproximation.selectStages_sample]
      exact real (stages stage)
    have bounds : ∀ stage, located.cell.lower ≤ (selected.sample stage).re ∧
        (selected.sample stage).re ≤ located.cell.upper := fun stage => by
      change located.cell.lower ≤ ((source.selectStages stages above).sample stage).re ∧
        ((source.selectStages stages above).sample stage).re ≤ located.cell.upper
      rw [GeometricApproximation.selectStages_sample, sameReal]
      have inside := root.sample_state_inside located.stage (located.stage + stage) (Nat.le_add_right _ _)
      exact ⟨located.fit.1.trans inside.1, inside.2.1.trans located.fit.2⟩
    exact ⟨prepared.leftBoundary.slice_not_zero leftClear leftPaid cache leftSlice root.value
        selected selectedAgreement selectedReal bounds,
      prepared.rightBoundary.slice_not_zero rightClear rightPaid cache rightSlice root.value
        selected selectedAgreement selectedReal bounds⟩

set_option genInjectivity false in
/-- A bounded scan retains each inspected original root box and any unresolved cell boundary. -/
inductive RootCellAttempt : Nat → Nat → Type where
  /-- No requested stage remains. -/
  | exhausted {start} : RootCellAttempt start 0
  /-- This original stage selected a cell in the retained mesh. -/
  | found {start budget} (box : Box) (box_eq : box = (root.stateAt start).box)
      (located : RootCellLocation root index mesh) (stage_eq : located.stage = start)
      (selection : findBoxCell mesh.cells box =
        some ⟨located.cell, located.member, by simpa [stage_eq, box_eq] using located.fit⟩) :
      RootCellAttempt start (budget + 1)
  /-- The original stage did not fit any retained cell; keep the remaining attempt. -/
  | next {start budget} (box : Box) (box_eq : box = (root.stateAt start).box)
      (unresolved : findBoxCell mesh.cells box = none)
      (rest : RootCellAttempt (start + 1) budget) : RootCellAttempt start (budget + 1)

/-- Scan at most the requested number of original root-box stages. -/
@[expose] def rootCellAttempt : (start budget : Nat) →
    RootCellAttempt root index mesh start budget
  | _, 0 => .exhausted
  | start, budget + 1 =>
    let box := (root.stateAt start).box
    match selection : findBoxCell mesh.cells box with
    | none => .next box rfl selection (rootCellAttempt (start + 1) budget)
    | some found =>
      .found box rfl ⟨start, found.val, found.property.1, found.property.2⟩ rfl selection

/-- Scan cells from a retained path mesh at the original piece index. -/
@[expose] def PieceMeshes.locateRoot (meshes : PieceMeshes pieces) (start budget : Nat) :
    RootCellAttempt root index (meshes.atIndex index) start budget :=
  rootCellAttempt root index (meshes.atIndex index) start budget

/-- Read the located original cell, if a checked stage succeeded. -/
@[expose] def RootCellAttempt.location : {start budget : Nat} →
    RootCellAttempt root index mesh start budget → Option (RootCellLocation root index mesh)
  | _, _, .exhausted => none
  | _, _, .found _ _ located _ _ => some located
  | _, _, .next _ _ _ rest => rest.location

/-- Count the stages actually inspected by the bounded cell scan. -/
@[expose] def RootCellAttempt.spent : {start budget : Nat} →
    RootCellAttempt root index mesh start budget → Nat
  | _, _, .exhausted => 0
  | _, _, .found _ _ _ _ _ => 1
  | _, _, .next _ _ _ rest => rest.spent + 1

/-- The bounded scan never consumes more stages than requested. -/
theorem RootCellAttempt.spent_le {start budget : Nat} (attempt : RootCellAttempt root index mesh start budget) :
    attempt.spent root index mesh ≤ budget := by
  induction attempt with
  | exhausted => exact Nat.le_refl _
  | found => exact Nat.succ_le_succ (Nat.zero_le _)
  | next _ _ _ _ ih => exact Nat.succ_le_succ ih

/-- Any fitting original cache stage within the request forces the scan to return a location.

An earlier fitting stage can be returned instead; the result retains its own
original cell, membership and root-box fit. -/
theorem RootCellAttempt.location_isSome_of_fit {start budget : Nat}
    (attempt : RootCellAttempt root index mesh start budget) :
    ∀ (stage : Nat), start ≤ stage → stage < start + budget →
      (cell : ParameterCell (pieces.get index)) → cell ∈ mesh.cells →
      cell.lower ≤ (root.stateAt stage).box.xLower →
      (root.stateAt stage).box.xUpper ≤ cell.upper →
      (attempt.location root index mesh).isSome = true := by
  induction attempt with
  | exhausted =>
    intro stage lower upper cell member first last
    omega0
  | found _ _ _ _ _ =>
    intro stage lower upper cell member first last
    rfl
  | @next startIndex budget box boxEq unresolved rest ih =>
    intro stage lower upper cell member first last
    by_cases atStart : stage = startIndex
    · subst stage
      have present := (findBoxCell_complete mesh.cells (root.stateAt startIndex).box).mpr
        ⟨cell, member, first, last⟩
      rw [← boxEq, unresolved] at present
      cases present
    · apply ih stage (by omega0) (by omega0) cell member first last

/-- Return the scan's actual location when a requested original cache stage fits a mesh cell. -/
def RootCellAttempt.locationOfFit {start budget : Nat} (attempt : RootCellAttempt root index mesh start budget)
    (stage : Nat) (lower : start ≤ stage) (upper : stage < start + budget)
    (cell : ParameterCell (pieces.get index)) (member : cell ∈ mesh.cells)
    (first : cell.lower ≤ (root.stateAt stage).box.xLower)
    (last : (root.stateAt stage).box.xUpper ≤ cell.upper) :
    {located : RootCellLocation root index mesh // attempt.location root index mesh = some located} := by
  have available := attempt.location_isSome_of_fit root index mesh stage lower upper cell member first last
  cases reading : attempt.location root index mesh with
  | none => rw [reading] at available; cases available
  | some located => exact ⟨located, rfl⟩

/-- A returned location's original cache stage lies within the actual scan request. -/
theorem RootCellAttempt.location_stage_bounds {start budget : Nat}
    (attempt : RootCellAttempt root index mesh start budget) :
    ∀ located, attempt.location root index mesh = some located →
      start ≤ located.stage ∧ located.stage < start + budget := by
  induction attempt with
  | exhausted =>
    intro located selected
    cases selected
  | @found startIndex budget box boxEq found stageEq selection =>
    intro located selected
    change some found = some located at selected
    have same : found = located := Option.some.inj selected
    subst located
    rw [stageEq]
    constructor <;> omega0
  | @next startIndex budget box boxEq unresolved rest ih =>
    intro located selected
    have bounds := ih located selected
    constructor <;> omega0

/-- Endpoint separations fit an overlapping real-axis root box in the same original cell.

The two separation stages refer to the cell's actual endpoints; axis and
overlap evidence determine the side of each separated endpoint. -/
theorem ParameterCell.fit_of_separations {piece : RawPiece n} (cell : ParameterCell piece)
    {leftStage rightStage stage : Nat} (leftOrder : leftStage ≤ stage) (rightOrder : rightStage ≤ stage)
    (left : Box.SeparationCertificate (root.stateAt leftStage).box (Box.Point.pointBox ⟨cell.lower, 0⟩))
    (right : Box.SeparationCertificate (root.stateAt rightStage).box (Box.Point.pointBox ⟨cell.upper, 0⟩))
    (axis : (root.stateAt stage).box.yLower ≤ 0 ∧ 0 ≤ (root.stateAt stage).box.yUpper)
    (overlap : cell.lower ≤ (root.stateAt stage).box.xUpper ∧
      (root.stateAt stage).box.xLower ≤ cell.upper) :
    cell.lower < (root.stateAt stage).box.xLower ∧ (root.stateAt stage).box.xUpper < cell.upper := by
  have leftOutside := RootLocation.point_outside_of_separation root leftOrder ⟨cell.lower, 0⟩ left
  have rightOutside := RootLocation.point_outside_of_separation root rightOrder ⟨cell.upper, 0⟩ right
  constructor
  · apply Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct
    intro opposite
    exact leftOutside ⟨opposite, overlap.1, axis.1, axis.2⟩
  · apply Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct
    intro opposite
    exact rightOutside ⟨overlap.2, opposite, axis.1, axis.2⟩

/-- Endpoint separations and a covered common stage force the actual cell scan to succeed.

The scan may stop at an earlier original stage or a different fitting cell;
its returned location retains that cell and its own box-fit witness. -/
theorem RootCellAttempt.location_isSome_of_separations {start budget : Nat}
    (attempt : RootCellAttempt root index mesh start budget)
    (cell : ParameterCell (pieces.get index)) (member : cell ∈ mesh.cells)
    (leftStage rightStage : Nat)
    (left : Box.SeparationCertificate (root.stateAt leftStage).box (Box.Point.pointBox ⟨cell.lower, 0⟩))
    (right : Box.SeparationCertificate (root.stateAt rightStage).box (Box.Point.pointBox ⟨cell.upper, 0⟩))
    (covers : max start (max leftStage rightStage) < start + budget)
    (axis : (root.stateAt (max start (max leftStage rightStage))).box.yLower ≤ 0 ∧
      0 ≤ (root.stateAt (max start (max leftStage rightStage))).box.yUpper)
    (overlap : cell.lower ≤ (root.stateAt (max start (max leftStage rightStage))).box.xUpper ∧
      (root.stateAt (max start (max leftStage rightStage))).box.xLower ≤ cell.upper) :
    (attempt.location root index mesh).isSome = true := by
  let stage := max start (max leftStage rightStage)
  have startOrder : start ≤ stage := Purelib.Data.Nat.Order.le_max_left _ _
  have leftOrder : leftStage ≤ stage :=
    (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have rightOrder : rightStage ≤ stage :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have fit := cell.fit_of_separations root leftOrder rightOrder left right axis overlap
  exact attempt.location_isSome_of_fit root index mesh stage startOrder covers cell member fit.1.le fit.2.le

/-- Read the first boundary cell of the original nonempty piece mesh. -/
@[expose] def PieceMeshes.firstCell {piece : RawPiece n} {tail : List (RawPiece n)} :
    PieceMeshes (piece :: tail) → ParameterCell piece
  | .cons mesh _ => mesh.head

/-- The first original boundary cell starts at the original path endpoint. -/
theorem PieceMeshes.firstCell_lower {piece : RawPiece n} {tail : List (RawPiece n)}
    (meshes : PieceMeshes (piece :: tail)) : meshes.firstCell.lower = piece.start := by
  cases meshes with
  | cons mesh _ => exact mesh.head_lower

/-- Read the final boundary cell along the original checked chain and its meshes. -/
@[expose] def PieceMeshes.lastCell : {pieces : List (RawPiece n)} → (chain : Chain pieces) →
    PieceMeshes pieces → ParameterCell chain.lastPiece
  | _, .single _ _, .cons mesh .nil => mesh.last
  | _, .cons _ _ _ _ rest, .cons _ meshes => meshes.lastCell rest

/-- The last original boundary cell ends at the original path endpoint. -/
theorem PieceMeshes.lastCell_upper : {pieces : List (RawPiece n)} → (chain : Chain pieces) →
    (meshes : PieceMeshes pieces) → (meshes.lastCell chain).upper = chain.lastPiece.stop
  | _, .single _ _, .cons mesh .nil => mesh.last_upper
  | _, .cons _ _ _ _ rest, .cons _ meshes => meshes.lastCell_upper rest

/-- Read both boundary cells of the same original tracked join. -/
@[expose] def PieceMeshes.joinCells {pieces : List (RawPiece n)} {chain : Chain pieces}
    {start : Nat} (meshes : PieceMeshes pieces) (found : TrackJoinMatch root start chain) :
    ParameterCell (pieces.get found.location.leftIndex) × ParameterCell (pieces.get found.location.rightIndex) :=
  ((meshes.atIndex found.location.leftIndex).last, (meshes.atIndex found.location.rightIndex).head)

/-- The retained cells meet at the original join and retain its original root coordinate. -/
theorem PieceMeshes.joinCells_join {pieces : List (RawPiece n)} {chain : Chain pieces}
    {start : Nat} (meshes : PieceMeshes pieces) (found : TrackJoinMatch root start chain) :
    (meshes.joinCells root found).1.upper = (meshes.joinCells root found).2.lower ∧
      found.candidate.point = ⟨(meshes.joinCells root found).1.upper, 0⟩ := by
  change (meshes.atIndex found.location.leftIndex).last.upper =
      (meshes.atIndex found.location.rightIndex).head.lower ∧
    found.candidate.point = ⟨(meshes.atIndex found.location.leftIndex).last.upper, 0⟩
  rw [CellMesh.last_upper, CellMesh.head_lower]
  exact ⟨found.location.join.1, found.location.point_eq⟩

/-- Read the actual piece meshes retained by the path preparations. -/
@[expose] def PathMeshAttempts.meshes {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
    (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper) :
    {pieces : List (RawPiece n)} →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces → PieceMeshes pieces
  | _, .nil => .nil
  | _, .cons _ mesh _ rest => .cons mesh (rest.meshes positive budget ordered height heightPositive proper)

/-- Read the Hermitian evidence at an original bounded piece index. -/
theorem PathMeshAttempts.indexHermitian {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper) :
    {pieces : List (RawPiece n)} →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces →
    (index : Fin pieces.length) → CoefficientHermitian (pieces.get index)
  | _, .cons hermitian _ _ _, ⟨0, _⟩ => hermitian
  | _, .cons _ _ _ rest, ⟨index + 1, bound⟩ =>
      rest.indexHermitian positive budget ordered height heightPositive proper
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the existing mesh preparation at an original bounded piece index. -/
def PathMeshAttempts.indexPreparation {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper) :
    {pieces : List (RawPiece n)} →
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces) →
    (index : Fin pieces.length) →
    MeshPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.indexHermitian positive budget ordered height heightPositive proper index)
      ((attempts.meshes positive budget ordered height heightPositive proper).atIndex index)
  | _, .cons _ _ prepared _, ⟨0, _⟩ => prepared
  | _, .cons _ _ _ rest, ⟨index + 1, bound⟩ =>
      rest.indexPreparation positive budget ordered height heightPositive proper
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Equal endpoints identify cells of the same original piece. -/
theorem ParameterCell.eq_of_endpoints {piece : RawPiece n} (a b : ParameterCell piece)
    (lower : a.lower = b.lower) (upper : a.upper = b.upper) : a = b := by
  cases a with
  | mk al au ao ain aout =>
    cases b with
    | mk bl bu bo bin bout =>
      cases lower
      cases upper
      rfl

/-- The first original cell is a member of the retained mesh. -/
theorem CellMesh.head_mem {piece : RawPiece n} : {first last : Rational} →
    (mesh : CellMesh piece first last) → mesh.head ∈ mesh.cells
  | _, _, .single _ => List.Mem.head _
  | _, _, .cons _ _ => List.Mem.head _

/-- Select the cached attempt of an original cell known to occur in the mesh.

The finite search compares cell endpoints and selects the first equal cell;
membership rules out the impossible missing case. It never prepares the cell again. -/
def MeshPreparation.atCell {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {first last : Rational} → {mesh : CellMesh piece first last} →
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) →
    (cell : ParameterCell piece) → cell ∈ mesh.cells →
      FullCellPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) cell
  | _, _, _, .single (cell := firstCell) prepared, cell, member => by
      have same : cell = firstCell := by
        change cell ∈ [firstCell] at member
        cases member with
        | head => rfl
        | tail _ impossible => cases impossible
      cases same
      exact prepared
  | _, _, _, .cons (cell := firstCell) (tail := tail) prepared rest, cell, member =>
      if same : cell.lower = firstCell.lower ∧ cell.upper = firstCell.upper then
        (ParameterCell.eq_of_endpoints cell firstCell same.1 same.2).symm ▸ prepared
      else
        rest.atCell positive budget ordered height heightPositive proper cell (by
          have casesMember : cell = firstCell ∨ cell ∈ tail.cells := by
            change cell ∈ firstCell :: tail.cells at member
            cases member with
            | head => exact Or.inl rfl
            | tail _ member => exact Or.inr member
          cases casesMember with
          | inl equal => exact False.elim (same ⟨congrArg ParameterCell.lower equal,
              congrArg ParameterCell.upper equal⟩)
          | inr member => exact member)

/-- A sufficient fitting stage selects the actual returned cell's existing preparation.

The returned location is the scan's own result, which may precede the
sufficient stage and select a different fitting cell. Its preparation is read
from the same retained mesh cache; unresolved outcomes remain unchanged. -/
def RootCellAttempt.preparationOfFit {left right epsilon : Rational} (positive : 0 < epsilon)
    (preparationBudget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {hermitian : CoefficientHermitian (pieces.get index)} {start budget : Nat}
    (attempt : RootCellAttempt root index mesh start budget)
    (prepared : MeshPreparation positive preparationBudget ordered height heightPositive proper
      (hermitian := hermitian) mesh)
    (stage : Nat) (lower : start ≤ stage) (upper : stage < start + budget)
    (cell : ParameterCell (pieces.get index)) (member : cell ∈ mesh.cells)
    (first : cell.lower ≤ (root.stateAt stage).box.xLower)
    (last : (root.stateAt stage).box.xUpper ≤ cell.upper) :
    Σ located : {located : RootCellLocation root index mesh // attempt.location root index mesh = some located},
      FullCellPreparation positive preparationBudget ordered height heightPositive proper
        (hermitian := hermitian) located.val.cell := by
  let located := attempt.locationOfFit root index mesh stage lower upper cell member first last
  exact ⟨located, prepared.atCell positive preparationBudget ordered height heightPositive proper
    located.val.cell located.val.member⟩

/-- Endpoint separations select the actual scan result and its retained cell preparation.

The common separation stage must be covered by the request and the original
box must meet the real axis and overlap the same cell there. An earlier
successful stage retains its own cell and cached preparation. -/
def RootCellAttempt.preparationOfSeparations {left right epsilon : Rational} (positive : 0 < epsilon)
    (preparationBudget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {hermitian : CoefficientHermitian (pieces.get index)} {start budget : Nat}
    (attempt : RootCellAttempt root index mesh start budget)
    (prepared : MeshPreparation positive preparationBudget ordered height heightPositive proper
      (hermitian := hermitian) mesh)
    (cell : ParameterCell (pieces.get index)) (member : cell ∈ mesh.cells) (leftStage rightStage : Nat)
    (leftClear : Box.SeparationCertificate (root.stateAt leftStage).box (Box.Point.pointBox ⟨cell.lower, 0⟩))
    (rightClear : Box.SeparationCertificate (root.stateAt rightStage).box (Box.Point.pointBox ⟨cell.upper, 0⟩))
    (covers : max start (max leftStage rightStage) < start + budget)
    (axis : (root.stateAt (max start (max leftStage rightStage))).box.yLower ≤ 0 ∧
      0 ≤ (root.stateAt (max start (max leftStage rightStage))).box.yUpper)
    (overlap : cell.lower ≤ (root.stateAt (max start (max leftStage rightStage))).box.xUpper ∧
      (root.stateAt (max start (max leftStage rightStage))).box.xLower ≤ cell.upper) :
    Σ located : {located : RootCellLocation root index mesh // attempt.location root index mesh = some located},
      FullCellPreparation positive preparationBudget ordered height heightPositive proper
        (hermitian := hermitian) located.val.cell := by
  let stage := max start (max leftStage rightStage)
  have startOrder : start ≤ stage := Purelib.Data.Nat.Order.le_max_left _ _
  have leftOrder : leftStage ≤ stage :=
    (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have rightOrder : rightStage ≤ stage :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have fit := cell.fit_of_separations root leftOrder rightOrder leftClear rightClear axis overlap
  exact attempt.preparationOfFit root index mesh positive preparationBudget ordered height heightPositive proper
    prepared stage startOrder covers cell member fit.1.le fit.2.le

/-- Read the first piece's Hermitian evidence from its retained preparation. -/
theorem PathMeshAttempts.firstHermitian {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)} :
    PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail) →
      CoefficientHermitian piece
  | .cons hermitian _ _ _ => hermitian

/-- Read the existing first-cell attempt, including its unresolved outcome. -/
def PathMeshAttempts.firstPreparation {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail)) :
    FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.firstHermitian positive budget ordered height heightPositive proper)
      (attempts.meshes positive budget ordered height heightPositive proper).firstCell := by
  cases attempts with
  | cons _ _ prepared _ => exact prepared.head positive budget ordered height heightPositive proper

/-- Read the final piece's Hermitian evidence along the original checked chain. -/
theorem PathMeshAttempts.lastHermitian {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper) :
    {pieces : List (RawPiece n)} → (chain : Chain pieces) →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces →
      CoefficientHermitian chain.lastPiece
  | _, .single _ _, .cons hermitian _ _ .nil => hermitian
  | _, .cons _ _ _ _ chain, .cons _ _ _ rest =>
      rest.lastHermitian positive budget ordered height heightPositive proper chain

/-- Read the existing final-cell attempt along the original checked chain. -/
def PathMeshAttempts.lastPreparation {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper) :
    {pieces : List (RawPiece n)} → (chain : Chain pieces) →
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces) →
    FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.lastHermitian positive budget ordered height heightPositive proper chain)
      ((attempts.meshes positive budget ordered height heightPositive proper).lastCell chain)
  | _, .single _ _, .cons _ _ prepared .nil =>
      prepared.last positive budget ordered height heightPositive proper
  | _, .cons _ _ _ _ chain, .cons _ _ _ rest =>
      rest.lastPreparation positive budget ordered height heightPositive proper chain

/-- Select the retained preparations of both cells incident to an original exact-root join.

The returned cells and unresolved outcomes are read from the original path
preparations. The displayed piece equalities refer to the join's original
bounded indices, not to a separately reconstructed path. -/
def PathMeshAttempts.atRootJoin {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
    (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper) :
    {pieces : List (RawPiece n)} → {chain : Chain pieces} →
    {candidate : Purelib.Polynomial.Dense.Gaussian.Roots.Certificate.ExactRoot polynomial} →
    (location : ExactRootJoin candidate chain) →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces →
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper //
      join.first = pieces.get location.leftIndex ∧ join.next = pieces.get location.rightIndex}
  | _, _, _, .here (left := first) (right := next) (bounds := bounds) (entries := entries) _,
      .cons firstHermitian firstMesh firstPrepared (.cons nextHermitian nextMesh nextPrepared _) =>
    ⟨⟨first, next, firstMesh.last, nextMesh.head,
      ⟨bounds, entries, firstHermitian, nextHermitian, firstMesh.last_upper, nextMesh.head_lower⟩,
      firstPrepared.last positive budget ordered height heightPositive proper,
      nextPrepared.head positive budget ordered height heightPositive proper⟩, rfl, rfl⟩
  | _, _, _, .later location, .cons _ _ _ remaining =>
      atRootJoin positive budget ordered height heightPositive proper location remaining

/-- Both join cells are the cells of the meshes retained by the same attempts. -/
theorem PathMeshAttempts.atRootJoin_cells {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {pieces : List (RawPiece n)} {chain : Chain pieces} {start : Nat}
    (found : TrackJoinMatch root start chain)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces) :
    HEq (attempts.atRootJoin positive budget ordered height heightPositive proper found.location).val.firstCell
        ((attempts.meshes positive budget ordered height heightPositive proper).joinCells root found).1 ∧
      HEq (attempts.atRootJoin positive budget ordered height heightPositive proper found.location).val.nextCell
        ((attempts.meshes positive budget ordered height heightPositive proper).joinCells root found).2 := by
  cases found with
  | mk candidate location comparison equal =>
    induction location with
    | here =>
      cases attempts with
      | cons _ _ _ tail => cases tail; exact ⟨HEq.rfl, HEq.rfl⟩
    | later location ih =>
      cases attempts with
      | cons _ _ _ tail => exact ih tail comparison equal

/-- Original mesh-cell data selected by a retained root classification.

Interior classifications retain their bounded cell attempt. Endpoint and join
classifications retain their original incident cells and exact coordinates;
excluded and unresolved classifications do not start an extra cell scan. -/
@[expose] def ClassifiedRootCellAttempt {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (meshes : PieceMeshes (piece :: tail)) (cellStart cellBudget : Nat) :
    RootLocation.Classification cache → Type
  | .interior _ _ location _ =>
      RootCellAttempt root location.index (meshes.atIndex location.index) cellStart cellBudget
  | .first reading _ => {cell : ParameterCell piece // reading.value = ⟨cell.lower, 0⟩}
  | .last reading _ => {cell : ParameterCell chain.lastPiece // reading.value = ⟨cell.upper, 0⟩}
  | .join found _ =>
      {cells : ParameterCell ((piece :: tail).get found.location.leftIndex) ×
          ParameterCell ((piece :: tail).get found.location.rightIndex) //
        cells.1.upper = cells.2.lower ∧ found.candidate.point = ⟨cells.1.upper, 0⟩}
  | _ => PUnit

/-- Execute cell selection only for the retained classification's interior branch. -/
@[expose] def prepareClassifiedRootCells {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (meshes : PieceMeshes (piece :: tail)) (cellStart cellBudget : Nat) :
    (classification : RootLocation.Classification cache) →
      ClassifiedRootCellAttempt root cache meshes cellStart cellBudget classification
  | .interior _ _ location _ => meshes.locateRoot root location.index cellStart cellBudget
  | .above _ => PUnit.unit
  | .below _ => PUnit.unit
  | .first _ same => ⟨meshes.firstCell, by
      rw [meshes.firstCell_lower]
      exact cache.endpoints.first_value same⟩
  | .last _ same => ⟨meshes.lastCell chain, by
      rw [meshes.lastCell_upper chain]
      exact cache.endpoints.last_value same⟩
  | .join found _ => ⟨meshes.joinCells root found, meshes.joinCells_join root found⟩
  | .before _ _ _ _ => PUnit.unit
  | .after _ _ _ _ => PUnit.unit
  | .unresolved _ _ _ _ _ _ _ => PUnit.unit

/-- Classify the original cache once and retain its corresponding bounded cell attempt. -/
@[expose] def PieceMeshes.classifyRootCells {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (meshes : PieceMeshes (piece :: tail))
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (cellStart cellBudget : Nat) :
    Σ classification : RootLocation.Classification cache,
      ClassifiedRootCellAttempt root cache meshes cellStart cellBudget classification :=
  let classification := cache.classify
  ⟨classification, prepareClassifiedRootCells root cache meshes cellStart cellBudget classification⟩

/-- The mesh preparation retains the exact classification returned by the original cache. -/
theorem PieceMeshes.classifyRootCells_classification {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (meshes : PieceMeshes (piece :: tail))
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (cellStart cellBudget : Nat) :
    (meshes.classifyRootCells root cache cellStart cellBudget).1 = cache.classify := rfl

/-- Boundary preparations indexed by the original cached classification and cells.

The endpoint and join cases reuse the existing path preparations. Other
classifications retain their original cell attempt without inventing a boundary result. -/
@[expose] def ClassifiedBoundaryPreparation {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail)) :
    RootLocation.Classification cache → Type 1
  | .first _ _ => FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.firstHermitian positive budget ordered height heightPositive proper)
      (attempts.meshes positive budget ordered height heightPositive proper).firstCell
  | .last _ _ => FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.lastHermitian positive budget ordered height heightPositive proper chain)
      ((attempts.meshes positive budget ordered height heightPositive proper).lastCell chain)
  | .join found _ =>
      {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper //
        join.first = (piece :: tail).get found.location.leftIndex ∧
        join.next = (piece :: tail).get found.location.rightIndex ∧
        HEq join.firstCell
          ((attempts.meshes positive budget ordered height heightPositive proper).joinCells root found).1 ∧
        HEq join.nextCell
          ((attempts.meshes positive budget ordered height heightPositive proper).joinCells root found).2}
  | _ => PUnit

/-- Select boundary preparations from the very attempts supplying classified cells. -/
def PathMeshAttempts.classifiedBoundary {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail)) :
    (classification : RootLocation.Classification cache) →
      ClassifiedBoundaryPreparation root positive budget ordered height heightPositive proper
        cache attempts classification
  | .first _ _ => attempts.firstPreparation positive budget ordered height heightPositive proper
  | .last _ _ => attempts.lastPreparation positive budget ordered height heightPositive proper chain
  | .join found _ =>
      let selected := attempts.atRootJoin positive budget ordered height heightPositive proper found.location
      ⟨selected.val, selected.property.1, selected.property.2,
        attempts.atRootJoin_cells root positive budget ordered height heightPositive proper found⟩
  | .interior _ _ _ _ => PUnit.unit
  | .above _ => PUnit.unit
  | .below _ => PUnit.unit
  | .before _ _ _ _ => PUnit.unit
  | .after _ _ _ _ => PUnit.unit
  | .unresolved _ _ _ _ _ _ _ => PUnit.unit

/-- An interior scan's cached cell preparation, when that scan found an original cell.

The result is indexed by the same retained scan. An exhausted scan has no
preparation result, and remains available to the caller. -/
@[expose] def ClassifiedInteriorPreparation {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    (cellStart cellBudget : Nat) :
    (classification : RootLocation.Classification cache) →
    ClassifiedRootCellAttempt root cache (attempts.meshes positive budget ordered height heightPositive proper)
      cellStart cellBudget classification → Type 1
  | .interior _ _ location _, scan =>
    match scan.location root location.index
        ((attempts.meshes positive budget ordered height heightPositive proper).atIndex location.index) with
    | none => PUnit
    | some located => FullCellPreparation positive budget ordered height heightPositive proper
        (hermitian := attempts.indexHermitian positive budget ordered height heightPositive proper location.index)
        located.cell
  | _, _ => PUnit

/-- Select a located interior cell's existing preparation from the same path attempts. -/
def PathMeshAttempts.classifiedInterior {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    (cellStart cellBudget : Nat) :
    (classification : RootLocation.Classification cache) →
    (scan : ClassifiedRootCellAttempt root cache
      (attempts.meshes positive budget ordered height heightPositive proper) cellStart cellBudget classification) →
    ClassifiedInteriorPreparation root positive budget ordered height heightPositive proper
      cache attempts cellStart cellBudget classification scan
  | .interior _ _ location _, scan => by
    change match scan.location root location.index
        ((attempts.meshes positive budget ordered height heightPositive proper).atIndex location.index) with
      | none => PUnit
      | some located => FullCellPreparation positive budget ordered height heightPositive proper
          (hermitian := attempts.indexHermitian positive budget ordered height heightPositive proper location.index)
          located.cell
    cases scan.location root location.index
        ((attempts.meshes positive budget ordered height heightPositive proper).atIndex location.index) with
    | none => exact PUnit.unit
    | some located =>
      exact (attempts.indexPreparation positive budget ordered height heightPositive proper location.index).atCell
        positive budget ordered height heightPositive proper located.cell located.member
  | .first _ _, _ => PUnit.unit
  | .last _ _, _ => PUnit.unit
  | .join _ _, _ => PUnit.unit
  | .above _, _ => PUnit.unit
  | .below _, _ => PUnit.unit
  | .before _ _ _ _, _ => PUnit.unit
  | .after _ _ _ _, _ => PUnit.unit
  | .unresolved _ _ _ _ _ _ _, _ => PUnit.unit

/-- Classify once and retain its original cell scan and cached boundary preparation. -/
def PathMeshAttempts.classifyPreparedRootCells {left right epsilon : Rational} (positive : 0 < epsilon)
    (budget : Nat) (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    (cellStart cellBudget : Nat) :
    Σ classification : RootLocation.Classification cache,
      Σ scan : ClassifiedRootCellAttempt root cache
        (attempts.meshes positive budget ordered height heightPositive proper)
        cellStart cellBudget classification,
      ClassifiedBoundaryPreparation root positive budget ordered height heightPositive proper
        cache attempts classification ×
      ClassifiedInteriorPreparation root positive budget ordered height heightPositive proper
        cache attempts cellStart cellBudget classification scan :=
  let classification := cache.classify
  let scan := prepareClassifiedRootCells root cache
    (attempts.meshes positive budget ordered height heightPositive proper) cellStart cellBudget classification
  ⟨classification, scan,
    attempts.classifiedBoundary root positive budget ordered height heightPositive proper cache classification,
    attempts.classifiedInterior root positive budget ordered height heightPositive proper
      cache cellStart cellBudget classification scan⟩

/-- The combined selection retains the classifier's actual computed result. -/
theorem PathMeshAttempts.classifyPreparedRootCells_classification {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {piece : RawPiece n} {tail : List (RawPiece n)}
    {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {classificationStart classificationBudget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource classificationStart classificationBudget)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    (cellStart cellBudget : Nat) :
    (attempts.classifyPreparedRootCells root positive budget ordered height heightPositive proper
      cache cellStart cellBudget).1 = cache.classify := by
  unfold PathMeshAttempts.classifyPreparedRootCells
  rfl

end Purelib.LinearAlgebra.SpectralFlow.Clusters
