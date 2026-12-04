module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Filter
import Purelib.Tactic.QuotientFreeOmega

/-! Exact parameter incidences in the original path meshes. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat} {piece : RawPiece n}
variable {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

/-- Read the preparation at an original mesh-list index, including repeated equal cells. -/
def MeshPreparation.atIndex {hermitian : CoefficientHermitian piece} :
    {first last : Rational} → {mesh : CellMesh piece first last} →
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) →
    (index : Fin mesh.cells.length) →
      FullCellPreparation positive budget ordered height heightPositive proper
        (hermitian := hermitian) (mesh.cells.get index)
  | _, _, _, .single prepared, ⟨0, _⟩ => prepared
  | _, _, _, .single _, ⟨index + 1, bound⟩ => by
      change index + 1 < 1 at bound
      omega0
  | _, _, _, .cons prepared _, ⟨0, _⟩ => prepared
  | _, _, _, .cons _ rest, ⟨index + 1, bound⟩ =>
      atIndex rest ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Original bounded piece and cell positions in the supplied mesh family. -/
abbrev MeshOccurrence {pieces : List (RawPiece n)} (meshes : PieceMeshes pieces) :=
  (index : Fin pieces.length) × Fin (meshes.atIndex index).cells.length

/-- Enumerate every original piece/cell occurrence in path order. -/
@[expose] def PieceMeshes.occurrences {pieces : List (RawPiece n)} (meshes : PieceMeshes pieces) :
    List (MeshOccurrence meshes) :=
  (List.ofFn fun index : Fin pieces.length => index).flatMap fun index =>
    List.ofFn fun cell : Fin (meshes.atIndex index).cells.length => ⟨index, cell⟩

/-- Every original bounded occurrence appears in the enumeration. -/
theorem PieceMeshes.mem_occurrences {pieces : List (RawPiece n)} (meshes : PieceMeshes pieces)
    (occurrence : MeshOccurrence meshes) : occurrence ∈ meshes.occurrences := by
  cases occurrence with
  | mk index cell =>
    apply Purelib.Data.List.Flatten.mem_flatMap.mpr
    exact ⟨index, Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩,
      Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨cell, rfl⟩⟩

/-- Read the actual original cell at a bounded occurrence. -/
@[expose] def MeshOccurrence.cell {pieces : List (RawPiece n)} {meshes : PieceMeshes pieces}
    (occurrence : MeshOccurrence meshes) : ParameterCell (pieces.get occurrence.1) :=
  (meshes.atIndex occurrence.1).cells.get occurrence.2

/-- Enumerate all original cell occurrences containing the displayed parameter. -/
@[expose] def PieceMeshes.incidences {pieces : List (RawPiece n)} (meshes : PieceMeshes pieces)
    (value : Rational) : List (MeshOccurrence meshes) :=
  meshes.occurrences.filter fun occurrence =>
    decide (occurrence.cell.lower ≤ value ∧ value ≤ occurrence.cell.upper)

/-- An original occurrence is returned exactly when its cell contains the parameter. -/
theorem PieceMeshes.mem_incidences {pieces : List (RawPiece n)} (meshes : PieceMeshes pieces)
    (value : Rational) (occurrence : MeshOccurrence meshes) :
    occurrence ∈ meshes.incidences value ↔
      occurrence.cell.lower ≤ value ∧ value ≤ occurrence.cell.upper := by
  constructor
  · intro member
    exact of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp member).2
  · intro bounds
    exact Purelib.Data.List.Filter.mem_filter.mpr ⟨meshes.mem_occurrences occurrence, decide_eq_true bounds⟩

/-- Read the exact retained preparation at the original piece and cell positions. -/
def PathMeshAttempts.occurrencePreparation {pieces : List (RawPiece n)}
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces)
    (occurrence : MeshOccurrence (attempts.meshes positive budget ordered height heightPositive proper)) :
    FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.indexHermitian positive budget ordered height heightPositive proper occurrence.1)
      occurrence.cell :=
  (attempts.indexPreparation positive budget ordered height heightPositive proper occurrence.1).atIndex
    positive budget ordered height heightPositive proper occurrence.2

/-- Every piece containing a parameter contributes an original incident cell occurrence. -/
theorem PieceMeshes.exists_incidence_at_piece {pieces : List (RawPiece n)} (meshes : PieceMeshes pieces)
    (value : Rational) (index : Fin pieces.length)
    (inside : (pieces.get index).start ≤ value ∧ value ≤ (pieces.get index).stop) :
    ∃ cell : Fin (meshes.atIndex index).cells.length, (⟨index, cell⟩ : MeshOccurrence meshes) ∈
      meshes.incidences value := by
  let mesh := meshes.atIndex index
  obtain ⟨cell, member, lower, upper⟩ := mesh.covers value inside
  have table : List.ofFn (fun i : Fin mesh.cells.length => mesh.cells.get i) = mesh.cells :=
    Purelib.Data.List.OfFn.Basic.ofFn_getElem mesh.cells
  rw [← table] at member
  obtain ⟨cellIndex, same⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member
  refine ⟨cellIndex, (meshes.mem_incidences value ⟨index, cellIndex⟩).mpr ?_⟩
  change (mesh.cells.get cellIndex).lower ≤ value ∧ value ≤ (mesh.cells.get cellIndex).upper
  rw [same]
  exact ⟨lower, upper⟩

/-- An exact root at an original path join has incident cells on both pieces. -/
theorem PieceMeshes.exactRootJoin_incidences {polynomial : GaussianPolynomial} {root : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Chain pieces} (meshes : PieceMeshes pieces)
    (join : ExactRootJoin root chain) :
    (∃ cell : Fin (meshes.atIndex join.leftIndex).cells.length,
      (⟨join.leftIndex, cell⟩ : MeshOccurrence meshes) ∈ meshes.incidences root.point.re) ∧
    (∃ cell : Fin (meshes.atIndex join.rightIndex).cells.length,
      (⟨join.rightIndex, cell⟩ : MeshOccurrence meshes) ∈ meshes.incidences root.point.re) := by
  have leftValue : root.point.re = (pieces.get join.leftIndex).stop :=
    congrArg (fun value : Canonical => value.re) join.point_eq
  have rightValue : root.point.re = (pieces.get join.rightIndex).start := leftValue.trans join.join.1
  constructor
  · apply meshes.exists_incidence_at_piece root.point.re join.leftIndex
    rw [leftValue]
    exact ⟨(meshes.atIndex join.leftIndex).ordered, le_rfl⟩
  · apply meshes.exists_incidence_at_piece root.point.re join.rightIndex
    rw [rightValue]
    exact ⟨le_rfl, (meshes.atIndex join.rightIndex).ordered⟩

set_option genInjectivity false in
/-- Complete exact-parameter incidences and their original cached preparations.

The retained list is the actual finite selection, and every preparation is
read by both original bounded indices. Repeated equal cells remain distinct. -/
structure ExactIncidences {pieces : List (RawPiece n)}
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces)
    (value : Rational) where
  /-- The returned original piece and cell occurrences. -/
  occurrences : List (MeshOccurrence (attempts.meshes positive budget ordered height heightPositive proper))
  /-- The returned list is the actual complete finite selection. -/
  occurrences_eq : occurrences = (attempts.meshes positive budget ordered height heightPositive proper).incidences value
  /-- Read the preparation retained at each returned original occurrence. -/
  prepared : (index : Fin occurrences.length) →
    FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := attempts.indexHermitian positive budget ordered height heightPositive proper
        (occurrences.get index).1) (occurrences.get index).cell
  /-- Each readback is from the exact original piece and cell indices. -/
  prepared_eq : ∀ index, prepared index = attempts.occurrencePreparation positive budget ordered height
    heightPositive proper (occurrences.get index)

/-- Construct complete parameter incidences from the same retained path preparations. -/
def PathMeshAttempts.exactIncidences {pieces : List (RawPiece n)}
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces)
    (value : Rational) : ExactIncidences positive budget ordered height heightPositive proper attempts value :=
  let occurrences := (attempts.meshes positive budget ordered height heightPositive proper).incidences value
  ⟨occurrences, rfl,
    (fun index => attempts.occurrencePreparation positive budget ordered height heightPositive proper
      (occurrences.get index)), fun _ => rfl⟩

/-- The retained list contains exactly the original cells containing the parameter. -/
theorem ExactIncidences.mem_occurrences {pieces : List (RawPiece n)}
    {attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces} {value : Rational}
    (incidences : ExactIncidences positive budget ordered height heightPositive proper attempts value)
    (occurrence : MeshOccurrence (attempts.meshes positive budget ordered height heightPositive proper)) :
    occurrence ∈ incidences.occurrences ↔
      occurrence.cell.lower ≤ value ∧ value ≤ occurrence.cell.upper := by
  rw [incidences.occurrences_eq]
  exact (attempts.meshes positive budget ordered height heightPositive proper).mem_incidences value occurrence

end Purelib.LinearAlgebra.SpectralFlow.Clusters
