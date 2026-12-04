module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
public import Purelib.Data.List.Search

/-! The first fitting original cell and its bounded occurrence. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Data.List.Search
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial WindingOneTrack CertifiedName)

/-- The displayed box's real interval fits inside this original parameter cell. -/
@[expose] def cellFits {n : Nat} {piece : RawPiece n} (box : Box) (cell : ParameterCell piece) : Prop :=
  cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper

/-- Fitting is decidable from the original rational endpoints. -/
instance {n : Nat} {piece : RawPiece n} (box : Box) (cell : ParameterCell piece) :
    Decidable (cellFits box cell) :=
  inferInstanceAs (Decidable (cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper))

/-- Forgetting the original box lookup's proof fields reads the same first fitting cell.

The two finite searches traverse the same ordered list and use the same fit
decision. Neither a later equal cell nor a later fitting cell is substituted. -/
theorem findBoxCell_firstValue {n : Nat} {piece : RawPiece n}
    (cells : List (ParameterCell piece)) (box : Box) :
    (findBoxCell cells box).map Subtype.val =
      firstValue (cellFits box) (fun cell => inferInstanceAs (Decidable (cellFits box cell))) cells := by
  induction cells with
  | nil =>
    rw [findBoxCell, firstValue_nil]
    rfl
  | cons head tail ih =>
    by_cases fit : cellFits box head
    · have accepted : head.lower ≤ box.xLower ∧ box.xUpper ≤ head.upper := fit
      rw [findBoxCell, dite_eq_left accepted, firstValue_cons_pos _ _ _ _ fit]
      rfl
    · have rejected : ¬ (head.lower ≤ box.xLower ∧ box.xUpper ≤ head.upper) := fit
      rw [findBoxCell, dite_eq_right rejected, firstValue_cons_neg _ _ _ _ fit]
      rw [← ih]
      cases findBoxCell tail box <;> rfl

/-- Recover the first fitting bounded occurrence selected by the original box lookup.

The exact returned cell, original list and prior rejections are retained. The
finite occurrence scan is derived from the existing selected value and its
fit evidence, without choosing from an erased existence proof. -/
def findBoxCellOccurrence {n : Nat} {piece : RawPiece n}
    (cells : List (ParameterCell piece)) (box : Box)
    (found : {cell : ParameterCell piece // cell ∈ cells ∧ cellFits box cell})
    (selection : findBoxCell cells box = some found) :
    {occurrence : Occurrence (cellFits box) cells // occurrence.entry = found.val ∧
      firstOccurrence (cellFits box) (fun cell => inferInstanceAs (Decidable (cellFits box cell))) cells =
        some occurrence} := by
  let occurrence := firstAccepted (cellFits box) (fun cell => inferInstanceAs (Decidable (cellFits box cell))) cells
    ⟨found.val, found.property.1, found.property.2⟩
  have values := findBoxCell_firstValue cells box
  rw [selection] at values
  rw [firstValue_eq_occurrence, occurrence.property] at values
  have same : occurrence.val.entry = found.val := by
    exact (Option.some.inj values).symm
  exact ⟨occurrence.val, same, occurrence.property⟩

/-- Read the first-fitting bounded cell occurrence of the original root scan.

The result follows the scan's retained found/next branches. A scan with no
location returns no occurrence, while a found location keeps the exact cell,
root-box stage and the proof that every earlier cell failed the same fit test. -/
def RootCellAttempt.selectedOccurrence {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (index : Fin pieces.length) (mesh : PieceCellMesh (pieces.get index)) :
    {start budget : Nat} → (attempt : RootCellAttempt root index mesh start budget) →
      match attempt.location root index mesh with
      | none => PUnit
      | some located => {occurrence : Occurrence (cellFits (root.stateAt located.stage).box) mesh.cells //
          occurrence.entry = located.cell}
  | _, _, .exhausted => PUnit.unit
  | _, _, .found box boxEq located stageEq selection => by
    have sameBox : box = (root.stateAt located.stage).box := by
      rw [stageEq]
      exact boxEq
    let found : {cell : ParameterCell (pieces.get index) // cell ∈ mesh.cells ∧ cellFits box cell} :=
      ⟨located.cell, located.member, by rw [sameBox]; exact located.fit⟩
    have selected : findBoxCell mesh.cells box = some found := selection
    let occurrence := findBoxCellOccurrence mesh.cells box found selected
    cases sameBox
    exact ⟨occurrence.val, occurrence.property.1⟩
  | _, _, .next _ _ _ rest => selectedOccurrence root index mesh rest

end Purelib.LinearAlgebra.SpectralFlow.Clusters
