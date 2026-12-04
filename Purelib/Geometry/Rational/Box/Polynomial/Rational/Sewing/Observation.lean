module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The saved side heads read the same original ordered program-output word. -/
private theorem head_word {count : Nat} (programs : VectorData (VectorData RefinementProgram 4) count)
    (heads : Fin count × Fin 4 → CoherentNamed)
    (original : ∀ occurrence, heads occurrence = (occurrenceProgram programs occurrence).output) :
    ∀ word : List (Fin count × Fin 4), Sum.sumList (word.map heads) =
      RefinementProgram.outputSum (word.map (occurrenceProgram programs))
  | [] => rfl
  | occurrence :: remaining => congrArg₂ CoherentNamed.add (original occurrence)
      (head_word programs heads original remaining)

/-- The original cell comparisons relate the two supplied complete ordered observation heads.

Every local comparison and side observation head is retained. The original cell word may be empty or repeat
indices; only missing proper tails are constructed by the existing observed flattening operation.
-/
def comparison_ofRows {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count} (locals : Bank areas programs)
    (heads : Fin count × Fin 4 → CoherentNamed)
    (headOriginal : ∀ occurrence, heads occurrence = (occurrenceProgram programs occurrence).output)
    (rows : VectorData (List (Fin count)) count)
    (targets : VectorData (List (Fin count × Fin 4)) count)
    (rowsOriginal : ∀ index, rows.get index = [index])
    (targetsOriginal : ∀ index, targets.get index = [(index, 0), (index, 1), (index, 2), (index, 3)])
    (indices : List (Fin count)) (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (indices.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList
      ((indices.flatMap fun index => [(index, 0), (index, 1), (index, 2), (index, 3)]).map heads)) :
    Equivalence.NamedEquivalent area.name sides.name := by
  let areaHeads := fun index : Fin count => (locals.get index).area
  let meanings : DependentVector (fun index =>
      Sum.OutputComparison ((rows.get index).map areaHeads) ((targets.get index).map heads)) :=
    .ofFn fun index =>
      ⟨CoherentNamed.add (areaHeads index) (CoherentNamed.Coherence.exact 0), (locals.get index).sides,
        ⟨(Arithmetic.Add.coherentAdd_zero_right (areaHeads index)).trans (locals.get index).comparison,
          by rewrite [rowsOriginal]; rfl, by
            rewrite [targetsOriginal]
            exact (locals.get index).sides_eq.trans
              (head_word programs heads headOriginal [(index, 0), (index, 1), (index, 2), (index, 3)]).symm⟩⟩
  have rowWord : ∀ word : List (Fin count), word.flatMap (fun index => rows.get index) = word := by
    intro word
    induction word with
    | nil => rfl
    | cons index remaining prior =>
      change rows.get index ++ (remaining.flatMap fun i => rows.get i) = index :: remaining
      rewrite [rowsOriginal, prior]
      rfl
  have targetWord : ∀ word : List (Fin count), word.flatMap (fun index => targets.get index) =
      word.flatMap (fun index => [(index, 0), (index, 1), (index, 2), (index, 3)]) := by
    intro word
    induction word with
    | nil => rfl
    | cons index remaining prior =>
      change targets.get index ++ (remaining.flatMap fun i => targets.get i) = _
      rewrite [targetsOriginal, prior]
      rfl
  have first : area = Sum.sumList ((indices.flatMap fun index => rows.get index).map areaHeads) := by
    rewrite [rowWord]
    exact areaOriginal
  have last : sides = Sum.sumList ((indices.flatMap fun index => targets.get index).map heads) := by
    rewrite [targetWord]
    exact sidesOriginal
  let compared := Sum.flatMap_ofObservations rows targets areaHeads heads meanings indices area sides first last
  have outputs := Sum.flatMap_ofObservations_original rows targets areaHeads heads meanings indices area sides
    first last
  exact Eq.mp (congrArg₂ (fun before after : CoherentNamed => Equivalence.NamedEquivalent before.name after.name)
    outputs.1 outputs.2) compared.2.2.val

/-- Compare supplied whole heads using original canonical singleton and four-side rows. -/
def comparison_ofOutputs {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count} (locals : Bank areas programs)
    (heads : Fin count × Fin 4 → CoherentNamed)
    (headOriginal : ∀ occurrence, heads occurrence = (occurrenceProgram programs occurrence).output)
    (indices : List (Fin count)) (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (indices.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList
      ((indices.flatMap fun index => [(index, 0), (index, 1), (index, 2), (index, 3)]).map heads)) :
    Equivalence.NamedEquivalent area.name sides.name :=
  let rows : VectorData (List (Fin count)) count := vectorOfFn fun index => [index]
  let targets : VectorData (List (Fin count × Fin 4)) count := vectorOfFn fun index =>
    [(index, 0), (index, 1), (index, 2), (index, 3)]
  comparison_ofRows locals heads headOriginal rows targets (vectorOfFn_apply _) (vectorOfFn_apply _)
    indices area sides areaOriginal sidesOriginal

/-- Adopt the supplied original whole outputs beside their derived ordered source comparison.

Both completed heads and all original local comparison and observation inputs remain unchanged; the cell
word is arbitrary and preserves every occurrence and its order.
-/
def sum_ofOutputs {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count} (locals : Bank areas programs)
    (heads : Fin count × Fin 4 → CoherentNamed)
    (headOriginal : ∀ occurrence, heads occurrence = (occurrenceProgram programs occurrence).output)
    (indices : List (Fin count)) (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (indices.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList
      ((indices.flatMap fun index => [(index, 0), (index, 1), (index, 2), (index, 3)]).map heads)) :
    SumComparison locals indices :=
  SumComparison.ofOutputs area sides areaOriginal
    (sidesOriginal.trans ((head_word programs heads headOriginal _).trans (congrArg RefinementProgram.outputSum
      (lookup_programs programs (occurrenceProgram programs) (fun _ => rfl) indices))))
    (comparison_ofOutputs locals heads headOriginal indices area sides areaOriginal sidesOriginal)

/-- The whole-output adopter returns the supplied two actual heads literally. -/
theorem sum_ofOutputs_original {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count} (locals : Bank areas programs)
    (heads : Fin count × Fin 4 → CoherentNamed)
    (headOriginal : ∀ occurrence, heads occurrence = (occurrenceProgram programs occurrence).output)
    (indices : List (Fin count)) (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (indices.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList
      ((indices.flatMap fun index => [(index, 0), (index, 1), (index, 2), (index, 3)]).map heads)) :
    (sum_ofOutputs locals heads headOriginal indices area sides areaOriginal sidesOriginal).area = area ∧
      (sum_ofOutputs locals heads headOriginal indices area sides areaOriginal sidesOriginal).sides = sides := by
  exact SumComparison.ofOutputs_outputs _ _ _ _ _

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

end
