module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadial
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Approximation.Gaussian.Arithmetic.Mul
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Aggregate

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Read the actual saved source head at its original six-occurrence index. -/
@[expose] public def head (index : Fin 6) := (Boundary.observations.get index).output

/-- Original side occurrence selection keeps the same complete old stationary output. -/
private theorem side_head (position : Fin 3) : head (Sides.codes.get position) = Sides.observation.output := by
  rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl <;> rfl

/-- Original corner occurrence selection keeps its exact retained whole-root output. -/
public theorem corner_head (position : Fin 3) : head (Corners.codes.get position) =
    (Corners.observations.get position).output := by
  rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl <;> rfl

/-- Read each source occurrence as its original singleton input word. -/
@[expose] public def sourceRows : VectorData (List (Fin 6)) 6 := vectorOfFn fun index => [index]

/-- The actual singleton word retains its original occurrence index. -/
public theorem source_row_original (index : Fin 6) : sourceRows index = [index] := vectorOfFn_apply _ index

/-- A corner contributes its already retained radial cells in their exact original order. -/
public def rowCells (root : Fin 3) : List Radial.Canonical.Cell :=
  (Radial.positions.get root).map fun cell => ⟨root, cell⟩

/-- The bounded cell word is the exhaustive original radial partition enumeration. -/
private theorem row_cells_original (root : Fin 3) : rowCells root =
    List.ofFn (fun cell : Fin (Radial.partitions.get root).count => (⟨root, cell⟩ : Radial.Canonical.Cell)) := by
  dsimp only [rowCells]
  rewrite [Radial.positions_original]
  exact map_ofFn

/-- Only corners contribute radial cells; each genuine stationary zero source contributes the empty target word. -/
@[expose] public def targetRows : VectorData (List Radial.Canonical.Cell) 6 :=
  .cons [] (.cons (rowCells 0) (.cons [] (.cons (rowCells 1) (.cons [] (.cons (rowCells 2) .nil)))))

/-- The corner's actual target fold is the same retained radial word, with no sum factory replay. -/
private theorem target_fold (root : Fin 3) : (Radial.folds.get root).1 =
    Sum.sumList ((rowCells root).map Radial.Canonical.head) := by
  exact (Radial.output_original root).trans (congrArg Sum.sumList
    (Map.map_map Radial.Canonical.head
      (fun cell : Fin (Radial.partitions.get root).count => (⟨root, cell⟩ : Radial.Canonical.Cell))
      (Radial.positions.get root)).symm)

/-- Row comparisons keep the exact original singleton source and target-cell words. -/
@[expose] public def Row (index : Fin 6) := Sum.OutputComparison ((sourceRows index).map head)
  ((targetRows index).map Radial.Canonical.head)

/-- Actual zero coefficient admission reuses the whole saved old stationary payment through its true source head. -/
private def sideZero (position : Fin 3) : NamedEquivalent (head (Sides.codes.get position)).name
    (CoherentNamed.Coherence.exact 0).name :=
  Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name)
    (side_head position).symm) Sides.zeroMeaning

/-- The genuine old stationary zero payment removes its original source occurrence in the observed row. -/
public def sideRow (position : Fin 3) :
    Sum.OutputComparison [head (Sides.codes.get position)] [] :=
  ⟨CoherentNamed.add (head (Sides.codes.get position)) (CoherentNamed.Coherence.exact 0),
    CoherentNamed.Coherence.exact 0,
      (Add.coherentAdd_zero_right (head (Sides.codes.get position))).trans (sideZero position), rfl, rfl⟩

/-- The paid original root-to-cell controller retains its exact old source head by incidence transport alone. -/
private def cornerMeaning (root : Fin 3) : NamedEquivalent (head (Corners.codes.get root)).name
    (Radial.folds.get root).1.name :=
  Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent value.name (Radial.folds.get root).1.name)
    (corner_head root).symm) (Radial.meanings.get root)

/-- The observed corner row consumes its actual finite-partition payment and original retained radial fold. -/
public def cornerRow (root : Fin 3) :
    Sum.OutputComparison [head (Corners.codes.get root)] ((rowCells root).map Radial.Canonical.head) :=
  ⟨CoherentNamed.add (head (Corners.codes.get root)) (CoherentNamed.Coherence.exact 0), (Radial.folds.get root).1,
    (Add.coherentAdd_zero_right (head (Corners.codes.get root))).trans (cornerMeaning root),
      rfl, target_fold root⟩

/-- Retain every actual side/corner row factor once in the original six-occurrence order. -/
@[expose] public def rows : DependentVector Row :=
  .cons (sideRow 0) (.cons (cornerRow 0) (.cons (sideRow 1)
    (.cons (cornerRow 1) (.cons (sideRow 2) (.cons (cornerRow 2) .nil)))))

/-- All original six singleton source occurrences flatten to the unchanged original word. -/
private theorem source_word : (JacobianTriangle.word.flatMap fun index => sourceRows index) =
    JacobianTriangle.word := by
  have retained (word : List (Fin 6)) : (word.flatMap fun index => sourceRows index) = word := by
    induction word with
    | nil => rfl
    | cons index remaining prior =>
      change sourceRows index ++ (remaining.flatMap fun selected => sourceRows selected) = index :: remaining
      rewrite [source_row_original]
      exact congrArg (List.cons index) prior
  exact retained _

/-- Only proved-zero side sources are omitted from the actual target word; all original radial cells remain ordered. -/
public theorem target_word : (JacobianTriangle.word.flatMap fun index => targetRows index) =
    Radial.Canonical.cells := by
  rewrite [Radial.Canonical.cells_original, Primitive.wordCells_eq]
  change rowCells 0 ++ (rowCells 1 ++ (rowCells 2 ++ [])) = _
  rewrite [row_cells_original 0, row_cells_original 1, row_cells_original 2]
  rfl

/-- Cache only the missing whole six-source output fold from its actual saved original observations. -/
@[expose] public def output := Sum.sumList (JacobianTriangle.word.map head)

/-- The whole operand is the exact original programme word's productive output. -/
public theorem output_programs : output = RefinementProgram.outputSum
    (JacobianTriangle.word.map fun index => Boundary.programs.get index) := by
  have original := Map.map_congr_left (function := head)
    (other := fun index => (Boundary.programs.get index).output) (values := JacobianTriangle.word)
    (fun index _ => (Boundary.observations.get index).output_original)
  exact (congrArg Sum.sumList (original.trans
    (Map.map_map (fun program : RefinementProgram => program.output)
      (fun index => Boundary.programs.get index) JacobianTriangle.word).symm)).trans
        (RefinementProgram.outputSum_eq_sumList _).symm

/-- The original whole source fold is supplied directly to the existing observed flattening operation. -/
private theorem source_original : output =
    Sum.sumList ((JacobianTriangle.word.flatMap fun index => sourceRows index).map head) :=
  congrArg (fun word : List (Fin 6) => Sum.sumList (word.map head)) source_word.symm

/-- The original whole cell fold is supplied directly to the same observed flattening operation. -/
private theorem target_original : Radial.Canonical.folds.1 =
    Sum.sumList ((JacobianTriangle.word.flatMap fun index => targetRows index).map Radial.Canonical.head) :=
  congrArg (fun word : List Radial.Canonical.Cell => Sum.sumList (word.map Radial.Canonical.head)) target_word.symm

/-- Flatten only the already paid original rows, keeping both supplied whole operands and every source occurrence. -/
public def flattened := Sum.flatMap_ofObservations sourceRows targetRows head Radial.Canonical.head rows
  JacobianTriangle.word output Radial.Canonical.folds.1 source_original target_original

/-- The full flattening tuple retains both exact supplied whole folded objects. -/
public theorem flattened_original : flattened.first = output ∧ flattened.last = Radial.Canonical.folds.1 :=
  Sum.flatMap_ofObservations_original ..

/-- The true six-source-to-cell comparison adopts the exact supplied source and target folds. -/
@[expose] public def cellsCompared : NamedEquivalent output.name Radial.Canonical.folds.1.name :=
  Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
    flattened_original.1 flattened_original.2) flattened.comparison

/-- Actual analytic payment gives one signed period only after the independently computed count is read back. -/
public def cell_period : NamedEquivalent Radial.Canonical.folds.1.name Radial.Canonical.period.1.name := by
  have actual := Eq.mp (congrArg (fun count : Int => NamedEquivalent Radial.Canonical.folds.1.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Radial.Canonical.period.1).name)
      Radial.Canonical.crossings) Radial.Canonical.compared
  rewrite [show ((1 : Int) : Canonical) = 1 by decide] at actual
  exact actual.trans (Mul.coherentMul_one_left Radial.Canonical.period.1)

/-- The same actual original six raw source observations are compared to their original retained canonical period.

Each corner uses its true coefficient admission and analytic partition
payment. Actual source-row flattening and the primitive cell theorem
compose the original controllers in order. Stationary sources are removed
only by their saved paid-zero factor, and the actual old scan count is
read after analytic comparison. No physical/Trace correction is discarded.
-/
@[expose] public def source_period : NamedEquivalent output.name Radial.Canonical.period.1.name :=
  cellsCompared.trans cell_period

/-- The complete six-source period relation retains the exact genuine row and canonical payments. -/
private theorem source_period_original : source_period = cellsCompared.trans cell_period := by rfl

end Coframe.Triangle.Raw.Aggregate

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
