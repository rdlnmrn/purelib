module
import Purelib.Geometry.Plane.Point.Affine

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

public import Purelib.Integration.Program.Gaussian.Admission.Reversal

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian

import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Planar
import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Path
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.Normalization.Preparations

/-! # Retained normalization meshes

Actual preparations supply the original filling, incidence and independent
comparison caches. Constructors adopt supplied whole stages before computing
missing fields, and exact readbacks retain every original cache parent.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration Slot)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)

open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  (common : CommonParameter realization.bank parameter) {axes : Fin faceCount → Point Rational}
  {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
  (segments : common.FrameSegments axes frames)

namespace Normalization

open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Surface.Triangulation.Quadrilateral (disk)

variable (actual : Preparations common segments)

/-- The fixed unit box is genuinely proper for every original normalization grid. -/
theorem unit_proper : Box.unit.Proper := ⟨by decide, by decide⟩

/-- Read the same original prepared grid at its exact coded occurrence. -/
abbrev preparedAt (index : Fin (faceCount * 3)) := ((corners common segments actual).get index).val

/-- Retain the original complete filling field at each same normalization preparation. -/
@[expose] def Fillings : Type _ :=
  DependentVector fun index => Grid.Filled (preparedAt common segments actual index)

/-- Retain each original stored-depth side decomposition and its complete factory identity. -/
@[expose] def Decompositions : Type _ :=
  {bank : DependentVector fun index =>
      PreparedBoxPartitions.SideDecomposition (preparedAt common segments actual index).actualDepth //
    ∀ index, bank.get index =
      PreparedBoxPartitions.decomposeSides (preparedAt common segments actual index).actualDepth}

/-- Retain each original side-code word with the same complete sideIndices identity. -/
@[expose] def Codes (decompositions : Decompositions common segments actual) : Type _ :=
  {bank : DependentVector fun index =>
      VectorData (List (Fin (preparedAt common segments actual index).leaves.length)) 4 //
    ∀ index, bank.get index = Grid.sideIndices (preparedAt common segments actual index)
      (decompositions.val.get index)}

/-- Original stored-depth decomposition identifies every retained ordered geometric boundary word. -/
theorem codes_boundary (decompositions : Decompositions common segments actual)
    (codes : Codes common segments actual decompositions) (index : Fin (faceCount * 3)) (side : Fin 4) :
    (codes.val.get index) side = Grid.boundaryIndices (preparedAt common segments actual index) side :=
  (congrArg (fun bank => bank side) (codes.property index)).trans
    (Grid.sideIndices_original (preparedAt common segments actual index) (decompositions.val.get index)
      (decompositions.property index) side)

/-- The exact original boundary-slot bank retains the same filling and checked code lookup. -/
@[expose] def Slots (fillings : Fillings common segments actual)
    (decompositions : Decompositions common segments actual)
    (codes : Codes common segments actual decompositions) : Type _ :=
  {bank : DependentVector fun index => Grid.Matrix.Corner.NormalizationSideSlotBank
      (corners common segments actual) fillings index //
    ∀ index, bank.get index = Grid.boundarySlots (preparedAt common segments actual index)
      (fillings.get index).realization.mesh (fillings.get index).realization.incidence unit_proper
      ((corners common segments actual).get index).property (codes.val.get index)
      (codes_boundary common segments actual decompositions codes index)}

/-- Actual original incidence certifies the same retained bounded side-slot words. -/
theorem slots_selected (fillings : Fillings common segments actual)
    (decompositions : Decompositions common segments actual)
    (codes : Codes common segments actual decompositions)
    (slots : Slots common segments actual fillings decompositions codes)
    (index : Fin (faceCount * 3)) (side : Fin 4) :
    List.Forall₂ (fun code boundary => (fillings.get index).realization.incidence.slot
      (Grid.boundaryCorner (preparedAt common segments actual index)
        (fillings.get index).realization.mesh code side) =
        .boundary boundary) ((codes.val.get index) side) ((slots.val.get index) side) := by
  have original := Grid.boundarySlots_retained (preparedAt common segments actual index)
    (fillings.get index).realization.mesh (fillings.get index).realization.incidence unit_proper
    ((corners common segments actual).get index).property (codes.val.get index)
    (codes_boundary common segments actual decompositions codes index) side
  have same := congrArg (fun bank => bank side) (slots.property index)
  exact Eq.ndrec (motive := fun word => List.Forall₂ (fun code boundary =>
    (fillings.get index).realization.incidence.slot
      (Grid.boundaryCorner (preparedAt common segments actual index)
        (fillings.get index).realization.mesh code side) =
        .boundary boundary) ((codes.val.get index) side) word) original same.symm

/-- Retain the target-parameter comparisons on the SAME original filled mesh path bank. -/
@[expose] def MeshComparisons (fillings : Fillings common segments actual) : Type _ :=
  DependentVector fun index => Comparisons (fillings.get index).originalPaths parameter

/-- Select only the original right and descending top sides; raw and connector owners stay independent. -/
@[expose] def exteriorSide (side : Fin 2) : Fin 4 := side.castSucc.succ

/-- Retain the complete two-side original polynomial restriction bank and its coefficient ownership. -/
@[expose] def ExteriorEdges : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => VectorData PolynomialEdge 2 //
    ∀ index side, (bank.get index) side = Grid.segment
      (((coordinates common segments actual).val.get index) 0)
      (((coordinates common segments actual).val.get index) 1)
      (Grid.WholeSides.start Box.unit (exteriorSide side))
      (Grid.WholeSides.finish Box.unit (exteriorSide side))}

/-- Retain both independently owned exterior comparisons on their SAME supplied original edges. -/
@[expose] def ExteriorComparisons (edges : ExteriorEdges common segments actual) : Type _ :=
  DependentVector fun index => DependentVector fun side => Comparison ((edges.val.get index) side) parameter

/-- Retain the target-parameter view of each original scalar-strip path/comparison bank. -/
@[expose] def StripComparisons : Type _ :=
  DependentVector fun index => Comparisons ((strips common segments actual).get index).val.originalPaths parameter

/-- Retain only the needed raw-reversal views and their complete original comparison equations. -/
@[expose] def Backwards : Type _ :=
  {bank : DependentVector fun index : Fin (faceCount * 3) =>
      Reversal (source common segments index).edge.reverse parameter //
    ∀ index, bank.get index = Reversal.ofComparison (source common segments index).comparison}

set_option genInjectivity false in
/-- The exact completed mesh/side fields remain a nominal record of their original owners. -/
structure Meshes where
  /-- The same complete original filling bank. -/
  fillings : Fillings common segments actual
  /-- The same stored-depth decomposition bank and its original equations. -/
  decompositions : Decompositions common segments actual
  /-- The same ordered side-code word banks and their original equations. -/
  codes : Codes common segments actual decompositions
  /-- The same checked side-slot words and their original incidence lookup. -/
  slots : Slots common segments actual fillings decompositions codes
  /-- The same target-D mesh comparison banks on the original path owners. -/
  meshComparisons : MeshComparisons common segments actual fillings
  /-- The same original right/top exterior edge banks. -/
  exteriorEdges : ExteriorEdges common segments actual
  /-- The same independently owned right/top comparison banks. -/
  exteriorComparisons : ExteriorComparisons common segments actual exteriorEdges
  /-- The same target-D strip comparison banks, keeping their original leaf/path parents. -/
  stripComparisons : StripComparisons common segments actual
  /-- The same original raw-reversal views and complete source-comparison provenance. -/
  backwards : Backwards common segments

/-- Exact seed fields select original whole caches at their retained preparation/mesh/edge parents. -/
@[expose] def MeshConstructor : Type _ :=
  (DependentVector fun index => Option (Grid.Filled (preparedAt common segments actual index))) →
  (DependentVector fun index => Option
    {value : PreparedBoxPartitions.SideDecomposition (preparedAt common segments actual index).actualDepth //
      value = PreparedBoxPartitions.decomposeSides (preparedAt common segments actual index).actualDepth}) →
  ((decompositions : Decompositions common segments actual) → DependentVector fun index => Option
    {value : VectorData (List (Fin (preparedAt common segments actual index).leaves.length)) 4 //
      value = Grid.sideIndices (preparedAt common segments actual index) (decompositions.val.get index)}) →
  ((fillings : Fillings common segments actual) → (decompositions : Decompositions common segments actual) →
    (codes : Codes common segments actual decompositions) → DependentVector fun index => Option
      {value : Grid.Matrix.Corner.NormalizationSideSlotBank (corners common segments actual) fillings index //
        value = Grid.boundarySlots (preparedAt common segments actual index) (fillings.get index).realization.mesh
          (fillings.get index).realization.incidence unit_proper
          ((corners common segments actual).get index).property (codes.val.get index)
          (codes_boundary common segments actual decompositions codes index)}) →
  ((fillings : Fillings common segments actual) → DependentVector fun index =>
    Option (Comparisons (fillings.get index).originalPaths parameter)) →
  (DependentVector fun index : Fin (faceCount * 3) => Option {value : VectorData PolynomialEdge 2 //
    ∀ side, value side = Grid.segment (((coordinates common segments actual).val.get index) 0)
      (((coordinates common segments actual).val.get index) 1)
      (Grid.WholeSides.start Box.unit (exteriorSide side))
      (Grid.WholeSides.finish Box.unit (exteriorSide side))}) →
  ((edges : ExteriorEdges common segments actual) → DependentVector fun index => Option
    (DependentVector fun side => Comparison ((edges.val.get index) side) parameter)) →
  (DependentVector fun index =>
    Option (Comparisons ((strips common segments actual).get index).val.originalPaths parameter)) →
  (DependentVector fun index : Fin (faceCount * 3) => Option
    {value : Reversal (source common segments index).edge.reverse parameter //
      value = Reversal.ofComparison (source common segments index).comparison}) →
  Meshes common segments actual

/-- Derive the whole corner polynomial realization from the SAME retained coefficient equation. -/
theorem realized (index : Fin (faceCount * 3)) : Grid.Matrix.Corner.Realization
    ((matrices common segments actual).val.get index) (left common segments index) (right common segments index)
    ((coordinates common segments actual).val.get index) := by
  intro point
  exact (congrArg (fun value : VectorData (Sparse Rational 2) 2 => Grid.image (value 0) (value 1) point)
    ((coordinates common segments actual).property index)).trans
      (Grid.Matrix.Corner.coefficients_value ((matrices common segments actual).val.get index)
        (left common segments index) (right common segments index) point)

/-- Fill and select the actual original grids, retaining every supplied whole stage before missing construction.

The existing constructors derive mesh incidence, code/slot words, positive-D
views and exterior clearance from the retained preparations and original
source geometry. Only absent stages execute their original constructor;
the raw source and both original/target comparison owners remain distinct.
-/
def fillOfStages : MeshConstructor common segments actual :=
  fun fillingSaved decompositionSaved codeSaved slotSaved meshSaved edgeSaved exteriorSaved stripSaved rawSaved =>
    let prepared := corners common segments actual
    let fillings : Fillings common segments actual :=
      Grid.Matrix.Corner.normalizationFillings prepared (fun _ => unit_proper) fillingSaved
    let decompositions : Decompositions common segments actual :=
      ⟨Grid.Matrix.Corner.normalizationDecompositions prepared decompositionSaved,
        Grid.Matrix.Corner.normalizationDecompositions_values prepared decompositionSaved⟩
    let codeSeeds := codeSaved decompositions
    let codes : Codes common segments actual decompositions :=
      ⟨Grid.Matrix.Corner.normalizationSideCodes prepared decompositions.val codeSeeds,
        Grid.Matrix.Corner.normalizationSideCodes_values prepared decompositions.val codeSeeds⟩
    let slotSeeds := slotSaved fillings decompositions codes
    let slots : Slots common segments actual fillings decompositions codes :=
      ⟨Grid.Matrix.Corner.normalizationSideSlots prepared fillings (fun _ => unit_proper) codes.val
          (codes_boundary common segments actual decompositions codes) slotSeeds,
        Grid.Matrix.Corner.normalizationSideSlots_values prepared fillings (fun _ => unit_proper) codes.val
          (codes_boundary common segments actual decompositions codes) slotSeeds⟩
    let meshComparisons : MeshComparisons common segments actual fillings :=
      Grid.Matrix.Corner.normalizationComparisons prepared fillings common.positive (meshSaved fillings)
    let coordinateBank := (coordinates common segments actual).val
    let edges : ExteriorEdges common segments actual :=
      ⟨Grid.Matrix.Corner.normalizationSideEdges coordinateBank Box.unit exteriorSide edgeSaved,
        Grid.Matrix.Corner.normalizationSideEdges_values coordinateBank Box.unit exteriorSide edgeSaved⟩
    let exterior : ExteriorComparisons common segments actual edges :=
      Grid.Matrix.Corner.normalizationSideComparisons
        (fun index => (source common segments index).comparison) (left common segments) (right common segments)
        (bases common segments actual).val (inverses common segments actual).val
        (inverses common segments actual).property (bases common segments actual).property
        (matrices common segments actual).val (matrices common segments actual).property coordinateBank
        (realized common segments actual) (raw common segments) (unit common segments)
        Box.unit (by decide) (by decide) exteriorSide edges.val edges.property (exteriorSaved edges)
    let stripComparisons : StripComparisons common segments actual :=
      Grid.Matrix.Corner.normalizationStripComparisons (box := Box.unit) (left := left common segments)
        (factors := fun index => (factors common segments actual).val.get index)
        (coordinates := (stripCoordinates common segments actual).val)
        (strips common segments actual) common.positive stripSaved
    let backwards : Backwards common segments :=
      ⟨DependentVector.ofFn fun index => match rawSaved.get index with
        | some original => original.val
        | none => Reversal.ofComparison (source common segments index).comparison,
        fun index => by
          have original := DependentVector.ofFn_get (fun entry => match rawSaved.get entry with
            | some original => original.val
            | none => Reversal.ofComparison (source common segments entry).comparison) index
          cases selected : rawSaved.get index with
          | none => exact original.trans (by rewrite [selected]; rfl)
          | some retained =>
            have chosen : (match rawSaved.get index with
              | some value => value.val
              | none => Reversal.ofComparison (source common segments index).comparison) = retained.val := by
              rewrite [selected]
              rfl
            exact original.trans (chosen.trans retained.property)⟩
    ⟨fillings, decompositions, codes, slots, meshComparisons, edges, exterior, stripComparisons, backwards⟩

/-- Adopt a complete original mesh/side chain before evaluating any missing-stage constructor. -/
def fill (saved : Option (Meshes common segments actual)) : Meshes common segments actual :=
  match saved with
  | some original => original
  | none => fillOfStages common segments actual
      (DependentVector.ofFn fun _ => none) (DependentVector.ofFn fun _ => none)
      (fun _ => DependentVector.ofFn fun _ => none)
      (fun _ _ _ => DependentVector.ofFn fun _ => none)
      (fun _ => DependentVector.ofFn fun _ => none)
      (DependentVector.ofFn fun _ => none)
      (fun _ => DependentVector.ofFn fun _ => none)
      (DependentVector.ofFn fun _ => none) (DependentVector.ofFn fun _ => none)

/-- The complete original mesh filling equation with every original parent bound inside the proposition.

The original optional whole cache and missing-stage seed values occur in the
same branch equation. This alias changes no data, constructor or cache owner.
-/
@[expose] def FillOriginal : Prop :=
  ∀ {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  (common : CommonParameter realization.bank parameter) {axes : Fin faceCount → Point Rational}
  {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
  (segments : common.FrameSegments axes frames)
    (actual : Preparations common segments) (saved : Option (Meshes common segments actual)),
    fill common segments actual saved = match saved with
      | some original => original
      | none => fillOfStages common segments actual
          (DependentVector.ofFn fun _ => none) (DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (DependentVector.ofFn fun _ => none) (DependentVector.ofFn fun _ => none)

/-- Internal complete branch identity preserves the original factory's intended opacity. -/
private theorem fill_original_proof : FillOriginal := by
  intro vertexCount faceCount owner gluing orders inputs surface realization parameter
    common axes frames segments actual saved
  rfl

/-- The complete mesh factory retains its supplied whole tuple or its actual original missing-stage construction. -/
theorem fill_original : FillOriginal := fill_original_proof

/-- A supplied whole mesh/side chain retains its complete original value and bypasses all missing stages. -/
theorem fill_some (original : Meshes common segments actual) :
    fill common segments actual (some original) = original := fill_original common segments actual (some original)

/-- Read the SAME complete original filling bank. -/
abbrev fillings (meshes : Meshes common segments actual) := Meshes.fillings meshes

/-- Read the SAME stored-depth decomposition bank and its original equations. -/
abbrev decompositions (meshes : Meshes common segments actual) := Meshes.decompositions meshes

/-- Read the SAME ordered side-code word banks and their original equations. -/
abbrev codes (meshes : Meshes common segments actual) := Meshes.codes meshes

/-- Read the SAME checked side-slot words and their original incidence lookup. -/
abbrev slots (meshes : Meshes common segments actual) := Meshes.slots meshes

/-- Read the SAME target-D mesh comparison banks on the original path owners. -/
abbrev meshComparisons (meshes : Meshes common segments actual) := Meshes.meshComparisons meshes

/-- Read the SAME original right/top exterior edge banks. -/
abbrev exteriorEdges (meshes : Meshes common segments actual) := Meshes.exteriorEdges meshes

/-- Read the SAME independently owned right/top comparison banks. -/
abbrev exteriorComparisons (meshes : Meshes common segments actual) := Meshes.exteriorComparisons meshes

/-- Read the SAME target-D strip comparison banks, keeping their original leaf/path parents. -/
abbrev stripComparisons (meshes : Meshes common segments actual) := Meshes.stripComparisons meshes

/-- Read the SAME original raw-reversal views and complete source-comparison provenance. -/
abbrev backwards (meshes : Meshes common segments actual) := Meshes.backwards meshes

end Normalization

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

end
