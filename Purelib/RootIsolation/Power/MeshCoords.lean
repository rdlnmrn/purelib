module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Owner.Local.Fibre.Derivative
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin.Two
import Purelib.Data.List.Flatten.Index
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Data.List.Flatten
import Purelib.Data.Nat.Order
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Per-leaf inverse banks and arithmetic face decoding retain the same
original mesh, leaves, corner fibres and materialized triangle spine. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Data.Fin.Product

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace Faces

/-- A row-major sheet/half code reads that same retained leaf's original stored triangle. -/
private theorem triangles_at_code {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (sheet : Fin degree.value) (half : Fin 2)
    (bound : (Code.encode sheet half).val < faces.triangles.length) :
    faces.triangles[(Code.encode sheet half).val]'bound = (faces.quadrilateralAt sheet).face half := by
  have sheetBound : sheet.val < faces.quadrilaterals.length := faces.length.symm ▸ sheet.isLt
  have shifted : (Code.encode sheet half).val = sheet.val * 2 + half.val :=
    congrArg (fun value => value + half.val) (Nat.mul_comm 2 sheet.val)
  have shiftedBound : sheet.val * 2 + half.val < faces.triangles.length := shifted ▸ bound
  have original := Flatten.getElem_flatMap_uniform faces.quadrilaterals
    IndexedQuadrilateral.triangles 2 (fun _quad _included => rfl)
    sheet.val sheetBound half.val half.isLt shiftedBound
  have read := (getElem_congr (Eq.refl faces.triangles) shifted bound).trans original
  have last :
      ((faces.quadrilaterals[sheet.val]'sheetBound).triangles)[half.val]'half.isLt =
      (faces.quadrilateralAt sheet).face half := by
    rcases Fin.Two.finTwo_cases half with rfl | rfl <;> rfl
  exact read.trans last

end Faces

namespace Mesh

/-- One inverse-coordinate bank for each original saved leaf, with its actual row and triangle-block counts.

The dependent vector reads the stored lower-left corner fibre of each
retained leaf. The two scalar caches fix the original leaf count and
sheet/half block width for later arithmetic face decoding.
-/
@[expose] public def Coordinates (mesh : Mesh budget) : Type 2 :=
  (count : {value : Nat // value = mesh.leaves.length}) ×
    {value : Nat // value = 2 * degree.value} ×
      DependentVector (fun index : Fin count.val =>
        ScalarBudget.FibreAt.Coordinates (budget := budget.data)
          (mesh.leaves[index.val]'(Nat.lt_of_lt_of_eq index.isLt count.property)).2.corners.lowerLeft)

/-- Materialize each saved leaf's inverse bank once from its original retained corner fibre.

Both counts are bound before the entry function. All sheets and both
triangle halves of one leaf subsequently read this same stored bank.
The mesh, vertex bank, leaf circuit and corner fibre are not reconstructed.
-/
public def prepareCoordinates (budget : Budget cell clearance degree) (mesh : Mesh budget) :
    Coordinates mesh :=
  let count := mesh.leaves.length
  let width := 2 * degree.value
  let banks := DependentVector.ofFn (size := count) (fun index : Fin count =>
    ScalarBudget.FibreAt.Coordinates.ofFibre (budget := budget.data)
      (mesh.leaves[index.val]'index.isLt).2.corners.lowerLeft mesh.atLeastTwo)
  ⟨⟨count, rfl⟩, ⟨width, rfl⟩, banks⟩

namespace Coordinates

/-- Read the actual saved leaf count. -/
@[expose] public def count {mesh : Mesh budget} (coordinates : Coordinates mesh) : Nat := coordinates.1.val

/-- The saved count is the original mesh's retained leaf-spine length. -/
public theorem count_eq {mesh : Mesh budget} (coordinates : Coordinates mesh) :
    coordinates.count = mesh.leaves.length := coordinates.1.property

/-- Read the actual saved sheet/half block width. -/
@[expose] public def width {mesh : Mesh budget} (coordinates : Coordinates mesh) : Nat := coordinates.2.1.val

/-- The saved width is exactly two original triangle halves per sheet. -/
public theorem width_eq {mesh : Mesh budget} (coordinates : Coordinates mesh) :
    coordinates.width = 2 * degree.value := coordinates.2.1.property

/-- The actual triangle block is positive because the original sheet count is positive. -/
private theorem width_positive {mesh : Mesh budget} (coordinates : Coordinates mesh) :
    0 < coordinates.width :=
  coordinates.width_eq.symm ▸ Nat.mul_pos (show 0 < 2 by decide) degree.positive

/-- Read the same retained leaf payload at its cached bounded row position. -/
@[expose] public def leaf (mesh : Mesh budget) (coordinates : Coordinates mesh) (index : Fin coordinates.count) :
    Faces.Leaf mesh.vertices :=
  mesh.leaves[index.val]'(Nat.lt_of_lt_of_eq index.isLt coordinates.count_eq)

/-- Read the same saved inverse bank at that leaf's original lower-left fibre. -/
@[expose] public def get (mesh : Mesh budget) (coordinates : Coordinates mesh) (index : Fin coordinates.count) :
    ScalarBudget.FibreAt.Coordinates (budget := budget.data)
      (leaf mesh coordinates index).2.corners.lowerLeft := coordinates.2.2.get index

/-- The stored triangle count is exactly the cached leaf count times its cached uniform block width. -/
public theorem triangles_length {mesh : Mesh budget} (coordinates : Coordinates mesh) :
    mesh.triangles.length = coordinates.width * coordinates.count := by
  have original : mesh.triangles.length = mesh.leaves.length * (2 * degree.value) :=
    (congrArg List.length mesh.triangles_eq).trans
      (Flatten.flatMap_length_of_constant mesh.leaves (fun leaf => leaf.2.triangles)
        (2 * degree.value) (fun leaf _member => leaf.2.triangles_length))
  have cached : mesh.leaves.length * (2 * degree.value) = coordinates.count * coordinates.width :=
    congrArg₂ Nat.mul coordinates.count_eq.symm coordinates.width_eq.symm
  exact original.trans (cached.trans (Nat.mul_comm _ _))

/-- The original retained leaf, sheet and half indices of one triangle occurrence. -/
@[expose] public def FaceIndex {mesh : Mesh budget} (coordinates : Coordinates mesh) : Type :=
  Fin coordinates.count × (Fin degree.value × Fin 2)

/-- Decode an actual local face by the two original row-major finite-product operations.

The first split reads the cached width and leaf count. The second splits
that same native leaf position into an original sheet and triangle half.
It performs no leaf search, circuit construction or inverse preparation.
-/
public def decode (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (index : Fin mesh.triangles.length) : FaceIndex coordinates :=
  let combined := Fin.cast coordinates.triangles_length index
  let row := Code.first coordinates.width_positive combined
  let native := Fin.cast coordinates.width_eq (Code.second coordinates.width_positive combined)
  ⟨row, Code.first (show 0 < 2 by decide) native, Code.second (show 0 < 2 by decide) native⟩

/-- Embed the same original bounded leaf, sheet and half into its retained triangle-spine position. -/
public def encode (mesh : Mesh budget) (coordinates : Coordinates mesh) (position : FaceIndex coordinates) :
    Fin mesh.triangles.length :=
  let native := Fin.cast coordinates.width_eq.symm (Code.encode position.2.1 position.2.2)
  Fin.cast coordinates.triangles_length.symm (Code.encode position.1 native)

/-- An encoded original leaf, sheet and half decode to the same bounded position.

The two saved block-size identities only transport finite bounds. Both
row-major decoders recover the original owner and indices.
-/
public theorem decode_encode (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (position : FaceIndex coordinates) : decode mesh coordinates (encode mesh coordinates position) = position := by
  let positive : 0 < 2 := by decide
  let native := Code.encode position.2.1 position.2.2
  let stored := Fin.cast coordinates.width_eq.symm native
  let combined := Code.encode position.1 stored
  have restored : Fin.cast coordinates.triangles_length (encode mesh coordinates position) = combined := Fin.ext rfl
  have row := (congrArg (Code.first coordinates.width_positive) restored).trans
    (Code.first_encode coordinates.width_positive position.1 stored)
  have column := (congrArg (Code.second coordinates.width_positive) restored).trans
    (Code.second_encode coordinates.width_positive position.1 stored)
  have nativeRead := (congrArg (Fin.cast coordinates.width_eq) column).trans
    (show Fin.cast coordinates.width_eq stored = native from Fin.ext rfl)
  have sheet := (congrArg (Code.first positive) nativeRead).trans
    (Code.first_encode positive position.2.1 position.2.2)
  have half := (congrArg (Code.second positive) nativeRead).trans
    (Code.second_encode positive position.2.1 position.2.2)
  exact congrArg₂ Prod.mk row (congrArg₂ Prod.mk sheet half)

/-- Decoding and re-encoding preserve the identical original local face index. -/
public theorem encode_decode (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (index : Fin mesh.triangles.length) : encode mesh coordinates (decode mesh coordinates index) = index := by
  let combined := Fin.cast coordinates.triangles_length index
  let row := Code.first coordinates.width_positive combined
  let storedNative := Code.second coordinates.width_positive combined
  let native := Fin.cast coordinates.width_eq storedNative
  have nativeSame : Fin.cast coordinates.width_eq.symm
      (Code.encode (Code.first (show 0 < 2 by decide) native)
        (Code.second (show 0 < 2 by decide) native)) = storedNative :=
    (congrArg (Fin.cast coordinates.width_eq.symm)
      (Code.encode_decode (show 0 < 2 by decide) native)).trans (Fin.ext rfl)
  have combinedSame := (congrArg (fun nativeIndex : Fin coordinates.width => Code.encode row nativeIndex)
    nativeSame).trans
    (Code.encode_decode coordinates.width_positive combined)
  exact (congrArg (Fin.cast coordinates.triangles_length.symm) combinedSame).trans (Fin.ext rfl)

/-- Encoding a leaf, sheet and half reads exactly that saved original triangle in the mesh.

Both uniform lookup laws preserve the original leaf and quadrilateral
spines. The only index transport is the scalar row-major code equation;
no geometric membership search or leaf reconstruction occurs.
-/
public theorem face_encode (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (position : FaceIndex coordinates) :
    mesh.triangulation.faces (encode mesh coordinates position) =
      ((leaf mesh coordinates position.1).2.quadrilateralAt position.2.1).face position.2.2 := by
  let native := Code.encode position.2.1 position.2.2
  let index := encode mesh coordinates position
  have rowBound : position.1.val < mesh.leaves.length := coordinates.count_eq ▸ position.1.isLt
  have scalar : index.val = position.1.val * (2 * degree.value) + native.val := by
    change coordinates.width * position.1.val + native.val = _
    exact (congrArg (fun width => width * position.1.val + native.val) coordinates.width_eq).trans
      (congrArg (fun value => value + native.val) (Nat.mul_comm _ _))
  have originalBound : index.val < (mesh.leaves.flatMap (fun leaf => leaf.2.triangles)).length :=
    Nat.lt_of_lt_of_eq index.isLt (congrArg List.length mesh.triangles_eq)
  have shiftedBound : position.1.val * (2 * degree.value) + native.val <
      (mesh.leaves.flatMap (fun leaf => leaf.2.triangles)).length := scalar ▸ originalBound
  have original := Flatten.getElem_flatMap_uniform mesh.leaves (fun leaf => leaf.2.triangles)
    (2 * degree.value) (fun leaf _included => leaf.2.triangles_length)
    position.1.val rowBound native.val native.isLt shiftedBound
  have first := (getElem_congr mesh.triangles_eq scalar index.isLt).trans original
  exact (mesh.faces_eq index).trans
    (first.trans ((leaf mesh coordinates position.1).2.triangles_at_code position.2.1 position.2.2 _))

/-- An actual retained triangle decodes to the same stored leaf, original sheet and triangle half. -/
public theorem face_decode (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (index : Fin mesh.triangles.length) :
    let position := decode mesh coordinates index
    mesh.triangulation.faces index =
      ((leaf mesh coordinates position.1).2.quadrilateralAt position.2.1).face position.2.2 := by
  let position := decode mesh coordinates index
  have same : encode mesh coordinates position = index := encode_decode mesh coordinates index
  exact (congrArg mesh.triangulation.faces same.symm).trans (face_encode mesh coordinates position)

set_option genInjectivity false in
/-- The original point Coordinate, family and both saved programs at one retained leaf/sheet/half position.

This structure retains the complete original Coordinate explicitly,
not merely a stage function. Its actual input and displacement have their
original identities, and its output is the one geometric program produced
from that same retained family. No new atlas or inverse owner is introduced.
-/
public structure QueryAt (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (position : FaceIndex coordinates) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) : Type 1 where
  /-- The stored exact base-input program and its indexed face-point identity. -/
  inputData : {value : GeometricApproximation //
    value = GeometricApproximation.exact
      (Faces.point mesh.vertices (coordinates.leaf mesh position.1).2 position.2.1 position.2.2 outer inner)}
  /-- The stored polynomial displacement program and its defining identity. -/
  deltaData : {value : GeometricApproximation //
    value = budget.displacement (Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val)
      inputData.val}
  /-- The complete original Coordinate retained outside the sample-stage function. -/
  coordinate : Owner.Local.Fibre.Neighborhood.Coordinate
    ((coordinates.get mesh position.1).inverse position.2.1).fibre (deltaData.val.sample 0)
    ((coordinates.get mesh position.1).target_contains position.2.1
      (Faces.point_displacement_paid budget mesh.vertices (coordinates.leaf mesh position.1).2
        (coordinates.get mesh position.1) position.2.1 position.2.2 outer inner
        outerUnit innerUnit inputData.val inputData.property deltaData.val deltaData.property 0))
  /-- The original inverse family on the stored displacement and its constant-coordinate identity. -/
  originalData : {family : Track.Inverse.Neighborhood.CoordinateSamples
    ((coordinates.get mesh position.1).inverse position.2.1) deltaData.val
    (fun stage => (coordinates.get mesh position.1).target_contains position.2.1
      (Faces.point_displacement_paid budget mesh.vertices (coordinates.leaf mesh position.1).2
        (coordinates.get mesh position.1) position.2.1 position.2.2 outer inner
        outerUnit innerUnit inputData.val inputData.property deltaData.val deltaData.property stage)) //
    family = Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate coordinate deltaData.val
      (fun stage => (coordinates.get mesh position.1).target_contains position.2.1
        (Faces.point_displacement_paid budget mesh.vertices (coordinates.leaf mesh position.1).2
          (coordinates.get mesh position.1) position.2.1 position.2.2 outer inner
          outerUnit innerUnit inputData.val inputData.property deltaData.val deltaData.property stage))
      (fun stage =>
        (Faces.point_displacement_sample budget mesh.vertices (coordinates.leaf mesh position.1).2
          position.2.1 position.2.2 outer inner
          inputData.val inputData.property deltaData.val deltaData.property stage).trans
            (Faces.point_displacement_sample budget mesh.vertices (coordinates.leaf mesh position.1).2
              position.2.1 position.2.2 outer inner
              inputData.val inputData.property deltaData.val deltaData.property 0).symm)}
  /-- The saved geometric output and its original inverse-family identity. -/
  outputData : {output : GeometricApproximation // output = originalData.val.geometric}

/-- Materialize one rational point query from the same retained leaf inverse bank.

One original Coordinate is computed outside the stage function, stored as
an actual tuple field, and passed as a VALUE to ofConstantCoordinate.
The input, displacement, family and geometric output are each bound once.
-/
public def prepareAt (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (position : FaceIndex coordinates) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    QueryAt budget mesh coordinates position outer inner outerUnit innerUnit :=
  let leaf := coordinates.leaf mesh position.1
  let inverse := coordinates.get mesh position.1
  let point := Faces.point mesh.vertices leaf.2 position.2.1 position.2.2 outer inner
  let input := GeometricApproximation.exact point
  let delta := budget.displacement (Box.Gaussian.Corners.lowerLeft leaf.1.val) input
  let paid := Faces.point_displacement_paid budget mesh.vertices leaf.2 inverse position.2.1 position.2.2 outer inner
    outerUnit innerUnit input rfl delta rfl
  let coordinate := (inverse.inverse position.2.1).fibre.coordinate (delta.sample 0)
    (inverse.target_contains position.2.1 (paid 0))
  let constant := fun stage =>
    (Faces.point_displacement_sample budget mesh.vertices leaf.2 position.2.1 position.2.2 outer inner
      input rfl delta rfl stage).trans
        (Faces.point_displacement_sample budget mesh.vertices leaf.2 position.2.1 position.2.2 outer inner
          input rfl delta rfl 0).symm
  let original := Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate coordinate delta
    (fun stage => inverse.target_contains position.2.1 (paid stage)) constant
  let output := original.geometric
  ⟨⟨input, rfl⟩, ⟨delta, rfl⟩, coordinate, ⟨original, rfl⟩, ⟨output, rfl⟩⟩

namespace QueryAt

variable {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- Read the same stored exact base-input program of the point query. -/
@[expose] public def input (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    GeometricApproximation := query.inputData.val

/-- Every stored input sample is the same original indexed triangle point. -/
public theorem input_sample (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (stage : Nat) : query.input.sample stage =
      Faces.point mesh.vertices (coordinates.leaf mesh position.1).2 position.2.1 position.2.2 outer inner :=
  (congrArg (fun value : GeometricApproximation => value.sample stage) query.inputData.property).trans
    (GeometricApproximation.exact_sample _ stage)

/-- The original saved leaf contains every actual base-input sample. -/
public theorem input_inside (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (stage : Nat) : (coordinates.leaf mesh position.1).1.val.Contains (query.input.sample stage) :=
  (query.input_sample stage).symm ▸ Faces.point_inside mesh.vertices (coordinates.leaf mesh position.1).2
    position.2.1 position.2.2 outerUnit innerUnit

/-- Read the same stored polynomial displacement program of the point query. -/
@[expose] public def displacement (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    GeometricApproximation := query.deltaData.val

/-- Read the actual original inverse family on the same stored displacement. -/
@[expose] public def original (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :=
  query.originalData.val

/-- Every inverse stage consumes the same complete stored Coordinate. -/
public theorem original_eq (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    query.original =
      Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate query.coordinate query.displacement
        (fun stage => (coordinates.get mesh position.1).target_contains position.2.1
          (Faces.point_displacement_paid budget mesh.vertices (coordinates.leaf mesh position.1).2
            (coordinates.get mesh position.1) position.2.1 position.2.2 outer inner outerUnit innerUnit
            query.inputData.val query.inputData.property query.deltaData.val query.deltaData.property stage))
        (fun stage =>
          (Faces.point_displacement_sample budget mesh.vertices (coordinates.leaf mesh position.1).2
            position.2.1 position.2.2 outer inner
            query.inputData.val query.inputData.property query.deltaData.val query.deltaData.property stage).trans
              (Faces.point_displacement_sample budget mesh.vertices (coordinates.leaf mesh position.1).2
                position.2.1 position.2.2 outer inner
                query.inputData.val query.inputData.property query.deltaData.val query.deltaData.property 0).symm) :=
  query.originalData.property

/-- Read the one saved geometric output of the original inverse family. -/
@[expose] public def geometric (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    GeometricApproximation := query.outputData.val

/-- The saved output belongs to that same retained original inverse family. -/
public theorem geometric_eq (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    query.geometric = query.original.geometric := query.outputData.property

/-- Read the same cached inverse family in the ORIGINAL LeafSamples type.

Scalar displacement equality transports each original sample target. The
Coordinate, inverse reading, selected stages and residual payments are
those of the same stored sample; no new sample producer is invoked.
-/
@[expose] public def leafSamples (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    LeafSamples budget (coordinates.leaf mesh position.1).1.property
      (Box.Gaussian.Corners.lowerLeft_inside (coordinates.leaf mesh position.1).1.val)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft (coordinates.get mesh position.1) position.2.1
      query.input query.input_inside :=
  fun stage => (query.original stage).transport
    (congrArg (fun value : GeometricApproximation => value.sample stage) query.deltaData.property)

/-- The saved geometric output is also the output of the same ORIGINAL LeafSamples view. -/
public theorem geometric_eq_leafSamples
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    query.geometric = query.leafSamples.geometric := by
  rcases query with ⟨input, ⟨delta, delta_eq⟩, coordinate, original, output⟩
  cases delta_eq
  exact output.property

/-- The same saved whole-face output satisfies the original curve equation with its original paid residual. -/
public theorem power_residual (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (stage : Nat) :
    Gaussian.Norm.Basic.normSq (query.geometric.sample stage ^ degree.value -
      polynomial.eval (query.input.sample stage)) ≤ quarterRadius 1 stage :=
  (congrArg (fun output : GeometricApproximation => Gaussian.Norm.Basic.normSq
    (output.sample stage ^ degree.value - polynomial.eval (query.input.sample stage)))
    query.geometric_eq_leafSamples).trans_le (leafSamples_power_residual query.leafSamples stage)

/-- Scalar equality of sheet indices preserves the original transported sample family's geometric program. -/
private theorem leafSamples_geometric_transport (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {origin : Gaussian.Basic.Canonical} (originInside : leaf.Contains origin) {originCell : cell.box.Contains origin}
    (source : Fibre budget origin originCell)
    (inverse : ScalarBudget.FibreAt.Coordinates (budget := budget.data) source)
    {first last : Fin degree.value} (same : first = last) (input : GeometricApproximation)
    (inside : ∀ stage, leaf.Contains (input.sample stage))
    (samples : LeafSamples budget member originInside source inverse last input inside) :
    (Eq.mpr (congrArg (fun selected =>
      LeafSamples budget member originInside source inverse selected input inside) same) samples).geometric =
        samples.geometric := by
  cases same
  rfl

/-- View the same family at the original bottom traversal's internally computed incoming label.

The forward/backward law of that same stored matching identifies the
selected sheet. Only the original family's index is transported; no bank,
Coordinate or sample stage is produced by this view.
-/
@[expose] public def bottom_leafSamples
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (entry : Mesh.EdgeBank.Entry mesh.vertices) (reversed : Bool) :
    LeafSamples budget (coordinates.leaf mesh position.1).1.property
      (Box.Gaussian.Corners.lowerLeft_inside (coordinates.leaf mesh position.1).1.val)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft (coordinates.get mesh position.1)
      (entry.sourceSheet reversed
        (if reversed then entry.matching.forward position.2.1 else position.2.1))
      query.input query.input_inside :=
  Eq.mpr (congrArg (fun selected =>
    LeafSamples budget (coordinates.leaf mesh position.1).1.property
      (Box.Gaussian.Corners.lowerLeft_inside (coordinates.leaf mesh position.1).1.val)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft (coordinates.get mesh position.1) selected
      query.input query.input_inside)
    (Mesh.EdgeBank.Entry.sourceSheet_from_positive entry reversed position.2.1)) query.leafSamples

/-- The same saved output belongs to the signed-bottom sample-family view. -/
public theorem geometric_eq_bottom_leafSamples
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (entry : Mesh.EdgeBank.Entry mesh.vertices) (reversed : Bool) :
    query.geometric = (query.bottom_leafSamples entry reversed).geometric :=
  query.geometric_eq_leafSamples.trans
    (leafSamples_geometric_transport budget (coordinates.leaf mesh position.1).1.property
      (Box.Gaussian.Corners.lowerLeft_inside (coordinates.leaf mesh position.1).1.val)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft (coordinates.get mesh position.1)
      (Mesh.EdgeBank.Entry.sourceSheet_from_positive entry reversed position.2.1)
      query.input query.input_inside query.leafSamples).symm

/-- The lower-face query's input supplies the actual signed bottom-side point at every stage. -/
public theorem leafPoint_bottom (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (row : Fin coordinates.count) (sheet : Fin degree.value)
    (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.bottomEntry)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : QueryAt budget mesh coordinates ⟨row, sheet, 0⟩ (Mesh.EdgeBank.Entry.orientedTime reversed time) 0
      (Mesh.EdgeBank.Entry.orientedTime_inside reversed unit) (by decide)) :
    ∀ stage, query.input.sample stage = entry.signedPoint reversed time := by
  intro stage
  exact (query.input_sample stage).trans
    (Faces.point_bottom mesh (coordinates.leaf mesh row).2 entry entry_eq sheet reversed time)

/-- The lower-face query's input supplies the actual signed right-side point at every stage. -/
public theorem leafPoint_right (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (row : Fin coordinates.count) (sheet : Fin degree.value)
    (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.rightEntry)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : QueryAt budget mesh coordinates ⟨row, sheet, 0⟩ 1 (Mesh.EdgeBank.Entry.orientedTime reversed time)
      (by decide) (Mesh.EdgeBank.Entry.orientedTime_inside reversed unit)) :
    ∀ stage, query.input.sample stage = entry.signedPoint reversed time := by
  intro stage
  exact (query.input_sample stage).trans
    (Faces.point_right mesh (coordinates.leaf mesh row).2 entry entry_eq sheet reversed time)

/-- The upper-face query's input supplies the actual signed top-side point at every stage. -/
public theorem leafPoint_top (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (row : Fin coordinates.count) (sheet : Fin degree.value)
    (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.topEntry)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : QueryAt budget mesh coordinates ⟨row, sheet, 1⟩ 1 (Mesh.EdgeBank.Entry.orientedTime reversed time)
      (by decide) (Mesh.EdgeBank.Entry.orientedTime_inside reversed unit)) :
    ∀ stage, query.input.sample stage = entry.signedPoint reversed time := by
  intro stage
  exact (query.input_sample stage).trans
    (Faces.point_top mesh (coordinates.leaf mesh row).2 entry entry_eq sheet reversed time)

/-- The upper-face query's input supplies the actual signed left-side point at every stage. -/
public theorem leafPoint_left (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (row : Fin coordinates.count) (sheet : Fin degree.value)
    (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.leftEntry)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : QueryAt budget mesh coordinates ⟨row, sheet, 1⟩
      (1 - Mesh.EdgeBank.Entry.orientedTime reversed time) 1 (Faces.left_clock_inside reversed unit) (by decide)) :
    ∀ stage, query.input.sample stage = entry.signedPoint reversed time := by
  intro stage
  exact (query.input_sample stage).trans
    (Faces.point_left mesh (coordinates.leaf mesh row).2 entry entry_eq sheet reversed time)

end QueryAt

/-- A saved arithmetic face position and its original whole-face point caches.

The position is stored as an actual value with its original global-index
identity. Query readers consume that saved position and point tuple;
none reruns arithmetic decoding or prepares a leaf inverse bank.
-/
@[expose] public def FaceQuery (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (index : Fin mesh.triangles.length) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) : Type 1 :=
  (position : {value : FaceIndex coordinates // encode mesh coordinates value = index}) ×
    QueryAt budget mesh coordinates position.val outer inner outerUnit innerUnit

/-- Decode one original face once and prepare its point using the same retained per-leaf bank. -/
public def prepareFace (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (index : Fin mesh.triangles.length) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit :=
  let position := decode mesh coordinates index
  let point := prepareAt budget mesh coordinates position outer inner outerUnit innerUnit
  ⟨⟨position, encode_decode mesh coordinates index⟩, point⟩

namespace FaceQuery

variable {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {index : Fin mesh.triangles.length} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- Read the same stored leaf, sheet and triangle-half position. -/
@[expose] public def position (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    FaceIndex coordinates := query.1.val

/-- The stored original position has exactly the supplied local mesh face index. -/
public theorem position_eq (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    encode mesh coordinates query.position = index := query.1.property

/-- Read the same point-cache tuple at its actual saved position. -/
@[expose] public def get (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    QueryAt budget mesh coordinates query.position outer inner outerUnit innerUnit := query.2

/-- The saved query position selects exactly the same original indexed triangle. -/
public theorem triangle_eq (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    mesh.triangulation.faces index =
      ((coordinates.leaf mesh query.position.1).2.quadrilateralAt query.position.2.1).face query.position.2.2 :=
  (congrArg mesh.triangulation.faces query.position_eq.symm).trans
    (face_encode mesh coordinates query.position)

end FaceQuery

end Coordinates

end Mesh

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
