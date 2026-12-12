module

public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient
public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Table.Reading
public import Purelib.Approximation.Gaussian.Projective.Chart
import Purelib.Approximation.Gaussian.Sequence.SamplePrefix
import Purelib.Approximation.Gaussian.Geometric
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Approximation.Matrix
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.CCL.Progressive.Cursor.Image
import Purelib.Data.CCL.Progressive.Cursor.Request
import Purelib.Data.CCL.Transducer.Mode.Semantics
import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Geometry.Projective.Line.Matrix

/-! # Persistent equal-index readings of the homogeneous period quotient -/

public section
namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CCL
open Cursor.Basic (ChannelCursor)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse (completeScaledInverse)
open Purelib.LinearAlgebra.Gaussian.Energy (divideGaussianMatrix)
open Purelib.Approximation.Matrix (sampleMatrix)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)

/-- The ordered period inputs and homogeneous normalization channels at one common original stage.

Every matrix retains its two indices. All numerator entries share the same denominator cursor,
including at early stages where its origin may be zero. -/
structure PeriodCursor (size : Nat) where
  /-- The unshifted index shared by all original observations. -/
  originalStage : Nat
  /-- The original A-period input cursors. -/
  left : SquareMatrix ChannelCursor size
  /-- The original B-period input cursors. -/
  right : SquareMatrix ChannelCursor size
  /-- The cursors of the synchronized fraction-free product. -/
  numerator : SquareMatrix ChannelCursor size
  /-- The single cursor of the synchronized fraction-free inverse scalar. -/
  denominator : ChannelCursor

namespace PeriodCursor
universe u

/-- The retained row-major cursors of one period matrix. -/
@[expose] def entries {size : Nat} {α : Type u} (matrix : SquareMatrix α size) : List α :=
  (List.ofFn fun row : Fin size => List.ofFn fun column : Fin size => matrix row column).flatten

/-- Collect the three matrices in row-major order followed by their common scalar. -/
@[expose] def table {size : Nat} (cursor : PeriodCursor size) : Table.TableCursor :=
  ⟨entries cursor.left ++ entries cursor.right ++ entries cursor.numerator ++ [cursor.denominator]⟩

/-- Advance every retained channel in place, preserving the matrix indices and shared denominator. -/
@[expose] def request {size : Nat} (cursor : PeriodCursor size)
    (target : Coordinate) (positive : 0 < target) (bits : Nat) : PeriodCursor size :=
  let advance (matrix : SquareMatrix ChannelCursor size) :=
    matrixOfFn fun row column => (matrix row column).request target positive bits
  ⟨cursor.originalStage, advance cursor.left, advance cursor.right, advance cursor.numerator,
    cursor.denominator.request target positive bits⟩

private theorem entries_map {size : Nat} {α : Type u} (matrix : SquareMatrix α size)
    (f : α → ChannelCursor) :
    entries (matrixOfFn fun row column => f (matrix row column)) = (entries matrix).map f := by
  unfold entries
  rw [Purelib.Data.List.Flatten.map_flatten, Purelib.Data.List.OfFn.Basic.map_ofFn]
  apply congrArg List.flatten
  apply Purelib.Data.List.OfFn.Basic.ofFn_congr
  intro row
  dsimp only [Function.comp_apply]
  rw [Purelib.Data.List.OfFn.Basic.map_ofFn]
  apply Purelib.Data.List.OfFn.Basic.ofFn_congr
  intro column
  exact matrixOfFn_apply _ _ _

/-- The shaped period request is exactly the persistent request on the original ordered table. -/
theorem request_table {size : Nat} (cursor : PeriodCursor size)
    (target : Coordinate) (positive : 0 < target) (bits : Nat) :
    (cursor.request target positive bits).table = cursor.table.request target positive bits := by
  unfold table request Table.TableCursor.request
  let advance (entry : ChannelCursor) := entry.request target positive bits
  rw [entries_map cursor.left advance, entries_map cursor.right advance, entries_map cursor.numerator advance]
  simp only [Purelib.Data.List.Map.map_append, List.map_cons, List.map_nil]
  rfl

open Purelib.Data.CCL.Progressive.Cursor.Image.Machine (Frame)
open Purelib.Data.CCL.Progressive.Cursor.Request.Machine (reciprocal)
open Purelib.Data.CCL.Transducer.Mode.Semantics
open Purelib.Geometry.Projective

/-- Each reciprocal scalar tail reconstructs a candidate at the original denominator cursor, including at a pole. -/
theorem scalarReciprocal_exact {size : Nat} (cursor : PeriodCursor size)
    (frame : Frame cursor.denominator.cursor.machine)
    {tail : Gaussian} (possible : SemanticMode.possible cursor.denominator.cursor.machine.mode tail) :
    ∃ value, cursor.denominator.channel.name.process.Possible cursor.denominator.rootState value ∧
      (Line.Matrix.act (reciprocal frame) (Line.Proj.affine tail)).Equivalent
        (Line.Matrix.act (Line.Matrix.invert 1) (Line.Proj.affine value)) :=
  cursor.denominator.cursor.reciprocal_exact frame possible

/-- The common scalar reciprocal has the requested chordal tolerance using the denominator of the same table request. -/
theorem request_scalarReciprocal_close {size : Nat} (cursor : PeriodCursor size)
    (target : Coordinate) (positive : 0 < target) (bits : Nat)
    (frame : Frame (cursor.request target positive bits).denominator.cursor.machine) {x y : Gaussian}
    (hx : SemanticMode.possible (cursor.request target positive bits).denominator.cursor.machine.mode x)
    (hy : SemanticMode.possible (cursor.request target positive bits).denominator.cursor.machine.mode y) :
    Chordal.Basic.chordalSq (Line.Matrix.act (reciprocal frame) (Line.Proj.affine x))
      (Line.Matrix.act (reciprocal frame) (Line.Proj.affine y)) ≤ target :=
  cursor.denominator.cursor.request_reciprocal_pair_chordalSq_le target positive bits frame hx hy

/-- The homogeneous entry retains both original channels through finite denominator zeros. -/
@[expose] def projective {size : Nat} (cursor : PeriodCursor size) (row column : Fin size) : Projective.Basic.Pair :=
  ⟨Expression.leaf (cursor.numerator row column).channel, Expression.leaf cursor.denominator.channel⟩

/-- Read a structural matrix of the actual witnesses stored at the cursor origins. -/
@[expose] def originMatrix {size : Nat} (matrix : SquareMatrix ChannelCursor size) : SquareMatrix Gaussian size :=
  matrixOfFn fun row column => (matrix row column).originReading

/-- Divide the retained numerator witnesses by the shared origin of the denominator. -/
@[expose] def quotient {size : Nat} (cursor : PeriodCursor size)
    (_separated : cursor.denominator.originReading ≠ 0) : SquareMatrix Gaussian size :=
  divideGaussianMatrix (originMatrix cursor.numerator) cursor.denominator.originReading

/-- A displayed affine matrix with its persistent homogeneous table and finite scalar separation. -/
structure AffineReading {size : Nat} (value : SquareMatrix Gaussian size) where
  /-- The original period cursors supplying the matrix. -/
  cursor : PeriodCursor size
  /-- The shared scalar at the selected stage is nonzero. -/
  separated : cursor.denominator.originReading ≠ 0
  /-- The displayed matrix is the quotient of the retained readings. -/
  readback : cursor.quotient separated = value
  /-- The original A-period matrix whose inverse scalar is the shared denominator. -/
  scalarMatrix : NamedMatrix size
  /-- Compare a supplied inverse denominator of that same matrix with the retained scalar channel. -/
  compareScalar : (inverse : ScaledInverseCertificate scalarMatrix) →
    NamedEquivalent inverse.scalar.name cursor.denominator.channel.name

/-- Start each original matrix entry on its native sampling trajectory at the common index. -/
@[expose] def inputCursors {size : Nat} (matrix : NamedMatrix size) (stage : Nat) : SquareMatrix ChannelCursor size :=
  matrixOfFn fun row column => ChannelCursor.atSampleIndex (matrix row column) stage

/-- The input cursors display precisely the original named matrix sample at the common index. -/
theorem inputCursors_read {size : Nat} (matrix : NamedMatrix size) (stage : Nat) :
    PeriodCursor.originMatrix (inputCursors matrix stage) = sampledMatrix matrix stage := by
  apply matrix_ext
  intro row column
  rw [PeriodCursor.originMatrix, matrixOfFn_apply, inputCursors, matrixOfFn_apply, sampledMatrix_apply]
  rfl

private theorem inputCursors_entries {size : Nat} (matrix : NamedMatrix size) (stage : Nat) :
    PeriodCursor.entries (inputCursors matrix stage) =
      (Table.TableCursor.atSampleIndex (PeriodData.matrixChannels matrix) stage).entries := by
  let rows := List.ofFn fun row : Fin size => List.ofFn fun column : Fin size => matrix row column
  change _ = (rows.flatMap (fun word => word)).map (fun channel => ChannelCursor.atSampleIndex channel stage)
  rw [← Purelib.Data.List.Flatten.flatten_eq_flatMap]
  exact entries_map matrix (fun channel => ChannelCursor.atSampleIndex channel stage)

end PeriodCursor

open PeriodCursor (inputCursors inputCursors_read)

namespace SynchronizedFactors

variable {size : Nat} {a b : NamedMatrix size}

/-- Prepare the original input cursors, one finite fraction-free calculation, and the cursors seeded by its result.

The stage is absolute. Both output programs keep their original fallback at every other index.
This preparation also accepts stages below the scalar floor for homogeneous observations. -/
@[expose] def cursorAt (saved : SynchronizedFactors a b) (stage : Nat) : PeriodCursor size :=
  let left := inputCursors a stage
  let right := inputCursors b stage
  let aRead := PeriodCursor.originMatrix left
  let bRead := PeriodCursor.originMatrix right
  let inverse := completeScaledInverse aRead
  let product := mul inverse.inverse bRead
  have readings := saved.sample stage
  have scalarRead : inverse.scalar = saved.inverse.scalar.sample stage := by
    exact (congrArg (fun matrix : SquareMatrix Gaussian size => (completeScaledInverse matrix).scalar)
      (inputCursors_read a stage)).trans readings.1.symm
  have productRead : product = sampleMatrix saved.numerator stage := by
    exact (congrArg₂ (fun x y : SquareMatrix Gaussian size => mul (completeScaledInverse x).inverse y)
      (inputCursors_read a stage) (inputCursors_read b stage)).trans readings.2.symm
  let numerators := matrixOfFn fun row column =>
    ChannelCursor.ofSavedSample (saved.numerator row column).toApproximation ⟨stage, product row column, by
      rw [productRead, Purelib.Approximation.Matrix.sampleMatrix_apply]
      rfl⟩
  ⟨stage, left, right, numerators,
    ChannelCursor.ofSavedSample saved.inverse.scalar.toApproximation ⟨stage, inverse.scalar, scalarRead⟩⟩

/-- The input matrices of the retained table read the two original period samples at the same stage. -/
theorem cursorAt_inputs (saved : SynchronizedFactors a b) (stage : Nat) :
    PeriodCursor.originMatrix (saved.cursorAt stage).left = sampledMatrix a stage ∧
      PeriodCursor.originMatrix (saved.cursorAt stage).right = sampledMatrix b stage :=
  ⟨inputCursors_read a stage, inputCursors_read b stage⟩

/-- The table starts with the exact original A and B cursor lists, including repeated matrix entries. -/
theorem cursorAt_inputEntries (saved : SynchronizedFactors a b) (stage : Nat) :
    let cursor := saved.cursorAt stage
    cursor.table.entries =
      (Table.TableCursor.atSampleIndex (PeriodData.matrixChannels a) stage).entries ++
      (Table.TableCursor.atSampleIndex (PeriodData.matrixChannels b) stage).entries ++
      PeriodCursor.entries cursor.numerator ++ [cursor.denominator] := by
  dsimp only [PeriodCursor.table]
  rw [show PeriodCursor.entries (saved.cursorAt stage).left = _ from PeriodCursor.inputCursors_entries a stage,
    show PeriodCursor.entries (saved.cursorAt stage).right = _ from PeriodCursor.inputCursors_entries b stage]

/-- The actual numerator witnesses give the fraction-free product computed from the two retained inputs. -/
theorem cursorAt_numerator (saved : SynchronizedFactors a b) (stage : Nat) :
    PeriodCursor.originMatrix (saved.cursorAt stage).numerator =
      mul (completeScaledInverse (sampledMatrix a stage)).inverse (sampledMatrix b stage) := by
  rw [← (saved.sample stage).2]
  apply matrix_ext
  intro row column
  rw [PeriodCursor.originMatrix, matrixOfFn_apply, Purelib.Approximation.Matrix.sampleMatrix_apply]
  unfold cursorAt
  rw [matrixOfFn_apply, ChannelCursor.ofSavedSample_source]
  rfl

/-- The shared denominator retains the original unshifted scalar at every stage, including its zeros. -/
theorem cursorAt_scalar (saved : SynchronizedFactors a b) (stage : Nat) :
    (saved.cursorAt stage).denominator.originReading = (canonicalScaledInverse a).scalar.sample stage := by
  calc
    _ = saved.inverse.scalar.sample stage := ChannelCursor.ofSavedSample_source _ _
    _ = _ := congrArg (fun owner : Purelib.Approximation.Matrix.ScaledInverseApproximation size =>
      owner.scalar.sample stage) saved.inverse_eq

/-- Compare the actual retained scalar cursor with an original named inverse denominator.

The original comparison keeps its indices and allowance. Its right-hand observations run through the
supplied cursor's cache, including after rebasing the comparison at later native sampling indices. -/
def scalarComparison (saved : SynchronizedFactors a b) (stage : Nat) (cursor : PeriodCursor size)
    (obtained : cursor = saved.cursorAt stage) (inverse : ScaledInverseCertificate a) :
    NamedEquivalent inverse.scalar.name cursor.denominator.channel.name :=
  inverse.canonicalScalarEquivalent.symm.withSamples _ _ (fun _ => rfl) (by
    intro index
    rw [obtained]
    unfold cursorAt
    rw [ChannelCursor.ofSavedSample_named]
    exact congrArg (fun owner : Purelib.Approximation.Matrix.ScaledInverseApproximation size =>
      (Name.Sampling.approximation (geometricNamed owner.scalar).name).sample index) saved.inverse_eq)

/-- Read both homogeneous coordinates at their actual saved origins, without a scalar separation hypothesis. -/
theorem cursorAt_projective (saved : SynchronizedFactors a b) (stage : Nat) (row column : Fin size) :
    let cursor := saved.cursorAt stage
    let inverse := completeScaledInverse (sampledMatrix a stage)
    (cursor.projective row column).readAt (cursor.numerator row column).rootState cursor.denominator.rootState =
      ⟨mul inverse.inverse (sampledMatrix b stage) row column, inverse.scalar⟩ := by
  let cursor := saved.cursorAt stage
  change (⟨(cursor.numerator row column).originCenter, cursor.denominator.originCenter⟩ :
    Purelib.Geometry.Projective.Line.GaussianLine) = _
  have center : (cursor.numerator row column).originCenter = (cursor.numerator row column).originReading := by
    unfold cursor cursorAt
    rw [matrixOfFn_apply]
    exact ChannelCursor.ofSavedSample_center _ _
  have scalarCenter : cursor.denominator.originCenter = cursor.denominator.originReading :=
    ChannelCursor.ofSavedSample_center _ _
  have numerator := Purelib.LinearAlgebra.Matrix.matrix_eq_at (saved.cursorAt_numerator stage) row column
  rw [PeriodCursor.originMatrix, matrixOfFn_apply] at numerator
  exact congrArg₂ _ (center.trans numerator)
    (scalarCenter.trans ((saved.cursorAt_scalar stage).trans (canonicalScaledInverse_sample a stage).1))

end SynchronizedFactors

namespace TailSynchronizedPreparation

variable {size : Nat} {a b : NamedMatrix size} {floor : ScalarTailLowerCertificate a}

/-- The actual saved scalar witness is nonzero at every original stage paid by the scalar floor. -/
theorem cursorAt_separated (saved : TailSynchronizedPreparation a b floor) (stage : Nat)
    (late : floor.threshold ≤ stage) :
    (saved.toSynchronizedFactors.cursorAt stage).denominator.originReading ≠ 0 := by
  rw [SynchronizedFactors.cursorAt_scalar]
  exact floor.sample_nonzero stage late

/-- The original scalar floor gives an affine readback of the same homogeneous cursor table. -/
theorem cursorAt_quotient (saved : TailSynchronizedPreparation a b floor) (index : Nat) :
    (saved.toSynchronizedFactors.cursorAt (floor.threshold + index)).quotient
      (saved.cursorAt_separated _ (Nat.le_add_right _ _)) = sampleMatrix saved.values index := by
  rw [saved.sample_eq]
  unfold PeriodCursor.quotient
  rw [SynchronizedFactors.cursorAt_numerator, SynchronizedFactors.cursorAt_scalar,
    (canonicalScaledInverse_sample a _).1]

end TailSynchronizedPreparation

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
end
