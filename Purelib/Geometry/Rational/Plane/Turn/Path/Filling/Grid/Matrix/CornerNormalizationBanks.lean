module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.CornerNormalization
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.StripScale
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Topology.Surface.Triangulation.Quadrilateral

/-!
# Retained families of normalized corner grids and strips

The exact input indices and cache identities connect normalizations,
prepared grids, fillings and exterior comparisons. Each bank keeps
supplied entries and constructs only missing entries.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Slot Gluing Incidence)

namespace Corner

section NormalizationFamilies

open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Plane.Point
open Purelib.Algebra.Quadratic (Pair)

universe u v

/-- Retain each supplied normalization cache or compute its genuinely absent entry. -/
private def retainNormalizations {size : Nat} {Cache : Fin size → Type u} {Value : Fin size → Type v}
    (saved : DependentVector fun index => Option (Cache index))
    (project : ∀ index, Cache index → Value index) (missing : ∀ index, Value index) :
    DependentVector Value :=
  DependentVector.ofFn fun index => match saved.get index with
    | some original => project index original
    | none => missing index

/-- Internal complete branch equation for normalization-cache materialization. -/
private theorem retainNormalizations_original {size : Nat} {Cache : Fin size → Type u} {Value : Fin size → Type v}
    (saved : DependentVector fun index => Option (Cache index))
    (project : ∀ index, Cache index → Value index) (missing : ∀ index, Value index) :
    retainNormalizations saved project missing =
      DependentVector.ofFn (fun index => match saved.get index with
        | some original => project index original
        | none => missing index) := rfl

/-- Internal entry equation retains the exact supplied cache or its actual missing-entry producer. -/
private theorem retainNormalizations_get {size : Nat} {Cache : Fin size → Type u} {Value : Fin size → Type v}
    (saved : DependentVector fun index => Option (Cache index))
    (project : ∀ index, Cache index → Value index) (missing : ∀ index, Value index) (index : Fin size) :
    (retainNormalizations saved project missing).get index = match saved.get index with
      | some original => project index original
      | none => missing index := by
  rewrite [retainNormalizations_original]
  exact DependentVector.ofFn_get _ index

/-- Internal some/none equations preserve the complete projected cache and defer the missing branch. -/
private theorem retainNormalizations_branches {size : Nat} {Cache : Fin size → Type u} {Value : Fin size → Type v}
    (saved : DependentVector fun index => Option (Cache index))
    (project : ∀ index, Cache index → Value index) (missing : ∀ index, Value index) (index : Fin size) :
    (∀ original, saved.get index = some original →
      (retainNormalizations saved project missing).get index = project index original) ∧
    (saved.get index = none → (retainNormalizations saved project missing).get index = missing index) := by
  constructor
  · intro original retained
    have entry := retainNormalizations_get saved project missing index
    rewrite [retained] at entry
    exact entry
  · intro absent
    have entry := retainNormalizations_get saved project missing index
    rewrite [absent] at entry
    exact entry

/-- Internal correctness uses the retained cache certificate or the actual missing construction. -/
private theorem retainNormalizations_valid {size : Nat} {Value : Fin size → Type v}
    (valid : ∀ index, Value index → Prop)
    (saved : DependentVector fun index => Option {value : Value index // valid index value})
    (missing : ∀ index, Value index) (constructed : ∀ index, valid index (missing index)) (index : Fin size) :
    valid index ((retainNormalizations saved (fun _ value => value.val) missing).get index) := by
  cases retained : saved.get index with
  | none =>
    have entry := (retainNormalizations_branches saved (fun _ value => value.val) missing index).2 retained
    exact Eq.ndrec (motive := valid index) (constructed index) entry.symm
  | some original =>
    have entry := (retainNormalizations_branches saved (fun _ value => value.val) missing index).1 original retained
    exact Eq.ndrec (motive := valid index) original.property entry.symm

/-- Internal structural congruence preserves complete materialized banks without function extensionality. -/
private theorem normalization_ofFn_congr : ∀ {size : Nat} {family : Fin size → Type u}
    (first last : ∀ index, family index) (_ : ∀ index, first index = last index),
    DependentVector.ofFn first = DependentVector.ofFn last
  | 0, _, _, _, _ => rfl
  | _ + 1, _, first, last, same =>
    congrArg₂ (fun head tail => DependentVector.cons head tail) (same 0)
      (normalization_ofFn_congr (fun index => first index.succ) (fun index => last index.succ)
        (fun index => same index.succ))

variable {size : Nat}

/-- Materialize original two-ray bases while adopting each supplied certified basis unchanged.

Only absent entries call the original column constructor. Its actual
noncollinearity proof belongs to the same retained endpoint pair; no
inverse, matrix normalization or segment scan is constructed here.
-/
def normalizationBases (left right : Fin size → Point Rational)
    (independent : ∀ index, Point.Determinant.positionDeterminant (left index) (right index) ≠ 0)
    (saved : DependentVector fun index => Option {basis : Matrix2.Invertible Rational //
      basis.matrix = ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩}) :
    DependentVector fun _ : Fin size => Matrix2.Invertible Rational :=
  retainNormalizations saved (fun _ original => original.val)
    (fun index => Vector.columns (left index) (right index) (independent index))

/-- Internal full factory equation for the two-ray basis bank. -/
private theorem normalizationBases_eq (left right : Fin size → Point Rational)
    (independent : ∀ index, Point.Determinant.positionDeterminant (left index) (right index) ≠ 0)
    (saved : DependentVector fun index => Option {basis : Matrix2.Invertible Rational //
      basis.matrix = ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩}) :
    normalizationBases left right independent saved = DependentVector.ofFn (fun index =>
      match saved.get index with
      | some original => original.val
      | none => Vector.columns (left index) (right index) (independent index)) := by
  dsimp only [normalizationBases]
  refine (retainNormalizations_original saved (fun _ original => original.val)
    (fun index => Vector.columns (left index) (right index) (independent index))).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The basis bank uses the original explicit retained-or-missing branch at every index. -/
theorem normalizationBases_original (left right : Fin size → Point Rational)
    (independent : ∀ index, Point.Determinant.positionDeterminant (left index) (right index) ≠ 0)
    (saved : DependentVector fun index => Option {basis : Matrix2.Invertible Rational //
      basis.matrix = ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩}) :
    normalizationBases left right independent saved = DependentVector.ofFn (fun index =>
      match saved.get index with
      | some original => original.val
      | none => Vector.columns (left index) (right index) (independent index)) :=
  normalizationBases_eq left right independent saved

/-- Both basis branches retain their complete original values without evaluating the other branch. -/
theorem normalizationBases_branches (left right : Fin size → Point Rational)
    (independent : ∀ index, Point.Determinant.positionDeterminant (left index) (right index) ≠ 0)
    (saved : DependentVector fun index => Option {basis : Matrix2.Invertible Rational //
      basis.matrix = ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩}) (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationBases left right independent saved).get index = original.val) ∧
    (saved.get index = none → (normalizationBases left right independent saved).get index =
      Vector.columns (left index) (right index) (independent index)) :=
  retainNormalizations_branches saved (fun _ original => original.val)
    (fun index => Vector.columns (left index) (right index) (independent index)) index

/-- Every retained or newly built basis has the same actual endpoint columns. -/
theorem normalizationBases_columns (left right : Fin size → Point Rational)
    (independent : ∀ index, Point.Determinant.positionDeterminant (left index) (right index) ≠ 0)
    (saved : DependentVector fun index => Option {basis : Matrix2.Invertible Rational //
      basis.matrix = ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩}) (index : Fin size) :
    ((normalizationBases left right independent saved).get index).matrix =
      ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩ :=
  retainNormalizations_valid
    (fun index (basis : Matrix2.Invertible Rational) =>
      basis.matrix = ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩)
    saved (fun index => Vector.columns (left index) (right index) (independent index))
    (fun index => Vector.columns_matrix (left index) (right index) (independent index)) index

section InverseBanks

variable (bases : DependentVector fun _ : Fin size => Matrix2.Invertible Rational)
  (saved : DependentVector fun index => Option {inverse : Matrix2.Invertible Rational //
    inverse = (bases.get index).inverse})

/-- Cache original basis inverses once while adopting each supplied inverse unchanged.

The retained branch returns its exact supplied value. Only an absent entry
executes the original constructor using the previously retained stage banks.
-/
def normalizationInverses : DependentVector fun _ : Fin size => Matrix2.Invertible Rational :=
  retainNormalizations saved (fun _ original => original.val) (fun index => (bases.get index).inverse)

/-- Internal complete factory equation for this normalization stage. -/
private theorem normalizationInverses_eq :
    normalizationInverses bases saved = DependentVector.ofFn (fun index => match saved.get index with
      | some original => original.val
      | none => (bases.get index).inverse) := by
  dsimp only [normalizationInverses]
  refine (retainNormalizations_original saved (fun _ original => original.val) (fun index => (bases.get
      index).inverse)).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete stage factory preserves its explicit retained-or-missing branch. -/
theorem normalizationInverses_original :
    normalizationInverses bases saved = DependentVector.ofFn (fun index => match saved.get index with
      | some original => original.val
      | none => (bases.get index).inverse) :=
  normalizationInverses_eq bases saved

/-- Both stage branches retain their complete values and execute only the selected construction. -/
theorem normalizationInverses_branches (index : Fin size) :
    (∀ original, saved.get index = some original → (normalizationInverses bases saved).get index = original.val) ∧
    (saved.get index = none → (normalizationInverses bases saved).get index = (bases.get index).inverse) :=
  retainNormalizations_branches saved (fun _ original => original.val) (fun index => (bases.get index).inverse) index

/-- Every retained or missing entry satisfies its original stage equation. -/
theorem normalizationInverses_values (index : Fin size) :
    ((normalizationInverses bases saved).get index) = (bases.get index).inverse :=
  retainNormalizations_valid (fun index value => value = (bases.get index).inverse) saved
    (fun index => (bases.get index).inverse) (fun _ => rfl) index

end InverseBanks

section MatrixBanks

variable {parameter : Rational} {edges : Fin size → PolynomialEdge}
  (sources : ∀ index, Path.Winding.Comparison (edges index) parameter)
  (left right : Fin size → Point Rational)
  (bases inverses : DependentVector fun _ : Fin size => Matrix2.Invertible Rational)
  (inverseOriginal : ∀ index, inverses.get index = (bases.get index).inverse)
  (saved : DependentVector fun index => Option {matrix : Matrix2 Rational //
    matrix = normalizationMatrix (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index)})

/-- Cache endpoint-normalization matrices from the same original source scans and inverse banks.

An adopted matrix remains the supplied complete value. Only absent entries
read the original two sample lengths and evaluate the existing matrix
constructor using the already retained basis and inverse.
-/
def normalizationMatrices : DependentVector fun _ : Fin size => Matrix2 Rational :=
  retainNormalizations saved (fun _ original => original.val) (fun index =>
    normalizationMatrix (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index))

/-- Internal complete factory equation for the normalization-matrix bank. -/
private theorem normalizationMatrices_eq :
    normalizationMatrices sources left right bases inverses inverseOriginal saved =
      DependentVector.ofFn (fun index => match saved.get index with
        | some original => original.val
        | none => normalizationMatrix (sources index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index)) := by
  dsimp only [normalizationMatrices]
  refine (retainNormalizations_original saved (fun _ original => original.val) (fun index =>
    normalizationMatrix (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index))).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- Every matrix factory branch retains the exact original source, basis and inverse operands. -/
theorem normalizationMatrices_original :
    normalizationMatrices sources left right bases inverses inverseOriginal saved =
      DependentVector.ofFn (fun index => match saved.get index with
        | some original => original.val
        | none => normalizationMatrix (sources index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index)) :=
  normalizationMatrices_eq sources left right bases inverses inverseOriginal saved

/-- The exact retained matrix or original missing matrix is selected without evaluating the other branch. -/
theorem normalizationMatrices_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationMatrices sources left right bases inverses inverseOriginal saved).get index = original.val) ∧
    (saved.get index = none →
      (normalizationMatrices sources left right bases inverses inverseOriginal saved).get index =
        normalizationMatrix (sources index) (left index) (right index)
          (bases.get index) (inverses.get index) (inverseOriginal index)) :=
  retainNormalizations_branches saved (fun _ original => original.val) (fun index =>
    normalizationMatrix (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index)) index

/-- Every cached matrix has its complete equation against the same source and original inverse operands. -/
theorem normalizationMatrices_values (index : Fin size) :
    (normalizationMatrices sources left right bases inverses inverseOriginal saved).get index =
      normalizationMatrix (sources index) (left index) (right index)
        (bases.get index) (inverses.get index) (inverseOriginal index) :=
  retainNormalizations_valid (fun index matrix =>
    matrix = normalizationMatrix (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index)) saved
    (fun index => normalizationMatrix (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index)) (fun _ => rfl) index

end MatrixBanks

section CoordinateBanks

variable (matrices : DependentVector fun _ : Fin size => Matrix2 Rational)
  (left right : Fin size → Point Rational)
  (saved : DependentVector fun index => Option {coordinates : VectorData (Sparse Rational 2) 2 //
    coordinates = coefficients (matrices.get index) (left index) (right index)})

/-- Cache the same normalization homotopy polynomial pairs without reconstructing supplied coordinates.

The retained branch returns its exact supplied value. Only an absent entry
executes the original constructor using the previously retained stage banks.
-/
def normalizationCoordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2 :=
  retainNormalizations saved (fun _ original => original.val) (fun index => coefficients (matrices.get index)
      (left index) (right index))

/-- Internal complete factory equation for this normalization stage. -/
private theorem normalizationCoordinates_eq :
    normalizationCoordinates matrices left right saved = DependentVector.ofFn (fun index => match saved.get index with
      | some original => original.val
      | none => coefficients (matrices.get index) (left index) (right index)) := by
  dsimp only [normalizationCoordinates]
  refine (retainNormalizations_original saved (fun _ original => original.val) (fun index => coefficients
      (matrices.get
      index) (left index) (right index))).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete stage factory preserves its explicit retained-or-missing branch. -/
theorem normalizationCoordinates_original :
    normalizationCoordinates matrices left right saved = DependentVector.ofFn (fun index => match saved.get index with
      | some original => original.val
      | none => coefficients (matrices.get index) (left index) (right index)) :=
  normalizationCoordinates_eq matrices left right saved

/-- Both stage branches retain their complete values and execute only the selected construction. -/
theorem normalizationCoordinates_branches (index : Fin size) :
    (∀ original, saved.get index = some original → (normalizationCoordinates matrices left right saved).get index
        = original.val) ∧
    (saved.get index = none → (normalizationCoordinates matrices left right saved).get index = coefficients
        (matrices.get index) (left index) (right index)) :=
  retainNormalizations_branches saved (fun _ original => original.val) (fun index => coefficients (matrices.get
      index) (left index) (right index)) index

/-- Every retained or missing entry satisfies its original stage equation. -/
theorem normalizationCoordinates_values (index : Fin size) :
    ((normalizationCoordinates matrices left right saved).get index) = coefficients (matrices.get index) (left
        index) (right index) :=
  retainNormalizations_valid (fun index value => value = coefficients (matrices.get index) (left index) (right
      index)) saved
    (fun index => coefficients (matrices.get index) (left index) (right index)) (fun _ => rfl) index

end CoordinateBanks

section CoefficientBounds

variable (coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2)
  (box : Box) (axis : Fin 2)
  (saved : DependentVector fun index => Option {bound : Horner //
    bound = Sparse.Bounds.bounds ((coordinates.get index) axis) box.normSqBound})

/-- Cache one original Horner-coordinate bound per occurrence and retain every supplied bound unchanged.

The retained branch returns its exact supplied value. Only an absent entry
executes the original constructor using the previously retained stage banks.
-/
def normalizationBounds : DependentVector fun _ : Fin size => Horner :=
  retainNormalizations saved (fun _ original => original.val) (fun index => Sparse.Bounds.bounds
      ((coordinates.get index) axis) box.normSqBound)

/-- Internal complete factory equation for this normalization stage. -/
private theorem normalizationBounds_eq :
    normalizationBounds coordinates box axis saved = DependentVector.ofFn (fun index => match saved.get index with
      | some original => original.val
      | none => Sparse.Bounds.bounds ((coordinates.get index) axis) box.normSqBound) := by
  dsimp only [normalizationBounds]
  refine (retainNormalizations_original saved (fun _ original => original.val) (fun index => Sparse.Bounds.bounds
      ((coordinates.get index) axis) box.normSqBound)).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete stage factory preserves its explicit retained-or-missing branch. -/
theorem normalizationBounds_original :
    normalizationBounds coordinates box axis saved = DependentVector.ofFn (fun index => match saved.get index with
      | some original => original.val
      | none => Sparse.Bounds.bounds ((coordinates.get index) axis) box.normSqBound) :=
  normalizationBounds_eq coordinates box axis saved

/-- Both stage branches retain their complete values and execute only the selected construction. -/
theorem normalizationBounds_branches (index : Fin size) :
    (∀ original, saved.get index = some original → (normalizationBounds coordinates box axis saved).get index =
        original.val) ∧
    (saved.get index = none → (normalizationBounds coordinates box axis saved).get index = Sparse.Bounds.bounds
        ((coordinates.get index) axis) box.normSqBound) :=
  retainNormalizations_branches saved (fun _ original => original.val) (fun index => Sparse.Bounds.bounds
      ((coordinates.get index) axis) box.normSqBound) index

/-- Every retained or missing entry satisfies its original stage equation. -/
theorem normalizationBounds_values (index : Fin size) :
    ((normalizationBounds coordinates box axis saved).get index) = Sparse.Bounds.bounds ((coordinates.get index)
        axis) box.normSqBound :=
  retainNormalizations_valid (fun index value => value = Sparse.Bounds.bounds ((coordinates.get index) axis)
      box.normSqBound) saved
    (fun index => Sparse.Bounds.bounds ((coordinates.get index) axis) box.normSqBound) (fun _ => rfl) index

end CoefficientBounds

/-- The exact original prepared normalization field type retains its source scan and all polynomial caches. -/
abbrev NormalizationPreparation {parameter : Rational} {edge : PolynomialEdge}
    (source : Path.Winding.Comparison edge parameter) (left right : Point Rational) (matrix : Matrix2 Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (horizontal vertical : Horner) (box : Box) :=
  {retained : Prepared box (coordinates 0) (coordinates 1) horizontal vertical
    (scaledFloor matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹) //
      CanonicalVertices retained}

section PreparationBanks

variable {parameter : Rational} {edges : Fin size → PolynomialEdge}
  (sources : ∀ index, Path.Winding.Comparison (edges index) parameter)
  (left right : Fin size → Point Rational)
  (bases inverses : DependentVector fun _ : Fin size => Matrix2.Invertible Rational)
  (inverseOriginal : ∀ index, inverses.get index = (bases.get index).inverse)
  (basisOriginal : ∀ index, (bases.get index).matrix =
    ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩)
  (matrices : DependentVector fun _ : Fin size => Matrix2 Rational)
  (matrixOriginal : ∀ index, matrices.get index = normalizationMatrix (sources index) (left index) (right index)
    (bases.get index) (inverses.get index) (inverseOriginal index))
  (coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2)
  (realized : ∀ index, Realization (matrices.get index) (left index) (right index) (coordinates.get index))
  (raw : ∀ index time, Path.value (edges index) parameter time =
    (⟨(left index).x + time * ((right index).x - (left index).x),
      (left index).y + time * ((right index).y - (left index).y)⟩ : Pair Rational parameter))
  (unit : ∀ index, (sources index).interval.lower = 0 ∧ (sources index).interval.upper = 1)
  (box : Box) (horizontal vertical : DependentVector fun _ : Fin size => Horner)
  (horizontalOriginal : ∀ index, horizontal.get index =
    Sparse.Bounds.bounds ((coordinates.get index) 0) box.normSqBound)
  (verticalOriginal : ∀ index, vertical.get index =
    Sparse.Bounds.bounds ((coordinates.get index) 1) box.normSqBound)
  (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (saved : DependentVector fun index => Option (NormalizationPreparation (sources index) (left index)
    (right index) (matrices.get index) (coordinates.get index) (horizontal.get index) (vertical.get index) box))

/-- Materialize missing normalization preparations and adopt each original supplied preparation unchanged.

The original comparison and independent endpoint lengths, two-ray basis,
inverse, normalization matrix, polynomial coordinates and both Horner
caches remain explicit operands. Only absent entries call the existing
positive-eigenray preparation; no determinant or image floor is assumed.
-/
def normalizationPreparations : DependentVector fun index =>
    NormalizationPreparation (sources index) (left index) (right index) (matrices.get index)
      (coordinates.get index) (horizontal.get index) (vertical.get index) box :=
  retainNormalizations saved (fun _ original => original) (fun index => prepare_normalized (sources index) (left
      index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
            (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
            (raw index) (unit index) box (horizontal.get index) (vertical.get index)
            (horizontalOriginal index) (verticalOriginal index) afterZero beforeOne)

/-- Internal full branch equation for the original preparation bank. -/
private theorem normalizationPreparations_eq :
    normalizationPreparations sources left right bases inverses inverseOriginal basisOriginal matrices
        matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal verticalOriginal
        afterZero beforeOne saved =
      DependentVector.ofFn (fun index => match saved.get index with
        | some original => original
        | none => prepare_normalized (sources index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
            (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
            (raw index) (unit index) box (horizontal.get index) (vertical.get index)
            (horizontalOriginal index) (verticalOriginal index) afterZero beforeOne) := by
  dsimp only [normalizationPreparations]
  refine (retainNormalizations_original saved (fun _ original => original) (fun index => prepare_normalized (sources
      index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
            (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
            (raw index) (unit index) box (horizontal.get index) (vertical.get index)
            (horizontalOriginal index) (verticalOriginal index) afterZero beforeOne)).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete preparation factory retains each supplied cache or its actual missing-entry construction. -/
theorem normalizationPreparations_original :
    normalizationPreparations sources left right bases inverses inverseOriginal basisOriginal matrices
        matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal verticalOriginal
        afterZero beforeOne saved =
      DependentVector.ofFn (fun index => match saved.get index with
        | some original => original
        | none => prepare_normalized (sources index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
            (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
            (raw index) (unit index) box (horizontal.get index) (vertical.get index)
            (horizontalOriginal index) (verticalOriginal index) afterZero beforeOne) :=
  normalizationPreparations_eq sources left right bases inverses inverseOriginal basisOriginal matrices
      matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal verticalOriginal
      afterZero beforeOne saved

/-- Both preparation branches retain their complete values without evaluating the unused constructor. -/
theorem normalizationPreparations_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationPreparations sources left right bases inverses inverseOriginal basisOriginal matrices
          matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal
          verticalOriginal afterZero beforeOne saved).get index = original) ∧
    (saved.get index = none →
      (normalizationPreparations sources left right bases inverses inverseOriginal basisOriginal matrices
          matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal
          verticalOriginal afterZero beforeOne saved).get index =
        prepare_normalized (sources index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
            (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
            (raw index) (unit index) box (horizontal.get index) (vertical.get index)
            (horizontalOriginal index) (verticalOriginal index) afterZero beforeOne) :=
  retainNormalizations_branches saved (fun _ original => original) (fun index => prepare_normalized (sources
      index) (left index) (right index)
            (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
            (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
            (raw index) (unit index) box (horizontal.get index) (vertical.get index)
            (horizontalOriginal index) (verticalOriginal index) afterZero beforeOne) index

/-- Every adopted or constructed preparation retains its exact canonical vertices. -/
theorem normalizationPreparations_vertices (index : Fin size) :
    CanonicalVertices ((normalizationPreparations sources left right bases inverses inverseOriginal basisOriginal
        matrices matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal
        verticalOriginal afterZero beforeOne saved).get index).val :=
  ((normalizationPreparations sources left right bases inverses inverseOriginal basisOriginal matrices
      matrixOriginal coordinates realized raw unit box horizontal vertical horizontalOriginal verticalOriginal
      afterZero beforeOne saved).get index).property

end PreparationBanks

section NormalizationMeshes

open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Surface.Triangulation (slotCount)

/-- Complete deferred branch agreement for arbitrary retained cache and value families. -/
private theorem retainNormalizations_elim {size : Nat} {Cache : Fin size → Type u}
    {Value : Fin size → Type v} (saved : DependentVector fun index => Option (Cache index))
    (project : ∀ index, Cache index → Value index) (missing : ∀ index, Value index) :
    retainNormalizations saved project missing = DependentVector.ofFn (fun index =>
      Option.elim (saved.get index) (fun _ : Unit => missing index)
        (fun original _ => project index original) ()) := by
  refine (retainNormalizations_original saved project missing).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

variable {size : Nat} {boxes : Fin size → Box}
  {coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2}
  {horizontal vertical : DependentVector fun _ : Fin size => Horner}
  {floors : Fin size → Rational}
  (preparations : DependentVector fun index =>
    {prepared : Prepared (boxes index) ((coordinates.get index) 0) ((coordinates.get index) 1)
      (horizontal.get index) (vertical.get index) (floors index) // CanonicalVertices prepared})

section normalizationFillingsBank

variable (proper : ∀ index, (boxes index).Proper)
  (saved : DependentVector fun index => Option (Filled (preparations.get index).val))

/-- Materialize missing corner fillings from the actual supplied prepared grids.

Supplied entries retain their complete original values. Only absent entries
execute the original constructor on the same retained preceding-stage data.
-/
def normalizationFillings : DependentVector fun index => Filled (preparations.get index).val :=
  retainNormalizations saved (fun _ original => original) (fun index => fill (preparations.get index).val (proper
      index))

/-- Internal complete retained-or-missing factory equation. -/
private theorem normalizationFillings_eq :
    normalizationFillings preparations proper saved = DependentVector.ofFn (family := fun index => Filled
        (preparations.get index).val) (fun index => match saved.get index with
      | some original => original
      | none => fill (preparations.get index).val (proper index)) := by
  dsimp only [normalizationFillings]
  refine (retainNormalizations_original saved (fun _ original => original)
    (fun index => fill (preparations.get index).val (proper index))).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete original stage factory retains its explicit selected branch. -/
theorem normalizationFillings_original :
    normalizationFillings preparations proper saved = DependentVector.ofFn (family := fun index => Filled
        (preparations.get index).val) (fun index => match saved.get index with
      | some original => original
      | none => fill (preparations.get index).val (proper index)) :=
  normalizationFillings_eq preparations proper saved

/-- Both stage branches retain whole values and defer every absent-entry producer. -/
theorem normalizationFillings_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationFillings preparations proper saved).get index = original) ∧
    (saved.get index = none → (normalizationFillings preparations proper saved).get index = fill (preparations.get
        index).val (proper index)) :=
  retainNormalizations_branches saved (fun _ original => original)
    (fun index => fill (preparations.get index).val (proper index)) index

end normalizationFillingsBank

section normalizationDecompositionsBank

variable (saved : DependentVector fun index => Option
    {decomposition : PreparedBoxPartitions.SideDecomposition (preparations.get index).val.actualDepth //
      decomposition = PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth})

/-- Retain or construct each original side decomposition at its stored preparation depth.

Supplied entries retain their complete original values. Only absent entries
execute the original constructor on the same retained preceding-stage data.
-/
def normalizationDecompositions : DependentVector fun index => PreparedBoxPartitions.SideDecomposition
    (preparations.get index).val.actualDepth :=
  retainNormalizations saved (fun _ original => original.val) (fun index => PreparedBoxPartitions.decomposeSides
      (preparations.get index).val.actualDepth)

/-- Internal complete retained-or-missing factory equation. -/
private theorem normalizationDecompositions_eq :
    normalizationDecompositions preparations saved = DependentVector.ofFn (family := fun index =>
        PreparedBoxPartitions.SideDecomposition (preparations.get index).val.actualDepth)
      (fun index => match saved.get index with
      | some original => original.val
      | none => PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) := by
  dsimp only [normalizationDecompositions]
  refine (retainNormalizations_original saved (fun _ original => original.val)
    (fun index => PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth)).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete original stage factory retains its explicit selected branch. -/
theorem normalizationDecompositions_original :
    normalizationDecompositions preparations saved = DependentVector.ofFn (family := fun index =>
        PreparedBoxPartitions.SideDecomposition (preparations.get index).val.actualDepth)
      (fun index => match saved.get index with
      | some original => original.val
      | none => PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) :=
  normalizationDecompositions_eq preparations saved

/-- Both stage branches retain whole values and defer every absent-entry producer. -/
theorem normalizationDecompositions_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationDecompositions preparations saved).get index = original.val) ∧
    (saved.get index = none → (normalizationDecompositions preparations saved).get index =
        PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) :=
  retainNormalizations_branches saved (fun _ original => original.val)
    (fun index => PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) index

/-- Each selected decomposition is the original constructor at that same retained depth. -/
theorem normalizationDecompositions_values (index : Fin size) :
    (normalizationDecompositions preparations saved).get index =
      PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth :=
  retainNormalizations_valid (fun index value =>
    value = PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) saved
    (fun index => PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) (fun _ => rfl) index

end normalizationDecompositionsBank

variable (decompositions : DependentVector fun index =>
  PreparedBoxPartitions.SideDecomposition (preparations.get index).val.actualDepth)

section normalizationSideCodesBank

variable (saved : DependentVector fun index => Option
    {codes : VectorData (List (Fin (preparations.get index).val.leaves.length)) 4 //
      codes = sideIndices (preparations.get index).val (decompositions.get index)})

/-- Materialize only missing original ordered side-code words from retained decompositions.

Supplied entries retain their complete original values. Only absent entries
execute the original constructor on the same retained preceding-stage data.
-/
def normalizationSideCodes : DependentVector fun index => VectorData (List (Fin (preparations.get
    index).val.leaves.length)) 4 :=
  retainNormalizations saved (fun _ original => original.val) (fun index => sideIndices (preparations.get index).val
      (decompositions.get index))

/-- Internal complete retained-or-missing factory equation. -/
private theorem normalizationSideCodes_eq :
    normalizationSideCodes preparations decompositions saved = DependentVector.ofFn (family := fun index =>
        VectorData (List (Fin (preparations.get index).val.leaves.length)) 4)
      (fun index => match saved.get index with
      | some original => original.val
      | none => sideIndices (preparations.get index).val (decompositions.get index)) := by
  dsimp only [normalizationSideCodes]
  refine (retainNormalizations_original saved (fun _ original => original.val)
    (fun index => sideIndices (preparations.get index).val (decompositions.get index))).trans ?_
  apply normalization_ofFn_congr
  intro index
  cases retained : saved.get index with
  | none => rfl
  | some original => rfl

/-- The complete original stage factory retains its explicit selected branch. -/
theorem normalizationSideCodes_original :
    normalizationSideCodes preparations decompositions saved = DependentVector.ofFn (family := fun index =>
        VectorData (List (Fin (preparations.get index).val.leaves.length)) 4)
      (fun index => match saved.get index with
      | some original => original.val
      | none => sideIndices (preparations.get index).val (decompositions.get index)) :=
  normalizationSideCodes_eq preparations decompositions saved

/-- Both stage branches retain whole values and defer every absent-entry producer. -/
theorem normalizationSideCodes_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationSideCodes preparations decompositions saved).get index = original.val) ∧
    (saved.get index = none → (normalizationSideCodes preparations decompositions saved).get index = sideIndices
        (preparations.get index).val (decompositions.get index)) :=
  retainNormalizations_branches saved (fun _ original => original.val)
    (fun index => sideIndices (preparations.get index).val (decompositions.get index)) index

/-- Each retained side-code bank is the complete original adoption from its supplied decomposition. -/
theorem normalizationSideCodes_values (index : Fin size) :
    (normalizationSideCodes preparations decompositions saved).get index =
      sideIndices (preparations.get index).val (decompositions.get index) :=
  retainNormalizations_valid (fun index value =>
    value = sideIndices (preparations.get index).val (decompositions.get index)) saved
    (fun index => sideIndices (preparations.get index).val (decompositions.get index)) (fun _ => rfl) index

/-- Actual decompositions derive the geometric ordered boundary words of every side. -/
theorem normalizationSideCodes_boundary
    (original : ∀ index, decompositions.get index =
      PreparedBoxPartitions.decomposeSides (preparations.get index).val.actualDepth) (index : Fin size) (side : Fin 4) :
    ((normalizationSideCodes preparations decompositions saved).get index) side =
      boundaryIndices (preparations.get index).val side := by
  rewrite [normalizationSideCodes_values]
  exact sideIndices_original (preparations.get index).val (decompositions.get index) (original index) side

end normalizationSideCodesBank

variable (fillings : DependentVector fun index => Filled (preparations.get index).val)

/-- Name the exact original four checked side-slot word field for a retained normalization mesh. -/
abbrev NormalizationSideSlotBank (index : Fin size) : Type :=
  VectorData (List (Fin (fillings.get index).realization.mesh.triangulation.boundary.length)) 4

section normalizationSideSlotsBank

variable (proper : ∀ index, (boxes index).Proper)
  (codes : DependentVector fun index =>
    VectorData (List (Fin (preparations.get index).val.leaves.length)) 4)
  (codesOriginal : ∀ index side, (codes.get index) side = boundaryIndices (preparations.get index).val side)
  (saved : DependentVector fun index => Option
    {slots : NormalizationSideSlotBank preparations fillings index //
      slots = boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
        (fillings.get index).realization.incidence (proper index) (preparations.get index).property
        (codes.get index) (codesOriginal index)})

/-- Retain checked side-slot words or construct the missing words from the actual filling incidence.

Supplied entries retain their complete original values. Only absent entries
execute the original constructor on the same retained preceding-stage data.
-/
def normalizationSideSlots : DependentVector fun index => NormalizationSideSlotBank preparations fillings index :=
  retainNormalizations saved (fun _ original => original.val) (fun index => boundarySlots (preparations.get
      index).val (fillings.get index).realization.mesh
        (fillings.get index).realization.incidence (proper index) (preparations.get index).property
        (codes.get index) (codesOriginal index))

/-- The complete original stage factory retains its explicit selected branch. -/
theorem normalizationSideSlots_original :
    normalizationSideSlots preparations fillings proper codes codesOriginal saved = DependentVector.ofFn (family :=
        fun index => NormalizationSideSlotBank preparations fillings index) (fun index => Option.elim (saved.get
        index) (fun _ : Unit => boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
        (fillings.get index).realization.incidence (proper index) (preparations.get index).property
        (codes.get index) (codesOriginal index)) (fun original _ => original.val) ()) := by
  let missing (index : Fin size) : NormalizationSideSlotBank preparations fillings index :=
    boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
      (fillings.get index).realization.incidence (proper index) (preparations.get index).property
      (codes.get index) (codesOriginal index)
  exact retainNormalizations_elim (Value := NormalizationSideSlotBank preparations fillings)
    saved (fun _ original => original.val) missing

end normalizationSideSlotsBank

/-- Name the exact original target-parameter comparison-bank field at a retained normalization mesh. -/
abbrev NormalizationComparisonBank (parameter : Rational) (index : Fin size) : Type _ :=
  Comparisons (fillings.get index).originalPaths parameter

section normalizationComparisonsBank

variable {parameter : Rational} (positive : 0 < parameter)
  (saved : DependentVector fun index => Option (NormalizationComparisonBank preparations fillings parameter index))

/-- Adopt supplied target-parameter mesh banks and materialize only missing retained-coordinate views.

Supplied entries retain their complete original values. Only absent entries
execute the original constructor on the same retained preceding-stage data.
-/
def normalizationComparisons : DependentVector fun index => NormalizationComparisonBank preparations fillings
    parameter index :=
  retainNormalizations saved (fun _ original => original) (fun index => Comparisons.withParameter (fillings.get
      index).originalComparisons positive)

/-- Internal complete retained-or-missing factory equation. -/
private theorem normalizationComparisons_eq :
    normalizationComparisons preparations fillings positive saved = DependentVector.ofFn (family := fun index =>
        NormalizationComparisonBank preparations fillings parameter index) (fun index => Option.elim (saved.get
        index) (fun _ : Unit => Comparisons.withParameter (fillings.get index).originalComparisons positive)
        (fun original _ => original) ()) :=
  retainNormalizations_elim saved (fun _ original => original) (fun index => Comparisons.withParameter (fillings.get
      index).originalComparisons positive)

/-- The complete original stage factory retains its explicit selected branch. -/
theorem normalizationComparisons_original :
    normalizationComparisons preparations fillings positive saved = DependentVector.ofFn (family := fun index =>
        NormalizationComparisonBank preparations fillings parameter index) (fun index => Option.elim (saved.get
        index) (fun _ : Unit => Comparisons.withParameter (fillings.get index).originalComparisons positive)
        (fun original _ => original) ()) :=
  normalizationComparisons_eq preparations fillings positive saved

/-- Both stage branches retain whole values and defer every absent-entry producer. -/
theorem normalizationComparisons_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationComparisons preparations fillings positive saved).get index = original) ∧
    (saved.get index = none → (normalizationComparisons preparations fillings positive saved).get index =
        Comparisons.withParameter (fillings.get index).originalComparisons positive) :=
  retainNormalizations_branches saved (fun _ original => original)
    (fun index => Comparisons.withParameter (fillings.get index).originalComparisons positive) index

/-- Each missing comparison entry is the exact original coordinate-preserving parameter adopter.

The complete bank equation retains the original path, interval, resolution,
cover, endpoint lengths and crossing caches through the existing operation;
no scan or quadratic-pair algebra isomorphism is performed.
-/
theorem normalizationComparisons_missing_get (index : Fin size) (absent : saved.get index = none)
    (slot : Fin (slotCount (fillings.get index).realization.mesh.triangulation)) :
    ((normalizationComparisons preparations fillings positive saved).get index).get slot =
      ((fillings.get index).originalComparisons.get slot).withParameter positive := by
  have bank := (normalizationComparisons_branches preparations fillings positive saved index).2 absent
  exact (congrArg (fun original => original.get slot) bank).trans
    (Comparisons.withParameter_get (fillings.get index).originalComparisons positive slot)

end normalizationComparisonsBank

end NormalizationMeshes

section NormalizationExterior

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

variable {size sideCount : Nat}

section SideEdges

variable (coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2)
  (box : Box) (sides : Fin sideCount → Fin 4)
  (saved : DependentVector fun index => Option {edges : VectorData PolynomialEdge sideCount //
    ∀ side, edges side = Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side))})

/-- Adopt supplied exterior edge banks and construct only missing original coordinate restrictions.

Each retained edge bank keeps its complete polynomial values and original
side indices. Missing banks use only the supplied coordinate polynomials;
no source comparison, normalization or scan is reconstructed.
-/
def normalizationSideEdges : DependentVector fun _ : Fin size => VectorData PolynomialEdge sideCount :=
  retainNormalizations saved (fun _ original => original.val) (fun index => vectorOfFn fun side =>
    Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)))

/-- The complete exterior-edge factory keeps the supplied branch and defers every missing bank. -/
theorem normalizationSideEdges_original : normalizationSideEdges coordinates box sides saved =
    DependentVector.ofFn (fun index => Option.elim (saved.get index)
      (fun _ : Unit => vectorOfFn fun side => Grid.segment
        ((coordinates.get index) 0) ((coordinates.get index) 1)
        (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)))
      (fun original _ => original.val) ()) :=
  retainNormalizations_elim saved (fun _ original => original.val) (fun index => vectorOfFn fun side =>
    Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)))

/-- Exterior edge branches return the exact supplied bank or its original missing restriction bank. -/
theorem normalizationSideEdges_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationSideEdges coordinates box sides saved).get index = original.val) ∧
    (saved.get index = none → (normalizationSideEdges coordinates box sides saved).get index =
      vectorOfFn (fun side => Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
        (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)))) :=
  retainNormalizations_branches saved (fun _ original => original.val) (fun index => vectorOfFn fun side =>
    Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side))) index

/-- Every selected exterior edge is its same original whole coordinate-side restriction. -/
theorem normalizationSideEdges_values (index : Fin size) (side : Fin sideCount) :
    ((normalizationSideEdges coordinates box sides saved).get index) side =
      Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
        (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)) := by
  have actual := retainNormalizations_valid (fun index (value : VectorData PolynomialEdge sideCount) =>
    ∀ side, value side = Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side))) saved
    (fun index => vectorOfFn fun side => Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)))
    (fun index side => vectorOfFn_apply _ side) index
  exact actual side

/-- Every original exterior restriction retains its complete unit source interval. -/
theorem normalizationSideEdges_unit (index : Fin size) (side : Fin sideCount) :
    (((normalizationSideEdges coordinates box sides saved).get index) side).start = 0 ∧
      (((normalizationSideEdges coordinates box sides saved).get index) side).stop = 1 := by
  have edge := normalizationSideEdges_values coordinates box sides saved index side
  have unit := Grid.segment_unit ((coordinates.get index) 0) ((coordinates.get index) 1)
    (WholeSides.start box (sides side)) (WholeSides.finish box (sides side))
  exact ⟨(congrArg PolynomialEdge.start edge).trans unit.1,
    (congrArg PolynomialEdge.stop edge).trans unit.2⟩

end SideEdges

section SideComparisons

variable {parameter : Rational} {rawEdges : Fin size → PolynomialEdge}
  (sources : ∀ index, Comparison (rawEdges index) parameter) (left right : Fin size → Point Rational)
  (bases inverses : DependentVector fun _ : Fin size => Matrix2.Invertible Rational)
  (inverseOriginal : ∀ index, inverses.get index = (bases.get index).inverse)
  (basisOriginal : ∀ index, (bases.get index).matrix =
    ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩)
  (matrices : DependentVector fun _ : Fin size => Matrix2 Rational)
  (matrixOriginal : ∀ index, matrices.get index = normalizationMatrix (sources index) (left index) (right index)
    (bases.get index) (inverses.get index) (inverseOriginal index))
  (coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2)
  (realized : ∀ index, Realization (matrices.get index) (left index) (right index) (coordinates.get index))
  (raw : ∀ index time, Path.value (rawEdges index) parameter time =
    (⟨(left index).x + time * ((right index).x - (left index).x),
      (left index).y + time * ((right index).y - (left index).y)⟩ : Pair Rational parameter))
  (unit : ∀ index, (sources index).interval.lower = 0 ∧ (sources index).interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (sides : Fin sideCount → Fin 4)
  (edges : DependentVector fun _ : Fin size => VectorData PolynomialEdge sideCount)
  (edgeOriginal : ∀ index side, (edges.get index) side =
    Grid.segment ((coordinates.get index) 0) ((coordinates.get index) 1)
      (WholeSides.start box (sides side)) (WholeSides.finish box (sides side)))

include edgeOriginal in
/-- The actual side restrictions derive proper source intervals without another geometric premise. -/
theorem normalization_side_proper (index : Fin size) (side : Fin sideCount) :
    ((edges.get index) side).start < ((edges.get index) side).stop := by
  have actual := edgeOriginal index side
  have unit := Grid.segment_unit ((coordinates.get index) 0) ((coordinates.get index) 1)
    (WholeSides.start box (sides side)) (WholeSides.finish box (sides side))
  have initial := (congrArg PolynomialEdge.start actual).trans unit.1
  have terminal := (congrArg PolynomialEdge.stop actual).trans unit.2
  rewrite [initial, terminal]
  decide

variable (saved : DependentVector fun index => Option
  (DependentVector fun side => Comparison ((edges.get index) side) parameter))

/-- Adopt complete exterior comparison banks and scan only genuinely missing whole sides.

The original source, its positive endpoint samples, retained basis/inverse,
normalization matrix and coordinate realization derive each missing side's
clearance through the existing constructor. No floor, winding or proposed
whole-side/period balance is accepted.
-/
def normalizationSideComparisons : DependentVector fun index =>
    DependentVector fun side => Comparison ((edges.get index) side) parameter :=
  retainNormalizations saved (fun _ original => original) (fun index => DependentVector.ofFn fun side =>
    compare_normalized_side (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
      (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
      (raw index) (unit index) box afterZero beforeOne (sides side) ((edges.get index) side)
      (edgeOriginal index side) (normalization_side_proper coordinates box sides edges edgeOriginal index side))

/-- The complete exterior comparison factory defers missing scans and returns supplied banks unchanged. -/
theorem normalizationSideComparisons_original :
    normalizationSideComparisons sources left right bases inverses inverseOriginal basisOriginal matrices
        matrixOriginal coordinates realized raw unit box afterZero beforeOne sides edges edgeOriginal saved =
        DependentVector.ofFn (fun index =>
      Option.elim (saved.get index) (fun _ : Unit => DependentVector.ofFn fun side =>
    compare_normalized_side (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
      (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
      (raw index) (unit index) box afterZero beforeOne (sides side) ((edges.get index) side)
      (edgeOriginal index side) (normalization_side_proper coordinates box sides edges edgeOriginal index side)) (fun
          original _ => original) ()) :=
  retainNormalizations_elim saved (fun _ original => original) (fun index => DependentVector.ofFn fun side =>
    compare_normalized_side (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
      (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
      (raw index) (unit index) box afterZero beforeOne (sides side) ((edges.get index) side)
      (edgeOriginal index side) (normalization_side_proper coordinates box sides edges edgeOriginal index side))

/-- Both exterior comparison branches retain their complete actual constructor operands. -/
theorem normalizationSideComparisons_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationSideComparisons sources left right bases inverses inverseOriginal basisOriginal matrices
          matrixOriginal coordinates realized raw unit box afterZero beforeOne sides edges edgeOriginal saved).get
          index = original) ∧
    (saved.get index = none → (normalizationSideComparisons sources left right bases inverses inverseOriginal
        basisOriginal matrices matrixOriginal coordinates realized raw unit box afterZero beforeOne sides edges
        edgeOriginal saved).get index =
      DependentVector.ofFn fun side =>
    compare_normalized_side (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
      (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
      (raw index) (unit index) box afterZero beforeOne (sides side) ((edges.get index) side)
      (edgeOriginal index side) (normalization_side_proper coordinates box sides edges edgeOriginal index side)) :=
  retainNormalizations_branches saved (fun _ original => original) (fun index => DependentVector.ofFn fun side =>
    compare_normalized_side (sources index) (left index) (right index)
      (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
      (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
      (raw index) (unit index) box afterZero beforeOne (sides side) ((edges.get index) side)
      (edgeOriginal index side) (normalization_side_proper coordinates box sides edges edgeOriginal index side)) index

/-- Every absent side-bank entry is exactly the original normalized-side scanner at its retained operands. -/
theorem normalizationSideComparisons_missing_get (index : Fin size) (absent : saved.get index = none)
    (side : Fin sideCount) :
    ((normalizationSideComparisons sources left right bases inverses inverseOriginal basisOriginal matrices
        matrixOriginal coordinates realized raw unit box afterZero beforeOne sides edges edgeOriginal saved).get
        index).get side =
      compare_normalized_side (sources index) (left index) (right index)
        (bases.get index) (inverses.get index) (inverseOriginal index) (basisOriginal index)
        (matrices.get index) (matrixOriginal index) (coordinates.get index) (realized index)
        (raw index) (unit index) box afterZero beforeOne (sides side) ((edges.get index) side)
        (edgeOriginal index side) (normalization_side_proper coordinates box sides edges edgeOriginal index side) :=
            by
  have bank := (normalizationSideComparisons_branches sources left right bases inverses inverseOriginal basisOriginal
      matrices matrixOriginal coordinates realized raw unit box afterZero beforeOne sides edges edgeOriginal saved
      index).2 absent
  exact (congrArg (fun original => original.get side) bank).trans (DependentVector.ofFn_get _ side)

end SideComparisons

end NormalizationExterior

end NormalizationFamilies

section NormalizationStrips

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (slotCount)
open Purelib.Topology.Surface.Triangulation.Quadrilateral (disk)

variable {size : Nat}

section Factors

variable {parameter : Rational} {edges : Fin size → PolynomialEdge}
  (sources : ∀ index, Comparison (edges index) parameter)
  (saved : DependentVector fun index => Option {factor : Rational //
    factor = (sources index).traversal.initial.length⁻¹})

/-- Retain actual inverse-initial-length factors and compute only absent scalar values once. -/
def normalizationStripFactors : DependentVector fun _ : Fin size => Rational :=
  retainNormalizations saved (fun _ original => original.val)
    (fun index => (sources index).traversal.initial.length⁻¹)

/-- The complete factor factory retains the supplied branch and defers every missing inverse. -/
theorem normalizationStripFactors_original : normalizationStripFactors sources saved =
    DependentVector.ofFn (fun index => Option.elim (saved.get index)
      (fun _ : Unit => (sources index).traversal.initial.length⁻¹) (fun original _ => original.val) ()) :=
  retainNormalizations_elim saved (fun _ original => original.val)
    (fun index => (sources index).traversal.initial.length⁻¹)

/-- Both factor branches retain their complete original scalar values. -/
theorem normalizationStripFactors_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationStripFactors sources saved).get index = original.val) ∧
    (saved.get index = none → (normalizationStripFactors sources saved).get index =
      (sources index).traversal.initial.length⁻¹) :=
  retainNormalizations_branches saved (fun _ original => original.val)
    (fun index => (sources index).traversal.initial.length⁻¹) index

/-- Every retained factor is the inverse of the SAME original initial sample length. -/
theorem normalizationStripFactors_values (index : Fin size) :
    (normalizationStripFactors sources saved).get index = (sources index).traversal.initial.length⁻¹ :=
  retainNormalizations_valid (fun index value => value = (sources index).traversal.initial.length⁻¹)
    saved (fun index => (sources index).traversal.initial.length⁻¹) (fun _ => rfl) index

/-- Original sample positivity derives strict positivity of each adopted normalization factor. -/
theorem normalizationStripFactors_positive (index : Fin size) :
    0 < (normalizationStripFactors sources saved).get index :=
  (Field.inv_pos_direct (sources index).traversal.initial.positive).trans_eq
    (normalizationStripFactors_values sources saved index).symm

end Factors

section Matrices

variable (factors : DependentVector fun _ : Fin size => Rational)
  (saved : DependentVector fun index => Option {matrix : Matrix2 Rational //
    matrix = Matrix2.scalarScale (factors.get index) Matrix2.identity})

/-- Retain scalar endpoint matrices and construct only missing matrices from cached factors. -/
def normalizationStripMatrices : DependentVector fun _ : Fin size => Matrix2 Rational :=
  retainNormalizations saved (fun _ original => original.val)
    (fun index => Matrix2.scalarScale (factors.get index) Matrix2.identity)

/-- The complete scalar-matrix factory defers missing arithmetic and retains the supplied matrix. -/
theorem normalizationStripMatrices_original : normalizationStripMatrices factors saved =
    DependentVector.ofFn (fun index => Option.elim (saved.get index)
      (fun _ : Unit => Matrix2.scalarScale (factors.get index) Matrix2.identity) (fun original _ => original.val) ())
          :=
  retainNormalizations_elim saved (fun _ original => original.val)
    (fun index => Matrix2.scalarScale (factors.get index) Matrix2.identity)

/-- Scalar-matrix branches preserve whole original matrix values. -/
theorem normalizationStripMatrices_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationStripMatrices factors saved).get index = original.val) ∧
    (saved.get index = none → (normalizationStripMatrices factors saved).get index =
      Matrix2.scalarScale (factors.get index) Matrix2.identity) :=
  retainNormalizations_branches saved (fun _ original => original.val)
    (fun index => Matrix2.scalarScale (factors.get index) Matrix2.identity) index

/-- Every selected scalar matrix keeps its exact original factor action. -/
theorem normalizationStripMatrices_values (index : Fin size) :
    (normalizationStripMatrices factors saved).get index = Matrix2.scalarScale (factors.get index) Matrix2.identity :=
  retainNormalizations_valid (fun index value => value = Matrix2.scalarScale (factors.get index) Matrix2.identity)
    saved (fun index => Matrix2.scalarScale (factors.get index) Matrix2.identity) (fun _ => rfl) index

end Matrices

/-- The same original two-ray basis excludes zero for its actual initial ray. -/
theorem normalization_left_nonzero (left right : Point Rational) (basis : Matrix2.Invertible Rational)
    (original : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩) : left ≠ ⟨0, 0⟩ := by
  intro zero
  apply normalization_independent left right basis original
  rewrite [zero]
  ring1

section Leaves

variable {parameter : Rational} {edges : Fin size → PolynomialEdge}
  (sources : ∀ index, Comparison (edges index) parameter)
  (left right : Fin size → Point Rational)
  (bases : DependentVector fun _ : Fin size => Matrix2.Invertible Rational)
  (basisOriginal : ∀ index, (bases.get index).matrix =
    ⟨(left index).x, (right index).x, (left index).y, (right index).y⟩)
  (factors : DependentVector fun _ : Fin size => Rational)
  (factorOriginal : ∀ index, factors.get index = (sources index).traversal.initial.length⁻¹)
  (matrices : DependentVector fun _ : Fin size => Matrix2 Rational)
  (matrixOriginal : ∀ index, matrices.get index = Matrix2.scalarScale (factors.get index) Matrix2.identity)
  (coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2)
  (coordinatesOriginal : ∀ index, coordinates.get index = coefficients (matrices.get index) (left index) (left index))
  (box : Box) (initial : box.xLower = 0) (terminal : box.xUpper ≤ 1)
  (saved : DependentVector fun index => Option (Strip.ScalePreparation box (factors.get index)
    (left index) (coordinates.get index)))

include factorOriginal in
/-- Supplied inverse-length provenance derives positivity from the original sample certificate. -/
theorem normalization_strip_factor_positive (index : Fin size) : 0 < factors.get index :=
  (Field.inv_pos_direct (sources index).traversal.initial.positive).trans_eq (factorOriginal index).symm

/-- Adopt the SAME complete scalar-strip leaves and construct only missing signed-coordinate leaves.

Positivity comes from original sample lengths, ray nonvanishing from the
original two-ray basis, and the full realization from the retained scalar
matrix/equal-ray coefficient equations. Existing prepare_scale derives its
signed pivot floor; no image-floor or desired turn is an input.
-/
def normalizationStrips : DependentVector fun index =>
    Strip.ScalePreparation box (factors.get index) (left index) (coordinates.get index) :=
  retainNormalizations saved (fun _ original => original) (fun index =>
    Strip.prepare_scale box (factors.get index) (normalization_strip_factor_positive sources factors factorOriginal
        index)
      (left index) (normalization_left_nonzero (left index) (right index) (bases.get index) (basisOriginal index))
      (coordinates.get index)
      (Strip.scale_realization (factors.get index) (left index) (matrices.get index) (matrixOriginal index)
        (coordinates.get index) (coordinatesOriginal index)) initial terminal)

/-- The complete strip-leaf factory preserves supplied caches and defers every missing leaf/scanner producer. -/
theorem normalizationStrips_original : normalizationStrips sources left right bases basisOriginal factors
    factorOriginal matrices matrixOriginal coordinates coordinatesOriginal box initial terminal saved =
    DependentVector.ofFn (fun index => Option.elim (saved.get index) (fun _ : Unit => Strip.prepare_scale box
        (factors.get index) (normalization_strip_factor_positive sources factors factorOriginal index)
      (left index) (normalization_left_nonzero (left index) (right index) (bases.get index) (basisOriginal index))
      (coordinates.get index)
      (Strip.scale_realization (factors.get index) (left index) (matrices.get index) (matrixOriginal index)
        (coordinates.get index) (coordinatesOriginal index)) initial terminal)
      (fun original _ => original) ()) :=
  retainNormalizations_elim saved (fun _ original => original) (fun index => Strip.prepare_scale box (factors.get
      index) (normalization_strip_factor_positive sources factors factorOriginal index)
      (left index) (normalization_left_nonzero (left index) (right index) (bases.get index) (basisOriginal index))
      (coordinates.get index)
      (Strip.scale_realization (factors.get index) (left index) (matrices.get index) (matrixOriginal index)
        (coordinates.get index) (coordinatesOriginal index)) initial terminal)

/-- Both strip branches return their complete original retained-or-missing LeafData value. -/
theorem normalizationStrips_branches (index : Fin size) :
    (∀ original, saved.get index = some original → (normalizationStrips sources left right bases basisOriginal
        factors factorOriginal matrices matrixOriginal coordinates coordinatesOriginal box initial terminal
        saved).get index = original) ∧
    (saved.get index = none → (normalizationStrips sources left right bases basisOriginal factors factorOriginal
        matrices matrixOriginal coordinates coordinatesOriginal box initial terminal saved).get index =
        Strip.prepare_scale box (factors.get index) (normalization_strip_factor_positive sources factors
        factorOriginal index)
      (left index) (normalization_left_nonzero (left index) (right index) (bases.get index) (basisOriginal index))
      (coordinates.get index)
      (Strip.scale_realization (factors.get index) (left index) (matrices.get index) (matrixOriginal index)
        (coordinates.get index) (coordinatesOriginal index)) initial terminal) :=
  retainNormalizations_branches saved (fun _ original => original) (fun index => Strip.prepare_scale box (factors.get
      index) (normalization_strip_factor_positive sources factors factorOriginal index)
      (left index) (normalization_left_nonzero (left index) (right index) (bases.get index) (basisOriginal index))
      (coordinates.get index)
      (Strip.scale_realization (factors.get index) (left index) (matrices.get index) (matrixOriginal index)
        (coordinates.get index) (coordinatesOriginal index)) initial terminal) index

/-- Every selected scalar-strip leaf retains its canonical vertices without replaying its producer. -/
theorem normalizationStrips_vertices (index : Fin size) :
    ((normalizationStrips sources left right bases basisOriginal factors factorOriginal matrices matrixOriginal
        coordinates coordinatesOriginal box initial terminal saved).get index).val.vertices = vertices box :=
  ((normalizationStrips sources left right bases basisOriginal factors factorOriginal matrices matrixOriginal
      coordinates coordinatesOriginal box initial terminal saved).get index).property

end Leaves

section ComparisonViews

variable {box : Box} {left : Fin size → Point Rational}
  {factors : Fin size → Rational}
  {coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2}
  (strips : DependentVector fun index => Strip.ScalePreparation box (factors index)
    (left index) (coordinates.get index))
  {parameter : Rational} (positive : 0 < parameter)
  (saved : DependentVector fun index => Option (Comparisons (strips.get index).val.originalPaths parameter))

/-- Retain target-parameter strip banks or materialize only absent coordinate-preserving views of the old scans. -/
def normalizationStripComparisons : DependentVector fun index =>
    Comparisons (strips.get index).val.originalPaths parameter :=
  retainNormalizations saved (fun _ original => original)
    (fun index => Comparisons.withParameter (strips.get index).val.originalComparisons positive)

/-- The complete strip-view factory preserves supplied banks and defers every absent parameter adopter. -/
theorem normalizationStripComparisons_original : normalizationStripComparisons strips positive saved =
    DependentVector.ofFn (fun index => Option.elim (saved.get index)
      (fun _ : Unit => Comparisons.withParameter (strips.get index).val.originalComparisons positive)
      (fun original _ => original) ()) :=
  retainNormalizations_elim saved (fun _ original => original)
    (fun index => Comparisons.withParameter (strips.get index).val.originalComparisons positive)

/-- Complete strip-bank branches retain their original comparison ownership and cached fields. -/
theorem normalizationStripComparisons_branches (index : Fin size) :
    (∀ original, saved.get index = some original →
      (normalizationStripComparisons strips positive saved).get index = original) ∧
    (saved.get index = none → (normalizationStripComparisons strips positive saved).get index =
      Comparisons.withParameter (strips.get index).val.originalComparisons positive) :=
  retainNormalizations_branches saved (fun _ original => original)
    (fun index => Comparisons.withParameter (strips.get index).val.originalComparisons positive) index

/-- Each missing target-parameter strip entry is the exact original retained-coordinate adopter. -/
theorem normalizationStripComparisons_missing_get (index : Fin size) (absent : saved.get index = none)
    (slot : Fin (slotCount disk)) :
    ((normalizationStripComparisons strips positive saved).get index).get slot =
      ((strips.get index).val.originalComparisons.get slot).withParameter positive := by
  have bank := (normalizationStripComparisons_branches strips positive saved index).2 absent
  exact (congrArg (fun original => original.get slot) bank).trans
    (Comparisons.withParameter_get (strips.get index).val.originalComparisons positive slot)

end ComparisonViews

end NormalizationStrips

end Corner

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
