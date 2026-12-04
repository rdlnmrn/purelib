module

public import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
public import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
public import Purelib.LinearAlgebra.Vector.Unit

/-! Nonzero kernel vectors of wide finite rectangles. -/

public section

namespace Purelib.LinearAlgebra.Matrix.NormalForm

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Data.Vector.Split
open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Vector.Unit (unitVector unitVector_apply)

section Ring

variable {K : Type*} [CommRing K] {rows columns : Nat}
variable {matrix : Rectangular K rows columns} (normal : NormalForm matrix)

/-- The retained free-coordinate reading sends the original zero vector to zero. -/
theorem kernelCoordinates_zero :
    normal.kernelCoordinates (vectorOfFn fun _ => 0) = vectorOfFn (fun _ => 0) := by
  unfold kernelCoordinates sourceCoordinates
  rw [Rectangular.apply_zero]
  apply vector_ext
  intro index
  rw [drop_apply, vectorOfFn_apply, vectorOfFn_apply]

/-- The first free coordinate of a retained normal form of a wide rectangle. -/
@[expose] def wideFreeIndex (wide : rows < columns) : Fin (columns - normal.rank) :=
  ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt normal.rank_le_rows wide)⟩

/-- Construct a kernel vector from the first free coordinate of this original normal form. -/
@[expose] def wideKernel (wide : rows < columns) : Vec K columns :=
  normal.kernelVector (unitVector (normal.wideFreeIndex wide))

/-- The constructed vector lies in the original rectangular kernel. -/
theorem matrix_wideKernel (wide : rows < columns) :
    Rectangular.apply matrix (normal.wideKernel wide) = vectorOfFn (fun _ => 0) :=
  normal.matrix_kernelVector _

/-- When zero and one differ, the constructed wide-kernel vector is nonzero. -/
theorem wideKernel_ne_zero (wide : rows < columns) (oneNonzero : (1 : K) ≠ 0) :
    normal.wideKernel wide ≠ vectorOfFn (fun _ => 0) := by
  intro vanishes
  have reading := normal.kernelCoordinates_kernelVector (unitVector (K := K) (normal.wideFreeIndex wide))
  change normal.kernelCoordinates (normal.wideKernel wide) = _ at reading
  rw [vanishes, normal.kernelCoordinates_zero] at reading
  have coordinate := congrArg (fun values : Vec K (columns - normal.rank) =>
    values (normal.wideFreeIndex wide)) reading
  rw [vectorOfFn_apply, unitVector_apply, ite_eq_left rfl] at coordinate
  exact oneNonzero coordinate.symm

/-- An injective action of a retained normal form cannot have more columns than rows. -/
theorem columns_le_rows_of_injective
    (normal : NormalForm matrix)
    (oneNonzero : (1 : K) ≠ 0)
    (injective : ∀ first second, Rectangular.apply matrix first = Rectangular.apply matrix second →
      first = second) : columns ≤ rows := by
  by_cases bounded : columns ≤ rows
  · exact bounded
  · have wide : rows < columns := Nat.lt_of_not_ge bounded
    exfalso
    apply normal.wideKernel_ne_zero wide oneNonzero
    apply injective
    rw [normal.matrix_wideKernel, Rectangular.apply_zero]

end Ring

section Field

variable {K : Type*} [ExplicitField K] [DecidableEq K] {rows columns : Nat}

/-- Compute a nonzero-kernel candidate for an actual wide rectangle using its own normal form. -/
@[expose] def computeWideKernel (matrix : Rectangular K rows columns) (wide : rows < columns) : Vec K columns :=
  (compute matrix).wideKernel wide

/-- The computed candidate is in the kernel of the same original rectangle. -/
theorem matrix_computeWideKernel (matrix : Rectangular K rows columns) (wide : rows < columns) :
    Rectangular.apply matrix (computeWideKernel matrix wide) = vectorOfFn (fun _ => 0) :=
  (compute matrix).matrix_wideKernel wide

/-- The computed candidate is nonzero when the displayed coefficient unit is nonzero. -/
theorem computeWideKernel_ne_zero (matrix : Rectangular K rows columns) (wide : rows < columns)
    (oneNonzero : (1 : K) ≠ 0) : computeWideKernel matrix wide ≠ vectorOfFn (fun _ => 0) :=
  (compute matrix).wideKernel_ne_zero wide oneNonzero

end Field

end Purelib.LinearAlgebra.Matrix.NormalForm
