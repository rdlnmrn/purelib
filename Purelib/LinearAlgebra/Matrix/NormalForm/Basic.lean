module

public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Rectangular
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained rectangular normal forms

Both coordinate changes retain their original square inverse certificates at
scalar one. The cached reduced rectangle is their actual product with the
original matrix, with an initial identity block and zero remaining entries.
-/

@[expose] public section

namespace Purelib.LinearAlgebra.Matrix

open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Inverse.Scaled.Basic

variable {K : Type*} [CommRing K] {rows columns : Nat}

set_option genInjectivity false in
/-- Dimension bounds, unit-scalar inverse identities and diagonal-block reduction laws for a normal form. -/
structure NormalFormLaws (matrix : Rectangular K rows columns) (rank : Nat)
    (source : SquareMatrix K columns) (sourceInverse : ScaledInverse source)
    (target : SquareMatrix K rows) (targetInverse : ScaledInverse target)
    (reduced : Rectangular K rows columns) : Prop where
  /-- The identity block fits the original target coordinates. -/
  rank_le_rows : rank ≤ rows
  /-- The identity block fits the original source coordinates. -/
  rank_le_columns : rank ≤ columns
  /-- The retained source inverse is an actual inverse at scalar one. -/
  source_scalar : sourceInverse.scalar = 1
  /-- The retained target inverse is an actual inverse at scalar one. -/
  target_scalar : targetInverse.scalar = 1
  /-- The cached reduction is the actual product of the original retained data. -/
  reduced_eq : reduced = Rectangular.mul (Rectangular.mul target matrix) source
  /-- The cached entries are precisely the bounded initial identity block. -/
  reduced_apply : ∀ row column, reduced row column =
    if row.val = column.val ∧ row.val < rank then 1 else 0

set_option genInjectivity false in
/-- An original rectangle with certified invertible coordinates and a diagonal reduction.

The initial identity block is bounded by both original dimensions. Its size
records this specific coordinate reduction over the coefficient ring; no field
or intrinsic rank classification is assumed. Both inverse records refer to the
same retained coordinate matrices, and the reduced rectangle is cached once.
-/
structure NormalForm (matrix : Rectangular K rows columns) where
  /-- The size of the initial identity block of the retained reduction. -/
  rank : Nat
  /-- The retained change from reduced to original source coordinates. -/
  source : SquareMatrix K columns
  /-- Both inverse identities for the same retained source change. -/
  sourceInverse : ScaledInverse source
  /-- The retained change from original to reduced target coordinates. -/
  target : SquareMatrix K rows
  /-- Both inverse identities for the same retained target change. -/
  targetInverse : ScaledInverse target
  /-- The original rectangle after both retained coordinate changes. -/
  reduced : Rectangular K rows columns
  /-- Dimension bounds, unit-scalar inverse identities and diagonal-block reduction laws. -/
  laws : NormalFormLaws matrix rank source sourceInverse target targetInverse reduced

constructive_injectivity NormalForm

namespace NormalForm

/-- The identity block fits the original target coordinates. -/
theorem rank_le_rows {matrix : Rectangular K rows columns} (normal : NormalForm matrix) :
    normal.rank ≤ rows :=
  normal.laws.rank_le_rows

/-- The identity block fits the original source coordinates. -/
theorem rank_le_columns {matrix : Rectangular K rows columns} (normal : NormalForm matrix) :
    normal.rank ≤ columns :=
  normal.laws.rank_le_columns

/-- The retained source inverse is an actual inverse at scalar one. -/
theorem source_scalar {matrix : Rectangular K rows columns} (normal : NormalForm matrix) :
    normal.sourceInverse.scalar = 1 :=
  normal.laws.source_scalar

/-- The retained target inverse is an actual inverse at scalar one. -/
theorem target_scalar {matrix : Rectangular K rows columns} (normal : NormalForm matrix) :
    normal.targetInverse.scalar = 1 :=
  normal.laws.target_scalar

/-- The cached reduction is the actual product of the original retained data. -/
theorem reduced_eq {matrix : Rectangular K rows columns} (normal : NormalForm matrix) :
    normal.reduced = Rectangular.mul (Rectangular.mul normal.target matrix) normal.source :=
  normal.laws.reduced_eq

/-- The cached entries are precisely the bounded initial identity block. -/
theorem reduced_apply {matrix : Rectangular K rows columns} (normal : NormalForm matrix) :
    ∀ row column, normal.reduced row column =
      if row.val = column.val ∧ row.val < normal.rank then 1 else 0 :=
  normal.laws.reduced_apply

end NormalForm

end Purelib.LinearAlgebra.Matrix

end
