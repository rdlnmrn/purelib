module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
import Purelib.LinearAlgebra.Matrix.Pivot
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact joins between original polynomial matrix pieces. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

set_option genInjectivity false in
/-- The result of checking the parameter and evaluated matrix at an original join. -/
inductive JoinCheck {n : Nat} (left right : RawPiece n) where
  /-- The two displayed mesh coordinates differ. -/
  | boundsMismatch (failure : left.stop ≠ right.start)
  /-- The original evaluations differ at the retained coordinate. -/
  | entryMismatch (row column : Fin n)
      (failure : left.eval left.stop row column ≠ right.eval right.start row column)
  /-- Both the mesh coordinate and every original matrix entry agree. -/
  | valid (bounds : left.stop = right.start)
      (entries : ∀ row column, left.eval left.stop row column = right.eval right.start row column)

constructive_injectivity JoinCheck

/-- Check an actual join, retaining a failing coordinate or all matrix-entry equalities. -/
@[expose] def checkJoin {n : Nat} (left right : RawPiece n) : JoinCheck left right := by
  if bounds : left.stop = right.start then
    let mismatch := fun row column : Fin n =>
      if left.eval left.stop row column = right.eval right.start row column then (0 : Nat) else 1
    match Pivot.scan mismatch with
    | .found row column nonzero =>
      apply JoinCheck.entryMismatch row column
      intro equal
      apply nonzero
      exact ite_eq_left equal
    | .zero allZero =>
      apply JoinCheck.valid bounds
      intro row column
      by_cases equal : left.eval left.stop row column = right.eval right.start row column
      · exact equal
      · have impossible := allZero row column
        change (if left.eval left.stop row column = right.eval right.start row column then
          (0 : Nat) else 1) = 0 at impossible
        rw [ite_eq_right equal] at impossible
        exact Nat.noConfusion impossible
  else
    exact .boundsMismatch bounds

/-- Entrywise join agreement identifies the two original structural matrices. -/
theorem join_matrix_eq {n : Nat} {left right : RawPiece n}
    (entries : ∀ row column, left.eval left.stop row column = right.eval right.start row column) :
    left.eval left.stop = right.eval right.start :=
  Matrix.matrix_ext entries

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
