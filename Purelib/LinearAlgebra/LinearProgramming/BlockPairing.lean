module

public import Purelib.LinearAlgebra.LinearProgramming.StandardForm

/-! Splitting rational pairings into their original consecutive coordinate blocks. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n : Nat}

/-- Pair an explicitly concatenated cost with the two blocks of an arbitrary vector. -/
theorem dot_blocks_left (a : Fin n → Rational) (b : Fin m → Rational) (x : Fin (n + m) → Rational) :
    dot (Data.Fin.addCases a b) x =
      dot a (fun j => x (Fin.castAdd m j)) + dot b (fun i => x (Fin.natAdd n i)) := by
  unfold dot
  rw [sumFin_split (left := n) (right := m)]
  exact congrArg₂ (· + ·)
    (sumFin_congr fun j => congrArg (fun t => t * x (Fin.castAdd m j)) (Data.Fin.addCases_left a b j))
    (sumFin_congr fun i => congrArg (fun t => t * x (Fin.natAdd n i)) (Data.Fin.addCases_right a b i))

/-- Pair an arbitrary row with two consecutive coordinate blocks. -/
theorem dot_blocks_right (x : Fin (n + m) → Rational) (a : Fin n → Rational) (b : Fin m → Rational) :
    dot x (Data.Fin.addCases a b) =
      dot (fun j => x (Fin.castAdd m j)) a + dot (fun i => x (Fin.natAdd n i)) b :=
  (dot_comm _ _).trans ((dot_blocks_left a b x).trans (congrArg₂ (· + ·) (dot_comm _ _) (dot_comm _ _)))

end Purelib.LinearAlgebra.LinearProgramming
