module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets.RationalRoots
public import Purelib.Polynomial.Dense.Rational.RootCandidates.Ordered
import Purelib.Data.List.FilterMap

/-! Depth independence of the ordered rational singular parameters read from the actual Sturm leaves. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.Polynomial.Dense.Rational.RootCandidates
open Purelib.Data.List.FilterMap (mem_filterMap)

/-- Read, deduplicate and order the rational singular coordinates on the original leaves. -/
def rootCoordinates {n : Nat} {piece : RawPiece n} {cell : Interval.Proper.Cell} {d : Nat}
    (result : EventBrackets piece cell d) : Option (List Rational) :=
  match result with
  | .identicallySingular _ => none
  | .subdivided _ tree _ _ _ =>
    let search := locate (realEventPolynomial piece)
    some (orderedPoints (tree.leaves.filterMap fun leaf => (search leaf.interval).point?))

/-- Every sufficient depth returns the same coefficient-determined list, including original endpoints.
The identically singular case retains its separate outcome. -/
theorem rootCoordinates_eq {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell) {d : Nat}
    (later : rationalSeparationDepth piece cell ≤ d) :
    rootCoordinates (prepare piece cell d) =
      if (realEventPolynomial piece).isZero then none
      else some (ordered (realEventPolynomial piece) cell.interval) := by
  have covers := rationalRoots_complete piece cell later
  generalize h : prepare piece cell d = result at covers ⊢
  cases result with
  | identicallySingular zero => rw [zero]; rfl
  | subdivided nz tree _ _ _ =>
    rw [nz]
    apply congrArg some
    apply eq_of_ordered_mem (orderedPoints_pairwise _) (ordered_pairwise _ _)
    intro x
    exact (mem_orderedPoints _ _).trans (mem_filterMap.trans ((covers x).trans
      ((and_congr_right fun _ => (realEventPolynomial_zero piece x).symm).trans (mem_ordered nz _ x).symm)))

end Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets

end
