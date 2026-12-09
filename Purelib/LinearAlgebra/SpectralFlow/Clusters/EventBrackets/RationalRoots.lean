module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets
public import Purelib.Polynomial.Dense.Rational.RootCandidates.Separation
public import Purelib.Data.Rat.Geometric.Depth
import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution
import Purelib.Polynomial.Dense.Arithmetic

/-! A sufficient Sturm depth for separating rational singular parameters of a matrix piece. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.Polynomial.Dense.Rational.RootCandidates (separation separation_pos locate)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition (Subdivision)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution (build_leaf_width_lt_of_depth_le)

variable {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell)

/-- A depth computed from the determinant coefficients and the original interval width. -/
@[expose] def rationalSeparationDepth : Nat :=
  Geometric.Depth.geometricDepth cell.interval.width
    (separation (realEventPolynomial piece) / 2)

/-- Every sufficient depth gives exact rational root readback on each original closed leaf.
An identically singular piece instead certifies all rational parameters at once. -/
theorem rationalRoots_at_depth {depth : Nat} (later : rationalSeparationDepth piece cell ≤ depth) :
    match prepare piece cell depth with
    | .identicallySingular _ => ∀ x : Rational, scalarDeterminant n (piece.eval x) = 0
    | .subdivided _ tree _ _ _ =>
      ∀ leaf ∈ tree.leaves, ∀ x : Rational,
        (locate (realEventPolynomial piece) leaf.interval).point? = some x ↔
          leaf.interval.Contains x ∧ scalarDeterminant n (piece.eval x) = 0 := by
  cases prepare piece cell depth with
  | identicallySingular zero =>
    exact fun x => (realEventPolynomial_zero piece x).mp
      (Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_eq_zero_of_isZero zero x)
  | subdivided nz tree same _ _ =>
    intro leaf member x
    rw [same] at member
    have width := build_leaf_width_lt_of_depth_le _ _ nz cell (separation_pos _) later member
    exact ((locate _ leaf.interval).point?_eq_some_iff nz width x).trans
      (and_congr_right fun _ => realEventPolynomial_zero piece x)

/-- The values returned across all leaves are exactly the rational singular parameters in the original interval. -/
theorem rationalRoots_complete {depth : Nat} (later : rationalSeparationDepth piece cell ≤ depth) :
    match prepare piece cell depth with
    | .identicallySingular _ => ∀ x : Rational, scalarDeterminant n (piece.eval x) = 0
    | .subdivided _ tree _ _ _ => ∀ x : Rational,
      (∃ leaf ∈ tree.leaves, (locate (realEventPolynomial piece) leaf.interval).point? = some x) ↔
        cell.interval.Contains x ∧ scalarDeterminant n (piece.eval x) = 0 := by
  have read := rationalRoots_at_depth piece cell later
  generalize observed : prepare piece cell depth = result at read ⊢
  cases result with
  | identicallySingular _ => exact read
  | subdivided nz tree same _ _ =>
    subst tree
    intro x
    constructor
    · rintro ⟨leaf, member, found⟩
      obtain ⟨inside, singular⟩ := (read leaf member x).mp found
      have refines := Subdivision.build_leaf_refines _ _ nz depth cell member
      exact ⟨⟨refines.1.trans inside.1, inside.2.trans refines.2⟩, singular⟩
    · rintro ⟨inside, singular⟩
      obtain ⟨leaf, member, covers⟩ := Subdivision.build_leaves_cover
        (Purelib.Polynomial.Dense.Derivative.derivative (realEventPolynomial piece)) _ nz depth cell x inside
      exact ⟨leaf, member, (read leaf member x).mpr ⟨covers, singular⟩⟩

/-- At any sufficient depth, each actual closed leaf contains at most one rational singular parameter.
The nonzero event polynomial may have repeated roots. -/
theorem rationalRoots_separated (nonzero : (realEventPolynomial piece).isZero = false)
    {depth : Nat} (later : rationalSeparationDepth piece cell ≤ depth) :
    match prepare piece cell depth with
    | .identicallySingular _ => False
    | .subdivided _ tree _ _ _ =>
      ∀ leaf ∈ tree.leaves, ∀ x y : Rational,
        leaf.interval.lower ≤ x ∧ x ≤ leaf.interval.upper →
        leaf.interval.lower ≤ y ∧ y ≤ leaf.interval.upper →
        scalarDeterminant n (piece.eval x) = 0 → scalarDeterminant n (piece.eval y) = 0 → x = y := by
  have read := rationalRoots_at_depth piece cell later
  generalize observed : prepare piece cell depth = result at read ⊢
  cases result with
  | identicallySingular zero => exact Bool.noConfusion (zero.symm.trans nonzero)
  | subdivided _ tree _ _ _ =>
    intro leaf member x y insideX insideY hx hy
    exact Option.some.inj (((read leaf member x).mpr ⟨insideX, hx⟩).symm.trans
      ((read leaf member y).mpr ⟨insideY, hy⟩))

end Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets

end
