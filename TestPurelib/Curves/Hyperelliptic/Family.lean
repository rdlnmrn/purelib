module

import Purelib.Curves.Hyperelliptic.Conventions
import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.Family.Regular
public import Purelib.Curves.Legendre.Paths.Polygonal
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment.Clearance
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.LinearAlgebra.Matrix.Integral.Two
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Bivariate.Resultant
import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Topology.Knot.Braid.Word.Basic

/-! # Regressions for Stage 0 family/convention owners and Stage 1 polygonal Legendre paths -/

namespace TestPurelib.Curves.Hyperelliptic.Family

open Purelib.Curves.Hyperelliptic.Conventions
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.Preparation
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Paths
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Rational.Affine
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrix_ext)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Integral
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Topology.Knot.Braid

/-- The Legendre bivariate specialization matches `Legendre.Paths.polynomial` at a sample parameter. -/
example :
    let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
      (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
    (legendreRegularFamily.fibre ⟨1 / 4, 2⟩ inside).val.polynomial =
      Paths.polynomial ⟨1 / 4, 2⟩ :=
  (legendreRegularFamily.fibre _ _).property.trans
    ((congrArg (atInner ⟨1 / 4, 2⟩) legendreRegularFamily_coefficients).trans
      (legendreBivariate_atInner _))

/-- Both Legendre nodal families certify order two, vanishing smoothing derivative, and winding two. -/
example :
    (legendreNodalFamily 0).node.power.order = 2 ∧
    (legendreNodalFamily 1).node.power.order = 2 ∧
    (legendreNodalFamily 0).smoothingWinding = 2 ∧
    (legendreNodalFamily 1).smoothingWinding = 2 :=
  ⟨(legendreNodalFamily 0).node.order_eq, (legendreNodalFamily 1).node.order_eq,
    (legendreNodalFamily 0).smoothingWinding_eq, (legendreNodalFamily 1).smoothingWinding_eq⟩

/-- Derived bilinear-evaluation transpose law on a concrete genus-one matrix, cycle, and period vector. -/
example :
    let m := Two.matrix₂ 1 (-2) 0 1
    let c := vectorOfFn (fun i : Fin 2 => if i = 0 then (3 : Int) else 5)
    let p := vectorOfFn (fun i : Fin 2 => if i = 0 then (⟨2, 1⟩ : Canonical) else ⟨-1, 4⟩)
    evaluate (cycleAction m c) p =
      evaluate c (periodAction (Transpose.transpose m) p) :=
  evaluate_cycleAction_eq_transpose _ _ _

/-- A diagonal Legendre polygon with real-projection ties at `re = 0` and `re = 1`. -/
@[expose] public def tieVertices : Fin 4 → Canonical
  | ⟨0, _⟩ => ⟨0, 2⟩
  | ⟨1, _⟩ => ⟨1, 2⟩
  | ⟨2, _⟩ => ⟨2, -1⟩
  | ⟨3, _⟩ => ⟨0, 2⟩

/-- Avoidance of `0` along every edge of `tieVertices`. -/
private theorem tieVertices_avoidsZero (idx : Fin 3) :
    Segment.Avoids (tieVertices idx.castSucc) (tieVertices idx.succ) 0 := by
  match idx with
  | ⟨0, _⟩ =>
    change Segment.Avoids ⟨0, 2⟩ ⟨1, 2⟩ 0
    exact Segment.Avoids.ofLinear 0 1 (by decide +kernel) (by decide +kernel)
  | ⟨1, _⟩ =>
    change Segment.Avoids ⟨1, 2⟩ ⟨2, -1⟩ 0
    exact Segment.Avoids.ofLinear 3 1 (by decide +kernel) (by decide +kernel)
  | ⟨2, _⟩ =>
    change Segment.Avoids ⟨2, -1⟩ ⟨0, 2⟩ 0
    exact Segment.Avoids.ofLinear 3 2 (by decide +kernel) (by decide +kernel)

/-- Avoidance of `1` along every edge of `tieVertices`. -/
private theorem tieVertices_avoidsOne (idx : Fin 3) :
    Segment.Avoids (tieVertices idx.castSucc) (tieVertices idx.succ) 1 := by
  match idx with
  | ⟨0, _⟩ =>
    change Segment.Avoids ⟨0, 2⟩ ⟨1, 2⟩ 1
    exact Segment.Avoids.ofLinear 0 1 (by decide +kernel) (by decide +kernel)
  | ⟨1, _⟩ =>
    change Segment.Avoids ⟨1, 2⟩ ⟨2, -1⟩ 1
    exact Segment.Avoids.ofLinear 3 1 (by decide +kernel) (by decide +kernel)
  | ⟨2, _⟩ =>
    change Segment.Avoids ⟨2, -1⟩ ⟨0, 2⟩ 1
    exact Segment.Avoids.ofLinear 3 2 (by decide +kernel) (by decide +kernel)

/-- Prepared diagonal Legendre polygon avoiding `0` and `1` (shared across Stage-1/Stage-3 regressions). -/
public def tiePrepared : Polygonal.Prepared 3 tieVertices :=
  Polygonal.prepare 3 tieVertices tieVertices_avoidsZero tieVertices_avoidsOne
    (by decide +kernel) (by decide +kernel)

/-- Checked polygonal preparation succeeds on the diagonal projection-tie loop and bounds word length. -/
example :
    ∃ prepared : Polygonal.Prepared 3 tieVertices,
      Polygonal.checkPrepare 3 tieVertices = .inl prepared ∧ prepared.word.length ≤ 6 := by
  rcases Polygonal.checkPrepare_succeeds 3 tieVertices tieVertices_avoidsZero tieVertices_avoidsOne
      (by decide +kernel) (by decide +kernel) with ⟨prepared, eq⟩
  exact ⟨prepared, eq, prepared.word_length_le⟩

/-- A singular Legendre leg passing through `0` is rejected with an exact collision witness. -/
private def singularVertices : Fin 2 → Canonical
  | ⟨0, _⟩ => ⟨-1, 0⟩
  | ⟨1, _⟩ => ⟨1 / 2, 0⟩

/-- Checked polygonal preparation rejects the singular leg without overclaiming. -/
example :
    (Polygonal.checkPrepare 1 singularVertices).isRight = true :=
  Polygonal.checkPrepare_rejects_of_hit 1 singularVertices 0 (2 / 3)
    (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

/-- Reversing and concatenating a prepared polygonal Legendre path invert and append its braid word. -/
example :
    tiePrepared.reverse.word = Word.inverse tiePrepared.word ∧
    (tiePrepared.append tiePrepared rfl).word = tiePrepared.word ++ tiePrepared.word :=
  ⟨tiePrepared.word_reverse, tiePrepared.word_append tiePrepared rfl⟩

/-- Even-degree (`2g + 2 = 4`, genus 1) regular family bivariate `x^4 - t` (shared across regressions). -/
@[expose] public def evenDegFourBivariate : GaussianBivariate :=
  ⟨[⟨[1]⟩, 0, 0, 0, ⟨[-1, 0]⟩]⟩

/-- Certified even-degree (`2g + 2 = 4`, genus 1) regular family `y^2 = x^4 - t` at `t = 1/2`. -/
@[expose] public def evenDegFourFamily : RegularHyperellipticFamily where
  genus := 1
  coefficients := evenDegFourBivariate
  degreeShape := Or.inr (by decide +kernel)
  region := fun t => t = ⟨1 / 2, 0⟩
  leading_nonzero := by
    intro t ht
    rw [ht]
    decide +kernel
  resultant_nonzero := by
    intro t ht
    rw [ht, Resultant.derivativeResultant_eq]
    have outer_eq : Derivative.outer evenDegFourBivariate =
        ⟨[DensePolynomial.scale (4 : Canonical) ⟨[1]⟩, 0, 0, 0]⟩ := by
      cases h : Derivative.outer evenDegFourBivariate with
      | mk cs =>
        congr 1
        have h' : (Derivative.outer evenDegFourBivariate).coeffs = cs := by rw [h]
        rw [← h', evenDegFourBivariate,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_singleton]
        rfl
    change (Resultant.resultant evenDegFourBivariate
      (Derivative.outer evenDegFourBivariate) 4 3).eval ⟨1 / 2, 0⟩ ≠ 0
    rw [outer_eq, Resultant.eval_resultant]
    let invMat : Purelib.LinearAlgebra.Matrix Canonical (4 + 3) :=
      matrixOfFn fun row col =>
        if row.val = 0 ∧ col.val = 3 then ⟨-1 / 2, 0⟩
        else if 1 ≤ row.val ∧ row.val ≤ 3 ∧ col.val = row.val + 3 then ⟨-1 / 2, 0⟩
        else if 1 ≤ row.val ∧ row.val ≤ 3 ∧ col.val + 1 = row.val then (-1 : Canonical)
        else if 4 ≤ row.val ∧ col.val + 4 = row.val then (4 : Canonical)
        else 0
    let scaledInv : ScaledInverse (matrixOfFn fun row column =>
        (Resultant.sylvester evenDegFourBivariate
          ⟨[DensePolynomial.scale (4 : Canonical) ⟨[1]⟩, 0, 0, 0]⟩ 4 3 row column).eval ⟨1 / 2, 0⟩) :=
      { scalar := ⟨-2, 0⟩
        inverse := invMat
        left_identity := by
          apply matrix_ext; intro r c; revert r c; decide +kernel
        right_identity := by
          apply matrix_ext; intro r c; revert r c; decide +kernel }
    exact scalarDeterminant_ne_zero_of_scaledInverse scaledInv (by decide +kernel)

/-- Stage 1 general path preparation produces an empty braid word on a stationary regular fibre. -/
example :
    let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
      (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
    let degGeTwo : 2 ≤ legendreRegularFamily.degree :=
      Nat.le_of_succ_le (legendreRegularFamily.degree_ge_two_of_genus_pos
        (legendreRegularFamily_genus.symm ▸ (by decide +kernel : 0 < 1)))
    (preparePath legendreRegularFamily degGeTwo (.nil ⟨1 / 4, 2⟩ inside)).words?.isSome = true := by
  dsimp only
  rw [PreparedPath.words?_stationary]
  rfl

end TestPurelib.Curves.Hyperelliptic.Family
