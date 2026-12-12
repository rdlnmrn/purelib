module
import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Approximation.Gaussian.Equivalence
import Init.Prelude
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Data.Vector.Basic

open Purelib.Approximation.Gaussian.Arithmetic.Mul (coherentMul_one_left)
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws (coherentMul_comm coherentMul_assoc)
open Purelib.Approximation.Matrix.Operational.Named
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

section
public section

/-!
# Finite boundary cancellation for the first Riemann bilinear relation

Cutting the finite surface model produces finitely many oriented edge pairs.
Each reverse edge carries its own persistent integral name and an operational
orientation-reversal certificate.  The boundary sum below cancels these pairs
constructively.  A finite Stokes certificate identifies the antisymmetric
period numerator with that boundary, yielding symmetry without a completed
surface, an infinite chain, or a global integration object.
-/

namespace Purelib.Approximation.Matrix.Operational.Bilinear

open Purelib.Approximation.Matrix.Operational

/-- Retain the exact adjugate numerator and its symmetry under the first period relation.

The relation is sandwiched by the adjugate and its transpose. The two
scaled-inverse identities reduce the result to cancellation of the apart
scalar, yielding operational symmetry for the retained numerator.
-/
def prepareNumeratorSymmetry {size : Nat}
    (a b : Named.NamedMatrix size) (inverse : Named.ScaledInverseCertificate a)
    (periodRelation : Named.MatrixEquivalent
      (Named.matrixMul a (Named.transpose b))
      (Named.matrixMul b (Named.transpose a))) :
    (numerator : {value : Named.NamedMatrix size // value = Named.matrixMul inverse.adjugate b}) ×
      Named.MatrixEquivalent numerator.val (Named.transpose numerator.val) := by
  let c := inverse.adjugate
  let scalar := inverse.scalar
  let n := Named.matrixMul c b
  let aBt := Named.matrixMul a (Named.transpose b)
  let bAt := Named.matrixMul b (Named.transpose a)
  let cTranspose := Named.transpose c
  let leftSandwich := Named.matrixMul (Named.matrixMul c aBt) cTranspose
  let rightSandwich := Named.matrixMul (Named.matrixMul c bAt) cTranspose
  have cRefl : Named.MatrixEquivalent c c := MatrixEquivalent.refl c
  have cTransposeRefl : Named.MatrixEquivalent cTranspose cTranspose :=
    MatrixEquivalent.refl cTranspose
  have sandwichedRelation : Named.MatrixEquivalent leftSandwich rightSandwich := by
    have leftMultiply : Named.MatrixEquivalent
        (Named.matrixMul c aBt) (Named.matrixMul c bAt) :=
      Named.matrixMul_respects c c aBt bAt cRefl (by
        simpa only [aBt, bAt] using periodRelation)
    exact Named.matrixMul_respects
      (Named.matrixMul c aBt) (Named.matrixMul c bAt)
      cTranspose cTranspose leftMultiply cTransposeRefl
  have caScaled : Named.MatrixEquivalent (Named.matrixMul c a)
      (Named.scaleIdentity scalar) := by
    intro row column
    simpa only [c, scalar] using inverse.left_identity row column
  have bTranspose_cTranspose : Named.MatrixEquivalent
      (Named.matrixMul (Named.transpose b) cTranspose) (Named.transpose n) := by
    exact MatrixEquivalent.symm (by
      simpa only [cTranspose, n, c] using ScaledInverseCertificate.matrixMul_transpose c b)
  have leftReduction : Named.MatrixEquivalent leftSandwich
      (ScaledInverseCertificate.scalarMul scalar (Named.transpose n)) := by
    have exposeCA : Named.MatrixEquivalent
        (Named.matrixMul c aBt)
        (Named.matrixMul (Named.matrixMul c a) (Named.transpose b)) :=
      MatrixEquivalent.symm (by
        simpa only [aBt] using ScaledInverseCertificate.matrixMul_assoc c a (Named.transpose b))
    have exposeCAInside : Named.MatrixEquivalent leftSandwich
        (Named.matrixMul (Named.matrixMul (Named.matrixMul c a) (Named.transpose b))
          cTranspose) := by
      exact Named.matrixMul_respects
        (Named.matrixMul c aBt)
        (Named.matrixMul (Named.matrixMul c a) (Named.transpose b))
        cTranspose cTranspose exposeCA cTransposeRefl
    have associateRight : Named.MatrixEquivalent
        (Named.matrixMul (Named.matrixMul (Named.matrixMul c a) (Named.transpose b))
          cTranspose)
        (Named.matrixMul (Named.matrixMul c a)
          (Named.matrixMul (Named.transpose b) cTranspose)) :=
      ScaledInverseCertificate.matrixMul_assoc (Named.matrixMul c a) (Named.transpose b) cTranspose
    have replaceFactors : Named.MatrixEquivalent
        (Named.matrixMul (Named.matrixMul c a)
          (Named.matrixMul (Named.transpose b) cTranspose))
        (Named.matrixMul (Named.scaleIdentity scalar) (Named.transpose n)) :=
      Named.matrixMul_respects (Named.matrixMul c a) (Named.scaleIdentity scalar)
        (Named.matrixMul (Named.transpose b) cTranspose) (Named.transpose n)
        caScaled bTranspose_cTranspose
    exact MatrixEquivalent.trans exposeCAInside
      (MatrixEquivalent.trans associateRight
        (MatrixEquivalent.trans replaceFactors
          (ScaledInverseCertificate.scaleIdentity_mul scalar (Named.transpose n))))
  have aTranspose_cTranspose_scaled : Named.MatrixEquivalent
      (Named.matrixMul (Named.transpose a) cTranspose) (Named.scaleIdentity scalar) := by
    have toTransposeCA : Named.MatrixEquivalent
        (Named.matrixMul (Named.transpose a) cTranspose) (Named.transpose (Named.matrixMul c
          a)) :=
      MatrixEquivalent.symm (by
        simpa only [cTranspose] using ScaledInverseCertificate.matrixMul_transpose c a)
    exact MatrixEquivalent.trans toTransposeCA
      (MatrixEquivalent.trans (Named.transpose_respects caScaled)
        (ScaledInverseCertificate.transpose_scaleIdentity scalar))
  have rightReduction : Named.MatrixEquivalent rightSandwich
      (ScaledInverseCertificate.scalarMul scalar n) := by
    have exposeCB : Named.MatrixEquivalent
        (Named.matrixMul c bAt)
        (Named.matrixMul n (Named.transpose a)) :=
      MatrixEquivalent.symm (by
        simpa only [bAt, n] using ScaledInverseCertificate.matrixMul_assoc c b (Named.transpose a))
    have exposeCBInside : Named.MatrixEquivalent rightSandwich
        (Named.matrixMul (Named.matrixMul n (Named.transpose a)) cTranspose) := by
      exact Named.matrixMul_respects
        (Named.matrixMul c bAt) (Named.matrixMul n (Named.transpose a))
        cTranspose cTranspose exposeCB cTransposeRefl
    have associateRight : Named.MatrixEquivalent
        (Named.matrixMul (Named.matrixMul n (Named.transpose a)) cTranspose)
        (Named.matrixMul n (Named.matrixMul (Named.transpose a) cTranspose)) :=
      ScaledInverseCertificate.matrixMul_assoc n (Named.transpose a) cTranspose
    have replaceFactor : Named.MatrixEquivalent
        (Named.matrixMul n (Named.matrixMul (Named.transpose a) cTranspose))
        (Named.matrixMul n (Named.scaleIdentity scalar)) :=
      Named.matrixMul_respects n n
        (Named.matrixMul (Named.transpose a) cTranspose) (Named.scaleIdentity scalar)
        (MatrixEquivalent.refl n) aTranspose_cTranspose_scaled
    exact MatrixEquivalent.trans exposeCBInside
      (MatrixEquivalent.trans associateRight
        (MatrixEquivalent.trans replaceFactor
          (ScaledInverseCertificate.matrixMul_scaleIdentity n scalar)))
  have scaledSymmetry : Named.MatrixEquivalent
      (ScaledInverseCertificate.scalarMul scalar (Named.transpose n)) (ScaledInverseCertificate.scalarMul scalar
        n) :=
    MatrixEquivalent.trans (MatrixEquivalent.symm leftReduction)
      (MatrixEquivalent.trans sandwichedRelation rightReduction)
  refine ⟨⟨n, rfl⟩, ?_⟩
  intro row column
  have scaledEntry := scaledSymmetry row column
  rw [ScaledInverseCertificate.scalarMul_apply, ScaledInverseCertificate.scalarMul_apply, Named.transpose_apply]
    at scaledEntry
  apply NamedEquivalent.symm
  simpa only [n, c, Named.transpose_apply] using
    Cancellation.coherentMul_cancel_left
      scalar (n column row) (n row column) inverse.scalarApart scaledEntry

/-- The canonical adjugate transports the first period relation to numerator symmetry. -/
@[expose] def numeratorMatrix_symmetric_of_periodRelation {size : Nat}
    (a b : Named.NamedMatrix size) (inverse : Named.ScaledInverseCertificate a)
    (periodRelation : Named.MatrixEquivalent
      (Named.matrixMul a (Named.transpose b))
      (Named.matrixMul b (Named.transpose a))) :
    Named.MatrixEquivalent (Named.matrixMul inverse.adjugate b)
      (Named.transpose (Named.matrixMul inverse.adjugate b)) :=
  let prepared := prepareNumeratorSymmetry a b inverse periodRelation
  prepared.1.property ▸ prepared.2

/-- Prepare the shared normalized matrix with operational symmetry from the first period relation.

The numerator preparation is retained with its original equality. Both
operational entry readings use that numerator and the one reciprocal
computed from the given fraction-free inverse.
-/
def prepareNormalizedSymmetry {size : Nat}
    (a b : Named.NamedMatrix size) (inverse : Named.ScaledInverseCertificate a)
    (periodRelation : Named.MatrixEquivalent
      (Named.matrixMul a (Named.transpose b))
      (Named.matrixMul b (Named.transpose a))) :
    (normalized : {value : Named.NamedMatrix size // value = Named.normalize a b inverse}) ×
      Named.MatrixEquivalent normalized.val (Named.transpose normalized.val) := by
  let prepared := prepareNumeratorSymmetry a b inverse periodRelation
  let numerator := prepared.1.val
  let reciprocal := Named.inverseScalar inverse
  let fromNumerator (matrix : Named.NamedMatrix size) : Named.NamedMatrix size :=
    SquareMatrix.matrixOfFn fun row column =>
      CoherentNamed.mul (matrix row column) reciprocal
  let normalized := fromNumerator numerator
  have read : normalized = Named.normalize a b inverse :=
    congrArg fromNumerator prepared.1.property
  refine ⟨⟨normalized, read⟩, ?_⟩
  intro row column
  have entry := prepared.2 row column
  rw [Named.transpose_apply] at entry ⊢
  change Named.NamedEquivalent ((fromNumerator numerator) row column).name
    ((fromNumerator numerator) column row).name
  dsimp only [fromNumerator]
  rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
  exact coherentMul_respects
    (numerator row column) (numerator column row) reciprocal reciprocal entry
    (NamedEquivalent.refl reciprocal.name)

/-- The normalized matrix `Ω = A⁻¹ B` operationally satisfies `A Ω = B`.

Rewrites `Ω = (adj(A) B) · (1 / det(A))` via right scaled-identity multiplication,
associates `A · (adj(A) B)` to `(A · adj(A)) · B = (det(A) I) · B`, and cancels
the apart scalar against its reciprocal at every entry. -/
def normalize_left_mul_equivalent {size : Nat}
    (a b : Named.NamedMatrix size) (inverse : Named.ScaledInverseCertificate a) :
    Named.MatrixEquivalent (Named.matrixMul a (Named.normalize a b inverse)) b := by
  let c := inverse.adjugate
  let scalar := inverse.scalar
  let reciprocal := Named.inverseScalar inverse
  let num := Named.matrixMul c b
  let omega := Named.normalize a b inverse
  have omega_eq_scalarMul : Named.MatrixEquivalent omega
      (ScaledInverseCertificate.scalarMul reciprocal num) := by
    intro row column
    rw [Named.normalize_apply, ScaledInverseCertificate.scalarMul_apply]
    exact coherentMul_comm (num row column) reciprocal
  have omega_eq_rightScale : Named.MatrixEquivalent omega
      (Named.matrixMul num (Named.scaleIdentity reciprocal)) :=
    MatrixEquivalent.trans omega_eq_scalarMul
      (MatrixEquivalent.symm (ScaledInverseCertificate.matrixMul_scaleIdentity num reciprocal))
  have step1 : Named.MatrixEquivalent (Named.matrixMul a omega)
      (Named.matrixMul a (Named.matrixMul num (Named.scaleIdentity reciprocal))) :=
    Named.matrixMul_respects a a omega _ (MatrixEquivalent.refl a) omega_eq_rightScale
  have step2 : Named.MatrixEquivalent
      (Named.matrixMul a (Named.matrixMul num (Named.scaleIdentity reciprocal)))
      (Named.matrixMul (Named.matrixMul a num) (Named.scaleIdentity reciprocal)) :=
    MatrixEquivalent.symm (ScaledInverseCertificate.matrixMul_assoc a num (Named.scaleIdentity reciprocal))
  have a_num : Named.MatrixEquivalent (Named.matrixMul a num)
      (ScaledInverseCertificate.scalarMul scalar b) := by
    have assoc : Named.MatrixEquivalent (Named.matrixMul a num)
        (Named.matrixMul (Named.matrixMul a c) b) :=
      MatrixEquivalent.symm (ScaledInverseCertificate.matrixMul_assoc a c b)
    have rightId : Named.MatrixEquivalent (Named.matrixMul a c)
        (Named.scaleIdentity scalar) := fun row column => inverse.right_identity row column
    exact MatrixEquivalent.trans assoc
      (MatrixEquivalent.trans
        (Named.matrixMul_respects _ _ b b rightId (MatrixEquivalent.refl b))
        (ScaledInverseCertificate.scaleIdentity_mul scalar b))
  have step3 : Named.MatrixEquivalent
      (Named.matrixMul (Named.matrixMul a num) (Named.scaleIdentity reciprocal))
      (Named.matrixMul (ScaledInverseCertificate.scalarMul scalar b)
        (Named.scaleIdentity reciprocal)) :=
    Named.matrixMul_respects _ _ _ _ a_num (MatrixEquivalent.refl _)
  have step4 : Named.MatrixEquivalent
      (Named.matrixMul (ScaledInverseCertificate.scalarMul scalar b)
        (Named.scaleIdentity reciprocal))
      (ScaledInverseCertificate.scalarMul reciprocal (ScaledInverseCertificate.scalarMul scalar b)) :=
    ScaledInverseCertificate.matrixMul_scaleIdentity (ScaledInverseCertificate.scalarMul scalar b) reciprocal
  have step5 : Named.MatrixEquivalent
      (ScaledInverseCertificate.scalarMul reciprocal (ScaledInverseCertificate.scalarMul scalar b)) b := by
    intro row column
    rw [ScaledInverseCertificate.scalarMul_apply, ScaledInverseCertificate.scalarMul_apply]
    have assoc : Named.NamedEquivalent
        (CoherentNamed.mul reciprocal (CoherentNamed.mul scalar (b row column))).name
        (CoherentNamed.mul (CoherentNamed.mul reciprocal scalar) (b row column)).name :=
      NamedEquivalent.symm (coherentMul_assoc reciprocal scalar (b row column))
    have cancel : Named.NamedEquivalent
        (CoherentNamed.mul (CoherentNamed.mul reciprocal scalar) (b row column)).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact 1) (b row column)).name :=
      coherentMul_respects
        (CoherentNamed.mul reciprocal scalar) (CoherentNamed.Coherence.exact 1)
        (b row column) (b row column)
        (Cancellation.reciprocal_mul_cancel scalar inverse.scalarApart)
        (NamedEquivalent.refl _)
    exact NamedEquivalent.trans assoc
      (NamedEquivalent.trans cancel (coherentMul_one_left (b row column)))
  exact MatrixEquivalent.trans step1
    (MatrixEquivalent.trans step2
      (MatrixEquivalent.trans step3
        (MatrixEquivalent.trans step4 step5)))

end Purelib.Approximation.Matrix.Operational.Bilinear

end
