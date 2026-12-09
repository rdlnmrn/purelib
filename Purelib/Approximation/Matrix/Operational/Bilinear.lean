module
import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Riemann.Periods.PeriodMatrix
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
open Purelib.Riemann.Periods
open Purelib.Riemann.Periods.PeriodMatrix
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

/-- Retain the exact adjugate numerator and its symmetry under the first period relation.

The relation is sandwiched by the adjugate and its transpose. The two
scaled-inverse identities reduce the result to cancellation of the apart
scalar, yielding operational symmetry for the retained numerator.
-/
def prepareNumeratorSymmetry {size : Nat}
    (a b : PeriodMatrix.NamedMatrix size) (inverse : PeriodMatrix.ScaledInverseCertificate a)
    (periodRelation : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul a (PeriodMatrix.transpose b))
      (PeriodMatrix.matrixMul b (PeriodMatrix.transpose a))) :
    (numerator : {value : PeriodMatrix.NamedMatrix size // value = PeriodMatrix.matrixMul inverse.adjugate b}) ×
      PeriodMatrix.MatrixEquivalent numerator.val (PeriodMatrix.transpose numerator.val) := by
  let c := inverse.adjugate
  let scalar := inverse.scalar
  let n := PeriodMatrix.matrixMul c b
  let aBt := PeriodMatrix.matrixMul a (PeriodMatrix.transpose b)
  let bAt := PeriodMatrix.matrixMul b (PeriodMatrix.transpose a)
  let cTranspose := PeriodMatrix.transpose c
  let leftSandwich := PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c aBt) cTranspose
  let rightSandwich := PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c bAt) cTranspose
  have cRefl : PeriodMatrix.MatrixEquivalent c c := MatrixEquivalent.refl c
  have cTransposeRefl : PeriodMatrix.MatrixEquivalent cTranspose cTranspose :=
    MatrixEquivalent.refl cTranspose
  have sandwichedRelation : PeriodMatrix.MatrixEquivalent leftSandwich rightSandwich := by
    have leftMultiply : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul c aBt) (PeriodMatrix.matrixMul c bAt) :=
      PeriodMatrix.matrixMul_respects c c aBt bAt cRefl (by
        simpa only [aBt, bAt] using periodRelation)
    exact PeriodMatrix.matrixMul_respects
      (PeriodMatrix.matrixMul c aBt) (PeriodMatrix.matrixMul c bAt)
      cTranspose cTranspose leftMultiply cTransposeRefl
  have caScaled : PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul c a)
      (PeriodMatrix.scaleIdentity scalar) := by
    intro row column
    simpa only [c, scalar] using inverse.left_identity row column
  have bTranspose_cTranspose : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul (PeriodMatrix.transpose b) cTranspose) (PeriodMatrix.transpose n) := by
    exact MatrixEquivalent.symm (by
      simpa only [cTranspose, n, c] using ScaledInverseCertificate.matrixMul_transpose c b)
  have leftReduction : PeriodMatrix.MatrixEquivalent leftSandwich
      (ScaledInverseCertificate.scalarMul scalar (PeriodMatrix.transpose n)) := by
    have exposeCA : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul c aBt)
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c a) (PeriodMatrix.transpose b)) :=
      MatrixEquivalent.symm (by
        simpa only [aBt] using ScaledInverseCertificate.matrixMul_assoc c a (PeriodMatrix.transpose b))
    have exposeCAInside : PeriodMatrix.MatrixEquivalent leftSandwich
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c a) (PeriodMatrix.transpose b))
          cTranspose) := by
      exact PeriodMatrix.matrixMul_respects
        (PeriodMatrix.matrixMul c aBt)
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c a) (PeriodMatrix.transpose b))
        cTranspose cTranspose exposeCA cTransposeRefl
    have associateRight : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c a) (PeriodMatrix.transpose b))
          cTranspose)
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c a)
          (PeriodMatrix.matrixMul (PeriodMatrix.transpose b) cTranspose)) :=
      ScaledInverseCertificate.matrixMul_assoc (PeriodMatrix.matrixMul c a) (PeriodMatrix.transpose b) cTranspose
    have replaceFactors : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul c a)
          (PeriodMatrix.matrixMul (PeriodMatrix.transpose b) cTranspose))
        (PeriodMatrix.matrixMul (PeriodMatrix.scaleIdentity scalar) (PeriodMatrix.transpose n)) :=
      PeriodMatrix.matrixMul_respects (PeriodMatrix.matrixMul c a) (PeriodMatrix.scaleIdentity scalar)
        (PeriodMatrix.matrixMul (PeriodMatrix.transpose b) cTranspose) (PeriodMatrix.transpose n)
        caScaled bTranspose_cTranspose
    exact MatrixEquivalent.trans exposeCAInside
      (MatrixEquivalent.trans associateRight
        (MatrixEquivalent.trans replaceFactors
          (ScaledInverseCertificate.scaleIdentity_mul scalar (PeriodMatrix.transpose n))))
  have aTranspose_cTranspose_scaled : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul (PeriodMatrix.transpose a) cTranspose) (PeriodMatrix.scaleIdentity scalar) := by
    have toTransposeCA : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul (PeriodMatrix.transpose a) cTranspose) (PeriodMatrix.transpose (PeriodMatrix.matrixMul c
          a)) :=
      MatrixEquivalent.symm (by
        simpa only [cTranspose] using ScaledInverseCertificate.matrixMul_transpose c a)
    exact MatrixEquivalent.trans toTransposeCA
      (MatrixEquivalent.trans (PeriodMatrix.transpose_respects caScaled)
        (ScaledInverseCertificate.transpose_scaleIdentity scalar))
  have rightReduction : PeriodMatrix.MatrixEquivalent rightSandwich
      (ScaledInverseCertificate.scalarMul scalar n) := by
    have exposeCB : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul c bAt)
        (PeriodMatrix.matrixMul n (PeriodMatrix.transpose a)) :=
      MatrixEquivalent.symm (by
        simpa only [bAt, n] using ScaledInverseCertificate.matrixMul_assoc c b (PeriodMatrix.transpose a))
    have exposeCBInside : PeriodMatrix.MatrixEquivalent rightSandwich
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul n (PeriodMatrix.transpose a)) cTranspose) := by
      exact PeriodMatrix.matrixMul_respects
        (PeriodMatrix.matrixMul c bAt) (PeriodMatrix.matrixMul n (PeriodMatrix.transpose a))
        cTranspose cTranspose exposeCB cTransposeRefl
    have associateRight : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul n (PeriodMatrix.transpose a)) cTranspose)
        (PeriodMatrix.matrixMul n (PeriodMatrix.matrixMul (PeriodMatrix.transpose a) cTranspose)) :=
      ScaledInverseCertificate.matrixMul_assoc n (PeriodMatrix.transpose a) cTranspose
    have replaceFactor : PeriodMatrix.MatrixEquivalent
        (PeriodMatrix.matrixMul n (PeriodMatrix.matrixMul (PeriodMatrix.transpose a) cTranspose))
        (PeriodMatrix.matrixMul n (PeriodMatrix.scaleIdentity scalar)) :=
      PeriodMatrix.matrixMul_respects n n
        (PeriodMatrix.matrixMul (PeriodMatrix.transpose a) cTranspose) (PeriodMatrix.scaleIdentity scalar)
        (MatrixEquivalent.refl n) aTranspose_cTranspose_scaled
    exact MatrixEquivalent.trans exposeCBInside
      (MatrixEquivalent.trans associateRight
        (MatrixEquivalent.trans replaceFactor
          (ScaledInverseCertificate.matrixMul_scaleIdentity n scalar)))
  have scaledSymmetry : PeriodMatrix.MatrixEquivalent
      (ScaledInverseCertificate.scalarMul scalar (PeriodMatrix.transpose n)) (ScaledInverseCertificate.scalarMul scalar
        n) :=
    MatrixEquivalent.trans (MatrixEquivalent.symm leftReduction)
      (MatrixEquivalent.trans sandwichedRelation rightReduction)
  refine ⟨⟨n, rfl⟩, ?_⟩
  intro row column
  have scaledEntry := scaledSymmetry row column
  rw [ScaledInverseCertificate.scalarMul_apply, ScaledInverseCertificate.scalarMul_apply, PeriodMatrix.transpose_apply]
    at scaledEntry
  apply NamedEquivalent.symm
  simpa only [n, c, PeriodMatrix.transpose_apply] using
    Cancellation.coherentMul_cancel_left
      scalar (n column row) (n row column) inverse.scalarApart scaledEntry

/-- The canonical adjugate transports the first period relation to numerator symmetry. -/
@[expose] def numeratorMatrix_symmetric_of_periodRelation {size : Nat}
    (a b : PeriodMatrix.NamedMatrix size) (inverse : PeriodMatrix.ScaledInverseCertificate a)
    (periodRelation : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul a (PeriodMatrix.transpose b))
      (PeriodMatrix.matrixMul b (PeriodMatrix.transpose a))) :
    PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul inverse.adjugate b)
      (PeriodMatrix.transpose (PeriodMatrix.matrixMul inverse.adjugate b)) :=
  let prepared := prepareNumeratorSymmetry a b inverse periodRelation
  prepared.1.property ▸ prepared.2

/-- Prepare the shared normalized matrix with operational symmetry from the first period relation.

The numerator preparation is retained with its original equality. Both
operational entry readings use that numerator and the one reciprocal
computed from the given fraction-free inverse.
-/
def prepareNormalizedSymmetry {size : Nat}
    (a b : PeriodMatrix.NamedMatrix size) (inverse : PeriodMatrix.ScaledInverseCertificate a)
    (periodRelation : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul a (PeriodMatrix.transpose b))
      (PeriodMatrix.matrixMul b (PeriodMatrix.transpose a))) :
    (normalized : {value : PeriodMatrix.NamedMatrix size // value = PeriodMatrix.normalize a b inverse}) ×
      PeriodMatrix.MatrixEquivalent normalized.val (PeriodMatrix.transpose normalized.val) := by
  let prepared := prepareNumeratorSymmetry a b inverse periodRelation
  let numerator := prepared.1.val
  let reciprocal := PeriodMatrix.inverseScalar inverse
  let fromNumerator (matrix : PeriodMatrix.NamedMatrix size) : PeriodMatrix.NamedMatrix size :=
    SquareMatrix.matrixOfFn fun row column =>
      CoherentNamed.mul (matrix row column) reciprocal
  let normalized := fromNumerator numerator
  have read : normalized = PeriodMatrix.normalize a b inverse :=
    congrArg fromNumerator prepared.1.property
  refine ⟨⟨normalized, read⟩, ?_⟩
  intro row column
  have entry := prepared.2 row column
  rw [PeriodMatrix.transpose_apply] at entry ⊢
  change PeriodMatrix.NamedEquivalent ((fromNumerator numerator) row column).name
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
    (a b : PeriodMatrix.NamedMatrix size) (inverse : PeriodMatrix.ScaledInverseCertificate a) :
    PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul a (PeriodMatrix.normalize a b inverse)) b := by
  let c := inverse.adjugate
  let scalar := inverse.scalar
  let reciprocal := PeriodMatrix.inverseScalar inverse
  let num := PeriodMatrix.matrixMul c b
  let omega := PeriodMatrix.normalize a b inverse
  have omega_eq_scalarMul : PeriodMatrix.MatrixEquivalent omega
      (ScaledInverseCertificate.scalarMul reciprocal num) := by
    intro row column
    rw [PeriodMatrix.normalize_apply, ScaledInverseCertificate.scalarMul_apply]
    exact coherentMul_comm (num row column) reciprocal
  have omega_eq_rightScale : PeriodMatrix.MatrixEquivalent omega
      (PeriodMatrix.matrixMul num (PeriodMatrix.scaleIdentity reciprocal)) :=
    MatrixEquivalent.trans omega_eq_scalarMul
      (MatrixEquivalent.symm (ScaledInverseCertificate.matrixMul_scaleIdentity num reciprocal))
  have step1 : PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul a omega)
      (PeriodMatrix.matrixMul a (PeriodMatrix.matrixMul num (PeriodMatrix.scaleIdentity reciprocal))) :=
    PeriodMatrix.matrixMul_respects a a omega _ (MatrixEquivalent.refl a) omega_eq_rightScale
  have step2 : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul a (PeriodMatrix.matrixMul num (PeriodMatrix.scaleIdentity reciprocal)))
      (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul a num) (PeriodMatrix.scaleIdentity reciprocal)) :=
    MatrixEquivalent.symm (ScaledInverseCertificate.matrixMul_assoc a num (PeriodMatrix.scaleIdentity reciprocal))
  have a_num : PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul a num)
      (ScaledInverseCertificate.scalarMul scalar b) := by
    have assoc : PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul a num)
        (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul a c) b) :=
      MatrixEquivalent.symm (ScaledInverseCertificate.matrixMul_assoc a c b)
    have rightId : PeriodMatrix.MatrixEquivalent (PeriodMatrix.matrixMul a c)
        (PeriodMatrix.scaleIdentity scalar) := fun row column => inverse.right_identity row column
    exact MatrixEquivalent.trans assoc
      (MatrixEquivalent.trans
        (PeriodMatrix.matrixMul_respects _ _ b b rightId (MatrixEquivalent.refl b))
        (ScaledInverseCertificate.scaleIdentity_mul scalar b))
  have step3 : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul (PeriodMatrix.matrixMul a num) (PeriodMatrix.scaleIdentity reciprocal))
      (PeriodMatrix.matrixMul (ScaledInverseCertificate.scalarMul scalar b)
        (PeriodMatrix.scaleIdentity reciprocal)) :=
    PeriodMatrix.matrixMul_respects _ _ _ _ a_num (MatrixEquivalent.refl _)
  have step4 : PeriodMatrix.MatrixEquivalent
      (PeriodMatrix.matrixMul (ScaledInverseCertificate.scalarMul scalar b)
        (PeriodMatrix.scaleIdentity reciprocal))
      (ScaledInverseCertificate.scalarMul reciprocal (ScaledInverseCertificate.scalarMul scalar b)) :=
    ScaledInverseCertificate.matrixMul_scaleIdentity (ScaledInverseCertificate.scalarMul scalar b) reciprocal
  have step5 : PeriodMatrix.MatrixEquivalent
      (ScaledInverseCertificate.scalarMul reciprocal (ScaledInverseCertificate.scalarMul scalar b)) b := by
    intro row column
    rw [ScaledInverseCertificate.scalarMul_apply, ScaledInverseCertificate.scalarMul_apply]
    have assoc : PeriodMatrix.NamedEquivalent
        (CoherentNamed.mul reciprocal (CoherentNamed.mul scalar (b row column))).name
        (CoherentNamed.mul (CoherentNamed.mul reciprocal scalar) (b row column)).name :=
      NamedEquivalent.symm (coherentMul_assoc reciprocal scalar (b row column))
    have cancel : PeriodMatrix.NamedEquivalent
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
