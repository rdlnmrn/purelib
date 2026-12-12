module

public import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Topology.Polygon.Stokes
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Matrix
import Purelib.LinearAlgebra.Matrix.Multiplication

/-! # The first-bilinear residual of two named matrices -/

public section

namespace Purelib.Approximation.Matrix.Operational.Named.NamedMatrix

open Purelib.Algebra
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed (add neg)
open Purelib.LinearAlgebra.Matrix
open Purelib.Topology.Polygon

/-- The named first-bilinear residual `(A Bᵀ - B Aᵀ)ᵢⱼ` of the two original matrices. -/
@[expose] def pairingResidual {size : Nat} (aNames bNames : NamedMatrix size)
    (row column : Fin size) :
    CoherentNamed :=
  add
    (matrixMul aNames (transpose bNames) row column)
    (neg
      (matrixMul bNames (transpose aNames) row column))

/-- The equal-index geometric realization of the named first-bilinear residual.

Each finite sample uses one synchronized sample of every A and B entry.
The two products keep the original row, column and matrix order.
-/
@[expose] def synchronizedPairingResidual {size : Nat} (aNames bNames : NamedMatrix size)
    (row column : Fin size) :
    GeometricApproximation :=
  Geometric.GeometricApproximation.sub
    (ScaledInverseCertificate.geometricProductEntry
      (geometricMatrixOfNamed aNames)
      (ScaledInverseCertificate.geometricTranspose (geometricMatrixOfNamed bNames))
      row column)
    (ScaledInverseCertificate.geometricProductEntry
      (geometricMatrixOfNamed bNames)
      (ScaledInverseCertificate.geometricTranspose (geometricMatrixOfNamed aNames))
      row column)

/-- Each residual sample equals the finite symplectic pairing of the actual displayed matrices. -/
@[simp] theorem synchronizedPairingResidual_sample {size : Nat} (aNames bNames : NamedMatrix size)
    (row column : Fin size) (index : Nat) :
    (synchronizedPairingResidual aNames bNames row column).sample index =
      Stokes.symplecticPairing
        (sampledMatrix aNames index)
        (sampledMatrix bNames index) row column := by
  unfold synchronizedPairingResidual
  rw [Geometric.GeometricApproximation.sub_sample,
    ScaledInverseCertificate.geometricProductEntry_sample, ScaledInverseCertificate.geometricProductEntry_sample,
    Multiplication.mul_apply,
    Multiplication.mul_apply,
    Stokes.symplecticPairing,
    ← FiniteSum.Fin.sumFin_sub]
  apply FiniteSum.Fin.sumFin_congr
  intro cycle
  simp only [
    Matrix.sampleMatrix_apply,
    ScaledInverseCertificate.geometricTranspose_apply, geometricMatrixOfNamed_apply,
    Geometric.GeometricApproximation.ofNamed_sample,
    sampledMatrix_apply, -eq_self, -iff_self]
  rfl

/-- The stateful first-bilinear residual realizes the synchronized pairing stream.

The two original matrix products agree with their equal-index geometric
products. Operational negation and addition keep their signed difference.
-/
@[expose] def pairingResidual_equivalent_synchronized {size : Nat} (aNames bNames : NamedMatrix size)
    (row column : Fin size) :
    Gaussian.Equivalence.NamedEquivalent (pairingResidual aNames bNames row
      column).name
      (geometricNamed
        (synchronizedPairingResidual aNames bNames row column)).name := by
  let aSource := geometricMatrixOfNamed aNames
  let bSource := geometricMatrixOfNamed bNames
  let left := matrixMul aNames (transpose bNames) row column
  let right := matrixMul bNames (transpose aNames) row column
  let leftSource := ScaledInverseCertificate.geometricProductEntry aSource
    (ScaledInverseCertificate.geometricTranspose bSource) row column
  let rightSource := ScaledInverseCertificate.geometricProductEntry bSource
    (ScaledInverseCertificate.geometricTranspose aSource) row column
  have leftEquivalent : Gaussian.Equivalence.NamedEquivalent left.name
      (geometricNamed leftSource).name := by
    exact ScaledInverseCertificate.matrixMul_equivalent_geometricProduct
      aNames (transpose bNames)
      aSource (ScaledInverseCertificate.geometricTranspose bSource)
      (fun matrixRow matrixColumn => by
        simpa only [aSource, geometricMatrixOfNamed_apply] using
          ScaledInverseCertificate.named_equivalent_geometricOfNamed
            (aNames matrixRow matrixColumn))
      (fun matrixRow matrixColumn => by
        simpa only [transpose_apply, ScaledInverseCertificate.geometricTranspose_apply, bSource,
          geometricMatrixOfNamed_apply] using
          ScaledInverseCertificate.named_equivalent_geometricOfNamed
            (bNames matrixColumn matrixRow))
      row column
  have rightEquivalent : Gaussian.Equivalence.NamedEquivalent right.name
      (geometricNamed rightSource).name := by
    exact ScaledInverseCertificate.matrixMul_equivalent_geometricProduct
      bNames (transpose aNames)
      bSource (ScaledInverseCertificate.geometricTranspose aSource)
      (fun matrixRow matrixColumn => by
        simpa only [bSource, geometricMatrixOfNamed_apply] using
          ScaledInverseCertificate.named_equivalent_geometricOfNamed
            (bNames matrixRow matrixColumn))
      (fun matrixRow matrixColumn => by
        simpa only [transpose_apply, ScaledInverseCertificate.geometricTranspose_apply, aSource,
          geometricMatrixOfNamed_apply] using
          ScaledInverseCertificate.named_equivalent_geometricOfNamed
            (aNames matrixColumn matrixRow))
      row column
  have negativeEquivalent := Comparison.coherentNeg_equivalent_geometricNeg
    right rightSource rightEquivalent
  simpa only [pairingResidual,
    synchronizedPairingResidual,
    left, right, leftSource, rightSource, aSource, bSource,
    Geometric.GeometricApproximation.sub] using
    Comparison.coherentAdd_equivalent_geometricAdd
      left (neg right)
      leftSource
      (Geometric.GeometricApproximation.neg
        rightSource)
      leftEquivalent negativeEquivalent

end Purelib.Approximation.Matrix.Operational.Named.NamedMatrix
