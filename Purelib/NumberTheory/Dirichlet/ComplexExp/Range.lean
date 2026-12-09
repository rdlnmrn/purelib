module

public import Purelib.NumberTheory.Dirichlet.ComplexExp.Series
public import Purelib.Calculus.Analytic.ComplexVal.Channel
public import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.NumberTheory.Dirichlet.ComplexExp.Horner
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Approximation.Gaussian.Name.Arithmetic.Power.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Data.Gaussian.Dyadic

/-! Dyadic range restoration for the Dirichlet exponential on Gaussian rationals. -/

public section
namespace Purelib.NumberTheory.Dirichlet

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Name.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian

/-- Reconstruct a sharp exponential along a finite chain of analytic doublings using actual CCL squarings. -/
private def restore (argument : Nat → ComplexVal)
    (double : ∀ b, Eqv (argument b) (add (argument (b + 1)) (argument (b + 1))))
    (source : CoherentNamed) (n base : Nat)
    (localEq : Equivalence.NamedEquivalent (seriesExp (argument (base + n))).toChannel.name source.name) :
    Equivalence.NamedEquivalent (seriesExp (argument base)).toChannel.name (Power.squareIterate n source.name) := by
  induction n generalizing base with
  | zero => exact localEq
  | succ n ih =>
    let half := argument (base + 1)
    let smaller := (seriesExp half).toChannel
    let restored : CoherentNamed := ⟨Power.squareIterate n source.name,
      Power.Coherent.squareIterateCoherent n _ source.coherent⟩
    have previous : Equivalence.NamedEquivalent smaller.name restored.name :=
      ih (base + 1) (by simpa only [Nat.succ_add, Nat.add_succ] using localEq)
    have doubled := eqv_trans (seriesExp_congr (double base)) (seriesExp_add half half)
    exact (toChannel_congr doubled).trans ((toChannel_mul _ _).trans
      (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects smaller restored smaller restored
        previous previous))

private theorem doubleFactor (z : Basic.Canonical) (b : Nat) :
    Eqv (ofGaussian (Dyadic.dyadicScale b z))
      (add (ofGaussian (Dyadic.dyadicScale (b + 1) z)) (ofGaussian (Dyadic.dyadicScale (b + 1) z))) := by
  have split := ofGaussian_add (Dyadic.dyadicScale (b + 1) z) (Dyadic.dyadicScale (b + 1) z)
  rw [Dyadic.dyadicScale_succ_add_self] at split
  exact split

private theorem rangeName (input : Named) :
    (Range.Coherent.exp input).name = Power.squareIterate (Name.DyadicReduction.rangeExponent input)
      (Local.Name.named (Name.DyadicReduction.scaledInput input) (Name.DyadicReduction.scaledDomain input)) := rfl

/-- The native range-reduced exponential of a sharp analytic input agrees with the analytic series everywhere.

The original CCL range selector supplies the dyadic factor and the unit-disk certificate. Successive
native squarings restore that same local output along the finite analytic doubling identities. -/
def seriesExp_toChannelExp (x : ComplexVal) : Equivalence.NamedEquivalent (seriesExp x).toChannel.name
    (Range.Coherent.exp x.toChannel.name).name := by
  rw [rangeName]
  let input := x.toChannel
  let n := Name.DyadicReduction.rangeExponent input.name
  let factor := Name.DyadicReduction.inverseDyadic input.name
  let scaled := (CoherentNamed.Coherence.exact factor).mul input
  let unit := Name.DyadicReduction.scaledDomain input.name
  let source : CoherentNamed := ⟨Local.Name.named (Name.DyadicReduction.scaledInput input.name) unit,
    Local.Coherent.localExpCoherent _ unit⟩
  let argument (b : Nat) := mul (ofGaussian (Dyadic.dyadicScale b 1)) x
  have double (b : Nat) : Eqv (argument b) (add (argument (b + 1)) (argument (b + 1))) :=
    eqv_trans (mul_congr (doubleFactor 1 b) (eqv_refl x)) (right_distrib _ _ x)
  have factorEq : Dyadic.dyadicScale n 1 = factor := (Dyadic.dyadicScale_eq_inversePower n 1).trans (Basic.mul_one _)
  have scaledEq : Equivalence.NamedEquivalent (argument n).toChannel.name scaled.name := by
    dsimp only [argument]
    rw [factorEq]
    exact (toChannel_mul _ x).trans
      (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects _ _ input input
        (toChannel_ofGaussian factor) (Equivalence.NamedEquivalent.refl _))
  have read : Eqv (argument n) (ofChannel scaled 0) :=
    eqv_trans (eqv_symm (ofChannel_toChannel _ 0)) (ofChannel_congr scaledEq 0 0)
  have localEq : Equivalence.NamedEquivalent (seriesExp (argument n)).toChannel.name source.name :=
    (toChannel_congr (seriesExp_congr read)).trans (seriesExp_toLocalHorner_ofChannel scaled unit 0)
  have start : Eqv x (argument 0) := eqv_symm (one_mul x)
  have restored := restore argument double source n 0 (by rw [Nat.zero_add]; exact localEq)
  exact (toChannel_congr (seriesExp_congr start)).trans restored

/-- Every finite cursor bit count preserves the sharp value of native exponentiation at arbitrary analytic inputs. -/
theorem seriesExp_channel_readback (x : ComplexVal) (bits : Nat) :
    Eqv (ofChannel (Range.Coherent.exp x.toChannel.name) bits) (seriesExp x) :=
  eqv_trans (ofChannel_congr (seriesExp_toChannelExp x).symm bits bits) (ofChannel_toChannel _ bits)

end Purelib.NumberTheory.Dirichlet
