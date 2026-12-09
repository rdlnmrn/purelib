module

public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Geometric.Equivalence

/-! Conjugation of sums and products on the original coherent Gaussian channels. -/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (add_agreesWith mul_agreesWith)
open Purelib.Data.Gaussian

/-- Conjugating a coherent sum agrees with adding the conjugated inputs at every requested accuracy. -/
def conj_add (a b : CoherentNamed) : NamedEquivalent (a.add b).conj.name (a.conj.add b.conj).name := by
  let x := GeometricApproximation.ofNamed a.name
  let y := GeometricApproximation.ofNamed b.name
  have ax := (GeometricApproximation.ofNamed_equivalent a.name).symm
  have by' := (GeometricApproximation.ofNamed_equivalent b.name).symm
  have left := add_agreesWith a b x y (x.add y) ax by' (fun _ => rfl)
  have right := add_agreesWith a.conj b.conj x.conj y.conj (x.add y).conj
    (conj_geometric x ax) (conj_geometric y by') (fun i => Basic.conj_add (x.sample i) (y.sample i))
  exact (conj_geometric (x.add y) left).trans right.symm

/-- Conjugating a coherent product agrees with multiplying the conjugated inputs at every requested accuracy. -/
def conj_mul (a b : CoherentNamed) : NamedEquivalent (a.mul b).conj.name (a.conj.mul b.conj).name := by
  let x := GeometricApproximation.ofNamed a.name
  let y := GeometricApproximation.ofNamed b.name
  have ax := (GeometricApproximation.ofNamed_equivalent a.name).symm
  have by' := (GeometricApproximation.ofNamed_equivalent b.name).symm
  have left := mul_agreesWith a b x y (x.mul y) ax by' (fun _ => rfl)
  have right := mul_agreesWith a.conj b.conj x.conj y.conj (x.mul y).conj
    (conj_geometric x ax) (conj_geometric y by') (fun i => Basic.conj_mul (x.sample i) (y.sample i))
  exact (conj_geometric (x.mul y) left).trans right.symm

end Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
