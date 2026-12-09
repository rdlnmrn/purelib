module

public import Purelib.Data.CCL.Name.RealBracket
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.RootIsolation.Roots.CCL.Terminal.Basic
import Purelib.RootIsolation.Roots.CCL.Terminal.Build
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Exact terminals of contracting real root brackets -/

public section
namespace Purelib.RootIsolation.Roots.CCL.Terminal

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.CCL.Name (RealBracket)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- A finite root observation distinguishes a positive-width interval from an exact terminal.

An exact hit carries the terminal of the original annihilator, its point
readback and an operational comparison with the original bracket channel. -/
inductive BracketReading (p : CoefficientPolynomial) (t : RealBracket) (k : Nat) where
  /-- This finite observation still has distinct endpoints. -/
  | interval (ordered : (t.interval k).lower < (t.interval k).upper)
  /-- The interval has collapsed to the terminal's exact point. -/
  | exact (hit : (t.interval k).lower = (t.interval k).upper)
      (terminal : CCL.Terminal p) (point_eq : terminal.point = realPoint (t.interval k).lower)
      (agrees : NamedEquivalent t.channel.name (Coherence.exact terminal.point).name)

constructive_injectivity BracketReading

/-- Inspect a bracket stage, encoding the original polynomial's root when its endpoints coincide. -/
def readBracket {p : CoefficientPolynomial} (t : RealBracket)
    (equation : NamedEquivalent (Horner.polynomialEval p t.channel).name (Coherence.exact 0).name) (k : Nat) :
    BracketReading p t k := by
  if hit : (t.interval k).lower = (t.interval k).upper then
    let agrees := t.exactAt k hit
    let root : Polynomial.Dense.Gaussian.Roots.Certificate.ExactRoot p :=
      ⟨realPoint (t.interval k).lower, Horner.eval_eq_of_exact p agrees equation⟩
    let terminal := Build.terminalOfExactRoot root
    have point := Build.terminalOfExactRoot_point root
    exact .exact hit terminal point (point ▸ agrees)
  else
    exact .interval (lt_of_le_of_ne (t.interval k).valid hit)

/-- Read an IVT result's retained bracket using the annihilator equation at its reported root. -/
def readRealization {α : Type u} {root : α → CoherentNamed} (output : RealBracket.Realization α root)
    {p : CoefficientPolynomial}
    (equation : NamedEquivalent (Horner.polynomialEval p (root output.result)).name (Coherence.exact 0).name)
    (k : Nat) :
    BracketReading p output.bracket k :=
  readBracket output.bracket (output.root_eq ▸ equation) k

end Purelib.RootIsolation.Roots.CCL.Terminal
end
