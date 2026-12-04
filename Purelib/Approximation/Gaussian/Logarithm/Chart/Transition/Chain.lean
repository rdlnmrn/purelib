module
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Addition
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Exact
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Init.Prelude
import Purelib.Data.Gaussian.Basic

open Purelib.Approximation.Gaussian.Exponential.Progressive.Range

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Transition.Chain

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

public section

/-!
# Finite branch calculus for certified complex logarithms

A branch is represented by a finite chart, its operational anchoring
certificate, and coherence of its progressive correction.  Transitions are
ordinary CCL subtraction trees.  Their laws compare finite observations; no
completed logarithm, global cut, integer branch index, or completed `2πi` is
introduced.
-/

open Purelib.Approximation

/-- Sum a finite sequence of explicit chart transitions. The recursion is on the displayed finite list only. -/
@[expose] def transitionChain {input : CoherentNamed} :
    Anchored.AnchoredChart input → List (Anchored.AnchoredChart input) → CoherentNamed
  | _start, [] =>
      Coherence.exact 0
  | start, next :: rest =>
      CoherentNamed.add
        (transition start next)
          (Chain.transitionChain next rest)

open Purelib.Approximation.Gaussian.Exponential.Progressive in
/-- Every finite chart-transition chain has unit exponential.

This is the finite monodromy statement: it does not identify the chain with a completed multiple of any non-rational
constant. -/
@[expose] def exp_transitionChain_unit {input : CoherentNamed} :
    (start : Anchored.AnchoredChart input) → (rest : List (Anchored.AnchoredChart input)) →
    NamedEquivalent
      (Range.Name.named
        (transitionChain start rest).name)
      (Named.exact 1)
  | _start, [] => by
      simpa only [transitionChain,
        Coherence.exact] using
        Exact.automaticExp_zero
  | start, next :: rest => by
      let head := transition start next
      let tail := transitionChain next rest
      let headExp := Coherent.exp head.name
      let tailExp := Coherent.exp tail.name
      let one :=
        Coherence.exact 1
      have expName (value : Named) :
          (Coherent.exp value).name = Range.Name.named value := rfl
      have headExpName : headExp.name = Range.Name.named head.name :=
        expName head.name
      have tailExpName : tailExp.name = Range.Name.named tail.name :=
        expName tail.name
      have oneName : one.name = Named.exact 1 := rfl
      have headEquivalent : NamedEquivalent headExp.name one.name :=
        NamedEquivalent.transport headExpName.symm oneName.symm
          (exp_transition_unit start next)
      have tailEquivalent : NamedEquivalent tailExp.name one.name :=
        NamedEquivalent.transport tailExpName.symm oneName.symm
          (Chain.exp_transitionChain_unit next rest)
      have productToOne : NamedEquivalent
          (Named.mul
            headExp.name tailExp.name)
          (Named.mul
            one.name one.name) :=
        Congruence.coherentMul_respects headExp one tailExp one
          headEquivalent tailEquivalent
      have addName (left right : CoherentNamed) :
          (CoherentNamed.add left right).name = Named.add left.name right.name := rfl
      have chainName : (transitionChain start (next :: rest)).name =
          Named.add head.name tail.name :=
        addName head tail
      have chainExponential : NamedEquivalent
          (Named.mul headExp.name tailExp.name)
          (Range.Name.named (transitionChain start (next :: rest)).name) :=
        NamedEquivalent.transport
          (congrArg₂ Named.mul headExpName.symm tailExpName.symm)
          (congrArg Range.Name.named chainName.symm)
          (Addition.automaticExp_add head tail)
      have productUnit : NamedEquivalent
          (Named.mul one.name one.name) (Named.exact 1) :=
        NamedEquivalent.transport
          (congrArg (Named.mul one.name) oneName.symm) oneName
          (Mul.coherentMul_one_right one)
      exact NamedEquivalent.trans
        (middle := Named.mul headExp.name tailExp.name)
        (NamedEquivalent.symm chainExponential)
        (NamedEquivalent.trans
          (middle := Named.mul one.name one.name)
          productToOne productUnit)

end

end Purelib.Approximation.Gaussian.Logarithm.Chart.Transition.Chain
