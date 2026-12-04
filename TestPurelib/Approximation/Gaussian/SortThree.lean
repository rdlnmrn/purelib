module

import Purelib.Approximation.Gaussian.Provenance.Algebraic.SortThree
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! The six original-owner permutations of three exact real algebraic channels. -/

namespace TestPurelib.Approximation.Gaussian.SortThree

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- An exact Gaussian rational fixed by conjugation has the original operational realness evidence. -/
private def exactReal (value : Canonical) (real : Canonical.conj value = value) :
    NamedEquivalent (Coherence.exact value).name (Coherence.exact value).conj.name := by
  have comparison := CoherentNamed.conj_exact value
  rewrite [real] at comparison
  exact comparison.symm

/-- Distinct exact Gaussian rationals are distinct as their original operational names. -/
private theorem exactDistinct {first second : Canonical} (different : first ≠ second) :
    ¬ Nonempty (NamedEquivalent (Coherence.exact first).name (Coherence.exact second).name) := by
  intro equivalent
  cases equivalent with
  | intro comparison =>
      apply different
      exact Equivalence.Equivalent.constant_samples_eq comparison first second (fun _ => rfl) (fun _ => rfl)

/-- Identify which retained original comparison branch supplies an adjacent gap. -/
private def sourceCode {first second third : CoherentNamed}
    {firstSidecar : Sidecar first} {secondSidecar : Sidecar second} {thirdSidecar : Sidecar third}
    {firstReal : NamedEquivalent first.name first.conj.name}
    {secondReal : NamedEquivalent second.name second.conj.name}
    {thirdReal : NamedEquivalent third.name third.conj.name}
    {firstSecond : Sidecar.OrderResult firstSidecar secondSidecar firstReal secondReal}
    {firstThird : Sidecar.OrderResult firstSidecar thirdSidecar firstReal thirdReal}
    {secondThird : Sidecar.OrderResult secondSidecar thirdSidecar secondReal thirdReal}
    {lower upper : Fin 3}
    {gap : RealOrder.Strict (Sidecar.threeChannels first second third lower)
      (Sidecar.threeChannels first second third upper)}
    (source : Sidecar.AdjacentSource firstSecond firstThird secondThird lower upper gap) : Nat :=
  match source with
  | .firstSecondForward _ _ => 0
  | .firstSecondReverse _ _ => 1
  | .firstThirdForward _ _ => 2
  | .firstThirdReverse _ _ => 3
  | .secondThirdForward _ _ => 4
  | .secondThirdReverse _ _ => 5

/-- Check original indices, both positive gaps and both selected retained comparison branches. -/
private def checkCase (first second third : Canonical)
    (firstReal : Canonical.conj first = first) (secondReal : Canonical.conj second = second)
    (thirdReal : Canonical.conj third = third)
    (firstSecond : first ≠ second) (firstThird : first ≠ third) (secondThird : second ≠ third)
    (lower middle upper : Fin 3) (lowerSource upperSource : Nat) : IO Unit := do
  let firstSidecar := Sidecar.ofRational (RationalSidecar.exact first)
  let secondSidecar := Sidecar.ofRational (RationalSidecar.exact second)
  let thirdSidecar := Sidecar.ofRational (RationalSidecar.exact third)
  let sorted := Sidecar.sortThree firstSidecar secondSidecar thirdSidecar
    (exactReal first firstReal) (exactReal second secondReal) (exactReal third thirdReal)
    (exactDistinct firstSecond) (exactDistinct firstThird) (exactDistinct secondThird)
  unless sorted.lower = lower ∧ sorted.middle = middle ∧ sorted.upper = upper ∧
      0 < sorted.lower_middle.gap ∧ sorted.lower_middle.gap ≤ 1 ∧
      0 < sorted.middle_upper.gap ∧ sorted.middle_upper.gap ≤ 1 ∧
      sourceCode sorted.lower_middle_source = lowerSource ∧
      sourceCode sorted.middle_upper_source = upperSource do
    throw (IO.userError "three-channel sorting lost its original owners, gaps or cached branch")

/-- Exercise every permutation of the same three exact real algebraic values. -/
public def check : IO Unit := do
  checkCase 0 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 1 2 0 4
  checkCase 0 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 2 1 2 5
  checkCase 1 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 0 2 1 2
  checkCase 1 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 0 1 3 0
  checkCase 2 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 2 0 4 3
  checkCase 2 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 1 0 5 1

end TestPurelib.Approximation.Gaussian.SortThree
