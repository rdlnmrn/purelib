module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Data.Cached
import Purelib.Data.Fin
import Purelib.Data.Fin.Cases
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Sorting three real algebraic channels

The three original sidecar comparisons are computed once. Their strict
branches choose original bounded owner indices, with no new point or root.
-/

public section

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Index the three original channels in their supplied order. -/
@[expose] def threeChannels (first second third : CoherentNamed) : Fin 3 → CoherentNamed :=
  Data.Fin.cases first (Data.Fin.cases second (fun _ => third))

set_option genInjectivity false in
/-- The actual retained comparison branch supplying an adjacent strict gap.

Each constructor fixes both original owner indices and the literal strict
certificate selected by that same retained comparison's cached outcome.
-/
inductive AdjacentSource {first second third : CoherentNamed}
    {firstSidecar : Sidecar first} {secondSidecar : Sidecar second} {thirdSidecar : Sidecar third}
    {firstReal : NamedEquivalent first.name first.conj.name}
    {secondReal : NamedEquivalent second.name second.conj.name}
    {thirdReal : NamedEquivalent third.name third.conj.name}
    (firstSecond : OrderResult firstSidecar secondSidecar firstReal secondReal)
    (firstThird : OrderResult firstSidecar thirdSidecar firstReal thirdReal)
    (secondThird : OrderResult secondSidecar thirdSidecar secondReal thirdReal) :
    (lower upper : Fin 3) →
      RealOrder.Strict (threeChannels first second third lower) (threeChannels first second third upper) → Type 1 where
  /-- The first original comparison selected its forward strict branch. -/
  | firstSecondForward (gap : RealOrder.Strict first second)
      (selected : firstSecond.order = .inr (.inl gap)) : AdjacentSource firstSecond firstThird secondThird 0 1 gap
  /-- The first original comparison selected its reverse strict branch. -/
  | firstSecondReverse (gap : RealOrder.Strict second first)
      (selected : firstSecond.order = .inr (.inr gap)) : AdjacentSource firstSecond firstThird secondThird 1 0 gap
  /-- The first-third original comparison selected its forward strict branch. -/
  | firstThirdForward (gap : RealOrder.Strict first third)
      (selected : firstThird.order = .inr (.inl gap)) : AdjacentSource firstSecond firstThird secondThird 0 2 gap
  /-- The first-third original comparison selected its reverse strict branch. -/
  | firstThirdReverse (gap : RealOrder.Strict third first)
      (selected : firstThird.order = .inr (.inr gap)) : AdjacentSource firstSecond firstThird secondThird 2 0 gap
  /-- The second-third original comparison selected its forward strict branch. -/
  | secondThirdForward (gap : RealOrder.Strict second third)
      (selected : secondThird.order = .inr (.inl gap)) : AdjacentSource firstSecond firstThird secondThird 1 2 gap
  /-- The second-third original comparison selected its reverse strict branch. -/
  | secondThirdReverse (gap : RealOrder.Strict third second)
      (selected : secondThird.order = .inr (.inr gap)) : AdjacentSource firstSecond firstThird secondThird 2 1 gap

constructive_injectivity AdjacentSource

set_option genInjectivity false in
/-- The three retained pairwise real-order comparisons of three original sidecars. -/
structure ThreeComparisons {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name) where
  /-- The actual comparison of the first and second original sidecars. -/
  firstSecond : Data.Cached (compareOrder firstSidecar secondSidecar firstReal secondReal)
  /-- The actual comparison of the first and third original sidecars. -/
  firstThird : Data.Cached (compareOrder firstSidecar thirdSidecar firstReal thirdReal)
  /-- The actual comparison of the second and third original sidecars. -/
  secondThird : Data.Cached (compareOrder secondSidecar thirdSidecar secondReal thirdReal)

constructive_injectivity ThreeComparisons

set_option genInjectivity false in
/-- Distinctness and exhaustive coverage laws for three bounded owner indices. -/
structure ThreeOrderLaws (lower middle upper : Fin 3) : Prop where
  /-- The lower and middle owners are distinct. -/
  lower_ne_middle : lower ≠ middle
  /-- The lower and upper owners are distinct. -/
  lower_ne_upper : lower ≠ upper
  /-- The middle and upper owners are distinct. -/
  middle_ne_upper : middle ≠ upper
  /-- Every original owner appears in the retained ordering. -/
  covers : ∀ index : Fin 3, index = lower ∨ index = middle ∨ index = upper

set_option genInjectivity false in
/-- A sorted permutation of three original real algebraic channels.

All original comparison records remain retained. The bounded owner indices
are pairwise distinct and cover the original three inputs; the adjacent gaps
belong to those same indexed channels.
-/
structure SortedThree {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name) where
  /-- The three retained pairwise real-order comparisons of the original sidecars. -/
  comparisons : ThreeComparisons firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
  /-- The original owner of the smallest channel. -/
  lower : Fin 3
  /-- The original owner of the middle channel. -/
  middle : Fin 3
  /-- The original owner of the largest channel. -/
  upper : Fin 3
  /-- Pairwise distinctness and exhaustive coverage of the three original owner indices. -/
  orderLaws : ThreeOrderLaws lower middle upper
  /-- The lower and middle original channels have their retained strict gap. -/
  lower_middle : RealOrder.Strict (threeChannels first second third lower) (threeChannels first second third middle)
  /-- The lower gap is the exact selected branch of its same original comparison. -/
  lower_middle_source : AdjacentSource comparisons.firstSecond.value comparisons.firstThird.value
    comparisons.secondThird.value lower middle lower_middle
  /-- The middle and upper original channels have their retained strict gap. -/
  middle_upper : RealOrder.Strict (threeChannels first second third middle) (threeChannels first second third upper)
  /-- The upper gap is the exact selected branch of its same original comparison. -/
  middle_upper_source : AdjacentSource comparisons.firstSecond.value comparisons.firstThird.value
    comparisons.secondThird.value middle upper middle_upper

constructive_injectivity SortedThree

/-- Sort three pairwise operationally distinct real algebraic channels.

The three actual comparisons are retained, including their original sidecars,
states and observations. Pairwise distinctness eliminates equality outcomes;
the strict outcomes select a permutation and its two adjacent certificates.
-/
def sortThree {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name))
    (firstThirdDistinct : ¬ Nonempty (NamedEquivalent first.name third.name))
    (secondThirdDistinct : ¬ Nonempty (NamedEquivalent second.name third.name)) :
    SortedThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal := by
  let firstSecond := compareOrder firstSidecar secondSidecar firstReal secondReal
  let firstThird := compareOrder firstSidecar thirdSidecar firstReal thirdReal
  let secondThird := compareOrder secondSidecar thirdSidecar secondReal thirdReal
  let finish (lower middle upper : Fin 3) (lowerMiddle : lower ≠ middle) (lowerUpper : lower ≠ upper)
      (middleUpper : middle ≠ upper) (covers : ∀ index : Fin 3, index = lower ∨ index = middle ∨ index = upper)
      (firstGap : RealOrder.Strict (threeChannels first second third lower) (threeChannels first second third middle))
      (secondGap : RealOrder.Strict (threeChannels first second third middle) (threeChannels first second third upper))
      (firstSource : AdjacentSource firstSecond firstThird secondThird lower middle firstGap)
      (secondSource : AdjacentSource firstSecond firstThird secondThird middle upper secondGap) :
      SortedThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal :=
    ⟨⟨⟨firstSecond, rfl⟩, ⟨firstThird, rfl⟩, ⟨secondThird, rfl⟩⟩, lower, middle, upper,
      ⟨lowerMiddle, lowerUpper, middleUpper, covers⟩, firstGap, firstSource, secondGap, secondSource⟩
  cases firstSecondBranch : firstSecond.order with
  | inl equal => exact False.elim (firstSecondDistinct ⟨equal⟩)
  | inr firstSecondOrder =>
    cases firstSecondOrder with
    | inl firstBeforeSecond =>
      cases secondThirdBranch : secondThird.order with
      | inl equal => exact False.elim (secondThirdDistinct ⟨equal⟩)
      | inr secondThirdOrder =>
        cases secondThirdOrder with
        | inl secondBeforeThird =>
          exact finish 0 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by intro index; exact Data.Fin.Cases.three index) firstBeforeSecond secondBeforeThird
            (.firstSecondForward firstBeforeSecond firstSecondBranch)
            (.secondThirdForward secondBeforeThird secondThirdBranch)
        | inr thirdBeforeSecond =>
          cases firstThirdBranch : firstThird.order with
          | inl equal => exact False.elim (firstThirdDistinct ⟨equal⟩)
          | inr firstThirdOrder =>
            cases firstThirdOrder with
            | inl firstBeforeThird =>
              exact finish 0 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by intro index; rcases Data.Fin.Cases.three index with same | same | same <;>
                  rw [same] <;> decide +kernel) firstBeforeThird thirdBeforeSecond
                (.firstThirdForward firstBeforeThird firstThirdBranch)
                (.secondThirdReverse thirdBeforeSecond secondThirdBranch)
            | inr thirdBeforeFirst =>
              exact finish 2 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by intro index; rcases Data.Fin.Cases.three index with same | same | same <;>
                  rw [same] <;> decide +kernel) thirdBeforeFirst firstBeforeSecond
                (.firstThirdReverse thirdBeforeFirst firstThirdBranch)
                (.firstSecondForward firstBeforeSecond firstSecondBranch)
    | inr secondBeforeFirst =>
      cases firstThirdBranch : firstThird.order with
      | inl equal => exact False.elim (firstThirdDistinct ⟨equal⟩)
      | inr firstThirdOrder =>
        cases firstThirdOrder with
        | inl firstBeforeThird =>
          exact finish 1 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by intro index; rcases Data.Fin.Cases.three index with same | same | same <;>
              rw [same] <;> decide +kernel) secondBeforeFirst firstBeforeThird
            (.firstSecondReverse secondBeforeFirst firstSecondBranch)
            (.firstThirdForward firstBeforeThird firstThirdBranch)
        | inr thirdBeforeFirst =>
          cases secondThirdBranch : secondThird.order with
          | inl equal => exact False.elim (secondThirdDistinct ⟨equal⟩)
          | inr secondThirdOrder =>
            cases secondThirdOrder with
            | inl secondBeforeThird =>
              exact finish 1 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by intro index; rcases Data.Fin.Cases.three index with same | same | same <;>
                  rw [same] <;> decide +kernel) secondBeforeThird thirdBeforeFirst
                (.secondThirdForward secondBeforeThird secondThirdBranch)
                (.firstThirdReverse thirdBeforeFirst firstThirdBranch)
            | inr thirdBeforeSecond =>
              exact finish 2 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by intro index; rcases Data.Fin.Cases.three index with same | same | same <;>
                  rw [same] <;> decide +kernel) thirdBeforeSecond secondBeforeFirst
                (.secondThirdReverse thirdBeforeSecond secondThirdBranch)
                (.firstSecondReverse secondBeforeFirst firstSecondBranch)

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar

end
