module

public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Enclosure.Ball.Add
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample
import Purelib.Approximation.Gaussian.Name.Coherent.ConjugateArithmetic
import Purelib.Data.Gaussian.Conjugate.Arithmetic

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Inverse
public import Purelib.Data.Gaussian.Division
import Purelib.Approximation.Gaussian.Logarithm.Chart.Exact.Reconstruction
import Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Logarithm.Chart.Coherent
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Exact logarithm charts with certified corrections and rational changes of slope. -/

public section
namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.AnchoredChart

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Exponential.Progressive
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Adopt an original exact anchored chart at a provably equal exact input.

Only its input index is transported. The original chart, guards,
correction and output computation remain those of the supplied branch. -/
def castExact {start finish : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (input_eq : start = finish) :
    AnchoredChart (CoherentNamed.Coherence.exact finish) := input_eq ▸ branch

/-- Exact input transport preserves the complete original chart cache. -/
theorem castExact_chart {start finish : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (input_eq : start = finish) :
    HEq (branch.castExact input_eq).chart branch.chart := by
  cases input_eq
  rfl

/-- Exact input transport preserves the original anchored output literally. -/
theorem castExact_output {start finish : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (input_eq : start = finish) :
    (branch.castExact input_eq).output = branch.output := by
  cases input_eq
  rfl

/-- Anchor an exact chart at a target with a paid local disk and a retained logarithm of the source point. -/
@[expose] def ofCorrection {start : Canonical} (startNonzero : start ≠ 0)
    (correction : CoherentNamed) (inverse : Equivalence.NamedEquivalent
      (Range.Name.named correction.name) (Named.exact start))
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9) :
    AnchoredChart (CoherentNamed.Coherence.exact finish) := by
  let chart := Chart.ofBounds (Named.exact finish) start⁻¹
    (Gaussian.Norm.Basic.normSq (start⁻¹ * finish + 1)) (Gaussian.Norm.Basic.normSq_pos denominator)
    (by
      intro state value possible
      change value = finish at possible
      subst value
      exact Rat.Fraction.Order.Basic.le_refl _)
    (by
      intro numerator numeratorPossible
      change numerator = finish at numeratorPossible
      subst numerator
      exact bound)
    correction.name
  have reciprocal : 1 / start⁻¹ = start := by
    apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.inv_ne_zero_direct startNonzero)
    rw [Gaussian.Division.gaussian_div_mul_cancel _ _ (Gaussian.Field.inv_ne_zero_direct startNonzero)]
    exact (Canonical.mul_inv_cancel start startNonzero).symm
  exact
    { chart := chart
      certificate :=
        { factor_ne_zero := Gaussian.Field.inv_ne_zero_direct startNonzero
          correction_exponential := by
            change Equivalence.NamedEquivalent
              (Range.Name.named correction.name) (Named.exact (1 / start⁻¹))
            rw [reciprocal]
            exact inverse }
      correctionCoherent := correction.coherent }

/-- Center an exact chart at the point recovered by its supplied correction. Its local Cayley argument is zero. -/
@[expose] def atCorrection {z : Canonical} (nonzero : z ≠ 0)
    (correction : CoherentNamed) (inverse : Equivalence.NamedEquivalent
      (Range.Name.named correction.name) (Named.exact z)) :
    AnchoredChart (CoherentNamed.Coherence.exact z) :=
  ofCorrection nonzero correction inverse z
    (by rw [Canonical.inv_mul_cancel z nonzero]; decide)
    (by rw [Canonical.inv_mul_cancel z nonzero]; decide)

private def slope (t : Rational) : Canonical := ⟨1, t⟩

private theorem slope_nonzero (t : Rational) : slope t ≠ 0 :=
  fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Gaussian.Basic.re h)

private theorem disk_bound (s t : Rational) (small : (t - s) ^ 2 ≤ 1 / 4) :
    normSq (slope t - slope s) ≤ (1 / 9) * normSq (slope t + slope s) := by
  have num : normSq (slope t - slope s) = (t - s) ^ 2 := by
    change (1 - 1 : Rational) ^ 2 + (t - s) ^ 2 = _
    ring1
  have denom : normSq (slope t + slope s) = 4 + (t + s) ^ 2 := by
    change (1 + 1 : Rational) ^ 2 + (t + s) ^ 2 = _
    ring1
  rw [num, denom]
  exact small.trans ((by decide : (1 / 4 : Rational) ≤ 1 / 9 * 4).trans
    (Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (le_add_of_nonneg_right (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct (t + s))) (by decide)))

private theorem quotient_bound {k n d : Canonical} (hk : k ≠ 0) (hd : d ≠ 0)
    (bound : normSq n ≤ (1 / 9) * normSq d) : normSq ((k * n) / (k * d)) ≤ 1 / 9 := by
  rw [Gaussian.Field.normSq_div _ _ (Canonical.mul_ne_zero hk hd), normSq_mul, normSq_mul]
  change (normSq k * normSq n) / (normSq k * normSq d) ≤ _
  rw [Rat.Fraction.Field.mul_div_mul_left_direct _ _ _ (normSq_pos hk).ne']
  exact (Rat.Fraction.Order.Field.div_le_iff_pos (normSq_pos hd)).mpr bound

private theorem step_guard (base : Canonical) (nonzero : base ≠ 0) (s t : Rational)
    (small : (t - s) ^ 2 ≤ 1 / 4) :
    let a := base * slope s
    let b := base * slope t
    a⁻¹ * b + 1 ≠ 0 ∧ normSq ((a⁻¹ * b - 1) / (a⁻¹ * b + 1)) ≤ 1 / 9 := by
  let a := base * slope s
  let b := base * slope t
  let k := a⁻¹ * base
  have ha : a ≠ 0 := Canonical.mul_ne_zero nonzero (slope_nonzero s)
  have hk : k ≠ 0 := Canonical.mul_ne_zero (Gaussian.Field.inv_ne_zero_direct ha) nonzero
  have back : k * slope s = 1 := by
    change (a⁻¹ * base) * slope s = 1
    rw [Gaussian.Basic.mul_assoc]
    exact Canonical.inv_mul_cancel a ha
  have next : k * slope t = a⁻¹ * b := Gaussian.Basic.mul_assoc _ _ _
  have plus : a⁻¹ * b + 1 = k * (slope t + slope s) := by rw [_root_.mul_add, back, next]
  have minus : a⁻¹ * b - 1 = k * (slope t - slope s) := by rw [_root_.mul_sub, back, next]
  have hn : slope t + slope s ≠ 0 := fun h =>
    (by decide : (1 + 1 : Rational) ≠ 0) (congrArg Gaussian.Basic.re h)
  constructor
  · change a⁻¹ * b + 1 ≠ 0
    rw [plus]
    exact Canonical.mul_ne_zero hk hn
  · change normSq ((a⁻¹ * b - 1) / (a⁻¹ * b + 1)) ≤ _
    rw [minus, plus]
    exact quotient_bound hk hn (disk_bound s t small)

private theorem slopeGuards (base : Canonical) (nonzero : base ≠ 0) (t : Rational) (bounded : t ^ 2 ≤ 1) :
    let mid := base * slope (t / 2)
    let first := base⁻¹ * mid
    let last := mid⁻¹ * (base * slope t)
    (first + 1 ≠ 0 ∧ normSq ((first - 1) / (first + 1)) ≤ 1 / 9) ∧
      (last + 1 ≠ 0 ∧ normSq ((last - 1) / (last + 1)) ≤ 1 / 9) := by
  let h := t / 2
  have half : h ^ 2 ≤ 1 / 4 := by
    have eq : h ^ 2 = t ^ 2 * (1 / 4) := by
      change (t * (2 : Rational)⁻¹) ^ 2 = _
      rw [Rat.Fraction.Field.mul_pow_direct]
      rfl
    rw [eq]
    have bound := Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct bounded
      (by decide : (0 : Rational) ≤ 1 / 4)
    exact bound.trans_eq
      (Rat.Fraction.Field.one_mul _)
  have first := step_guard base nonzero 0 h (by
    rw [Rat.Fraction.Arithmetic.sub_eq_add_neg_direct, show -(0 : Rational) = 0 by decide, _root_.add_zero]
    exact half)
  have start : base * slope 0 = base := Gaussian.Basic.mul_one base
  rw [start] at first
  have second := step_guard base nonzero h t (by
    have eq : t - h = h := by
      calc
        t - h = (h + h) - h := congrArg (fun y : Rational => y - h) (Rat.Fraction.Field.two_halves t).symm
        _ = h := by ring1
    rw [eq]; exact half)
  exact ⟨first, second⟩

private def slopeSteps {base : Canonical} (nonzero : base ≠ 0) (correction : CoherentNamed)
    (inverse : Equivalence.NamedEquivalent (Range.Name.named correction.name)
      (Named.exact base))
    (t : Rational) (bounded : t ^ 2 ≤ 1) :
    AnchoredChart (CoherentNamed.Coherence.exact (base * (⟨1, t⟩ : Canonical))) := by
  have guards := slopeGuards base nonzero t bounded
  let mid := ofCorrection nonzero correction inverse (base * slope (t / 2)) guards.1.1 guards.1.2
  exact ofCorrection (Canonical.mul_ne_zero nonzero (slope_nonzero _)) mid.output
    mid.exponential_inverse (base * slope t) guards.2.1 guards.2.2

/-- Move a logarithm from a nonzero base to the ray with rational slope `t` in its closed octant.

The two half-steps use exact rational Cayley arguments inside the local disk.
The second correction is the actual output of the first chart. -/
def atSlope {base : Canonical} (nonzero : base ≠ 0) (correction : CoherentNamed)
    (inverse : Equivalence.NamedEquivalent (Range.Name.named correction.name)
      (Named.exact base))
    (t : Rational) (bounded : t ^ 2 ≤ 1) :
    AnchoredChart (CoherentNamed.Coherence.exact (base * (⟨1, t⟩ : Canonical))) := by
  if zero : t = 0 then
    subst t
    exact (atCorrection nonzero correction inverse).castExact (Gaussian.Basic.mul_one base).symm
  else
    exact slopeSteps nonzero correction inverse t bounded

/-- At zero slope the original axis chart supplies the entire output. -/
theorem atSlope_zero_output {z : Canonical} (hz : z ≠ 0) (c : CoherentNamed)
    (e : Equivalence.NamedEquivalent (Range.Name.named c.name) (Named.exact z)) :
    (atSlope hz c e 0 (by decide)).output = (atCorrection hz c e).output := by
  unfold atSlope
  split
  · exact castExact_output _ _
  · contradiction

private def translatedOutput {x y : Canonical} (left : AnchoredChart (CoherentNamed.Coherence.exact x))
    (right : AnchoredChart (CoherentNamed.Coherence.exact y)) (offset : CoherentNamed)
    (ratio : left.chart.factor * x = right.chart.factor * y)
    (correction : Equivalence.NamedEquivalent left.chart.correction
      ((Coherent.correctionName right).add offset).name) :
    Equivalence.NamedEquivalent left.output.name (right.output.add offset).name := by
  let first := Coherent.localOutputName _ left
  let last := Coherent.localOutputName _ right
  have localEq : Equivalence.NamedEquivalent first.name last.name := by
    refine Equivalence.Equivalent.toNamed ?_
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro i
    apply congrArg (fun value => Local.Horner.Sample.sample value i)
    exact (Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue x left.chart i).trans
      ((congrArg (fun value : Canonical => (value - 1) / (value + 1)) ratio).trans
        (Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue y right.chart i).symm)
  exact (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects first last
    (Coherent.correctionName left) ((Coherent.correctionName right).add offset) localEq correction).trans
    (Arithmetic.Add.coherentAdd_assoc last (Coherent.correctionName right) offset).symm

private theorem normalized_step (a x y : Canonical) (ha : a ≠ 0) (hx : x ≠ 0) :
    (a * x)⁻¹ * (a * y) = x⁻¹ * y := by
  apply Gaussian.Field.mul_right_cancel_of_ne (Canonical.mul_ne_zero ha hx)
  calc
    _ = ((a * x)⁻¹ * (a * x)) * (a * y) := by ring1
    _ = a * y := by rw [Canonical.inv_mul_cancel _ (Canonical.mul_ne_zero ha hx), Gaussian.Basic.one_mul]
    _ = (x⁻¹ * x) * (a * y) := by rw [Canonical.inv_mul_cancel x hx, Gaussian.Basic.one_mul]
    _ = _ := by ring1

/-- The exact Horner enclosure at a finite depth for a local Cayley step with the displayed endpoint ratio. -/
@[expose] def cayleyBall (ratio : Canonical) (depth : Nat) : Enclosure.Ball :=
  ⟨Local.Horner.Sample.sample ((ratio - 1) / (ratio + 1)) depth, 5 * (1 / 4 : Rational) ^ depth,
    Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
      (Rat.Fraction.Order.Arithmetic.pow_nonneg_direct (by decide) _)⟩

private def slopeEnclosure (enclose : Canonical → Enclosure.Ball) (t : Rational) (correction : Enclosure.Ball) :
    Enclosure.Ball :=
  let mid : Canonical := ⟨1, t / 2⟩
  (enclose (mid⁻¹ * (⟨1, t⟩ : Canonical))).add ((enclose mid).add correction)

/-- A pair of retained Horner readings encloses the transverse change from the axis to the requested slope.
The sum uses the original order of the two steps and the supplied enclosure of the axis correction. -/
@[expose] def slopeBall (t : Rational) (depth : Nat) (correction : Enclosure.Ball) : Enclosure.Ball :=
  let mid : Canonical := ⟨1, t / 2⟩
  (cayleyBall (mid⁻¹ * (⟨1, t⟩ : Canonical)) depth).add ((cayleyBall mid depth).add correction)

private abbrev CoversFrom (enclose : Canonical → Enclosure.Ball) (depth : Nat) :=
  ∀ (ratio : Canonical), let z := (ratio - 1) / (ratio + 1)
    normSq z ≤ 1 / 9 → ∀ later, depth ≤ later → (enclose ratio).Contains (Local.Horner.Sample.sample z later)

private def correctionReading {base : Canonical} (hb : base ≠ 0) (c : CoherentNamed)
    (inverse : Equivalence.NamedEquivalent (Range.Name.named c.name) (Named.exact base))
    (z : Canonical) (h : base⁻¹ * z + 1 ≠ 0) (bound : normSq ((base⁻¹ * z - 1) / (base⁻¹ * z + 1)) ≤ 1 / 9)
    (depth : Nat) (enclose : Canonical → Enclosure.Ball) (covers : CoversFrom enclose depth)
    (ball : Enclosure.Ball) (state : c.name.process.State)
    (inside : ∀ {x}, c.name.process.Possible state x → ball.Contains x) :
    let out := (ofCorrection hb c inverse z h bound).output
    {saved : out.name.process.State // ∀ {x}, out.name.process.Possible saved x →
      ((enclose (base⁻¹ * z)).add ball).Contains x} := by
  let branch := ofCorrection hb c inverse z h bound
  refine ⟨⟨depth, state⟩, ?_⟩
  rintro x ⟨localValue, offset, seen, origin, rfl⟩
  apply Enclosure.Ball.contains_add _ (inside origin)
  obtain ⟨later, ge, rfl⟩ := seen
  change normSq (Local.Horner.Sample.sample
    (Gaussian.Name.Sampling.ComplexLog.inputSample
      (Reduction.reduced (Named.exact z) branch.chart.factor branch.chart.denominatorApart) later) later - _) ≤ _
  rw [Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue z branch.chart later]
  exact covers (base⁻¹ * z) bound later ge

private def slopeReadingWith {base : Canonical} (hb : base ≠ 0) (c : CoherentNamed)
    (inverse : Equivalence.NamedEquivalent (Range.Name.named c.name) (Named.exact base))
    (t : Rational) (bounded : t ^ 2 ≤ 1) (depth : Nat)
    (enclose : Canonical → Enclosure.Ball) (covers : CoversFrom enclose depth) (ball : Enclosure.Ball)
    (state : c.name.process.State) (inside : ∀ {x}, c.name.process.Possible state x → ball.Contains x) :
    let out := (atSlope hb c inverse t bounded).output
    {saved : out.name.process.State // ∀ {x}, out.name.process.Possible saved x →
      (slopeEnclosure enclose t ball).Contains x} := by
  by_cases nonzero : t = 0
  · subst t
    rw [atSlope_zero_output]
    have den : base⁻¹ * base + 1 ≠ 0 := by rw [Canonical.inv_mul_cancel base hb]; decide
    have disk : normSq ((base⁻¹ * base - 1) / (base⁻¹ * base + 1)) ≤ 1 / 9 := by
      rw [Canonical.inv_mul_cancel base hb]; decide
    let read := correctionReading hb c inverse base den disk depth enclose covers ball state inside
    have initial := covers 1 (by decide) depth le_rfl
    have atZero : Local.Horner.Sample.sample (0 : Canonical) depth = 0 := by
      rw [Local.Horner.Sample.sample_eq, Local.Horner.Sample.outputFactor_eq, Gaussian.Basic.mul_zero,
        Gaussian.Basic.zero_mul]
    change (enclose 1).Contains (Local.Horner.Sample.sample 0 depth) at initial
    rw [atZero] at initial
    refine ⟨read.val, fun seen => ?_⟩
    have inner := read.property seen
    change ((enclose (base⁻¹ * base)).add ball).Contains _ at inner
    rw [Canonical.inv_mul_cancel base hb] at inner
    have outer := Enclosure.Ball.contains_add initial inner
    rw [Gaussian.Basic.zero_add] at outer
    exact outer
  unfold atSlope
  dsimp only
  rw [dite_eq_right nonzero]
  unfold slopeSteps
  dsimp only
  let half := slope (t / 2)
  have guards := slopeGuards base hb t bounded
  let branch := ofCorrection hb c inverse (base * half) guards.1.1 guards.1.2
  let mid := correctionReading hb c inverse (base * half) guards.1.1 guards.1.2 depth enclose covers ball state inside
  let next := correctionReading (Canonical.mul_ne_zero hb (slope_nonzero _)) branch.output
    branch.exponential_inverse (base * slope t) guards.2.1 guards.2.2 depth enclose covers _ mid.val mid.property
  refine ⟨next.val, fun seen => ?_⟩
  have outer := next.property seen
  change (((enclose ((base * half)⁻¹ * (base * slope t))).add
    ((enclose (base⁻¹ * (base * half))).add ball))).Contains _ at outer
  rw [normalized_step base half (slope t) hb (slope_nonzero _), ← Gaussian.Basic.mul_assoc,
    Canonical.inv_mul_cancel base hb, Gaussian.Basic.one_mul] at outer
  exact outer

/-- Read both original local logarithms at a finite Horner depth while reusing the correction state.
Every candidate at the returned state lies in the two-step rational enclosure. -/
def atSlopeReading {base : Canonical} (hb : base ≠ 0) (c : CoherentNamed)
    (inverse : Equivalence.NamedEquivalent (Range.Name.named c.name) (Named.exact base))
    (t : Rational) (bounded : t ^ 2 ≤ 1) (depth : Nat) (ball : Enclosure.Ball)
    (state : c.name.process.State) (inside : ∀ {x}, c.name.process.Possible state x → ball.Contains x) :
    let out := (atSlope hb c inverse t bounded).output
    {saved : out.name.process.State // ∀ {x}, out.name.process.Possible saved x →
      (slopeBall t depth ball).Contains x} :=
  slopeReadingWith hb c inverse t bounded depth (fun ratio => cayleyBall ratio depth)
    (fun _ bound _ ge => Local.Horner.Sample.sample_later_close bound ge) ball state inside

/-- All depths of a single exact chart step are enclosed around twice its reduced Cayley argument. -/
@[expose] def linearBall (ratio : Canonical) : Enclosure.Ball :=
  ⟨Local.Horner.Sample.outputFactor ((ratio - 1) / (ratio + 1)), (1 / 27 : Rational) ^ 2, by decide⟩

private theorem linear_covers : CoversFrom linearBall 0 :=
  fun _ disk later _ => Local.Horner.Sample.sample_linear_bound disk later

/-- Starting both local slope readings at depth zero encloses their sum around the two linear Cayley terms.
Every later reading uses the same correction state and satisfies the same rational bound. -/
def atSlopeLinearReading {base : Canonical} (hb : base ≠ 0) (c : CoherentNamed)
    (inverse : Equivalence.NamedEquivalent (Range.Name.named c.name) (Named.exact base))
    (t : Rational) (bounded : t ^ 2 ≤ 1) (ball : Enclosure.Ball)
    (state : c.name.process.State) (inside : ∀ {x}, c.name.process.Possible state x → ball.Contains x) :
    let out := (atSlope hb c inverse t bounded).output
    let mid : Canonical := ⟨1, t / 2⟩
    let range := (linearBall (mid⁻¹ * (⟨1, t⟩ : Canonical))).add ((linearBall mid).add ball)
    {saved : out.name.process.State // ∀ {x}, out.name.process.Possible saved x → range.Contains x} :=
  slopeReadingWith hb c inverse t bounded 0 linearBall linear_covers ball state inside

/-- A common slope change preserves the additive offset between the two original logarithm corrections.

Both charts follow the same rational half-steps. Their normalized inputs coincide at each step,
so their actual local Horner readings agree at every depth. -/
def atSlope_translate {a b : Canonical} (ha : a ≠ 0) (hb : b ≠ 0) (left right offset : CoherentNamed)
    (ea : Equivalence.NamedEquivalent (Range.Name.named left.name) (Named.exact a))
    (eb : Equivalence.NamedEquivalent (Range.Name.named right.name) (Named.exact b))
    (correction : Equivalence.NamedEquivalent left.name (right.add offset).name) (t : Rational) (bounded : t ^ 2 ≤ 1) :
    Equivalence.NamedEquivalent (atSlope ha left ea t bounded).output.name
      ((atSlope hb right eb t bounded).output.add offset).name := by
  by_cases zero : t = 0
  · subst t
    rw [atSlope_zero_output, atSlope_zero_output]
    apply translatedOutput _ _ offset _ correction
    change a⁻¹ * a = b⁻¹ * b
    rw [Canonical.inv_mul_cancel a ha, Canonical.inv_mul_cancel b hb]
  · have steps {z : Canonical} (hz : z ≠ 0) (c : CoherentNamed) (e) :
        atSlope hz c e t bounded = slopeSteps hz c e t bounded := by
      unfold atSlope
      split
      · contradiction
      · rfl
    rw [steps, steps]
    unfold slopeSteps
    apply translatedOutput _ _ offset
    · change (a * slope (t / 2))⁻¹ * (a * slope t) = (b * slope (t / 2))⁻¹ * (b * slope t)
      rw [normalized_step a _ _ ha (slope_nonzero _), normalized_step b _ _ hb (slope_nonzero _)]
    · apply translatedOutput _ _ offset _ correction
      change a⁻¹ * (a * slope (t / 2)) = b⁻¹ * (b * slope (t / 2))
      rw [← Gaussian.Basic.mul_assoc, Canonical.inv_mul_cancel a ha,
        ← Gaussian.Basic.mul_assoc, Canonical.inv_mul_cancel b hb]

private def conjugateOutput {x y : Canonical} (left : AnchoredChart (CoherentNamed.Coherence.exact x))
    (right : AnchoredChart (CoherentNamed.Coherence.exact y))
    (ratio : (left.chart.factor * x).conj = right.chart.factor * y)
    (correction : Equivalence.NamedEquivalent (Coherent.correctionName left).conj.name right.chart.correction) :
    Equivalence.NamedEquivalent left.output.conj.name right.output.name := by
  let first := Coherent.localOutputName _ left
  let last := Coherent.localOutputName _ right
  have coord : (Exact.Reconstruction.exactReducedValue x left.chart).conj =
      Exact.Reconstruction.exactReducedValue y right.chart := by
    let u := left.chart.factor * x
    change ((u - 1) * (u + 1)⁻¹).conj = _
    rw [Canonical.conj_mul, Canonical.conj_inv, Canonical.conj_sub, Canonical.conj_add]
    change (u.conj - 1) * (u.conj + 1)⁻¹ = _
    rw [show u.conj = right.chart.factor * y from ratio]
    rfl
  have localEq : Equivalence.NamedEquivalent first.conj.name last.name := by
    let data {z : Canonical} (branch : AnchoredChart (CoherentNamed.Coherence.exact z)) :=
      Complex.Progressive.Local.Name.approximation _ branch.chart.reducedDisk
    apply CoherentNamed.conj_approximationWith (channel := first) (data left) (data right)
      (Equivalence.NamedEquivalent.refl first.name)
    intro i
    let sample := fun z => Local.Horner.Sample.sample z i
    have l := congrArg sample (Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue x left.chart i)
    have r := congrArg sample (Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue y right.chart i)
    exact r.trans ((congrArg sample coord.symm).trans ((Local.Horner.Sample.sample_conj _ i).trans
      ((Gaussian.Basic.conj_eq_canonical _).symm.trans (congrArg Gaussian.Basic.conj l.symm))))
  exact (CoherentNamed.conj_add first (Coherent.correctionName left)).trans
    (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects first.conj last
      (Coherent.correctionName left).conj (Coherent.correctionName right) localEq correction)

/-- Opposite slopes with conjugate axis corrections produce conjugate logarithm readings.

Both Cayley steps reflect their normalized rational arguments, regardless of the two base magnitudes. -/
def atSlope_conj {a b : Canonical} (ha : a ≠ 0) (hb : b ≠ 0) (left right : CoherentNamed)
    (ea : Equivalence.NamedEquivalent (Range.Name.named left.name) (Named.exact a))
    (eb : Equivalence.NamedEquivalent (Range.Name.named right.name) (Named.exact b))
    (correction : Equivalence.NamedEquivalent left.conj.name right.name)
    (t : Rational) (bounded : t ^ 2 ≤ 1) :
    Equivalence.NamedEquivalent (atSlope ha left ea t bounded).output.conj.name
      (atSlope hb right eb (-t) ((by ring1 : (-t) ^ 2 = t ^ 2).trans_le bounded)).output.name := by
  have opposite : (-t) ^ 2 ≤ 1 := (by ring1 : (-t) ^ 2 = t ^ 2).trans_le bounded
  by_cases zero : t = 0
  · subst t
    change Equivalence.NamedEquivalent (atSlope ha left ea 0 _).output.conj.name (atSlope hb right eb 0 _).output.name
    rw [atSlope_zero_output, atSlope_zero_output]
    refine conjugateOutput (atCorrection ha left ea) (atCorrection hb right eb) ?_ correction
    change (a⁻¹ * a).conj = b⁻¹ * b
    rw [Canonical.inv_mul_cancel a ha, Canonical.inv_mul_cancel b hb]
    rfl
  · have steps {z : Canonical} (hz : z ≠ 0) (c : CoherentNamed) (e) {s : Rational} (h : s ^ 2 ≤ 1) (nz : s ≠ 0) :
        atSlope hz c e s h = slopeSteps hz c e s h := by
      unfold atSlope
      split
      · contradiction
      · rfl
    rw [steps ha left ea bounded zero, steps hb right eb opposite (fun h => zero
      ((show t = - -t by ring1).trans ((congrArg Neg.neg h).trans (by decide : -(0 : Rational) = 0))))]
    unfold slopeSteps
    have reflect (s : Rational) : (slope s).conj = slope (-s) := rfl
    have half : -t / 2 = -(t / 2) := by change (-t) * _ = -(t * _); ring1
    apply conjugateOutput
    · change ((a * slope (t / 2))⁻¹ * (a * slope t)).conj = (b * slope (-t / 2))⁻¹ * (b * slope (-t))
      rw [normalized_step a _ _ ha (slope_nonzero _), normalized_step b _ _ hb (slope_nonzero _),
        Canonical.conj_mul, Canonical.conj_inv, reflect, reflect, half]
    · refine conjugateOutput _ _ ?_ ?_
      · change (a⁻¹ * (a * slope (t / 2))).conj = b⁻¹ * (b * slope (-t / 2))
        rw [← Gaussian.Basic.mul_assoc, Canonical.inv_mul_cancel a ha, ← Gaussian.Basic.mul_assoc,
          Canonical.inv_mul_cancel b hb, Gaussian.Basic.one_mul, Gaussian.Basic.one_mul, reflect, half]
      · exact correction

end Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.AnchoredChart
