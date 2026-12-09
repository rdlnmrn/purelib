module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Interval.Entropy.PrimitiveWords
public import Purelib.Dynamics.Rational.BracketCycle
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Literal-rational topological entropy lower bounds

Constructs explicit finite families of literal rational numbers `q_i ∈ ℚ`
that are `(k, δ)`-separated under a rational polynomial `P ∈ ℚ[X]` with
cardinality `≥ fib (k + 2)` (certifying `3 ^ k ≤ 2 ^ k * card`, i.e.
positive topological entropy `h_top ≥ log(3/2)` entirely in `ℚ`), starting
from any disjoint rational Fibonacci cover or strict rational three-cycle
covering, and instantiated concretely on `P(x) = x² - 29/16`.
-/

public section

namespace Purelib.Dynamics.Rational.Entropy

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Interval.Entropy
  (fib fibWords fibWords_length fibWords_word_length fibWords_noAdjA
   fibWords_distinct noAdjA three_pow_le_two_pow_fib
   prependAll prependAll_length prependAll_get
   list_getElem_append_left list_getElem_append_right)
open Purelib.Dynamics.Rational.BracketCycle
  (absDiff absDiff_comm absDiff_nonneg linearLipschitz absDiff_eval_le
   one_le_linearLipschitz)
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.PeriodThree
  (RatThreeCover quad29Over16)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-! ### Rational helpers -/

/-- Exact rational midpoint `(I.lower + I.upper) / 2` of a closed interval `I`. -/
@[expose] def intervalMidpoint (I : Interval.Bounds) : Rational :=
  (I.lower + I.upper) / 2

/-- The midpoint of `I` lies in `I`. -/
theorem intervalMidpoint_contains (I : Interval.Bounds) :
    I.Contains (intervalMidpoint I) := by
  have h2pos : (0 : Rational) < 2 := by decide
  have h2ne : (2 : Rational) ≠ 0 := by decide
  constructor
  · by_cases h : I.lower ≤ intervalMidpoint I
    · exact h
    · exfalso
      have hlt : intervalMidpoint I < I.lower := lt_of_not_ge h
      have h2 := Arithmetic.mul_lt_mul_of_pos_right_direct hlt h2pos
      unfold intervalMidpoint at h2
      rw [Fraction.Field.div_mul_cancel_of_ne _ 2 h2ne] at h2
      have hle : I.lower * 2 ≤ I.lower + I.upper := by
        have h3 := Arithmetic.add_le_add_direct (le_refl I.lower) I.valid
        have hl : I.lower + I.lower = I.lower * 2 := by ring1
        rw [hl] at h3; exact h3
      exact lt_irrefl _ (lt_of_lt_of_le h2 hle)
  · by_cases h : intervalMidpoint I ≤ I.upper
    · exact h
    · exfalso
      have hlt : I.upper < intervalMidpoint I := lt_of_not_ge h
      have h2 := Arithmetic.mul_lt_mul_of_pos_right_direct hlt h2pos
      unfold intervalMidpoint at h2
      rw [Fraction.Field.div_mul_cancel_of_ne _ 2 h2ne] at h2
      have hle : I.lower + I.upper ≤ I.upper * 2 := by
        have h3 := Arithmetic.add_le_add_direct I.valid (le_refl I.upper)
        have hr : I.upper + I.upper = I.upper * 2 := by ring1
        rw [hr] at h3; exact h3
      exact lt_irrefl _ (lt_of_le_of_lt hle h2)

/-- If two intervals are strictly separated by `I.upper + g ≤ J.lower`, then every `x ∈ I`
and `y ∈ J` satisfy `g ≤ absDiff x y`. -/
theorem gap_le_absDiff_of_left_right {I J : Interval.Bounds} {g x y : Rational}
    (hSep : I.upper + g ≤ J.lower) (hx : I.Contains x) (hy : J.Contains y) :
    g ≤ absDiff x y := by
  have hxg : x + g ≤ y := (Arithmetic.add_le_add_right_direct hx.2 g).trans (hSep.trans hy.1)
  have hsub : g ≤ y - x := by
    have h := Arithmetic.add_le_add_right_direct hxg (-x)
    have hl : x + g + -x = g := by ring1
    have hr : y + -x = y - x := by ring1
    rw [hl, hr] at h; exact h
  have hle : y - x ≤ absDiff x y := by
    rw [absDiff_comm]; exact BracketCycle.sub_le_absDiff y x
  exact hsub.trans hle

/-! ### Literal-rational `(k, δ)`-separated families -/

set_option genInjectivity false in
/-- A finite `(k, delta)`-separated family of literal rational numbers in `hull` under `P`. -/
structure RatSeparatedFamily (P : CoordinatePolynomial) (hull : Interval.Bounds)
    (k : Nat) (delta : Rational) where
  /-- The separation threshold is strictly positive. -/
  deltaPos : 0 < delta
  /-- The literal rational sample points. -/
  points : List Rational
  /-- Every point lies in `hull`. -/
  inHull : ∀ i (hi : i < points.length), hull.Contains (points[i]'hi)
  /-- Any two distinct points separate by at least `delta` within time `t ≤ k`. -/
  separated : ∀ i j (hi : i < points.length) (hj : j < points.length), i ≠ j →
    ∃ t : Nat, t ≤ k ∧
      delta ≤ absDiff ((iterPoly P t).eval (points[i]'hi)) ((iterPoly P t).eval (points[j]'hj))

constructive_injectivity RatSeparatedFamily

/-! ### Disjoint rational Fibonacci covers and strict three-cycle covers -/

set_option genInjectivity false in
/-- Non-degeneracy and ambient-hull refinement laws for disjoint regions `regA` and `regB`. -/
structure RatRegionGeometry (regA regB hull : Interval.Bounds) : Prop where
  /-- `regA` has strictly positive width. -/
  widthA_pos : 0 < regA.width
  /-- `regB` has strictly positive width. -/
  widthB_pos : 0 < regB.width
  /-- `regA` refines `hull`. -/
  refA : regA.Refines hull
  /-- `regB` refines `hull`. -/
  refB : regB.Refines hull

set_option genInjectivity false in
/-- Oriented rational covering edges for the Fibonacci graph `A → B`, `B → A`, `B → B`. -/
structure RatFibonacciEdges (P : CoordinatePolynomial) (regA regB : Interval.Bounds) where
  /-- Covering orientation for `A → B`. -/
  oAB : Orientation
  /-- Covering orientation for `B → A`. -/
  oBA : Orientation
  /-- Covering orientation for `B → B`. -/
  oBB : Orientation
  /-- `regA` covers `regB`. -/
  coverAB : RatCover P oAB regA regB
  /-- `regB` covers `regA`. -/
  coverBA : RatCover P oBA regB regA
  /-- `regB` covers `regB`. -/
  coverBB : RatCover P oBB regB regB

constructive_injectivity RatFibonacciEdges

set_option genInjectivity false in
/-- Two strictly disjoint closed rational intervals `regA`, `regB` inside `hull` forming
a rational Fibonacci transition graph `A → B`, `B → A`, `B → B`. -/
structure RatFibonacciCover (P : CoordinatePolynomial) where
  /-- Region `A` (`false`). -/
  regA : Interval.Bounds
  /-- Region `B` (`true`). -/
  regB : Interval.Bounds
  /-- Ambient bounding interval containing both `regA` and `regB`. -/
  hull : Interval.Bounds
  /-- Positivity of widths and containment of `regA` and `regB` inside `hull`. -/
  geometry : RatRegionGeometry regA regB hull
  /-- Explicit positive separation gap between `regA` and `regB`. -/
  gap : Rational
  /-- Strict positivity of `gap`. -/
  gapPos : 0 < gap
  /-- Any point of `regA` and any point of `regB` are at least `gap` apart. -/
  disjoint : ∀ {x y : Rational}, regA.Contains x → regB.Contains y → gap ≤ absDiff x y
  /-- Oriented Fibonacci covering edges `A → B`, `B → A`, and `B → B`. -/
  edges : RatFibonacciEdges P regA regB

constructive_injectivity RatFibonacciCover

/-- Build a `RatFibonacciCover P` when `regA` lies strictly to the left of `regB`. -/
@[expose] def RatFibonacciCover.ofLeftRight {P : CoordinatePolynomial}
    (regA regB : Interval.Bounds)
    (hwA : 0 < regA.width) (hwB : 0 < regB.width) (hAB : regA.upper < regB.lower)
    {oAB oBA oBB : Orientation}
    (cAB : RatCover P oAB regA regB) (cBA : RatCover P oBA regB regA)
    (cBB : RatCover P oBB regB regB) : RatFibonacciCover P :=
  have hHullValid : regA.lower ≤ regB.upper :=
    regA.valid.trans (hAB.le.trans regB.valid)
  { regA := regA
    regB := regB
    hull := ⟨regA.lower, regB.upper, hHullValid⟩
    geometry :=
      { widthA_pos := hwA
        widthB_pos := hwB
        refA := ⟨le_rfl, hAB.le.trans regB.valid⟩
        refB := ⟨regA.valid.trans hAB.le, le_rfl⟩ }
    gap := regB.lower - regA.upper
    gapPos := Arithmetic.sub_pos_direct hAB
    disjoint := fun hx hy =>
      gap_le_absDiff_of_left_right (by
        have h : regA.upper + (regB.lower - regA.upper) = regB.lower := by ring1
        rw [h]) hx hy
    edges :=
      { oAB := oAB
        oBA := oBA
        oBB := oBB
        coverAB := cAB
        coverBA := cBA
        coverBB := cBB } }

/-- Build a `RatFibonacciCover P` when `regB` lies strictly to the left of `regA`. -/
@[expose] def RatFibonacciCover.ofRightLeft {P : CoordinatePolynomial}
    (regA regB : Interval.Bounds)
    (hwA : 0 < regA.width) (hwB : 0 < regB.width) (hBA : regB.upper < regA.lower)
    {oAB oBA oBB : Orientation}
    (cAB : RatCover P oAB regA regB) (cBA : RatCover P oBA regB regA)
    (cBB : RatCover P oBB regB regB) : RatFibonacciCover P :=
  have hHullValid : regB.lower ≤ regA.upper :=
    regB.valid.trans (hBA.le.trans regA.valid)
  { regA := regA
    regB := regB
    hull := ⟨regB.lower, regA.upper, hHullValid⟩
    geometry :=
      { widthA_pos := hwA
        widthB_pos := hwB
        refA := ⟨regB.valid.trans hBA.le, le_rfl⟩
        refB := ⟨le_rfl, hBA.le.trans regA.valid⟩ }
    gap := regA.lower - regB.upper
    gapPos := Arithmetic.sub_pos_direct hBA
    disjoint := fun hx hy => by
      rw [absDiff_comm]
      exact gap_le_absDiff_of_left_right (by
        have h : regB.upper + (regA.lower - regB.upper) = regA.lower := by ring1
        rw [h]) hy hx
    edges :=
      { oAB := oAB
        oBA := oBA
        oBB := oBB
        coverAB := cAB
        coverBA := cBA
        coverBB := cBB } }

set_option genInjectivity false in
/-- Strict rational three-cycle covering: `a < b < c` in `ℚ` with
`P(a) ≤ b`, strict `c < P(b)`, and `P(c) ≤ a`.

The single strict inequality `c < P(b)` allows carving out strictly disjoint
subintervals `[a, b - ε]` and `[b + ε, c]` forming a `RatFibonacciCover P`. -/
structure StrictRatThreeCover (P : CoordinatePolynomial) where
  /-- Left rational endpoint `a`. -/
  a : Rational
  /-- Middle rational endpoint `b`. -/
  b : Rational
  /-- Right rational endpoint `c`. -/
  c : Rational
  /-- Strict ordering `a < b`. -/
  hab : a < b
  /-- Strict ordering `b < c`. -/
  hbc : b < c
  /-- Endpoint bound `P(a) ≤ b`. -/
  hPa : P.eval a ≤ b
  /-- Strict peak bound `c < P(b)`. -/
  hPb : c < P.eval b
  /-- Endpoint bound `P(c) ≤ a`. -/
  hPc : P.eval c ≤ a

constructive_injectivity StrictRatThreeCover

/-- Underlying weak `RatThreeCover P` of a `StrictRatThreeCover P`. -/
@[expose] def StrictRatThreeCover.toThreeCover {P : CoordinatePolynomial}
    (stc : StrictRatThreeCover P) : RatThreeCover P :=
  { a := stc.a, b := stc.b, c := stc.c
    hab := stc.hab, hbc := stc.hbc
    hPa := stc.hPa, hPb := stc.hPb.le, hPc := stc.hPc }

/-- Carve a disjoint `RatFibonacciCover P` out of any `StrictRatThreeCover P`
using a single rational Lipschitz cushion around `b`. -/
def StrictRatThreeCover.toFibonacciCover {P : CoordinatePolynomial}
    (stc : StrictRatThreeCover P) : RatFibonacciCover P := by
  let D : Interval.Bounds := ⟨stc.a, stc.c, (stc.hab.trans stc.hbc).le⟩
  let L := linearLipschitz P D
  have hL1 : 1 ≤ L := one_le_linearLipschitz P D
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hL1
  have hbaPos : 0 < stc.b - stc.a := Arithmetic.sub_pos_direct stc.hab
  have hcbPos : 0 < stc.c - stc.b := Arithmetic.sub_pos_direct stc.hbc
  have hPkPos : 0 < P.eval stc.b - stc.c := Arithmetic.sub_pos_direct stc.hPb
  have h4pos : (0 : Rational) < 4 := by decide
  have h2Lpos : 0 < 2 * L := Arithmetic.mul_pos_direct (by decide) hLpos
  let eps : Rational := min (min ((stc.b - stc.a) / 4) ((stc.c - stc.b) / 4))
    ((P.eval stc.b - stc.c) / (2 * L))
  have hEpsPos : 0 < eps := Basic.lt_min
    (Basic.lt_min (Field.div_pos_direct hbaPos h4pos) (Field.div_pos_direct hcbPos h4pos))
    (Field.div_pos_direct hPkPos h2Lpos)
  have hdiv4_lt : ∀ {w : Rational}, 0 < w → w / 4 < w := fun {w} hw => by
    have h4ne : (4 : Rational) ≠ 0 := by decide
    have hmul : (w / 4) * 4 < w * 4 := by
      have hl : (w / 4) * 4 = w := by
        rw [ExplicitField.div_eq_mul_inv]
        calc
          w * (4 : Rational)⁻¹ * 4 = w * (4 * (4 : Rational)⁻¹) := by ring1
          _ = w * 1 := by rw [ExplicitField.mul_inv_cancel (4 : Rational) h4ne]
          _ = w := by ring1
      rw [hl]
      have h14 : (1 : Rational) < 4 := by decide
      have h := Arithmetic.mul_lt_mul_of_pos_left_direct hw h14
      have hl1 : w * 1 = w := by ring1
      rw [hl1] at h; exact h
    by_cases hle : w ≤ w / 4
    · exfalso
      exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle h4pos.le) hmul)
    · exact lt_of_not_ge hle
  have hEpsLtBA : eps < stc.b - stc.a :=
    lt_of_le_of_lt ((Basic.min_le_left _ _).trans (Basic.min_le_left _ _)) (hdiv4_lt hbaPos)
  have hEpsLtCB : eps < stc.c - stc.b :=
    lt_of_le_of_lt ((Basic.min_le_left _ _).trans (Basic.min_le_right _ _)) (hdiv4_lt hcbPos)
  have haLtBm : stc.a < stc.b - eps := by
    have h := Arithmetic.add_lt_add_right_direct hEpsLtBA (stc.a - eps)
    have hl : eps + (stc.a - eps) = stc.a := by ring1
    have hr : stc.b - stc.a + (stc.a - eps) = stc.b - eps := by ring1
    rw [hl, hr] at h; exact h
  have hBpLtC : stc.b + eps < stc.c := by
    have h := Arithmetic.add_lt_add_right_direct hEpsLtCB stc.b
    have hl : eps + stc.b = stc.b + eps := by ring1
    have hr : stc.c - stc.b + stc.b = stc.c := by ring1
    rw [hl, hr] at h; exact h
  have hBmLtBp : stc.b - eps < stc.b + eps := by
    have h2e : 0 < 2 * eps := Arithmetic.mul_pos_direct (by decide) hEpsPos
    have h := Arithmetic.add_lt_add_left_direct h2e (stc.b - eps)
    have hl : stc.b - eps + 0 = stc.b - eps := by ring1
    have hr : stc.b - eps + 2 * eps = stc.b + eps := by ring1
    rw [hl, hr] at h; exact h
  have hLEpsLe : L * eps ≤ P.eval stc.b - stc.c := by
    have h1 : eps ≤ (P.eval stc.b - stc.c) / (2 * L) := Basic.min_le_right _ _
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 h2Lpos.le
    have h2Lne : 2 * L ≠ 0 := ne_of_gt h2Lpos
    have hr : 2 * L * ((P.eval stc.b - stc.c) / (2 * L)) = P.eval stc.b - stc.c := by
      rw [ExplicitField.div_eq_mul_inv]
      calc
        2 * L * ((P.eval stc.b - stc.c) * (2 * L)⁻¹)
            = (2 * L * (2 * L)⁻¹) * (P.eval stc.b - stc.c) := by ring1
        _ = 1 * (P.eval stc.b - stc.c) := by
              rw [ExplicitField.mul_inv_cancel (2 * L) h2Lne]
        _ = P.eval stc.b - stc.c := by ring1
    rw [hr] at h2
    have hLe : L * eps ≤ 2 * L * eps := by
      have h12 : (1 : Rational) ≤ 2 := by decide
      have h3 := Arithmetic.mul_le_mul_of_nonneg_right_direct h12
        (Arithmetic.mul_pos_direct hLpos hEpsPos).le
      have hl : 1 * (L * eps) = L * eps := by ring1
      have hr2 : 2 * (L * eps) = 2 * L * eps := by ring1
      rw [hl, hr2] at h3; exact h3
    exact hLe.trans h2
  have hBmInD : D.Contains (stc.b - eps) :=
    ⟨haLtBm.le, (hBmLtBp.trans hBpLtC).le⟩
  have hBpInD : D.Contains (stc.b + eps) :=
    ⟨(haLtBm.trans hBmLtBp).le, hBpLtC.le⟩
  have hBInD : D.Contains stc.b := ⟨stc.hab.le, stc.hbc.le⟩
  have hPBmGeC : stc.c ≤ P.eval (stc.b - eps) := by
    have hlip := absDiff_eval_le P D hBInD hBmInD
    have hAbs : absDiff stc.b (stc.b - eps) = eps := by
      rw [absDiff_comm]; unfold absDiff
      have hle : stc.b - eps ≤ stc.b := by
        have h := Arithmetic.add_le_add_direct (le_refl (stc.b - eps)) hEpsPos.le
        have hl : stc.b - eps + 0 = stc.b - eps := by ring1
        have hr : stc.b - eps + eps = stc.b := by ring1
        rw [hl, hr] at h; exact h
      rw [ite_eq_left hle]; ring1
    rw [hAbs] at hlip
    have hdiff := (BracketCycle.sub_le_absDiff (P.eval stc.b) (P.eval (stc.b - eps))).trans
      (hlip.trans hLEpsLe)
    have h := Arithmetic.add_le_add_right_direct hdiff (P.eval (stc.b - eps) + stc.c - P.eval stc.b)
    have hl : P.eval stc.b - P.eval (stc.b - eps) + (P.eval (stc.b - eps) + stc.c - P.eval stc.b) =
        stc.c := by ring1
    have hr : P.eval stc.b - stc.c + (P.eval (stc.b - eps) + stc.c - P.eval stc.b) =
        P.eval (stc.b - eps) := by ring1
    rw [hl, hr] at h; exact h
  have hPBpGeC : stc.c ≤ P.eval (stc.b + eps) := by
    have hlip := absDiff_eval_le P D hBInD hBpInD
    have hAbs : absDiff stc.b (stc.b + eps) = eps := by
      unfold absDiff
      have hle : stc.b ≤ stc.b + eps := by
        have h := Arithmetic.add_le_add_direct (le_refl stc.b) hEpsPos.le
        have hl : stc.b + 0 = stc.b := by ring1
        rw [hl] at h; exact h
      rw [ite_eq_left hle]; ring1
    rw [hAbs] at hlip
    have hdiff := (BracketCycle.sub_le_absDiff (P.eval stc.b) (P.eval (stc.b + eps))).trans
      (hlip.trans hLEpsLe)
    have h := Arithmetic.add_le_add_right_direct hdiff (P.eval (stc.b + eps) + stc.c - P.eval stc.b)
    have hl : P.eval stc.b - P.eval (stc.b + eps) + (P.eval (stc.b + eps) + stc.c - P.eval stc.b) =
        stc.c := by ring1
    have hr : P.eval stc.b - stc.c + (P.eval (stc.b + eps) + stc.c - P.eval stc.b) =
        P.eval (stc.b + eps) := by ring1
    rw [hl, hr] at h; exact h
  let regA : Interval.Bounds := ⟨stc.a, stc.b - eps, haLtBm.le⟩
  let regB : Interval.Bounds := ⟨stc.b + eps, stc.c, hBpLtC.le⟩
  have hBLtBp : stc.b ≤ stc.b + eps := by
    have h := Arithmetic.add_le_add_direct (le_refl stc.b) hEpsPos.le
    have hl : stc.b + 0 = stc.b := by ring1
    rw [hl] at h; exact h
  exact RatFibonacciCover.ofLeftRight regA regB
    (Arithmetic.sub_pos_direct haLtBm)
    (Arithmetic.sub_pos_direct hBpLtC)
    hBmLtBp
    (oAB := .inc) (oBA := .dec) (oBB := .dec)
    ⟨stc.hPa.trans hBLtBp, hPBmGeC⟩
    ⟨stc.hPc, (hBmLtBp.trans hBpLtC).le.trans hPBpGeC⟩
    ⟨stc.hPc.trans (stc.hab.le.trans hBLtBp), hPBpGeC⟩

/-! ### Pulling back admissible Fibonacci words to literal rational sample points -/

/-- Select `regA` for `false` and `regB` for `true`. -/
@[expose] def RatFibonacciCover.regionOf {P : CoordinatePolynomial}
    (fc : RatFibonacciCover P) (b : Bool) : Interval.Bounds :=
  if b then fc.regB else fc.regA

/-- Construct a `CoverChain` of length `w.length` ending at `regB` whose `t`-th region
equals `fc.regionOf (w[t])` for every `t < w.length`. -/
private def chainOfWord {P : CoordinatePolynomial} (fc : RatFibonacciCover P) :
    (w : List Bool) → (hne : w ≠ []) → noAdjA w = true →
    Σ o : Orientation, CoverChain P w.length (fc.regionOf (w.head hne)) fc.regB o
  | [], hne, _ => (hne rfl).elim
  | [false], _, _ => ⟨fc.edges.oAB, .single fc.geometry.widthA_pos fc.edges.coverAB⟩
  | [true], _, _ => ⟨fc.edges.oBB, .single fc.geometry.widthB_pos fc.edges.coverBB⟩
  | false :: false :: _, _, hAdj => by nomatch hAdj
  | false :: true :: rest, _, hAdj =>
      let ⟨oTail, chTail⟩ := chainOfWord fc (true :: rest) (by intro h; nomatch h) hAdj
      ⟨fc.edges.oAB.mul oTail, .cons fc.geometry.widthA_pos fc.edges.coverAB chTail⟩
  | true :: false :: rest, _, hAdj =>
      let ⟨oTail, chTail⟩ := chainOfWord fc (false :: rest) (by intro h; nomatch h) hAdj
      ⟨fc.edges.oBA.mul oTail, .cons fc.geometry.widthB_pos fc.edges.coverBA chTail⟩
  | true :: true :: rest, _, hAdj =>
      let ⟨oTail, chTail⟩ := chainOfWord fc (true :: rest) (by intro h; nomatch h) hAdj
      ⟨fc.edges.oBB.mul oTail, .cons fc.geometry.widthB_pos fc.edges.coverBB chTail⟩

/-- The `t`-th region of `chainOfWord fc w` equals `fc.regionOf (w[t])` for all `t < w.length`. -/
private theorem chainOfWord_region {P : CoordinatePolynomial} (fc : RatFibonacciCover P) :
    ∀ (w : List Bool) (hne : w ≠ []) (hAdj : noAdjA w = true) (t : Nat) (ht : t < w.length),
      (chainOfWord fc w hne hAdj).2.region t = fc.regionOf (w[t]'ht)
  | [], hne, _, _, _ => (hne rfl).elim
  | [false], _, _, 0, _ => rfl
  | [false], _, _, _ + 1, ht => by dsimp only [List.length] at ht; omega0
  | [true], _, _, 0, _ => rfl
  | [true], _, _, _ + 1, ht => by dsimp only [List.length] at ht; omega0
  | false :: false :: _, _, hAdj, _, _ => by nomatch hAdj
  | false :: true :: rest, _, hAdj, 0, _ => rfl
  | false :: true :: rest, _, hAdj, t + 1, ht =>
      chainOfWord_region fc (true :: rest) (by intro h; nomatch h) hAdj t (Nat.lt_of_succ_lt_succ ht)
  | true :: false :: rest, _, hAdj, 0, _ => rfl
  | true :: false :: rest, _, hAdj, t + 1, ht =>
      chainOfWord_region fc (false :: rest) (by intro h; nomatch h) hAdj t (Nat.lt_of_succ_lt_succ ht)
  | true :: true :: rest, _, hAdj, 0, _ => rfl
  | true :: true :: rest, _, hAdj, t + 1, ht =>
      chainOfWord_region fc (true :: rest) (by intro h; nomatch h) hAdj t (Nat.lt_of_succ_lt_succ ht)

/-- Construct a single literal rational point `q ∈ fc.hull` following an admissible word `w`
at every time `t < w.length`. -/
def pointOfWord {P : CoordinatePolynomial} (fc : RatFibonacciCover P)
    (w : List Bool) (hne : w ≠ []) (hAdj : noAdjA w = true) :
    { q : Rational // fc.hull.Contains q ∧
        ∀ (t : Nat) (ht : t < w.length), (fc.regionOf (w[t]'ht)).Contains ((iterPoly P t).eval q) } :=
  let ch := chainOfWord fc w hne hAdj
  let K := middleHalf fc.regB fc.geometry.widthB_pos
  let pb := pullbackWalk ch.2 K (middleHalf_interior fc.regB fc.geometry.widthB_pos)
  let q := intervalMidpoint pb.sub
  have hqSub : pb.sub.Contains q := intervalMidpoint_contains pb.sub
  have hqStart : (fc.regionOf (w.head hne)).Contains q :=
    ⟨pb.interior.1.le.trans hqSub.1, hqSub.2.trans pb.interior.2.2.le⟩
  have hqHull : fc.hull.Contains q := by
    cases h : w.head hne with
    | false =>
        rw [h] at hqStart
        exact ⟨fc.geometry.refA.1.trans hqStart.1, hqStart.2.trans fc.geometry.refA.2⟩
    | true =>
        rw [h] at hqStart
        exact ⟨fc.geometry.refB.1.trans hqStart.1, hqStart.2.trans fc.geometry.refB.2⟩
  ⟨q, hqHull, fun t ht => by
    have hm := pb.mapsInto q hqSub t ht.le
    rw [chainOfWord_region fc w hne hAdj t ht] at hm
    exact ⟨hm.1.le, hm.2.le⟩⟩

/-- Two unequal lists of the same length differ at some explicit index `t`. -/
private theorem exists_diff_index :
    ∀ (l1 l2 : List Bool), l1.length = l2.length → l1 ≠ l2 →
      ∃ (t : Nat) (h1 : t < l1.length) (h2 : t < l2.length), l1[t]'h1 ≠ l2[t]'h2
  | [], [], _, hne => (hne rfl).elim
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen
  | a :: xs, b :: ys, hlen, hne => by
      by_cases hab : a = b
      · subst hab
        have hTailNe : xs ≠ ys := fun h => hne (congrArg (a :: ·) h)
        have hTailLen : xs.length = ys.length := Nat.succ.inj hlen
        obtain ⟨t, h1, h2, hDiff⟩ := exists_diff_index xs ys hTailLen hTailNe
        exact ⟨t + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, hDiff⟩
      · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hab⟩

/-- Build the list of rational points for a list of nonempty admissible words. -/
private def pointsOfWords {P : CoordinatePolynomial} (fc : RatFibonacciCover P) :
    (ws : List (List Bool)) →
    (∀ i (hi : i < ws.length), ws[i]'hi ≠ [] ∧ noAdjA (ws[i]'hi) = true) →
    List Rational
  | [], _ => []
  | w :: rest, h =>
      let h0 := h 0 (Nat.zero_lt_succ _)
      (pointOfWord fc w h0.1 h0.2).1 ::
        pointsOfWords fc rest (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

private theorem pointsOfWords_length {P : CoordinatePolynomial} (fc : RatFibonacciCover P) :
    ∀ (ws : List (List Bool))
      (h : ∀ i (hi : i < ws.length), ws[i]'hi ≠ [] ∧ noAdjA (ws[i]'hi) = true),
      (pointsOfWords fc ws h).length = ws.length
  | [], _ => rfl
  | _ :: rest, _ => congrArg Nat.succ (pointsOfWords_length fc rest _)

private theorem pointsOfWords_get {P : CoordinatePolynomial} (fc : RatFibonacciCover P) :
    ∀ (ws : List (List Bool))
      (h : ∀ i (hi : i < ws.length), ws[i]'hi ≠ [] ∧ noAdjA (ws[i]'hi) = true)
      (i : Nat) (hi : i < ws.length),
      (pointsOfWords fc ws h)[i]'(by rw [pointsOfWords_length]; exact hi) =
        (pointOfWord fc (ws[i]'hi) (h i hi).1 (h i hi).2).1
  | [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, h, i + 1, hi =>
      pointsOfWords_get fc rest (fun j hj => h (j + 1) (Nat.succ_lt_succ hj)) i
        (Nat.lt_of_succ_lt_succ hi)

/-- **Purely Rational Topological Entropy Lower Bound (Fibonacci Shift):**
From any disjoint `RatFibonacciCover P` and any horizon `k : Nat`, constructs a
`RatSeparatedFamily P fc.hull k fc.gap` of **literal rational numbers** of exact
cardinality `fib (k + 2)`. -/
def fibonacciSeparatedFamily {P : CoordinatePolynomial}
    (fc : RatFibonacciCover P) (k : Nat) :
    RatSeparatedFamily P fc.hull k fc.gap :=
  match k with
  | 0 =>
      let q := intervalMidpoint fc.regB
      have hqB : fc.regB.Contains q := intervalMidpoint_contains fc.regB
      have hqH : fc.hull.Contains q := ⟨fc.geometry.refB.1.trans hqB.1, hqB.2.trans fc.geometry.refB.2⟩
      { deltaPos := fc.gapPos
        points := [q]
        inHull := fun i hi => by
          have hi0 : i = 0 := by dsimp only [List.length] at hi; omega0
          subst hi0; exact hqH
        separated := fun i j hi hj hne =>
          False.elim (hne (by dsimp only [List.length] at hi hj; omega0)) }
  | k' + 1 =>
      let ws := fibWords (k' + 1)
      have hValid : ∀ i (hi : i < ws.length), ws[i]'hi ≠ [] ∧ noAdjA (ws[i]'hi) = true :=
        fun i hi =>
          ⟨(fun hEmpty => by
            have hlen := fibWords_word_length (k' + 1) i hi
            rw [hEmpty] at hlen; nomatch hlen),
           fibWords_noAdjA (k' + 1) i hi⟩
      let pts := pointsOfWords fc ws hValid
      have hLen : pts.length = ws.length := pointsOfWords_length fc ws hValid
      { deltaPos := fc.gapPos
        points := pts
        inHull := fun i hi => by
          have hi' : i < ws.length := hLen ▸ hi
          have hEq := pointsOfWords_get fc ws hValid i hi'
          change pts[i]'hi = _ at hEq
          rw [hEq]
          exact (pointOfWord fc (ws[i]'hi') (hValid i hi').1 (hValid i hi').2).2.1
        separated := fun i j hi hj hne => by
          have hi' : i < ws.length := hLen ▸ hi
          have hj' : j < ws.length := hLen ▸ hj
          have hWne : ws[i]'hi' ≠ ws[j]'hj' := by
            by_cases hlt : i < j
            · exact fibWords_distinct (k' + 1) i j hi' hj' hlt
            · exact fun hEq =>
                fibWords_distinct (k' + 1) j i hj' hi'
                  (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)) hEq.symm
          have hLenI : (ws[i]'hi').length = k' + 1 := fibWords_word_length (k' + 1) i hi'
          have hLenJ : (ws[j]'hj').length = k' + 1 := fibWords_word_length (k' + 1) j hj'
          obtain ⟨t, ht1, ht2, hDiff⟩ := exists_diff_index _ _ (hLenI.trans hLenJ.symm) hWne
          have hEqI := pointsOfWords_get fc ws hValid i hi'
          have hEqJ := pointsOfWords_get fc ws hValid j hj'
          change pts[i]'hi = _ at hEqI
          change pts[j]'hj = _ at hEqJ
          have hVisitI := (pointOfWord fc (ws[i]'hi') (hValid i hi').1 (hValid i hi').2).2.2 t ht1
          have hVisitJ := (pointOfWord fc (ws[j]'hj') (hValid j hj').1 (hValid j hj').2).2.2 t ht2
          rw [← hEqI] at hVisitI
          rw [← hEqJ] at hVisitJ
          refine ⟨t, (hLenI ▸ ht1).le, ?_⟩
          cases hbi : (ws[i]'hi')[t]'ht1 with
          | false =>
              cases hbj : (ws[j]'hj')[t]'ht2 with
              | false => exact (hDiff (hbi.trans hbj.symm)).elim
              | true =>
                  rw [hbi] at hVisitI; rw [hbj] at hVisitJ
                  exact fc.disjoint hVisitI hVisitJ
          | true =>
              cases hbj : (ws[j]'hj')[t]'ht2 with
              | false =>
                  rw [hbi] at hVisitI; rw [hbj] at hVisitJ
                  rw [absDiff_comm]
                  exact fc.disjoint hVisitJ hVisitI
              | true => exact (hDiff (hbi.trans hbj.symm)).elim }

/-- Exact cardinality `(fibonacciSeparatedFamily fc k).points.length = fib (k + 2)`. -/
theorem fibonacciSeparatedFamily_length {P : CoordinatePolynomial}
    (fc : RatFibonacciCover P) (k : Nat) :
    (fibonacciSeparatedFamily fc k).points.length = fib (k + 2) := by
  cases k with
  | zero => rfl
  | succ k' =>
      dsimp only [fibonacciSeparatedFamily]
      rw [pointsOfWords_length, fibWords_length]

/-- Constructive exponential growth bound `3 ^ k ≤ 2 ^ k * card` (`h_top ≥ log(3/2)`)
for `fibonacciSeparatedFamily`. -/
theorem fibonacciSeparatedFamily_exp_bound {P : CoordinatePolynomial}
    (fc : RatFibonacciCover P) (k : Nat) :
    3 ^ k ≤ 2 ^ k * (fibonacciSeparatedFamily fc k).points.length := by
  rw [fibonacciSeparatedFamily_length]
  exact three_pow_le_two_pow_fib k

/-- **Strict Rational Period-Three Entropy Lower Bound:**
Any `StrictRatThreeCover P` produces a literal-rational `(k, δ)`-separated family
of cardinality `fib (k + 2)` with `3 ^ k ≤ 2 ^ k * card` for every `k : Nat`. -/
def strictThreeCover_separatedFamily {P : CoordinatePolynomial}
    (stc : StrictRatThreeCover P) (k : Nat) :
    RatSeparatedFamily P stc.toFibonacciCover.hull k stc.toFibonacciCover.gap :=
  fibonacciSeparatedFamily stc.toFibonacciCover k

/-- Exact Fibonacci cardinality for `strictThreeCover_separatedFamily`. -/
theorem strictThreeCover_separatedFamily_length {P : CoordinatePolynomial}
    (stc : StrictRatThreeCover P) (k : Nat) :
    (strictThreeCover_separatedFamily stc k).points.length = fib (k + 2) :=
  fibonacciSeparatedFamily_length stc.toFibonacciCover k

/-! ### Full 2-branch rational horseshoe (`2 ^ (k + 1)` separated points, `h_top ≥ log 2`) -/

set_option genInjectivity false in
/-- Disjoint two-branch rational horseshoe cover: a `RatFibonacciCover P` that additionally
covers `regA → regA`, realizing the full 2-shift (`2 ^ (k + 1)` separated points at horizon `k`). -/
structure RatHorseshoeCover (P : CoordinatePolynomial) where
  /-- Underlying disjoint Fibonacci cover (`A → B`, `B → A`, `B → B`). -/
  toFib : RatFibonacciCover P
  /-- Orientation of the extra self-covering `A → A`. -/
  oAA : Orientation
  /-- Rational covering `A → A`. -/
  coverAA : RatCover P oAA toFib.regA toFib.regA

constructive_injectivity RatHorseshoeCover

/-- Build a `RatHorseshoeCover P` from disjoint left-right intervals `regA < regB`
covering both `regA` and `regB` from each branch. -/
@[expose] def RatHorseshoeCover.ofLeftRight {P : CoordinatePolynomial}
    (regA regB : Interval.Bounds)
    (hwA : 0 < regA.width) (hwB : 0 < regB.width) (hAB : regA.upper < regB.lower)
    {oAA oAB oBA oBB : Orientation}
    (cAA : RatCover P oAA regA regA) (cAB : RatCover P oAB regA regB)
    (cBA : RatCover P oBA regB regA) (cBB : RatCover P oBB regB regB) :
    RatHorseshoeCover P :=
  { toFib := RatFibonacciCover.ofLeftRight regA regB hwA hwB hAB cAB cBA cBB
    oAA := oAA
    coverAA := cAA }

/-- All binary words of length `n` (`2 ^ n` distinct words). -/
private def allBoolWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => prependAll [false] (allBoolWords n) ++ prependAll [true] (allBoolWords n)

private theorem allBoolWords_length : ∀ n : Nat, (allBoolWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [allBoolWords]
      rw [List.length_append, prependAll_length, prependAll_length, allBoolWords_length n,
        Nat.pow_succ, Nat.mul_succ, Nat.mul_one]

private theorem allBoolWords_word_length :
    ∀ (n i : Nat) (hi : i < (allBoolWords n).length), ((allBoolWords n)[i]'hi).length = n
  | 0, i, hi => by
      have hi0 : i = 0 := by dsimp only [allBoolWords, List.length] at hi; omega0
      subst hi0; rfl
  | n + 1, i, hi => by
      dsimp only [allBoolWords] at hi ⊢
      let half := prependAll [false] (allBoolWords n)
      have hHalf : half.length = (allBoolWords n).length := prependAll_length _ _
      by_cases hlt : i < half.length
      · rw [list_getElem_append_left _ _ i hlt hi]
        have hiL : i < (allBoolWords n).length := hHalf ▸ hlt
        rw [prependAll_get [false] (allBoolWords n) i hiL]
        exact congrArg Nat.succ (allBoolWords_word_length n i hiL)
      · have hge : half.length ≤ i := Nat.le_of_not_lt hlt
        have hSub : i - half.length < (allBoolWords n).length := by
          rw [List.length_append, prependAll_length, prependAll_length] at hi
          omega0
        have hSubR : i - half.length < (prependAll [true] (allBoolWords n)).length := by
          rw [prependAll_length [true]]; exact hSub
        rw [list_getElem_append_right _ _ i hge hi hSubR]
        rw [prependAll_get [true] (allBoolWords n) (i - half.length) hSub]
        exact congrArg Nat.succ (allBoolWords_word_length n (i - half.length) hSub)

private theorem allBoolWords_distinct :
    ∀ (n i j : Nat) (hi : i < (allBoolWords n).length) (hj : j < (allBoolWords n).length),
      i < j → (allBoolWords n)[i]'hi ≠ (allBoolWords n)[j]'hj
  | 0, i, j, hi, hj, hlt => by
      dsimp only [allBoolWords, List.length] at hi hj; omega0
  | n + 1, i, j, hi, hj, hlt => by
      dsimp only [allBoolWords] at hi hj ⊢
      let half := prependAll [false] (allBoolWords n)
      have hHalf : half.length = (allBoolWords n).length := prependAll_length _ _
      by_cases hiL : i < half.length <;> by_cases hjL : j < half.length
      · rw [list_getElem_append_left _ _ i hiL hi, list_getElem_append_left _ _ j hjL hj]
        have hi' : i < (allBoolWords n).length := hHalf ▸ hiL
        have hj' : j < (allBoolWords n).length := hHalf ▸ hjL
        rw [prependAll_get [false] (allBoolWords n) i hi',
            prependAll_get [false] (allBoolWords n) j hj']
        intro hEq
        exact allBoolWords_distinct n i j hi' hj' hlt (List.cons.inj hEq).2
      · have hi' : i < (allBoolWords n).length := hHalf ▸ hiL
        have hjR : j - half.length < (allBoolWords n).length := by
          rw [List.length_append, prependAll_length, prependAll_length] at hj; omega0
        have hjR' : j - half.length < (prependAll [true] (allBoolWords n)).length := by
          rw [prependAll_length [true]]; exact hjR
        rw [list_getElem_append_left _ _ i hiL hi,
            list_getElem_append_right _ _ j (Nat.le_of_not_lt hjL) hj hjR']
        rw [prependAll_get [false] (allBoolWords n) i hi',
            prependAll_get [true] (allBoolWords n) (j - half.length) hjR]
        intro hEq
        nomatch (List.cons.inj hEq).1
      · omega0
      · have hiR : i - half.length < (allBoolWords n).length := by
          rw [List.length_append, prependAll_length, prependAll_length] at hi; omega0
        have hjR : j - half.length < (allBoolWords n).length := by
          rw [List.length_append, prependAll_length, prependAll_length] at hj; omega0
        have hiR' : i - half.length < (prependAll [true] (allBoolWords n)).length := by
          rw [prependAll_length [true]]; exact hiR
        have hjR' : j - half.length < (prependAll [true] (allBoolWords n)).length := by
          rw [prependAll_length [true]]; exact hjR
        rw [list_getElem_append_right _ _ i (Nat.le_of_not_lt hiL) hi hiR',
            list_getElem_append_right _ _ j (Nat.le_of_not_lt hjL) hj hjR']
        rw [prependAll_get [true] (allBoolWords n) (i - half.length) hiR,
            prependAll_get [true] (allBoolWords n) (j - half.length) hjR]
        intro hEq
        exact allBoolWords_distinct n (i - half.length) (j - half.length) hiR hjR (by omega0)
          (List.cons.inj hEq).2

private def chainOfHorseshoeWord {P : CoordinatePolynomial} (hc : RatHorseshoeCover P) :
    (w : List Bool) → (hne : w ≠ []) →
    Σ o : Orientation, CoverChain P w.length (hc.toFib.regionOf (w.head hne)) hc.toFib.regB o
  | [], hne => (hne rfl).elim
  | [false], _ => ⟨hc.toFib.edges.oAB, .single hc.toFib.geometry.widthA_pos hc.toFib.edges.coverAB⟩
  | [true], _ => ⟨hc.toFib.edges.oBB, .single hc.toFib.geometry.widthB_pos hc.toFib.edges.coverBB⟩
  | false :: false :: rest, _ =>
      let ⟨oTail, chTail⟩ := chainOfHorseshoeWord hc (false :: rest) (by intro h; nomatch h)
      ⟨hc.oAA.mul oTail, .cons hc.toFib.geometry.widthA_pos hc.coverAA chTail⟩
  | false :: true :: rest, _ =>
      let ⟨oTail, chTail⟩ := chainOfHorseshoeWord hc (true :: rest) (by intro h; nomatch h)
      ⟨hc.toFib.edges.oAB.mul oTail, .cons hc.toFib.geometry.widthA_pos hc.toFib.edges.coverAB chTail⟩
  | true :: false :: rest, _ =>
      let ⟨oTail, chTail⟩ := chainOfHorseshoeWord hc (false :: rest) (by intro h; nomatch h)
      ⟨hc.toFib.edges.oBA.mul oTail, .cons hc.toFib.geometry.widthB_pos hc.toFib.edges.coverBA chTail⟩
  | true :: true :: rest, _ =>
      let ⟨oTail, chTail⟩ := chainOfHorseshoeWord hc (true :: rest) (by intro h; nomatch h)
      ⟨hc.toFib.edges.oBB.mul oTail, .cons hc.toFib.geometry.widthB_pos hc.toFib.edges.coverBB chTail⟩

private theorem chainOfHorseshoeWord_region {P : CoordinatePolynomial} (hc : RatHorseshoeCover P) :
    ∀ (w : List Bool) (hne : w ≠ []) (t : Nat) (ht : t < w.length),
      (chainOfHorseshoeWord hc w hne).2.region t = hc.toFib.regionOf (w[t]'ht)
  | [], hne, _, _ => (hne rfl).elim
  | [false], _, 0, _ => rfl
  | [false], _, _ + 1, ht => by dsimp only [List.length] at ht; omega0
  | [true], _, 0, _ => rfl
  | [true], _, _ + 1, ht => by dsimp only [List.length] at ht; omega0
  | false :: false :: rest, _, 0, _ => rfl
  | false :: false :: rest, _, t + 1, ht =>
      chainOfHorseshoeWord_region hc (false :: rest) (by intro h; nomatch h) t (Nat.lt_of_succ_lt_succ ht)
  | false :: true :: rest, _, 0, _ => rfl
  | false :: true :: rest, _, t + 1, ht =>
      chainOfHorseshoeWord_region hc (true :: rest) (by intro h; nomatch h) t (Nat.lt_of_succ_lt_succ ht)
  | true :: false :: rest, _, 0, _ => rfl
  | true :: false :: rest, _, t + 1, ht =>
      chainOfHorseshoeWord_region hc (false :: rest) (by intro h; nomatch h) t (Nat.lt_of_succ_lt_succ ht)
  | true :: true :: rest, _, 0, _ => rfl
  | true :: true :: rest, _, t + 1, ht =>
      chainOfHorseshoeWord_region hc (true :: rest) (by intro h; nomatch h) t (Nat.lt_of_succ_lt_succ ht)

/-- Construct a single literal rational point `q ∈ hc.toFib.hull` following any nonempty
binary itinerary `w` at every time `t < w.length`. -/
def pointOfHorseshoeWord {P : CoordinatePolynomial} (hc : RatHorseshoeCover P)
    (w : List Bool) (hne : w ≠ []) :
    { q : Rational // hc.toFib.hull.Contains q ∧
        ∀ (t : Nat) (ht : t < w.length), (hc.toFib.regionOf (w[t]'ht)).Contains ((iterPoly P t).eval q) } :=
  let ch := chainOfHorseshoeWord hc w hne
  let K := middleHalf hc.toFib.regB hc.toFib.geometry.widthB_pos
  let pb := pullbackWalk ch.2 K (middleHalf_interior hc.toFib.regB hc.toFib.geometry.widthB_pos)
  let q := intervalMidpoint pb.sub
  have hqSub : pb.sub.Contains q := intervalMidpoint_contains pb.sub
  have hqStart : (hc.toFib.regionOf (w.head hne)).Contains q :=
    ⟨pb.interior.1.le.trans hqSub.1, hqSub.2.trans pb.interior.2.2.le⟩
  have hqHull : hc.toFib.hull.Contains q := by
    cases h : w.head hne with
    | false =>
        rw [h] at hqStart
        exact ⟨hc.toFib.geometry.refA.1.trans hqStart.1, hqStart.2.trans hc.toFib.geometry.refA.2⟩
    | true =>
        rw [h] at hqStart
        exact ⟨hc.toFib.geometry.refB.1.trans hqStart.1, hqStart.2.trans hc.toFib.geometry.refB.2⟩
  ⟨q, hqHull, fun t ht => by
    have hm := pb.mapsInto q hqSub t ht.le
    rw [chainOfHorseshoeWord_region hc w hne t ht] at hm
    exact ⟨hm.1.le, hm.2.le⟩⟩

private def pointsOfHorseshoeWords {P : CoordinatePolynomial} (hc : RatHorseshoeCover P) :
    (ws : List (List Bool)) → (∀ i (hi : i < ws.length), ws[i]'hi ≠ []) → List Rational
  | [], _ => []
  | w :: rest, h =>
      (pointOfHorseshoeWord hc w (h 0 (Nat.zero_lt_succ _))).1 ::
        pointsOfHorseshoeWords hc rest (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

private theorem pointsOfHorseshoeWords_length {P : CoordinatePolynomial} (hc : RatHorseshoeCover P) :
    ∀ (ws : List (List Bool)) (h : ∀ i (hi : i < ws.length), ws[i]'hi ≠ []),
      (pointsOfHorseshoeWords hc ws h).length = ws.length
  | [], _ => rfl
  | _ :: rest, _ => congrArg Nat.succ (pointsOfHorseshoeWords_length hc rest _)

private theorem pointsOfHorseshoeWords_get {P : CoordinatePolynomial} (hc : RatHorseshoeCover P) :
    ∀ (ws : List (List Bool)) (h : ∀ i (hi : i < ws.length), ws[i]'hi ≠ [])
      (i : Nat) (hi : i < ws.length),
      (pointsOfHorseshoeWords hc ws h)[i]'(by rw [pointsOfHorseshoeWords_length]; exact hi) =
        (pointOfHorseshoeWord hc (ws[i]'hi) (h i hi)).1
  | [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, h, i + 1, hi =>
      pointsOfHorseshoeWords_get hc rest (fun j hj => h (j + 1) (Nat.succ_lt_succ hj)) i
        (Nat.lt_of_succ_lt_succ hi)

/-- **Purely Rational 2-Branch Horseshoe Entropy Theorem (`h_top ≥ log 2`):**
From any disjoint `RatHorseshoeCover P` and horizon `k : Nat`, constructs a
`RatSeparatedFamily P hc.toFib.hull k hc.toFib.gap` of **literal rational numbers** of
exact cardinality `2 ^ (k + 1)`. -/
def horseshoeSeparatedFamily {P : CoordinatePolynomial}
    (hc : RatHorseshoeCover P) (k : Nat) :
    RatSeparatedFamily P hc.toFib.hull k hc.toFib.gap :=
  let ws := allBoolWords (k + 1)
  have hValid : ∀ i (hi : i < ws.length), ws[i]'hi ≠ [] := fun i hi hEmpty => by
    have hlen := allBoolWords_word_length (k + 1) i hi
    rw [hEmpty] at hlen; nomatch hlen
  let pts := pointsOfHorseshoeWords hc ws hValid
  have hLen : pts.length = ws.length := pointsOfHorseshoeWords_length hc ws hValid
  { deltaPos := hc.toFib.gapPos
    points := pts
    inHull := fun i hi => by
      have hi' : i < ws.length := hLen ▸ hi
      have hEq := pointsOfHorseshoeWords_get hc ws hValid i hi'
      change pts[i]'hi = _ at hEq
      rw [hEq]
      exact (pointOfHorseshoeWord hc (ws[i]'hi') (hValid i hi')).2.1
    separated := fun i j hi hj hne => by
      have hi' : i < ws.length := hLen ▸ hi
      have hj' : j < ws.length := hLen ▸ hj
      have hWne : ws[i]'hi' ≠ ws[j]'hj' := by
        by_cases hlt : i < j
        · exact allBoolWords_distinct (k + 1) i j hi' hj' hlt
        · exact fun hEq =>
            allBoolWords_distinct (k + 1) j i hj' hi'
              (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)) hEq.symm
      have hLenI : (ws[i]'hi').length = k + 1 := allBoolWords_word_length (k + 1) i hi'
      have hLenJ : (ws[j]'hj').length = k + 1 := allBoolWords_word_length (k + 1) j hj'
      obtain ⟨t, ht1, ht2, hDiff⟩ := exists_diff_index _ _ (hLenI.trans hLenJ.symm) hWne
      have hEqI := pointsOfHorseshoeWords_get hc ws hValid i hi'
      have hEqJ := pointsOfHorseshoeWords_get hc ws hValid j hj'
      change pts[i]'hi = _ at hEqI
      change pts[j]'hj = _ at hEqJ
      have hVisitI := (pointOfHorseshoeWord hc (ws[i]'hi') (hValid i hi')).2.2 t ht1
      have hVisitJ := (pointOfHorseshoeWord hc (ws[j]'hj') (hValid j hj')).2.2 t ht2
      rw [← hEqI] at hVisitI
      rw [← hEqJ] at hVisitJ
      refine ⟨t, by have : t < k + 1 := hLenI ▸ ht1; omega0, ?_⟩
      cases hbi : (ws[i]'hi')[t]'ht1 with
      | false =>
          cases hbj : (ws[j]'hj')[t]'ht2 with
          | false => exact (hDiff (hbi.trans hbj.symm)).elim
          | true =>
              rw [hbi] at hVisitI; rw [hbj] at hVisitJ
              exact hc.toFib.disjoint hVisitI hVisitJ
      | true =>
          cases hbj : (ws[j]'hj')[t]'ht2 with
          | false =>
              rw [hbi] at hVisitI; rw [hbj] at hVisitJ
              rw [absDiff_comm]
              exact hc.toFib.disjoint hVisitJ hVisitI
          | true => exact (hDiff (hbi.trans hbj.symm)).elim }

/-- Exact cardinality `(horseshoeSeparatedFamily hc k).points.length = 2 ^ (k + 1)`. -/
theorem horseshoeSeparatedFamily_length {P : CoordinatePolynomial}
    (hc : RatHorseshoeCover P) (k : Nat) :
    (horseshoeSeparatedFamily hc k).points.length = 2 ^ (k + 1) := by
  dsimp only [horseshoeSeparatedFamily]
  rw [pointsOfHorseshoeWords_length, allBoolWords_length]

/-! ### Concrete instantiation on `P(x) = x² - 29/16` -/

/-- Exact disjoint rational Fibonacci horseshoe for `P(x) = x² - 29/16` with
`regB = [-7/4, -1/4]`, `regA = [0, 5/4]`, and separation gap `1/4`. -/
def quad29Over16_fibCover : RatFibonacciCover quad29Over16 :=
  RatFibonacciCover.ofRightLeft
    ⟨0, 5 / 4, by decide⟩
    ⟨-7 / 4, -1 / 4, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    (oAB := .inc) (oBA := .dec) (oBB := .dec)
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩

/-- Literal-rational `(k, 1/4)`-separated family of cardinality `fib (k + 2)` for
`P(x) = x² - 29/16` inside `[-7/4, 5/4]`. -/
def quad29Over16_separatedFamily (k : Nat) :
    RatSeparatedFamily quad29Over16 quad29Over16_fibCover.hull k quad29Over16_fibCover.gap :=
  fibonacciSeparatedFamily quad29Over16_fibCover k

/-- Exact Fibonacci count for `quad29Over16_separatedFamily k`. -/
theorem quad29Over16_separatedFamily_length (k : Nat) :
    (quad29Over16_separatedFamily k).points.length = fib (k + 2) :=
  fibonacciSeparatedFamily_length quad29Over16_fibCover k

end Purelib.Dynamics.Rational.Entropy

end
