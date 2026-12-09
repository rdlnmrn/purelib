module

import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Dynamics.Interval.Separation
public import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Sign
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive Li–Yorke schedules, approximate order bounds, and scrambled-pair contracts

Provides approximate real-order bounds `ApproxLe` for non-algebraic productive CCL channels,
constructive cotransitivity of strict real order, the public `ScrambledPair` certificate,
and synchronized block schedules for both the universal three-region refined graph and
fast monotone two-region `{A, B}` systems.
-/

public section
namespace Purelib.Dynamics.Interval.Chaos

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Equivalence.Observation (Request)
open Purelib.Dynamics.Interval (OrbitSeparation)
open Purelib.Dynamics.Interval.EndpointCover (Weak)

/-! ### Constructive approximate order bounds (`ApproxLe`) for productive CCL channels -/

set_option genInjectivity false in
/-- Persistent-state witness for an `ApproxLe` slack bound `x.re ≤ y.re + eps`. -/
structure ApproxLeWitness (a b : CoherentNamed) (eps : Rational) : Type 1 where
  /-- Persistent state of the left coherent channel. -/
  s1 : a.name.process.State
  /-- Persistent state of the right coherent channel. -/
  s2 : b.name.process.State
  /-- Persistence of both states and the real-part slack inequality. -/
  laws : PLift ((∀ {v : Canonical}, a.name.process.Possible s1 v → a.name.process.Possible a.name.state v) ∧
           (∀ {v : Canonical}, b.name.process.Possible s2 v → b.name.process.Possible b.name.state v) ∧
           ∀ {x y : Canonical}, a.name.process.Possible s1 x → b.name.process.Possible s2 y →
             x.re ≤ y.re + eps)

constructive_injectivity ApproxLeWitness

set_option genInjectivity false in
/-- Constructive non-strict order `a ≤ b` on arbitrary coherent channels without deciding `a < b ∨ a = b`:
for every positive rational slack `eps > 0`, persistent states guarantee `x.re ≤ y.re + eps`. -/
structure ApproxLe (a b : CoherentNamed) : Type 1 where
  /-- Given any slack `eps > 0`, produce persistent states bounding `x.re ≤ y.re + eps`. -/
  bound : (eps : Rational) → 0 < eps → ApproxLeWitness a b eps

constructive_injectivity ApproxLe

/-- Helper: `0 < g / 4` when `0 < g`. -/
theorem quarter_pos {g : Rational} (hg : 0 < g) : 0 < g / 4 :=
  div_pos_direct hg (by decide)

/-- Helper: `0 < g / 8` when `0 < g`. -/
theorem eighth_pos {g : Rational} (hg : 0 < g) : 0 < g / 8 :=
  div_pos_direct hg (by decide)

/-- Helper: `0 < g / 16` when `0 < g`. -/
theorem sixteenth_pos {g : Rational} (hg : 0 < g) : 0 < g / 16 :=
  div_pos_direct hg (by decide)

/-- Helper: `x / 2 + x / 2 = x` for rationals. -/
private theorem half_add_half (x : Rational) : x / 2 + x / 2 = x := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have h2 : ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) = 1 := by decide
  calc x * (2 : Rational)⁻¹ + x * (2 : Rational)⁻¹
      = x * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
    _ = x * 1 := by rw [h2]
    _ = x := by ring1

/-- Helper: `(2 * x) / 4 = x / 2` for rationals. -/
private theorem two_mul_div_four (x : Rational) : (2 * x) / 4 = x / 2 := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have h : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
  calc 2 * x * (4 : Rational)⁻¹ = x * (2 * (4 : Rational)⁻¹) := by ring1
    _ = x * (2 : Rational)⁻¹ := by rw [h]

/-- Helper: `g / 2 - g / 8 - g / 8 = g / 4` for rationals. -/
private theorem half_sub_two_eighths (g : Rational) : g / 2 + -(g / 8) - g / 8 = g / 4 := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
  have h : (2 : Rational)⁻¹ + -(8 : Rational)⁻¹ - (8 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
  calc g * (2 : Rational)⁻¹ + -(g * (8 : Rational)⁻¹) - g * (8 : Rational)⁻¹
      = g * ((2 : Rational)⁻¹ + -(8 : Rational)⁻¹ - (8 : Rational)⁻¹) := by ring1
    _ = g * (4 : Rational)⁻¹ := by rw [h]

/-- Helper: `g / 4 + g / 4 = g - (g / 8 + g / 8 + (g / 8 + g / 8))`. -/
private theorem quarter_add_quarter_eq (g : Rational) :
    g / 4 + g / 4 = g - (g / 8 + g / 8 + (g / 8 + g / 8)) := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have h : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ =
      1 - ((8 : Rational)⁻¹ + (8 : Rational)⁻¹ + ((8 : Rational)⁻¹ + (8 : Rational)⁻¹)) := by decide
  calc g * (4 : Rational)⁻¹ + g * (4 : Rational)⁻¹
      = g * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
    _ = g * (1 - ((8 : Rational)⁻¹ + (8 : Rational)⁻¹ + ((8 : Rational)⁻¹ + (8 : Rational)⁻¹))) := by rw [h]
    _ = g - (g * (8 : Rational)⁻¹ + g * (8 : Rational)⁻¹ + (g * (8 : Rational)⁻¹ + g * (8 : Rational)⁻¹)) := by
        ring1

/-- Helper: any two possible values at two refined states of the same coherent channel with
allowances `< t1, t2` satisfy `normSq (v1 - v2) ≤ 4 * (t1 + t2)`. -/
private theorem coherent_possible_close {ch : CoherentNamed} {s1 s2 : ch.name.process.State}
    {t1 t2 : Rational}
    (req1 : Request (ch.based s1) t1) (req2 : Request (ch.based s2) t2)
    {v1 v2 : Canonical}
    (h1 : ch.name.process.Possible req1.reading.state.source v1)
    (h2 : ch.name.process.Possible req2.reading.state.source v2) :
    Basic.normSq (v1 - v2) ≤ 4 * (t1 + t2) :=
  (ch.coherent.possible_close h1 h2).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct req1.allowance_lt.le req2.allowance_lt.le) (by decide))

/-- Helper: persistence of `req.reading.state.source` when `s` persists from `ch.name.state`. -/
private theorem request_persists {ch : CoherentNamed} {s : ch.name.process.State}
    (hs : ∀ {v : Canonical}, ch.name.process.Possible s v → ch.name.process.Possible ch.name.state v)
    {t : Rational} (req : Request (ch.based s) t)
    {v : Canonical} (hv : ch.name.process.Possible req.reading.state.source v) :
    ch.name.process.Possible ch.name.state v :=
  hs (req.reading.state.persists hv)

/-- Upgrade `Weak a b` (`Strict a b ⊕ NamedEquivalent a.name b.name`) to `ApproxLe a b`. -/
def ApproxLe.ofWeak {a b : CoherentNamed} (w : Weak a b) : ApproxLe a b :=
  match w with
  | .inl lt =>
    ⟨fun eps epsPos =>
      ⟨lt.firstState, lt.secondState, ⟨lt.firstPersists, lt.secondPersists, fun {x y} hx hy => by
        have hGap := lt.lower hx hy
        have hLe : x.re ≤ y.re := le_of_sub_nonneg_direct (lt.positive.le.trans hGap)
        have hAdd : y.re ≤ y.re + eps := by
          have h := add_le_add_direct (le_refl y.re) epsPos.le
          have e : y.re + 0 = y.re := by ring1
          rwa [e] at h
        exact hLe.trans hAdd⟩⟩⟩
  | .inr eq =>
    ⟨fun eps epsPos =>
      let twoEps : Rational := 2 * eps
      have twoEpsPos : 0 < twoEps := mul_pos_direct (by decide) epsPos
      let aligned := Strict.align a b a.name.state twoEps twoEpsPos eq
      let half : Rational := eps / 2
      have halfPos : 0 < half := div_pos_direct epsPos (by decide)
      let tgt : Rational := half ^ 2 / 8
      have tgtPos : 0 < tgt := div_pos_direct (pow_pos_direct halfPos 2) (by decide)
      let reqA := Request.build (a.based a.name.state) tgt tgtPos
      ⟨reqA.reading.state.source, aligned.targetRequest.reading.state,
        ⟨request_persists (fun hv => hv) reqA, aligned.targetPersists, fun {x y} hx hy => by
          have hSelf : Basic.normSq (x - aligned.sourceRequest.reading.value) ≤ half ^ 2 := by
            have h1 := coherent_possible_close reqA aligned.sourceRequest hx aligned.sourceRequest.reading.possible
            have hT : Strict.transportBudget twoEps ≤ tgt := by
              dsimp only [Strict.transportBudget, Strict.transportCost, tgt, twoEps, half]
              have hSq : 0 ≤ (eps / 2) ^ 2 := sq_nonneg_direct _
              rw [two_mul_div_four eps]
              have hInv : ((32 * 2 + 4 : Rational))⁻¹ ≤ (8 : Rational)⁻¹ := by decide
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
              exact mul_le_mul_of_nonneg_left_direct hInv hSq
            have h2 := h1.trans (mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (le_refl tgt) hT) (by decide))
            exact h2.trans (Bounds.Quarter.eight_eighths (half ^ 2)).le
          have hAl : Basic.normSq (aligned.sourceRequest.reading.value - y) ≤ half ^ 2 := by
            have h := aligned.close hy
            dsimp only [twoEps, half] at h ⊢
            rwa [two_mul_div_four eps] at h
          have d1 : x.re - aligned.sourceRequest.reading.value.re ≤ half :=
            (Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le
              ((Coordinates.re_sub_sq_le_basic_normSq _ _).trans hSelf)).2
          have d2 : aligned.sourceRequest.reading.value.re - y.re ≤ half :=
            (Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le
              ((Coordinates.re_sub_sq_le_basic_normSq _ _).trans hAl)).2
          have hSum := add_le_add_direct d1 d2
          have hShift := add_le_add_right_direct hSum y.re
          have eL : x.re - aligned.sourceRequest.reading.value.re +
              (aligned.sourceRequest.reading.value.re - y.re) + y.re = x.re := by ring1
          have eR : half + half + y.re = y.re + eps := by
            dsimp only [half]; rw [half_add_half eps]; ring1
          rw [eL, eR] at hShift
          exact hShift⟩⟩⟩

/-- Transport `ApproxLe` along an operational equivalence on the left channel. -/
def ApproxLe.replaceLeft {a a' b : CoherentNamed} (h : ApproxLe a b) (eq : NamedEquivalent a.name a'.name) :
    ApproxLe a' b :=
  ⟨fun eps epsPos =>
    let half : Rational := eps / 2
    have halfPos : 0 < half := div_pos_direct epsPos (by decide)
    let ⟨s1, s2, ⟨_, p2, hBnd⟩⟩ := h.bound half halfPos
    let twoEps : Rational := 2 * eps
    have twoEpsPos : 0 < twoEps := mul_pos_direct (by decide) epsPos
    let aligned := Strict.align a a' s1 twoEps twoEpsPos eq
    ⟨aligned.targetRequest.reading.state, s2, ⟨aligned.targetPersists, p2, fun {x' y} hx' hy => by
      have hSrc : a.name.process.Possible s1 aligned.sourceRequest.reading.value :=
        aligned.sourceRequest.reading.state.persists aligned.sourceRequest.reading.possible
      have h1 : aligned.sourceRequest.reading.value.re ≤ y.re + half := hBnd hSrc hy
      have hAl : Basic.normSq (aligned.sourceRequest.reading.value - x') ≤ half ^ 2 := by
        have hc := aligned.close hx'
        dsimp only [twoEps, half] at hc ⊢
        rwa [two_mul_div_four eps] at hc
      have hSq : (x'.re - aligned.sourceRequest.reading.value.re) ^ 2 ≤ half ^ 2 := by
        have hSym : (x'.re - aligned.sourceRequest.reading.value.re) ^ 2 =
            (aligned.sourceRequest.reading.value.re - x'.re) ^ 2 := by ring1
        rw [hSym]
        exact (Coordinates.re_sub_sq_le_basic_normSq _ _).trans hAl
      have d1 : x'.re - aligned.sourceRequest.reading.value.re ≤ half :=
        (Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le hSq).2
      have hSum := add_le_add_direct d1 h1
      have eL : x'.re - aligned.sourceRequest.reading.value.re + aligned.sourceRequest.reading.value.re =
          x'.re := by ring1
      have eR : half + (y.re + half) = y.re + eps := by
        calc half + (y.re + half) = y.re + (half + half) := by ring1
          _ = y.re + eps := by dsimp only [half]; rw [half_add_half eps]
      rw [eL, eR] at hSum
      exact hSum⟩⟩⟩

/-- Transport `ApproxLe` along an operational equivalence on the right channel. -/
def ApproxLe.replaceRight {a b b' : CoherentNamed} (h : ApproxLe a b) (eq : NamedEquivalent b.name b'.name) :
    ApproxLe a b' :=
  ⟨fun eps epsPos =>
    let half : Rational := eps / 2
    have halfPos : 0 < half := div_pos_direct epsPos (by decide)
    let ⟨s1, s2, ⟨p1, _, hBnd⟩⟩ := h.bound half halfPos
    let twoEps : Rational := 2 * eps
    have twoEpsPos : 0 < twoEps := mul_pos_direct (by decide) epsPos
    let aligned := Strict.align b b' s2 twoEps twoEpsPos eq
    ⟨s1, aligned.targetRequest.reading.state, ⟨p1, aligned.targetPersists, fun {x y'} hx hy' => by
      have hSrc : b.name.process.Possible s2 aligned.sourceRequest.reading.value :=
        aligned.sourceRequest.reading.state.persists aligned.sourceRequest.reading.possible
      have h1 : x.re ≤ aligned.sourceRequest.reading.value.re + half := hBnd hx hSrc
      have hAl : Basic.normSq (aligned.sourceRequest.reading.value - y') ≤ half ^ 2 := by
        have hc := aligned.close hy'
        dsimp only [twoEps, half] at hc ⊢
        rwa [two_mul_div_four eps] at hc
      have d1 : aligned.sourceRequest.reading.value.re - y'.re ≤ half :=
        (Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le
          ((Coordinates.re_sub_sq_le_basic_normSq _ _).trans hAl)).2
      have hA := add_le_add_right_direct d1 half
      have e1 : aligned.sourceRequest.reading.value.re - y'.re + half =
          aligned.sourceRequest.reading.value.re + half - y'.re := by ring1
      have e2 : half + half = eps := half_add_half eps
      rw [e1, e2] at hA
      have hB := (sub_le_sub_right_direct h1 y'.re).trans hA
      have hShift := add_le_add_right_direct hB y'.re
      have eL : x.re - y'.re + y'.re = x.re := by ring1
      have eR : eps + y'.re = y'.re + eps := by ring1
      rw [eL, eR] at hShift
      exact hShift⟩⟩⟩

/-- Combine `ApproxLe x a`, `Strict a b`, and `ApproxLe b y` into a strict order `Strict x y`
retaining at least `hAB.gap / 4` (without deciding equality at endpoints). -/
def strictOfApproxLe {x a b y : CoherentNamed}
    (hXA : ApproxLe x a) (hAB : Strict a b) (hBY : ApproxLe b y) :
    { s : Strict x y // hAB.gap / 4 ≤ s.gap } := by
  let g : Rational := hAB.gap
  have gPos : 0 < g := hAB.positive
  let eighth : Rational := g / 8
  have eighthPos : 0 < eighth := eighth_pos gPos
  let target : Rational := eighth ^ 2 / 8
  have targetPos : 0 < target := div_pos_direct (pow_pos_direct eighthPos 2) (by decide)
  let ⟨sx, sa1, ⟨px, _, bndXA⟩⟩ := hXA.bound eighth eighthPos
  let ⟨sb1, sy, ⟨_, py, bndBY⟩⟩ := hBY.bound eighth eighthPos
  let raA := Request.build (a.based hAB.firstState) target targetPos
  let raB := Request.build (a.based sa1) target targetPos
  let rbA := Request.build (b.based hAB.secondState) target targetPos
  let rbB := Request.build (b.based sb1) target targetPos
  have closeA := coherent_possible_close raB raA raB.reading.possible raA.reading.possible
  have closeB := coherent_possible_close rbA rbB rbA.reading.possible rbB.reading.possible
  have hFour : 4 * (target + target) = eighth ^ 2 := Bounds.Quarter.eight_eighths (eighth ^ 2)
  have diffA : raB.reading.value.re - raA.reading.value.re ≤ eighth :=
    (Bounds.Square.signed_bounds_of_sq_le_sq eighthPos.le
      ((Coordinates.re_sub_sq_le_basic_normSq _ _).trans (closeA.trans hFour.le))).2
  have diffB : rbA.reading.value.re - rbB.reading.value.re ≤ eighth :=
    (Bounds.Square.signed_bounds_of_sq_le_sq eighthPos.le
      ((Coordinates.re_sub_sq_le_basic_normSq _ _).trans (closeB.trans hFour.le))).2
  have hABRead : g ≤ rbA.reading.value.re - raA.reading.value.re :=
    hAB.lower (raA.reading.state.persists raA.reading.possible)
      (rbA.reading.state.persists rbA.reading.possible)
  have hRaB : a.name.process.Possible sa1 raB.reading.value :=
    raB.reading.state.persists raB.reading.possible
  have hRbB : b.name.process.Possible sb1 rbB.reading.value :=
    rbB.reading.state.persists rbB.reading.possible
  refine ⟨⟨sx, px, sy, py, g / 4, quarter_pos gPos, fun {vx vy} hx hy => ?_⟩, le_refl _⟩
  have h1 : vx.re ≤ raB.reading.value.re + eighth := bndXA hx hRaB
  have h2 : rbB.reading.value.re ≤ vy.re + eighth := bndBY hRbB hy
  have hSum1 : vx.re - raA.reading.value.re ≤ eighth + eighth := by
    have h := add_le_add_direct (sub_le_sub_right_direct h1 raB.reading.value.re) diffA
    have eL : vx.re - raB.reading.value.re + (raB.reading.value.re - raA.reading.value.re) =
        vx.re - raA.reading.value.re := by ring1
    have eR : raB.reading.value.re + eighth - raB.reading.value.re + eighth = eighth + eighth := by ring1
    rw [eL, eR] at h; exact h
  have hSum2 : rbA.reading.value.re - vy.re ≤ eighth + eighth := by
    have h := add_le_add_direct diffB (sub_le_sub_right_direct h2 vy.re)
    have eL : rbA.reading.value.re - rbB.reading.value.re + (rbB.reading.value.re - vy.re) =
        rbA.reading.value.re - vy.re := by ring1
    have eR : eighth + (vy.re + eighth - vy.re) = eighth + eighth := by ring1
    rw [eL, eR] at h; exact h
  have hSub := sub_le_sub_direct hABRead (add_le_add_direct hSum1 hSum2)
  have eR : rbA.reading.value.re - raA.reading.value.re -
      (vx.re - raA.reading.value.re + (rbA.reading.value.re - vy.re)) = vy.re - vx.re := by ring1
  have hQuarter : g / 4 ≤ g - (eighth + eighth + (eighth + eighth)) := by
    have hPos : 0 ≤ g / 4 := (quarter_pos gPos).le
    have hAdd := add_le_add_direct (le_refl (g / 4)) hPos
    have e1 : g / 4 + 0 = g / 4 := by ring1
    rw [e1, quarter_add_quarter_eq g] at hAdd; exact hAdd
  rw [eR] at hSub
  exact hQuarter.trans hSub

/-- Forward `OrbitSeparation x y` from `ApproxLe x a`, `Strict a b`, and `ApproxLe b y`. -/
def separationOfApproxLe {x a b y : CoherentNamed}
    (hXA : ApproxLe x a) (hAB : Strict a b) (hBY : ApproxLe b y) :
    { sep : OrbitSeparation x y // hAB.gap / 4 ≤ sep.gap } :=
  let ⟨s, hGap⟩ := strictOfApproxLe hXA hAB hBY
  ⟨⟨.inl s, Strict.paidReadings s, rfl⟩, hGap⟩

/-- Reverse `OrbitSeparation y x` from `ApproxLe x a`, `Strict a b`, and `ApproxLe b y`. -/
def separationOfApproxLeRev {x a b y : CoherentNamed}
    (hXA : ApproxLe x a) (hAB : Strict a b) (hBY : ApproxLe b y) :
    { sep : OrbitSeparation y x // hAB.gap / 4 ≤ sep.gap } :=
  let ⟨s, hGap⟩ := strictOfApproxLe hXA hAB hBY
  ⟨⟨.inr s, Strict.paidReadings s, rfl⟩, hGap⟩

/-- Constructive cotransitivity of strict real order on arbitrary coherent channels:
given `a < b` (`gap = g > 0`) and ANY coherent channel `z`, either `a < z` or `z < b`,
retaining at least `g / 4`! -/
def cotransitiveStrict {a b : CoherentNamed} (hAB : Strict a b) (z : CoherentNamed) :
    { s : Strict a z // hAB.gap / 4 ≤ s.gap } ⊕ { s : Strict z b // hAB.gap / 4 ≤ s.gap } := by
  let g : Rational := hAB.gap
  have gPos : 0 < g := hAB.positive
  let eighth : Rational := g / 8
  have eighthPos : 0 < eighth := eighth_pos gPos
  let target : Rational := eighth ^ 2 / 8
  have targetPos : 0 < target := div_pos_direct (pow_pos_direct eighthPos 2) (by decide)
  let ra := Request.build (a.based hAB.firstState) target targetPos
  let rb := Request.build (b.based hAB.secondState) target targetPos
  let rz := Request.build (z.based z.name.state) target targetPos
  have hFour : 4 * (target + target) = eighth ^ 2 := Bounds.Quarter.eight_eighths (eighth ^ 2)
  have hABRead : g ≤ rb.reading.value.re - ra.reading.value.re :=
    hAB.lower (ra.reading.state.persists ra.reading.possible)
      (rb.reading.state.persists rb.reading.possible)
  let mid : Rational := (ra.reading.value.re + rb.reading.value.re) / 2
  have zWithin : ∀ {v}, z.name.process.Possible rz.reading.state.source v →
      (v.re - rz.reading.value.re) ^ 2 ≤ eighth ^ 2 := fun {v} hv =>
    (Coordinates.re_sub_sq_le_basic_normSq _ _).trans
      ((coherent_possible_close rz rz hv rz.reading.possible).trans hFour.le)
  have aWithin : ∀ {v}, a.name.process.Possible ra.reading.state.source v →
      (v.re - ra.reading.value.re) ^ 2 ≤ eighth ^ 2 := fun {v} hv =>
    (Coordinates.re_sub_sq_le_basic_normSq _ _).trans
      ((coherent_possible_close ra ra hv ra.reading.possible).trans hFour.le)
  have bWithin : ∀ {v}, b.name.process.Possible rb.reading.state.source v →
      (v.re - rb.reading.value.re) ^ 2 ≤ eighth ^ 2 := fun {v} hv =>
    (Coordinates.re_sub_sq_le_basic_normSq _ _).trans
      ((coherent_possible_close rb rb hv rb.reading.possible).trans hFour.le)
  if hMid : mid ≤ rz.reading.value.re then
    refine .inl ⟨⟨ra.reading.state.source, request_persists hAB.firstPersists ra,
      rz.reading.state.source, request_persists (fun hv => hv) rz,
      g / 4, quarter_pos gPos, fun {va vz} hva hvz => ?_⟩, le_refl _⟩
    have haHi : va.re - ra.reading.value.re ≤ eighth :=
      (Bounds.Square.signed_bounds_of_sq_le_sq eighthPos.le (aWithin hva)).2
    have hzLo : -eighth ≤ vz.re - rz.reading.value.re :=
      (Bounds.Square.signed_bounds_of_sq_le_sq eighthPos.le (zWithin hvz)).1
    have hMidA : g / 2 ≤ mid - ra.reading.value.re := by
      have hHalf := mul_le_mul_of_nonneg_left_direct hABRead (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
      have eL : (2 : Rational)⁻¹ * g = g / 2 := by rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
      have eR : (2 : Rational)⁻¹ * (rb.reading.value.re - ra.reading.value.re) =
          mid - ra.reading.value.re := by
        dsimp only [mid]; rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
        calc (2 : Rational)⁻¹ * (rb.reading.value.re - ra.reading.value.re)
            = (ra.reading.value.re + rb.reading.value.re) * (2 : Rational)⁻¹ -
              ra.reading.value.re * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
          _ = (ra.reading.value.re + rb.reading.value.re) * (2 : Rational)⁻¹ - ra.reading.value.re := by
              rw [h2]; ring1
      rw [eL, eR] at hHalf; exact hHalf
    have hZRa : g / 2 ≤ rz.reading.value.re - ra.reading.value.re :=
      hMidA.trans (sub_le_sub_right_direct hMid ra.reading.value.re)
    have h1 := sub_le_sub_direct (add_le_add_direct hZRa hzLo) haHi
    have eL : g / 2 + -eighth - eighth = g / 4 := half_sub_two_eighths g
    have eR : rz.reading.value.re - ra.reading.value.re + (vz.re - rz.reading.value.re) -
        (va.re - ra.reading.value.re) = vz.re - va.re := by ring1
    rw [eL, eR] at h1; exact h1
  else
    have hZLtMid : rz.reading.value.re ≤ mid := (lt_of_not_ge hMid).le
    refine .inr ⟨⟨rz.reading.state.source, request_persists (fun hv => hv) rz,
      rb.reading.state.source, request_persists hAB.secondPersists rb,
      g / 4, quarter_pos gPos, fun {vz vb} hvz hvb => ?_⟩, le_refl _⟩
    have hzHi : vz.re - rz.reading.value.re ≤ eighth :=
      (Bounds.Square.signed_bounds_of_sq_le_sq eighthPos.le (zWithin hvz)).2
    have hbLo : -eighth ≤ vb.re - rb.reading.value.re :=
      (Bounds.Square.signed_bounds_of_sq_le_sq eighthPos.le (bWithin hvb)).1
    have hBMid : g / 2 ≤ rb.reading.value.re - mid := by
      have hHalf := mul_le_mul_of_nonneg_left_direct hABRead (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
      have eL : (2 : Rational)⁻¹ * g = g / 2 := by rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
      have eR : (2 : Rational)⁻¹ * (rb.reading.value.re - ra.reading.value.re) =
          rb.reading.value.re - mid := by
        dsimp only [mid]; rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
        calc (2 : Rational)⁻¹ * (rb.reading.value.re - ra.reading.value.re)
            = rb.reading.value.re * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) -
              (ra.reading.value.re + rb.reading.value.re) * (2 : Rational)⁻¹ := by ring1
          _ = rb.reading.value.re - (ra.reading.value.re + rb.reading.value.re) * (2 : Rational)⁻¹ := by
              rw [h2]; ring1
      rw [eL, eR] at hHalf; exact hHalf
    have hRbZ : g / 2 ≤ rb.reading.value.re - rz.reading.value.re :=
      hBMid.trans (sub_le_sub_left_direct hZLtMid rb.reading.value.re)
    have h1 := sub_le_sub_direct (add_le_add_direct hRbZ hbLo) hzHi
    have eL : g / 2 + -eighth - eighth = g / 4 := half_sub_two_eighths g
    have eR : rb.reading.value.re - rz.reading.value.re + (vb.re - rb.reading.value.re) -
        (vz.re - rz.reading.value.re) = vb.re - vz.re := by ring1
    rw [eL, eR] at h1; exact h1

/-! ### Public `ScrambledPair` certificate -/

set_option genInjectivity false in
/-- Convex-hull containment certificate for both channels of a scrambled pair. -/
structure ScrambledPairHull (first second : CoherentNamed) : Type 2 where
  /-- Lower convex-hull bound containing the pair. -/
  hullLower : CoherentNamed
  /-- Upper convex-hull bound containing the pair. -/
  hullUpper : CoherentNamed
  /-- `first` lies inside `[hullLower, hullUpper]`. -/
  firstInHull : ApproxLe hullLower first × ApproxLe first hullUpper
  /-- `second` lies inside `[hullLower, hullUpper]`. -/
  secondInHull : ApproxLe hullLower second × ApproxLe second hullUpper

constructive_injectivity ScrambledPairHull

set_option genInjectivity false in
/-- Uniform limsup separation certificate along an unbounded diverging iterate schedule. -/
structure LimsupSeparation (polynomial : CoefficientPolynomial)
    (first second : CoherentNamed) : Type 2 where
  /-- Uniform positive rational limsup separation threshold `δ > 0`. -/
  sepGap : Rational
  /-- Positivity of `sepGap`. -/
  sepGap_pos : 0 < sepGap
  /-- Unbounded schedule of diverging iterate times. -/
  divergeIndex : Nat → Nat
  /-- `divergeIndex k ≥ k` for every stage `k`. -/
  divergeIndex_ge : ∀ k, k ≤ divergeIndex k
  /-- Uniform `OrbitSeparation` with `gap ≥ sepGap` at every `divergeIndex k`. -/
  limsupSeparated : (k : Nat) →
    { sep : OrbitSeparation (iterateChannel polynomial (divergeIndex k) first)
        (iterateChannel polynomial (divergeIndex k) second) // sepGap ≤ sep.gap }

constructive_injectivity LimsupSeparation

set_option genInjectivity false in
/-- Effective liminf approach certificate via shared shrinking rational boxes. -/
structure LiminfApproach (polynomial : CoefficientPolynomial)
    (first second : CoherentNamed) : Type 2 where
  /-- Unbounded schedule of approaching iterate times. -/
  approachIndex : Nat → Nat
  /-- `approachIndex k ≥ k` for every stage `k`. -/
  approachIndex_ge : ∀ k, k ≤ approachIndex k
  /-- Shared shrinking rational box containing BOTH `P^[approachIndex k](first)` and
  `P^[approachIndex k](second)` at stage `k`. -/
  approachBox : Nat → Rat.Interval.Bounds
  /-- `P^[approachIndex k](first)` lies in `approachBox k`. -/
  firstInApproachBox : (k : Nat) →
    ApproxLe (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).lower))
      (iterateChannel polynomial (approachIndex k) first) ×
    ApproxLe (iterateChannel polynomial (approachIndex k) first)
      (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).upper))
  /-- `P^[approachIndex k](second)` lies in `approachBox k`. -/
  secondInApproachBox : (k : Nat) →
    ApproxLe (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).lower))
      (iterateChannel polynomial (approachIndex k) second) ×
    ApproxLe (iterateChannel polynomial (approachIndex k) second)
      (Coherence.exact (Gaussian.RationalEmbedding.realPoint (approachBox k).upper))
  /-- Effective liminf approach: for every rational `eps > 0`, returns an explicit threshold `K`
  such that for all `k ≥ K`, `approachBox k` has width `< eps`. -/
  liminfApproach : (eps : Rational) → 0 < eps →
    { K : Nat // ∀ k, K ≤ k → (approachBox k).upper - (approachBox k).lower < eps }

constructive_injectivity LiminfApproach

set_option genInjectivity false in
/-- Uniform asymptotic separation of both channels from every periodic orbit of any positive period. -/
structure PeriodicAvoidance (polynomial : CoefficientPolynomial)
    (first second : CoherentNamed) : Type 2 where
  /-- Uniform positive rational separation threshold from every periodic orbit. -/
  periodicSepGap : Rational
  /-- Positivity of `periodicSepGap`. -/
  periodicSepGap_pos : 0 < periodicSepGap
  /-- Constructive asymptotic separation of `first` from EVERY periodic point `z` of ANY
  positive period `p > 0` (real or complex): for every lower bound `m`, produces an explicit
  iterate `r ≥ m` with `OrbitSeparation (P^[r](first)) (P^[r](z))` having `gap ≥ periodicSepGap`. -/
  separatedFromPeriodic : (z : CoherentNamed) →
    (p : Nat) → 0 < p → NamedEquivalent (iterateChannel polynomial p z).name z.name →
    (m : Nat) →
    (r : { t : Nat // m ≤ t }) ×
    { sep : OrbitSeparation (iterateChannel polynomial r.val first)
        (iterateChannel polynomial r.val z) // periodicSepGap ≤ sep.gap }
  /-- Symmetric constructive asymptotic separation of `second` from EVERY periodic point `z` of
  ANY positive period `p > 0` (real or complex). -/
  secondSeparatedFromPeriodic : (z : CoherentNamed) →
    (p : Nat) → 0 < p → NamedEquivalent (iterateChannel polynomial p z).name z.name →
    (m : Nat) →
    (r : { t : Nat // m ≤ t }) ×
    { sep : OrbitSeparation (iterateChannel polynomial r.val second)
        (iterateChannel polynomial r.val z) // periodicSepGap ≤ sep.gap }

constructive_injectivity PeriodicAvoidance

set_option genInjectivity false in
/-- Constructive Li–Yorke scrambled pair of productive operationally real CCL channels
`(first, second)` for a rational polynomial `polynomial`, certifying:
1. Uniform limsup separation (`limsup`),
2. Effective liminf approach (`liminf`),
3. Uniform asymptotic separation of both `first` and `second` from EVERY periodic orbit `z`
   of ANY positive period `p > 0` (real or complex) (`periodic`). -/
structure ScrambledPair (polynomial : CoefficientPolynomial) : Type 2 where
  /-- First productive operationally real CCL channel of the scrambled pair. -/
  first : CoherentNamed
  /-- Second productive operationally real CCL channel of the scrambled pair. -/
  second : CoherentNamed
  /-- Operational realness of `first`. -/
  firstReal : NamedEquivalent first.name first.conj.name
  /-- Operational realness of `second`. -/
  secondReal : NamedEquivalent second.name second.conj.name
  /-- Convex-hull bounds containing both channels. -/
  hull : ScrambledPairHull first second
  /-- Uniform limsup separation along an unbounded diverging schedule. -/
  limsup : LimsupSeparation polynomial first second
  /-- Effective liminf approach via shared shrinking rational boxes. -/
  liminf : LiminfApproach polynomial first second
  /-- Uniform asymptotic separation of both channels from every periodic orbit. -/
  periodic : PeriodicAvoidance polynomial first second

constructive_injectivity ScrambledPair

/-! ### Synchronized 3-state `{0, 1, 2}` schedule (for universal three-cycle `Input`) -/

/-- Valid abstract transitions of the refined 3-region graph: `0 → 1, 0 → 2, 1 → 1, 1 → 2, 2 → 0`. -/
@[expose] def validEdge3 (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 0 && v == 2) || (u == 1 && v == 1) ||
    (u == 1 && v == 2) || (u == 2 && v == 0)

/-- Length-5 distinguishing block `0 → 2 → 0 → 1 → 2 → (0)`: visits `0` at offset `+2`. -/
@[expose] def block3Zero : List Nat := [0, 2, 0, 1, 2]

/-- Length-5 distinguishing block `0 → 1 → 2 → 0 → 2 → (0)`: visits `2` at offset `+2`. -/
@[expose] def block3One : List Nat := [0, 1, 2, 0, 2]

/-- Period-avoiding block `0 → 1^k → 2 → (0)` of exact length `k + 2`:
visits `0` at offset `0` and `2` at offset `k + 1`. -/
@[expose] def avoidBlock3 (k : Nat) : List Nat :=
  0 :: List.replicate k 1 ++ [2]

/-- Exact length of `avoidBlock3 k`. -/
theorem avoidBlock3_length (k : Nat) : (avoidBlock3 k).length = k + 2 := by
  unfold avoidBlock3
  rw [List.length_append, List.length_cons, List.length_replicate]
  change (k + 1) + 1 = k + 2
  omega0

/-- Exact synchronized length of stage `k` in the 3-state schedule:
`5` (contraction) + `5 * (k + 1)` (shared approach) + `5` (diverging bit) + `(k + 2)` (period avoidance). -/
@[expose] def stageLen3 (k : Nat) : Nat :=
  5 + 5 * (k + 1) + 5 + (k + 2)

/-- Starting time of stage `k` in the 3-state schedule. -/
@[expose] def stageStart3 : Nat → Nat
  | 0 => 0
  | k + 1 => stageStart3 k + stageLen3 k

/-- Approach evaluation index at stage `k` (`stageStart3 k + 5`). -/
@[expose] def approachIndex3 (k : Nat) : Nat := stageStart3 k + 5

/-- Diverging evaluation index at stage `k` (`stageStart3 k + 5 + 5 * (k + 1) + 2`). -/
@[expose] def divergeIndex3 (k : Nat) : Nat := stageStart3 k + 5 + 5 * (k + 1) + 2

/-- Period-avoidance start index at stage `k` (`stageStart3 k + 5 + 5 * (k + 1) + 5`). -/
@[expose] def avoidIndex3 (k : Nat) : Nat := stageStart3 k + 5 + 5 * (k + 1) + 5

/-- `k ≤ stageStart3 k` for every `k`. -/
theorem le_stageStart3 : (k : Nat) → k ≤ stageStart3 k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := le_stageStart3 k
    unfold stageStart3 stageLen3
    omega0

/-- `k ≤ approachIndex3 k` for every `k`. -/
theorem le_approachIndex3 (k : Nat) : k ≤ approachIndex3 k :=
  (le_stageStart3 k).trans (Nat.le_add_right _ _)

/-- `k ≤ divergeIndex3 k` for every `k`. -/
theorem le_divergeIndex3 (k : Nat) : k ≤ divergeIndex3 k :=
  (le_stageStart3 k).trans (by unfold divergeIndex3; omega0)

/-- `k ≤ avoidIndex3 k` for every `k`. -/
theorem le_avoidIndex3 (k : Nat) : k ≤ avoidIndex3 k :=
  (le_stageStart3 k).trans (by unfold avoidIndex3; omega0)

/-! ### Synchronized 2-state `{A, B}` schedule (for fast monotone `MonotoneABSystem`) -/

/-- Length-4 distinguishing `{A, B}` block `A B A B`: visits `A` (`false`) at offset `+2`. -/
@[expose] def abBlock0 : List Bool := [false, true, false, true]

/-- Length-4 distinguishing `{A, B}` block `A B B B`: visits `B` (`true`) at offset `+2`. -/
@[expose] def abBlock1 : List Bool := [false, true, true, true]

/-- Period-avoiding `{A, B}` block `A B^(k+1)` of exact length `k + 2`:
visits `A` (`false`) at offset `0` and `B` (`true`) at offset `k + 1`. -/
@[expose] def abAvoidBlock (k : Nat) : List Bool :=
  false :: List.replicate (k + 1) true

/-- Exact length of `abAvoidBlock k`. -/
theorem abAvoidBlock_length (k : Nat) : (abAvoidBlock k).length = k + 2 := by
  unfold abAvoidBlock
  rw [List.length_cons, List.length_replicate]

/-- Exact synchronized length of stage `k` in the 2-state `{A, B}` schedule:
`4` (contraction) + `4 * (k + 1)` (shared approach) + `4` (diverging bit) + `(k + 2)` (period avoidance). -/
@[expose] def abStageLen (k : Nat) : Nat :=
  4 + 4 * (k + 1) + 4 + (k + 2)

/-- Starting time of stage `k` in the 2-state `{A, B}` schedule. -/
@[expose] def abStageStart : Nat → Nat
  | 0 => 0
  | k + 1 => abStageStart k + abStageLen k

/-- Approach evaluation index at stage `k` (`abStageStart k + 4`). -/
@[expose] def abApproachIndex (k : Nat) : Nat := abStageStart k + 4

/-- Diverging evaluation index at stage `k` (`abStageStart k + 4 + 4 * (k + 1) + 2`). -/
@[expose] def abDivergeIndex (k : Nat) : Nat := abStageStart k + 4 + 4 * (k + 1) + 2

/-- Period-avoidance start index at stage `k` (`abStageStart k + 4 + 4 * (k + 1) + 4`). -/
@[expose] def abAvoidIndex (k : Nat) : Nat := abStageStart k + 4 + 4 * (k + 1) + 4

/-- `k ≤ abStageStart k` for every `k`. -/
theorem le_abStageStart : (k : Nat) → k ≤ abStageStart k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := le_abStageStart k
    unfold abStageStart abStageLen
    omega0

/-- `k ≤ abApproachIndex k` for every `k`. -/
theorem le_abApproachIndex (k : Nat) : k ≤ abApproachIndex k :=
  (le_abStageStart k).trans (Nat.le_add_right _ _)

/-- `k ≤ abDivergeIndex k` for every `k`. -/
theorem le_abDivergeIndex (k : Nat) : k ≤ abDivergeIndex k :=
  (le_abStageStart k).trans (by unfold abDivergeIndex; omega0)

/-- `k ≤ abAvoidIndex k` for every `k`. -/
theorem le_abAvoidIndex (k : Nat) : k ≤ abAvoidIndex k :=
  (le_abStageStart k).trans (by unfold abAvoidIndex; omega0)

end Purelib.Dynamics.Interval.Chaos
end
