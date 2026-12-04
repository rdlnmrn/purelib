module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Polynomial.Dense.Rational.Sign.Interval.Inverse

/-!
# Finite inverse brackets over original covers

The original cover determines the recursive cache family. Its cells need
no new observations. At a straddled original cut, a retained polynomial
inverse bracket supplies genuine whole-image half-plane evidence. Original
vectors retain all midpoint work, and one larger-root parameter modulus
serves every recursive query. Neither independent scan is replaced.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Cover.Inverse

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign
open Purelib.Polynomial.Dense.Rational.Sign.Interval

set_option genInjectivity false in
/-- The original observation, tolerance, state vector and half-plane at one actual source cut.

This nominal structure introduces no second history or path record.
Its original vector length is the computed sufficient depth for the same
initial bracket and supplied larger-root slope. The final half-plane is
indexed by that vector's actual newest image interval.
-/
structure BracketData {edge : PolynomialEdge} {polynomial : CoordinatePolynomial}
    {cut : Rational} (slope : Rational) (initial : Bracket polynomial.eval cut) where
  /-- Read the same retained original observation at this source cut. -/
  observation : Pair Rational (1 : Rational)
  /-- Read the original tolerance used by the retained state vector's computed depth. -/
  toleranceSq : Rational
  /-- Read the supplied original vector without repeating its finite refinement. -/
  states : VectorData (Bracket polynomial.eval cut) (initial.sufficientDepth slope toleranceSq + 1)
  /-- Read the genuine half-plane on that same newest original image interval. -/
  cell : HalfPlane edge (Bracket.latest states).image

namespace BracketData

/-- Read the newest state from the original retained vector. -/
@[expose] def latest {edge : PolynomialEdge} {polynomial : CoordinatePolynomial} {cut slope : Rational}
    {initial : Bracket polynomial.eval cut} (data : BracketData (edge := edge) slope initial) :
    Bracket polynomial.eval cut := Bracket.latest data.states

/-- Original observation, computed margin and finite-refinement provenance of this retained bracket work. -/
@[expose] def Certified {edge : PolynomialEdge} {polynomial : CoordinatePolynomial} {cut slope : Rational}
    {initial : Bracket polynomial.eval cut} (data : BracketData (edge := edge) slope initial)
    (realModulus imaginaryModulus : Horner) (requestSq : Rational) : Prop :=
  data.observation = value edge 1 cut ∧ 0 < data.toleranceSq ∧
    data.toleranceSq = (if data.observation.re ≠ 0 then
      Prepare.toleranceSq realModulus.slope data.observation.re requestSq else
      Prepare.toleranceSq imaginaryModulus.slope data.observation.im requestSq) ∧
    data.states = initial.refine (initial.sufficientDepth slope data.toleranceSq)

/-- Construct the retained original bracket work from actual source-cut nonvanishing and global coefficient caches.

The original cover proves that one observed coordinate is nonzero. Exact
rational discrimination selects that coordinate; its retained larger-root
bound derives a positive tolerance and a genuine strict-sign certificate.
Each midpoint is evaluated only by the original finite refinement.
-/
@[expose] def ofCoverCut {edge : PolynomialEdge} {sourceInterval : Interval.Bounds}
    (cover : Cover edge sourceInterval) {cut : Rational} (inside : sourceInterval.Contains cut)
    (polynomial : CoordinatePolynomial) (parameterRoot sourceRoot : Interval.Bounds)
    (initial : Bracket polynomial.eval cut) (parameterWithin : initial.interval.Refines parameterRoot)
    (parameterModulus realModulus imaginaryModulus : Horner)
    (parameter_eq : parameterModulus = Lipschitz.denseHornerSqBounds polynomial parameterRoot)
    (real_eq : realModulus = Lipschitz.denseHornerSqBounds edge.realPart sourceRoot)
    (imaginary_eq : imaginaryModulus = Lipschitz.denseHornerSqBounds edge.imagPart sourceRoot)
    (imageWithin : initial.image.Refines sourceRoot)
    (monotone : ∀ first last, initial.interval.Contains first → initial.interval.Contains last →
      first ≤ last → polynomial.eval first ≤ polynomial.eval last)
    (requestSq : Rational) (positive : 0 < requestSq) :
    {data : BracketData (edge := edge) parameterModulus.slope initial //
      data.Certified realModulus imaginaryModulus requestSq} :=
  let observed := value edge 1 cut
  if real : observed.re ≠ 0 then
    let tolerance := Prepare.toleranceSq realModulus.slope observed.re requestSq
    let retained := initial.refine (initial.sufficientDepth parameterModulus.slope tolerance)
    let certificate := StrictSign.ofInverseBracketOfRefines
      (parameterPolynomial := polynomial) (sourcePolynomial := edge.realPart)
      initial parameterWithin parameterModulus realModulus parameter_eq real_eq observed.re rfl real
      requestSq tolerance positive rfl retained rfl imageWithin monotone
    ⟨⟨observed, tolerance, retained, .real certificate⟩, by
      refine ⟨rfl, ?_, ?_, rfl⟩
      · have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg edge.realPart sourceRoot).2
        have slope_eq : realModulus.slope =
            Lipschitz.denseEvalSqLipschitzBound edge.realPart sourceRoot := congrArg Horner.slope real_eq
        rewrite [← slope_eq] at nonnegative
        exact Prepare.toleranceSq_pos nonnegative real positive
      · exact (ite_eq_left real).symm⟩
  else
    have imaginary : observed.im ≠ 0 := by
      rcases cover.eval_ne_zero inside with nonzero | nonzero
      · exact (real nonzero).elim
      · exact nonzero
    let tolerance := Prepare.toleranceSq imaginaryModulus.slope observed.im requestSq
    let retained := initial.refine (initial.sufficientDepth parameterModulus.slope tolerance)
    let certificate := StrictSign.ofInverseBracketOfRefines
      (parameterPolynomial := polynomial) (sourcePolynomial := edge.imagPart)
      initial parameterWithin parameterModulus imaginaryModulus parameter_eq imaginary_eq observed.im rfl imaginary
      requestSq tolerance positive rfl retained rfl imageWithin monotone
    ⟨⟨observed, tolerance, retained, .imaginary certificate⟩, by
      refine ⟨rfl, ?_, ?_, rfl⟩
      · have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg edge.imagPart sourceRoot).2
        have slope_eq : imaginaryModulus.slope =
            Lipschitz.denseEvalSqLipschitzBound edge.imagPart sourceRoot := congrArg Horner.slope imaginary_eq
        rewrite [← slope_eq] at nonnegative
        exact Prepare.toleranceSq_pos nonnegative imaginary positive
      · exact (ite_eq_right real).symm⟩

end BracketData

/-- Retained inverse-bracket work indexed by the same original cover and target query.

Cells retain `Unit`. A query wholly to one side retains only its original
child's cache. A straddled split retains its actual initial bracket, all
computed midpoint states and both original child caches at the resulting
outer queries. This is a dependent sum/product family, with no new cover
or nominal history constructors.
-/
@[reducible, expose] def Cache {edge : PolynomialEdge} (polynomial : CoordinatePolynomial) (slope : Rational) :
    {interval : Interval.Bounds} → Cover edge interval → Rational → Rational → Type
  | _, .cell _, _, _ => Unit
  | _, .split cut _ _ left right, lower, upper =>
      ((Cache polynomial slope left lower upper) ⊕ (Cache polynomial slope right lower upper)) ⊕
      (Σ initial : Bracket polynomial.eval cut, Σ data : BracketData (edge := edge) slope initial,
        (Cache polynomial slope left lower data.latest.interval.lower) ×
          (Cache polynomial slope right data.latest.interval.upper upper))

namespace Cache

/-- Exact branch decisions, original query endpoints and local work provenance of the retained cache. -/
@[expose] def Certified {edge : PolynomialEdge} {polynomial : CoordinatePolynomial} {slope : Rational}
    (realModulus imaginaryModulus : Horner) (requestSq : Rational) :
    {interval : Interval.Bounds} → (cover : Cover edge interval) → (lower upper : Rational) →
      Cache polynomial slope cover lower upper → Prop
  | _, .cell _, _, _, _ => True
  | _, .split cut _ _ left right, lower, upper, cache =>
      match cache with
      | Sum.inl (Sum.inl retained) =>
          polynomial.eval upper ≤ cut ∧ Certified realModulus imaginaryModulus requestSq left lower upper retained
      | Sum.inl (Sum.inr retained) =>
          cut ≤ polynomial.eval lower ∧ Certified realModulus imaginaryModulus requestSq right lower upper retained
      | Sum.inr ⟨initial, data, leftCache, rightCache⟩ =>
          initial.interval.lower = lower ∧ initial.interval.upper = upper ∧
            data.Certified realModulus imaginaryModulus requestSq ∧
            Certified realModulus imaginaryModulus requestSq left lower data.latest.interval.lower leftCache ∧
            Certified realModulus imaginaryModulus requestSq right data.latest.interval.upper upper rightCache

/-- Every certified retained cache supplies a geometric cut bridge on the same original cover.

The local source half-plane is transported by its actual cached endpoint
readbacks. Its vector provenance keeps the outer queries ordered and
inside the original query. No crossing or turn equality is a premise.
-/
theorem cutBridge {edge : PolynomialEdge} {polynomial : CoordinatePolynomial} {slope : Rational}
    (realModulus imaginaryModulus : Horner) (requestSq : Rational)
    {interval : Interval.Bounds} (cover : Cover edge interval) (lower upper : Rational)
    (cache : Cache polynomial slope cover lower upper)
    (certified : Certified realModulus imaginaryModulus requestSq cover lower upper cache) :
    CutBridge cover polynomial.eval lower upper := by
  induction cover generalizing lower upper with
  | cell => exact True.intro
  | split cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [Cache] at cache
      cases cache with
      | inl child =>
          cases child with
          | inl retained => exact .inl ⟨certified.1, leftIH lower upper retained certified.2⟩
          | inr retained => exact .inr (.inl ⟨certified.1, rightIH lower upper retained certified.2⟩)
      | inr retained =>
          rcases retained with ⟨initial, data, leftCache, rightCache⟩
          have refines := initial.refine_latest_refines (initial.sufficientDepth slope data.toleranceSq)
          rewrite [← certified.2.2.1.2.2.2] at refines
          have ordered := data.latest.below.trans data.latest.above
          rewrite [data.latest.lower_eq, data.latest.upper_eq] at ordered
          apply CutBridge.ofBracket cut afterStart beforeStop left right polynomial.eval lower upper
            data.latest.interval.lower data.latest.interval.upper ordered
          · exact certified.1 ▸ refines.1
          · exact data.latest.interval.valid
          · exact certified.2.1 ▸ refines.2
          · rewrite [← data.latest.lower_eq]
            exact data.latest.below
          · rewrite [← data.latest.upper_eq]
            exact data.latest.above
          · exact (data.latest.image_eq ordered) ▸ data.cell
          · exact leftIH lower data.latest.interval.lower leftCache certified.2.2.2.1
          · exact rightIH data.latest.interval.upper upper rightCache certified.2.2.2.2

end Cache

/-- A certified view of the actual original-cover cache at one retained parameter query. -/
abbrev Result {edge : PolynomialEdge} (polynomial : CoordinatePolynomial)
    (parameterModulus realModulus imaginaryModulus : Horner) (requestSq : Rational)
    {interval : Interval.Bounds} (cover : Cover edge interval) (query : Interval.Bounds) :=
  {cache : Cache polynomial parameterModulus.slope cover query.lower query.upper //
    cache.Certified realModulus imaginaryModulus requestSq cover query.lower query.upper}

/-- Construct all finite cut bridges using the supplied original endpoint and coefficient caches.

Recursion follows the actual finite source cover. Queries wholly on one
side retain only that original child's work. Otherwise the original cut's
nonzero coordinate supplies a positive margin, the computed finite depth
constructs its genuine image half-plane, and both outer queries continue
through the original children. The parameter coefficient fold is never
recomputed on a smaller interval, and child queries adopt the original
retained endpoint observations without another evaluation.
-/
@[expose] def build {edge : PolynomialEdge} (polynomial : CoordinatePolynomial)
    (parameterRoot sourceRoot : Interval.Bounds) (parameterModulus realModulus imaginaryModulus : Horner)
    (parameter_eq : parameterModulus = Lipschitz.denseHornerSqBounds polynomial parameterRoot)
    (real_eq : realModulus = Lipschitz.denseHornerSqBounds edge.realPart sourceRoot)
    (imaginary_eq : imaginaryModulus = Lipschitz.denseHornerSqBounds edge.imagPart sourceRoot)
    (requestSq : Rational) (positive : 0 < requestSq)
    (monotone : ∀ first last, parameterRoot.Contains first → parameterRoot.Contains last →
      first ≤ last → polynomial.eval first ≤ polynomial.eval last) :
    {interval : Interval.Bounds} → (cover : Cover edge interval) → interval.Refines sourceRoot →
      (query : Interval.Bounds) → query.Refines parameterRoot →
      (lowerValue upperValue : Rational) → lowerValue = polynomial.eval query.lower →
      upperValue = polynomial.eval query.upper →
      (interval.lower ≤ lowerValue ∧ upperValue ≤ interval.upper) →
      Result polynomial parameterModulus realModulus imaginaryModulus requestSq cover query
  | _, .cell _, _, _, _, _, _, _, _, _ => ⟨(), True.intro⟩
  | _, .split cut afterStart beforeStop left right, sourceWithin, query, parameterWithin,
      lowerValue, upperValue, lower_eq, upper_eq, imageWithin =>
      if before : upperValue ≤ cut then
        let retained := build polynomial parameterRoot sourceRoot parameterModulus realModulus imaginaryModulus
          parameter_eq real_eq imaginary_eq requestSq positive monotone left
          ⟨sourceWithin.1, beforeStop.le.trans sourceWithin.2⟩ query parameterWithin
          lowerValue upperValue lower_eq upper_eq ⟨imageWithin.1, before⟩
        ⟨Sum.inl (Sum.inl retained.val), by
          exact ⟨upper_eq ▸ before, retained.property⟩⟩
      else if after : cut ≤ lowerValue then
        let retained := build polynomial parameterRoot sourceRoot parameterModulus realModulus imaginaryModulus
          parameter_eq real_eq imaginary_eq requestSq positive monotone right
          ⟨sourceWithin.1.trans afterStart.le, sourceWithin.2⟩ query parameterWithin
          lowerValue upperValue lower_eq upper_eq ⟨after, imageWithin.2⟩
        ⟨Sum.inl (Sum.inr retained.val), by
          exact ⟨lower_eq ▸ after, retained.property⟩⟩
      else
        let initial := Bracket.ofValues query lowerValue upperValue lower_eq upper_eq
          (Arithmetic.lt_of_not_ge_direct after).le (Arithmetic.lt_of_not_ge_direct before).le
        let bracket := BracketData.ofCoverCut (.split cut afterStart beforeStop left right)
          ⟨afterStart.le, beforeStop.le⟩ polynomial parameterRoot sourceRoot initial parameterWithin
          parameterModulus realModulus imaginaryModulus parameter_eq real_eq imaginary_eq
          ⟨sourceWithin.1.trans imageWithin.1, imageWithin.2.trans sourceWithin.2⟩
          (fun first last firstInside lastInside ordered => monotone first last
            ⟨parameterWithin.1.trans firstInside.1, firstInside.2.trans parameterWithin.2⟩
            ⟨parameterWithin.1.trans lastInside.1, lastInside.2.trans parameterWithin.2⟩ ordered)
          requestSq positive
        let newest := bracket.val.latest
        have refines : newest.interval.Refines query := by
          have reading := initial.refine_latest_refines
            (initial.sufficientDepth parameterModulus.slope bracket.val.toleranceSq)
          rewrite [← bracket.property.2.2.2] at reading
          exact reading
        let leftQuery : Interval.Bounds := ⟨query.lower, newest.interval.lower, refines.1⟩
        let rightQuery : Interval.Bounds := ⟨newest.interval.upper, query.upper, refines.2⟩
        let leftRetained := build polynomial parameterRoot sourceRoot parameterModulus realModulus imaginaryModulus
          parameter_eq real_eq imaginary_eq requestSq positive monotone left
          ⟨sourceWithin.1, beforeStop.le.trans sourceWithin.2⟩ leftQuery
          ⟨parameterWithin.1, (newest.interval.valid.trans refines.2).trans parameterWithin.2⟩
          lowerValue newest.lowerValue lower_eq newest.lower_eq ⟨imageWithin.1, newest.below⟩
        let rightRetained := build polynomial parameterRoot sourceRoot parameterModulus realModulus imaginaryModulus
          parameter_eq real_eq imaginary_eq requestSq positive monotone right
          ⟨sourceWithin.1.trans afterStart.le, sourceWithin.2⟩ rightQuery
          ⟨parameterWithin.1.trans (refines.1.trans newest.interval.valid), parameterWithin.2⟩
          newest.upperValue upperValue newest.upper_eq upper_eq ⟨newest.above, imageWithin.2⟩
        ⟨Sum.inr ⟨initial, bracket.val, leftRetained.val, rightRetained.val⟩,
          ⟨rfl, rfl, bracket.property, leftRetained.property, rightRetained.property⟩⟩

namespace Result

/-- The actual retained original-cover result supplies its geometric cut bridge without a new scan. -/
theorem cutBridge {edge : PolynomialEdge} {polynomial : CoordinatePolynomial}
    {parameterModulus realModulus imaginaryModulus : Horner} {requestSq : Rational}
    {interval : Interval.Bounds} {cover : Cover edge interval} {query : Interval.Bounds}
    (result : Result polynomial parameterModulus realModulus imaginaryModulus requestSq cover query) :
    CutBridge cover polynomial.eval query.lower query.upper :=
  Cache.cutBridge realModulus imaginaryModulus requestSq cover query.lower query.upper result.val result.property

end Result

end Purelib.Geometry.Rational.Plane.Turn.Path.Cover.Inverse
