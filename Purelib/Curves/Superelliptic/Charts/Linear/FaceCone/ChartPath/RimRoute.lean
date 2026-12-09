module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Junction
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Affine
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# A finite chord continuing down the original reciprocal corner ray

The finite path runs from the midpoint of square side zero to the finish of
side one. Its directed affine time gives the original two bounded triangle
clocks. At the corner it continues along the reciprocal ray in fan one
towards the positive radial midpoint. The finite terminal and fan image
meet through their original signed rim queries and both named channels.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.RimRoute

open Purelib.Data.Gaussian
open Basic (Canonical)
open Scale (scale)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Projective.Line (GaussianLine Proj)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The original zero unit parameter. -/
private abbrev zero : UnitParameter := ⟨0, by decide, by decide⟩

/-- The original terminal unit parameter. -/
private abbrev one : UnitParameter := ⟨1, by decide, by decide⟩

/-- The original midpoint unit parameter. -/
private abbrev half : UnitParameter := ⟨1 / 2, by decide, by decide⟩

/-- Start on the original finite occurrence of the side-zero midpoint. -/
@[expose] def start : Contact := ⟨.inr (.inr 0), ⟨1 / 2, by decide, by decide⟩⟩

/-- Cross from the first finite half to fan one at the original corner ending side one. -/
@[expose] def rim : Contact := ⟨.inr (.inr 1), ⟨1, by decide, by decide⟩⟩

/-- Finish halfway down the original ray common to fan one and its successor. -/
@[expose] def finish : Contact := ⟨.inr (.inl 1), ⟨1 / 2, by decide, by decide⟩⟩

/-- The tangential clock denominator is at least one on the whole original affine time. -/
private theorem denominator_ge (time : UnitParameter) : 1 ≤ 1 + time.val :=
  (show (1 : Rational) = 1 + 0 by ring1).trans_le
    (add_le_add_direct (Fraction.Order.Basic.le_refl _) time.property.1)

/-- The tangential clock denominator stays strictly positive on the entire chord. -/
private theorem denominator_pos (time : UnitParameter) : 0 < 1 + time.val :=
  (by decide : (0 : Rational) < 1).trans_le (denominator_ge time)

/-- Read the chord's original two triangle clocks at the supplied affine time. -/
def finiteClocks (time : UnitParameter) : UnitParameter × UnitParameter :=
  let tangential : UnitParameter := ⟨2 * time.val / (1 + time.val),
    Fraction.Order.Field.div_nonneg_direct (mul_nonneg_direct (by decide) time.property.1)
      (denominator_pos time).le,
    (Fraction.Order.Field.div_le_iff_pos (denominator_pos time)).mpr
      ((show 2 * time.val = time.val + time.val by ring1).trans_le
        ((add_le_add_direct time.property.2 (Fraction.Order.Basic.le_refl _)).trans_eq (by ring1)))⟩
  (ContactSlide.interpolate half one time, tangential)

/-- Each local clock meets its original signed finite endpoint exactly. -/
private theorem finiteClocks_zero : finiteClocks zero = pairClocks start.1 false start.2 := by
  unfold finiteClocks
  exact Prod.ext (ContactSlide.interpolate_zero half one) (Subtype.ext (by decide))

/-- The last clock pair reads the terminal end of the original finite rim side. -/
private theorem finiteClocks_one : finiteClocks one = pairClocks rim.1 false rim.2 := by
  unfold finiteClocks
  exact Prod.ext (ContactSlide.interpolate_one half one) (Subtype.ext (by decide))

/-- The two original chord clocks have a common rational slope bound of two. -/
private def finiteClockBounds : ClockBounds finiteClocks := by
  refine ⟨2, by decide, fun first last => ?_⟩
  have positive := mul_pos_direct (denominator_pos first) (denominator_pos last)
  have product : 1 ≤ (1 + first.val) * (1 + last.val) :=
    (denominator_ge last).trans
      ((show 1 + last.val = 1 * (1 + last.val) by ring1).trans_le
        (mul_le_mul_of_nonneg_right_direct (denominator_ge first) (denominator_pos last).le))
  let delta := first.val - last.val
  have difference : (finiteClocks first).2.val - (finiteClocks last).2.val =
      (2 * delta) / ((1 + first.val) * (1 + last.val)) := by
    change 2 * first.val / (1 + first.val) - 2 * last.val / (1 + last.val) = _
    rewrite [Fraction.Field.div_sub_div_direct _ _ _ _ (denominator_pos first).ne' (denominator_pos last).ne']
    exact congrArg (fun numerator => numerator / ((1 + first.val) * (1 + last.val))) (by unfold delta; ring1)
  have absolute : Fraction.abs ((finiteClocks first).2.val - (finiteClocks last).2.val) =
      (2 * Fraction.abs delta) / ((1 + first.val) * (1 + last.val)) := by
    rewrite [difference, Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
      Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative (by decide : 0 ≤ (2 : Rational)),
      Bounds.Abs.abs_of_nonnegative (Fraction.Order.Field.inv_pos_direct positive).le]
    rfl
  have shorter := ContactSlide.interpolate_abs_sub_le half one first last
  exact ⟨shorter.trans ((Fraction.Field.one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 2) (abs_nonneg_direct delta))),
    absolute.trans_le ((Fraction.Order.Field.div_le_div_of_nonneg_left_direct
      (mul_nonneg_direct (by decide) (abs_nonneg_direct delta)) (by decide) product).trans_eq
      ((Fraction.Field.mul_one_direct _).symm.trans
        (Fraction.Field.div_mul_cancel_of_ne _ 1 (by decide))))⟩

/-- The retained original affine path in the physical finite coordinate. -/
def finitePoint (saved : LinearCharts curve degree) (time : UnitParameter) : Canonical :=
  let first := Box.Square.edgePoint saved.radius 0 half.val
  let last := Box.Square.corner saved.radius 2
  Affine.line first (last - first) time.val

/-- Both original triangle interpolations recover the actual affine chord at every supplied time. -/
theorem finiteClocks_point (saved : LinearCharts curve degree) (time : UnitParameter) :
    saved.finitePoint 0 (finiteClocks time).1 (finiteClocks time).2 = finitePoint saved time := by
  let outer := (finiteClocks time).1.val
  let inner := (finiteClocks time).2.val
  have outerValue : outer = 1 / 2 + time.val * (1 - 1 / 2) := rfl
  have area : outer * inner = time.val := by
    have rewriteOuter : outer = (1 + time.val) * (1 / 2) := outerValue.trans (by
      rewrite [(by decide : (1 : Rational) - 1 / 2 = 1 / 2)]
      ring1)
    have innerValue : inner = 2 * time.val / (1 + time.val) := rfl
    rewrite [rewriteOuter, innerValue]
    calc
      _ = (2 * time.val / (1 + time.val)) * (1 + time.val) * (1 / 2) := by ring1
      _ = (2 * time.val) * (1 / 2) :=
        congrArg (fun value => value * (1 / 2))
          (Fraction.Field.div_mul_cancel_of_ne _ _ (denominator_pos time).ne')
      _ = time.val := by
        calc
          _ = (2 * (1 / 2)) * time.val := by ring1
          _ = time.val := (congrArg (fun factor : Rational => factor * time.val) (by decide)).trans
            (Fraction.Field.one_mul _)
  have coordinate (a b c : Rational) :
      a + outer * (b + inner * (c - b) - a) =
        (a + (1 / 2) * (b - a)) + time.val * (c - (a + (1 / 2) * (b - a))) := by
    calc
      _ = a + outer * (b - a) + (outer * inner) * (c - b) := by ring1
      _ = _ := by
        rewrite [area, outerValue]
        ring1
  let a := Box.Square.corner saved.radius 0
  let b := Box.Square.corner saved.radius 1
  let c := Box.Square.corner saved.radius 2
  let midpoint := Affine.line a (b - a) (1 / 2)
  change Affine.Triangle.point a b c outer inner = Affine.line midpoint (c - midpoint) time.val
  have addZero (value : Rational) : value + 0 = value := by ring1
  have subZero (value : Rational) : value - 0 = value := by ring1
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, midpoint, Affine.Triangle.point, Affine.line, Basic.add_re, Basic.add_im,
      Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im,
      Fraction.Field.zero_mul_direct, addZero, subZero] <;>
    exact coordinate _ _ _

/-- Read the reciprocal ray's actual decreasing native radial clock and constant tangential clock. -/
def fanClocks (time : UnitParameter) : UnitParameter × UnitParameter :=
  (ContactSlide.interpolate one half time, zero)

/-- The ray starts at the reciprocal reading of the same original rim occurrence. -/
private theorem fanClocks_zero : fanClocks zero = pairClocks rim.1 true rim.2 := by
  unfold fanClocks
  exact Prod.ext (ContactSlide.interpolate_zero one half) (Subtype.ext (by decide))

/-- The ray finishes at the actual original positive shared fan contact. -/
private theorem fanClocks_one : fanClocks one = pairClocks finish.1 false finish.2 := by
  unfold fanClocks
  exact Prod.ext (ContactSlide.interpolate_one one half) rfl

/-- The ray's two native clocks have a common unit slope bound. -/
private def fanClockBounds : ClockBounds fanClocks := by
  refine ⟨1, by decide, fun first last => ?_⟩
  have upper := ContactSlide.interpolate_abs_sub_le one half first last
  exact ⟨upper.trans_eq (Fraction.Field.one_mul _).symm,
    (by decide : Fraction.abs (0 - 0) = 0).trans_le
      (mul_nonneg_direct (by decide) (abs_nonneg_direct _))⟩

/-- The same original corner inverse is scaled from full to half radial length. -/
def reciprocalPoint (saved : LinearCharts curve degree) (time : UnitParameter) : Canonical :=
  scale (ContactSlide.interpolate one half time).val (Box.Square.corner saved.radius 2)⁻¹

/-- The fan reads the same whole original reciprocal ray at its actual decreasing radial clock. -/
theorem fanClocks_point (saved : LinearCharts curve degree) (time : UnitParameter) :
    saved.fanPoint 1 (fanClocks time).1 (fanClocks time).2 = reciprocalPoint saved time := by
  let corner := Box.Square.corner saved.radius 2
  let previous := Box.Square.corner saved.radius 1
  have source := (Affine.ReciprocalRadial.source_eq_line corner previous 0).trans (Affine.line_zero _ _)
  change scale (ContactSlide.interpolate one half time).val (Affine.ReciprocalRadial.source corner previous 0)⁻¹ = _
  exact congrArg (fun point : Canonical => scale (ContactSlide.interpolate one half time).val point⁻¹) source

set_option genInjectivity false in
/-- The two retained pieces carry the original physical route and both actual rim channels. -/
structure Prepared (saved : LinearCharts curve degree) where
  /-- The retained finite chord piece from the starting midpoint to the rim corner. -/
  finite : {piece : Piece saved start rim // piece.leaving = false ∧ piece.clocks = finiteClocks ∧
    ∀ time, (piece.reading time).ordinate = Proj.affine (finitePoint saved time)}
  /-- The retained reciprocal ray piece from the rim corner to the finishing radial midpoint. -/
  fan : {piece : Piece saved rim finish // piece.entering = true ∧ piece.clocks = fanClocks ∧
    ∀ time, (piece.reading time).ordinate = (⟨1, reciprocalPoint saved time⟩ : GaussianLine)}
  /-- The retained pair of rim face queries at the joining contact. -/
  queries : saved.PairQueries rim.1 rim.2
  /-- The retained comparison of the two rim face queries. -/
  comparison : PairComparison rim.1 rim.2 queries

/-- Prepare the exact native finite chord and the reciprocal ray, then compare their original rim queries. -/
def prepare (saved : LinearCharts curve degree) : Prepared saved := by
  let finite := Piece.prepare saved start rim (Sphere.finiteIndex 0) false false rfl rfl
    finiteClocks finiteClockBounds finiteClocks_zero finiteClocks_one
  let fan := Piece.prepare saved rim finish (Sphere.infinityIndex 1) true false rfl rfl
    fanClocks fanClockBounds fanClocks_zero fanClocks_one
  have finiteSign : finite.leaving = false := congrArg Prod.snd
    (Piece.prepare_signs saved start rim false false (Sphere.finiteIndex 0) rfl rfl
      finiteClocks finiteClockBounds finiteClocks_zero finiteClocks_one)
  have fanSign : fan.entering = true := congrArg Prod.fst
    (Piece.prepare_signs saved rim finish true false (Sphere.infinityIndex 1) rfl rfl
      fanClocks fanClockBounds fanClocks_zero fanClocks_one)
  have finiteClocksRead := Piece.prepare_face_clocks saved start rim (Sphere.finiteIndex 0) false false rfl rfl
    finiteClocks finiteClockBounds finiteClocks_zero finiteClocks_one
  have fanClocksRead := Piece.prepare_face_clocks saved rim finish (Sphere.infinityIndex 1) true false rfl rfl
    fanClocks fanClockBounds fanClocks_zero fanClocks_one
  let comparison := Piece.compareJoin saved finite fan (fanSign.trans (congrArg Bool.not finiteSign).symm)
  refine
    { finite := ⟨finite, finiteSign, finiteClocksRead.2, fun time => ?_⟩
      fan := ⟨fan, fanSign, fanClocksRead.2, fun time => ?_⟩
      queries := comparison.1
      comparison := comparison.2 }
  · exact (finite.reading time).ordinate_eq.trans
      ((congrArg₂ saved.faceOrdinate finiteClocksRead.1 (congrFun finiteClocksRead.2 time)).trans
        ((saved.faceOrdinate_finite 0 (finiteClocks time)).trans
          (congrArg Proj.affine (finiteClocks_point saved time))))
  · exact (fan.reading time).ordinate_eq.trans
      ((congrArg₂ saved.faceOrdinate fanClocksRead.1 (congrFun fanClocksRead.2 time)).trans
        ((saved.faceOrdinate_fan 1 (fanClocks time)).trans
          (congrArg (fun point : Canonical => (⟨1, point⟩ : GaussianLine)) (fanClocks_point saved time))))

/-- The finite chord and reciprocal ray form the actual ordered native word through the same rim occurrence. -/
def nativePath (saved : LinearCharts curve degree) (route : Prepared saved) :
    NativePath saved start [rim, finish] :=
  .cons route.finite.val (.cons route.fan.val (.nil finish True.intro))

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.RimRoute
