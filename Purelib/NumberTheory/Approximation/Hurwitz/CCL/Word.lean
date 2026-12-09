module

public import Purelib.Geometry.Projective.Chordal.Enclosure.Box
public import Purelib.Geometry.Projective.Chordal.CCL.Box
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Approximation.Rational.Budget.Dyadic
public import Purelib.Data.ComplexContinuedFraction.Hurwitz.Encoding
import Purelib.NumberTheory.Approximation.Hurwitz.CCL.Stability
import Purelib.Approximation.CCL.Cylinder.Spread
import Purelib.Data.List.Append
import Purelib.Geometry.Rational.Box.Neighborhood.Reciprocal
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Data.GaussianInt.Embedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Open neighbourhoods preserving finite words of the original Hurwitz encoder -/

public section
namespace Purelib.NumberTheory.Approximation.Hurwitz.CCL

open Purelib.Data
open Purelib.Data.ComplexContinuedFraction.Hurwitz
open Purelib.Data.GaussianInt.Division.Nearest
open Purelib.Data.GaussianInt.Nearest (nearest)
open Purelib.Data.CCL.Encoding
open Purelib.Data.CCL.Encoding.Cylinder.Projective
open Purelib.Geometry
open Purelib.Geometry.Projective
open Purelib.Geometry.Rational.Box

/-- An open rational neighbourhood on which an entire initial word of the Hurwitz encoder is fixed. -/
structure WordRegion (reference : GaussianInt.Fraction) (digits : List GaussianInt) where
  /-- Closed source box on which every displayed fraction starts with these same digits. -/
  box : Rational.Box
  /-- The original reference is strictly inside the box. -/
  interior : box.StrictContains reference.value
  /-- Every actual encoded list in the box extends the complete original word. -/
  stable : ∀ fraction : GaussianInt.Fraction, box.Contains fraction.value →
    ∃ suffix, Encoding.encode fraction = digits ++ suffix

constructive_injectivity WordRegion

namespace WordRegion

private theorem encode_stop {f : GaussianInt.Fraction} (stop : remainder f = 0) :
    Encoding.encode f = [digit f] := by
  unfold Encoding.encode
  rw [Encoding.encodeResult_unroll]
  rw [Encoding.step, dite_eq_left stop]

private theorem encode_next {f : GaussianInt.Fraction} (next : remainder f ≠ 0) :
    Encoding.encode f = digit f :: Encoding.encode (Step.next f next) := by
  unfold Encoding.encode
  rw [Encoding.encodeResult_unroll f]
  rw [Encoding.step, dite_eq_right next]

/-- A single paid digit remains valid even if some readings terminate immediately. -/
def single (f : GaussianInt.Fraction) (box : Rational.Box) (inside : box.StrictContains f.value)
    (corners : nearest box.anchor = nearest (Bounds.oppositeCorner box)) : WordRegion f [digit f] where
  box := box
  interior := inside
  stable g hg := by
    have same := (digit_of_box corners hg).trans (digit_of_box corners inside.contains).symm
    by_cases stop : remainder g = 0
    · exact ⟨[], (encode_stop stop).trans (congrArg (fun d => [d]) same)⟩
    · exact ⟨_, (encode_next stop).trans (congrArg (fun d => d :: _) same)⟩

/-- Equal digits translate the two source readings by the same Gaussian integer. -/
private theorem residual_sub {f g : GaussianInt.Fraction} (same : digit g = digit f) :
    residual g - residual f = g.value - f.value := by
  change (g.value - GaussianInt.toGaussian (digit g)) - (f.value - GaussianInt.toGaussian (digit f)) = _
  rw [same]
  ring1

/-- Pull a certified suffix back through the reciprocal residual and the retained common first digit.

The selected positive neighbourhood keeps the residual away from zero and enters the same suffix
box at the next quotient. Iterating the constructor certifies any finite chain of strict digits. -/
def prepend {f : GaussianInt.Fraction} {digits : List GaussianInt} (next : remainder f ≠ 0)
    (tail : WordRegion (Step.next f next) digits) (box : Rational.Box) (inside : box.StrictContains f.value)
    (corners : nearest box.anchor = nearest (Bounds.oppositeCorner box)) : WordRegion f (digit f :: digits) := by
  have nz := residual_ne_zero next
  have qnz : (Step.next f next).value ≠ 0 := (Step.next_value f next) ▸ Gaussian.Field.inv_ne_zero_direct nz
  have invEq : (Step.next f next).value⁻¹ = residual f := by
    rw [Step.next_value, Gaussian.Basic.Canonical.inv_inv_nonzero _ nz]
  let pull := Neighborhood.reciprocalRegion tail.box (Step.next f next).value tail.interior qnz
  have atResidual : pull.val.StrictContains (residual f) := invEq ▸ pull.center_inside
  let radius := Neighborhood.radius pull.val (residual f) 1
  have radiusPos : 0 < radius := Neighborhood.radius_pos atResidual (by decide)
  have pos := Rat.Fraction.Order.Arithmetic.pow_pos_direct radiusPos 2
  let inner := Neighborhood.innerBox box f.value inside (radius ^ 2) pos
  refine ⟨inner, Neighborhood.innerBox_strictContains_center inside pos, ?_⟩
  intro g hg
  have original := (Refinement.StrictInterior.refines (Neighborhood.innerBox_strictInterior inside pos)).contains hg
  have same := (digit_of_box corners original).trans (digit_of_box corners inside.contains).symm
  have close := Neighborhood.innerBox_distance_lt inside pos hg
  have residualInside := (Neighborhood.strictContains_of_distance_le atResidual
    (by decide : (0 : Rat.Fraction.Rational) < 1)
    ((congrArg Gaussian.Norm.Basic.normSq (residual_sub same)).trans_le close.le)).contains
  have nonzero : residual g ≠ 0 := by
    intro equal
    have lower := pull.lower residualInside
    rw [invEq, equal, Gaussian.Norm.Basic.normSq_zero] at lower
    exact (Rat.Fraction.Order.Field.div_pos_direct (Gaussian.Norm.Basic.normSq_pos nz)
      (by decide : (0 : Rat.Fraction.Rational) < 4)).2 lower
  have nextG : remainder g ≠ 0 := by
    intro zero
    exact Gaussian.Field.mul_ne_zero_direct nonzero g.denominatorGaussianNonzero
      ((remainder_toGaussian g).symm.trans (GaussianInt.toGaussian_eq_zero.mpr zero))
  have enters : tail.box.Contains (Step.next g nextG).value :=
    (Step.next_value g nextG).symm ▸ (pull.inverse_inside residualInside).contains
  obtain ⟨suffix, more⟩ := tail.stable _ enters
  exact ⟨suffix, (encode_next nextG).trans (congrArg₂ List.cons same more)⟩

/-- Certify the original word directly on a retained enclosure, including a completed prefix or productive cursor.

The centre can differ from the reference fraction. Each candidate may use any equivalent homogeneous representative.
An unpaid coordinate returns the original enclosure's boundary observation. -/
def readEnclosure {f : GaussianInt.Fraction} {digits : List GaussianInt} (region : WordRegion f digits)
    {Candidate : Line.GaussianLine → Sort u} (enclosure : Chordal.Enclosure Candidate) :
    Except (Chordal.Enclosure.BoxObstruction enclosure region.box)
      (PLift (∀ {p}, Candidate p → ∀ g : GaussianInt.Fraction, p.Equivalent (Line.Proj.affine g.value) →
        ∃ suffix, Encoding.encode g = digits ++ suffix)) := by
  match enclosure.readBox region.box with
  | .error why => exact .error why
  | .ok all =>
    refine .ok ⟨fun h g same => ?_⟩
    obtain ⟨finite, inside⟩ := all.down h
    rw [Line.Gaussian.Proj.affineReading_eq_of_equivalent finite same] at inside
    exact region.stable g inside.contains

/-- Every affine realization of the completed input prefix has the certified entire initial word. -/
theorem stable_of_completed {f g : GaussianInt.Fraction} {digits : List GaussianInt} (region : WordRegion f digits)
    {blocks : List Block} {a b : Line.GaussianLine} (first : ProjectiveRealizes blocks a)
    (other : ProjectiveRealizes blocks b) (firstAffine : a.Equivalent (Line.Proj.affine f.value))
    (otherAffine : b.Equivalent (Line.Proj.affine g.value))
    (paid : (1 / 2 : Rat.Fraction.Rational) ^ blocks.length <
      Chordal.Box.Interior.strictChordalGap region.box f.value) :
    ∃ suffix, Encoding.encode g = digits ++ suffix :=
  region.stable g (Chordal.CCL.Box.contains_of_completed_gap first other firstAffine otherAffine region.interior paid)

/-- A computable completed-block count sufficient for the full retained Hurwitz word. -/
@[expose] def requiredBlocks {f : GaussianInt.Fraction} {digits : List GaussianInt} (region : WordRegion f digits) :
    Nat :=
  Purelib.Approximation.Rational.Budget.Dyadic.requiredBlockCount
    (Chordal.Box.Interior.strictChordalGap region.box f.value)

/-- At the computed block count the actual prefix continuant agrees with the original integral pair.

The result continues to hold after any number of further completed blocks realizing the same
reference and reading. Both numerator and denominator are the original unnormalized integers. -/
theorem convergent_of_completed {f g : GaussianInt.Fraction} {digits : List GaussianInt} (region : WordRegion f digits)
    {blocks : List Block} {a b : Line.GaussianLine} (first : ProjectiveRealizes blocks a)
    (other : ProjectiveRealizes blocks b) (firstAffine : a.Equivalent (Line.Proj.affine f.value))
    (otherAffine : b.Equivalent (Line.Proj.affine g.value)) (enough : region.requiredBlocks ≤ blocks.length) :
    Continuant.continuant ((Encoding.encode g).take digits.length) = Continuant.continuant digits := by
  obtain ⟨suffix, word⟩ := region.stable_of_completed first other firstAffine otherAffine
    (Purelib.Approximation.CCL.Cylinder.cylinderSpread_lt_of_requiredBlockCount_le
      (Chordal.Box.Interior.strictChordalGap_pos region.interior) enough)
  rw [word, Purelib.Data.List.Append.take_length_append]

end WordRegion
end Purelib.NumberTheory.Approximation.Hurwitz.CCL
end
