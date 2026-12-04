module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Incidence
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask.Signed
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Independent bracket masks on one physical mesh -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

/-- The original upper-envelope physical membership is decided at the original rational tag. -/
public instance (point : Canonical) : Decidable (Contains point) := by
  unfold Contains
  infer_instance

/-- Each stage decides the independently bracketed region at the original rational tag. -/
public instance (depth : Nat) (point : Canonical) : Decidable (ApproxContains depth point) := by
  unfold ApproxContains
  infer_instance

/-- A tag inside a clear sample box cannot belong to a separated enclosure. -/
private theorem separated_outside {sample enclosure : Box} {point : Canonical}
    (separated : sample.Separated enclosure) (inside : sample.Contains point) : ¬ enclosure.Contains point := by
  intro other
  rcases separated with left | right | below | above
  · exact left.2 (other.1.trans inside.2.1)
  · exact right.2 (inside.1.trans other.2.1)
  · exact below.2 (other.2.2.1.trans inside.2.2.2)
  · exact above.2 (inside.2.2.1.trans other.2.2.2)

/-- The single positive original bracket mask reproduces its exact scalar indicator. -/
private theorem signed_member (depth : Nat) (point : Canonical) :
    signedMembership (fun _ : Fin 1 => ApproxContains depth) (fun _ => 1) point =
      if ApproxContains depth point then 1 else 0 := by
  by_cases selected : ApproxContains depth point
  · rw [ite_eq_left selected]
    apply signedMembership_single _ _ _ 0
    intro cell
    exact ⟨fun _ => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ cell.isLt)), fun _ => selected⟩
  · rw [ite_eq_right selected]
    exact signedMembership_empty _ _ _ (fun _ => selected)

/-- The actual common physical mesh meets the accuracy bound chosen from the two original enclosures. -/
public def pairedMesh (first last : Nat) (extra : Rational) : Mesh Box.unit :=
  coverMesh Box.unit [enclosure first, enclosure last] extra

/-- Compare the two genuine bracket masks on the same retained density and physical samples.

The original upper-envelope membership is the common reference outside
the two original shrinking boxes. The returned signed comparison retains
the same mesh observation and both original masked sample words.
-/
public def compareArea (first last : Nat) {extra ceiling : Rational}
    (positive : 0 < extra) (nonnegative : 0 ≤ ceiling) (density : Canonical → Rational)
    (bounded : ∀ point, Box.unit.Contains point → Fraction.abs (density point) ≤ ceiling) :
    let cover := [enclosure first, enclosure last]
    let original := (pairedMesh first last extra).observe density
    SignedMaskComparison original (fun _ : Fin 1 => ApproxContains first) (fun _ => 1)
      (fun _ : Fin 1 => ApproxContains last) (fun _ => 1) cover
      (coverMargin_positive cover positive).le
      (signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ceiling) := by
  let cover := [enclosure first, enclosure last]
  let mesh := pairedMesh first last extra
  let original := mesh.observe density
  have fine := coverMesh_fine Box.unit cover positive
  have clear (depth : Nat) (saved : enclosure depth ∈ cover) (sample : Sample density)
      (apart : meetsCover sample.box cover = false) :
      signedMembership (fun _ : Fin 1 => ApproxContains depth) (fun _ => 1) sample.tag.point =
        if Contains sample.tag.point then 1 else 0 := by
    have outside := separated_outside (separated_of_meetsCover_false sample.box apart saved) sample.tag.inside
    rw [signed_member]
    have members := contains_iff_outside depth sample.tag.point outside
    by_cases actual : Contains sample.tag.point
    · rw [ite_eq_left actual, ite_eq_left (members.mp actual)]
    · rw [ite_eq_right actual, ite_eq_right (fun approximate => actual (members.mpr approximate))]
  exact original.compareSignedMasksOfReference Contains
    (fun _ : Fin 1 => ApproxContains first) (fun _ => 1) (fun _ : Fin 1 => ApproxContains last) (fun _ => 1)
    cover (coverMargin_positive cover positive).le nonnegative fine
    (fun sample _ apart => clear first List.mem_cons_self sample apart)
    (fun sample _ apart => clear last (List.mem_cons_of_mem _ List.mem_cons_self) sample apart)
    (fun sample member _ => by
      rw [sample.value_eq]
      exact bounded sample.tag.point (mesh.samples_tag_inside density sample (original.samples_eq ▸ member)))

/-- The paired comparison's actual paid allowance shrinks with both original bracket widths. -/
public theorem compareArea_allowance (first last : Nat) {extra ceiling : Rational}
    (positive : 0 < extra) (nonnegative : 0 ≤ ceiling) (density : Canonical → Rational)
    (bounded : ∀ point, Box.unit.Contains point → Fraction.abs (density point) ≤ ceiling) :
    let firstWidth := (1 / 2 : Rational) ^ first * (1 / 20)
    let lastWidth := (1 / 2 : Rational) ^ last * (1 / 20)
    (compareArea first last positive nonnegative density bounded).allowance ≤
      (2 * firstWidth ^ 2 + 2 * lastWidth ^ 2 + extra) *
        signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ceiling := by
  let cover := [enclosure first, enclosure last]
  let paid := compareArea first last positive nonnegative density bounded
  let cap := signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ceiling
  have capNonnegative : 0 ≤ cap := signedMaskCeiling_nonnegative _ _ nonnegative
  have coverPaid := coverMargin_enlarged_content_le cover positive
  have content := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (enclosure_content_le first) (enclosure_content_le last)) (Basic.le_refl extra)
  rw [paid.allowance_eq]
  apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ capNonnegative
  refine coverPaid.trans ?_
  exact (show (cover.map Box.Content.boxContent).sum + extra =
    Box.Content.boxContent (enclosure first) + Box.Content.boxContent (enclosure last) + extra by
      change Box.Content.boxContent (enclosure first) + (Box.Content.boxContent (enclosure last) + 0) + extra = _
      ring1).trans_le content

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
