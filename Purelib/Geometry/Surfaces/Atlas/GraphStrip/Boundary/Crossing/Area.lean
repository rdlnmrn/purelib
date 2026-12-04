module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Enclosure
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask.Signed
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Physical signed area comparison for two rational readings of the same isolated switch -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {extent : Bounds} {first second : RationalFunction 2}

set_option genInjectivity false in
/-- A rational switch marker retains the original bracket stage it resolves provisionally. -/
public structure Cut (crossing : UpperCrossing extent first second) where
  /-- The depth in the original finite bisection sequence. -/
  depth : Nat
  /-- A rational candidate in the retained interval. -/
  marker : Rational
  /-- The candidate is confined to the original stage. -/
  inside : (crossing.bracket depth).interval.Contains marker

namespace Cut

/-- Use the actual midpoint of the retained original sign bracket. -/
public def atDepth (crossing : UpperCrossing extent first second) (depth : Nat) : Cut crossing :=
  let span := (crossing.bracket depth).interval
  ⟨depth, midpoint span, ⟨lower_le_midpoint span, midpoint_le_upper span⟩⟩

/-- The midpoint construction retains exactly its supplied original depth. -/
public theorem atDepth_depth (crossing : UpperCrossing extent first second) (depth : Nat) :
    (atDepth crossing depth).depth = depth := by
  unfold atDepth
  rfl

/-- The midpoint construction retains the exact midpoint of its own original interval. -/
public theorem atDepth_marker (crossing : UpperCrossing extent first second) (depth : Nat) :
    (atDepth crossing depth).marker = midpoint (crossing.bracket depth).interval :=
  (rfl)

/-- The original selectable marker belongs to the admitted horizontal extent. -/
public theorem marker_inside {crossing : UpperCrossing extent first second} (cut : Cut crossing) :
    extent.Contains cut.marker :=
  let original := crossing.bracket_inside cut.depth
  ⟨original.1.trans cut.inside.1, cut.inside.2.trans original.2⟩

/-- The first and second original ray base points are retained inside the same physical neighbourhood. -/
public theorem basepoints {crossing : UpperCrossing extent first second} (cut : Cut crossing)
    (modulus : OrdinateModulus extent first second) :
    (modulus.enclosure crossing cut.depth).Contains ⟨cut.marker, ordinate first cut.marker⟩ ∧
      (modulus.enclosure crossing cut.depth).Contains ⟨cut.marker, ordinate second cut.marker⟩ :=
  modulus.arcs_inside crossing cut.depth cut.inside

/-- The physical region within the original base box under the exact upper envelope. -/
@[expose] public def Reference (_crossing : UpperCrossing extent first second) (base : Box)
    (point : Canonical) : Prop :=
  base.Contains point ∧ point.im ≤ upper first second point.re

/-- The physical mask given by the original graphs switched at the retained rational marker. -/
@[expose] public def Contains {crossing : UpperCrossing extent first second} (cut : Cut crossing)
    (base : Box) (point : Canonical) : Prop :=
  base.Contains point ∧ point.im ≤ switched first second cut.marker point.re

/-- Decide the reference membership by its exact rational ordinates. -/
public instance (crossing : UpperCrossing extent first second) (base : Box) (point : Canonical) :
    Decidable (Reference crossing base point) := by
  unfold Reference
  infer_instance

/-- Decide the approximation's membership by its retained marker and original ordinates. -/
public instance {crossing : UpperCrossing extent first second} (cut : Cut crossing) (base : Box)
    (point : Canonical) : Decidable (cut.Contains base point) := by
  unfold Contains
  infer_instance

/-- Outside the actual original uncertainty box, this retained mask has the exact physical membership. -/
public theorem contains_iff_of_apart {crossing : UpperCrossing extent first second} (cut : Cut crossing)
    (modulus : OrdinateModulus extent first second) (base : Box) (point : Canonical)
    (extentRead : base.Contains point → extent.Contains point.re)
    (apart : ¬ (modulus.enclosure crossing cut.depth).Contains point) :
    Reference crossing base point ↔ cut.Contains base point := by
  by_cases physical : base.Contains point
  · have boundary : point.im ≤ upper first second point.re ↔
        point.im ≤ switched first second cut.marker point.re := by
      by_cases exactRead : point.im ≤ upper first second point.re
      · refine ⟨fun _ => ?_, fun _ => exactRead⟩
        by_cases candidate : point.im ≤ switched first second cut.marker point.re
        · exact candidate
        · exact False.elim (apart (modulus.mem_enclosure_of_different crossing cut.depth cut.inside point
            (extentRead physical) (fun agree => candidate (agree.mp exactRead))))
      · refine ⟨fun evidence => False.elim (exactRead evidence), fun candidate => ?_⟩
        exact False.elim (apart (modulus.mem_enclosure_of_different crossing cut.depth cut.inside point
          (extentRead physical) (fun agree => exactRead (agree.mpr candidate))))
    exact ⟨fun exactRead => ⟨physical, boundary.mp exactRead.2⟩,
      fun approximate => ⟨physical, boundary.mpr approximate.2⟩⟩
  · exact ⟨fun exactRead => False.elim (physical exactRead.1), fun candidate => False.elim (physical candidate.1)⟩

/-- The retained area mask counts the actual single positive region precisely when active. -/
private theorem one_membership (active : Canonical → Prop) [∀ point, Decidable (active point)] (point : Canonical) :
    signedMembership (fun _ : Fin 1 => active) (fun _ => 1) point = if active point then 1 else 0 := by
  by_cases selected : active point
  · rw [ite_eq_left selected]
    apply signedMembership_single _ _ _ 0
    intro cell
    exact ⟨fun _ => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ cell.isLt)), fun _ => selected⟩
  · rw [ite_eq_right selected]
    exact signedMembership_empty _ _ _ (fun _ => selected)

/-- Original enclosure and sample boxes separated by their retained edges cannot share their tag. -/
private theorem apart_of_separated {sample tube : Box} {point : Canonical}
    (separated : sample.Separated tube) (inside : sample.Contains point) : ¬ tube.Contains point := by
  intro other
  rcases separated with left | right | below | above
  · exact left.2 (other.1.trans inside.2.1)
  · exact right.2 (inside.1.trans other.2.1)
  · exact below.2 (other.2.2.1.trans inside.2.2.2)
  · exact above.2 (inside.2.2.1.trans other.2.2.2)

variable {leftCrossing rightCrossing : UpperCrossing extent first second}

/-- The two retained enclosure boxes are the actual cover for the two independent original cuts. -/
@[expose] public def cover (left : Cut leftCrossing) (right : Cut rightCrossing)
    (modulus : OrdinateModulus extent first second) : List Box :=
  [modulus.enclosure leftCrossing left.depth, modulus.enclosure rightCrossing right.depth]

/-- The two original masked observations made on the selected physical cover mesh. -/
public abbrev AreaComparison (left : Cut leftCrossing) (right : Cut rightCrossing)
    (modulus : OrdinateModulus extent first second)
    (base : Box) {extra ceiling : Rational} (extraPositive : 0 < extra)
    (density : Canonical → Rational) :=
  let cover := left.cover right modulus
  let original := (coverMesh base cover extra).observe density
  SignedMaskComparison original (fun _ : Fin 1 => left.Contains base) (fun _ => 1)
    (fun _ : Fin 1 => right.Contains base) (fun _ => 1) cover
    (coverMargin_positive cover extraPositive).le
    (signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ceiling)

/-- Both independent original area masks use one adaptive physical mesh and density cache. -/
public def compareArea (left : Cut leftCrossing) (right : Cut rightCrossing)
    (modulus : OrdinateModulus extent first second)
    (base : Box) (horizontal : ∀ point, base.Contains point → extent.Contains point.re)
    {extra ceiling : Rational} (extraPositive : 0 < extra) (ceilingNonnegative : 0 ≤ ceiling)
    (density : Canonical → Rational) (bounded : ∀ point, base.Contains point → Fraction.abs (density point) ≤ ceiling) :
    AreaComparison left right modulus base (ceiling := ceiling) extraPositive density := by
  let cover := left.cover right modulus
  let mesh := coverMesh base cover extra
  let original := mesh.observe density
  have clear {crossing : UpperCrossing extent first second} (cut : Cut crossing)
      (inCover : modulus.enclosure crossing cut.depth ∈ cover)
      (sample : Sample density) (inMesh : sample ∈ original.samples) (apart : meetsCover sample.box cover = false) :
      signedMembership (fun _ : Fin 1 => cut.Contains base) (fun _ => 1) sample.tag.point =
        if Reference leftCrossing base sample.tag.point then 1 else 0 := by
    have separated := separated_of_meetsCover_false sample.box apart inCover
    have originalTag := mesh.samples_tag_inside density sample (original.samples_eq ▸ inMesh)
    have agreement := cut.contains_iff_of_apart modulus base sample.tag.point
      (fun _ => horizontal sample.tag.point originalTag) (apart_of_separated separated sample.tag.inside)
    rw [one_membership]
    by_cases active : Reference leftCrossing base sample.tag.point
    · rw [ite_eq_left active, ite_eq_left (agreement.mp active)]
    · rw [ite_eq_right active, ite_eq_right (fun member => active (agreement.mpr member))]
  exact original.compareSignedMasksOfReference (Reference leftCrossing base)
    (fun _ : Fin 1 => left.Contains base) (fun _ => 1) (fun _ : Fin 1 => right.Contains base) (fun _ => 1)
    cover (coverMargin_positive cover extraPositive).le ceilingNonnegative (coverMesh_fine base cover extraPositive)
    (clear left List.mem_cons_self) (clear right (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun sample member _ => by
      rw [sample.value_eq]
      exact bounded sample.tag.point (mesh.samples_tag_inside density sample (original.samples_eq ▸ member)))

/-- The actual paid area allowance decreases quadratically with the two independent bracket widths. -/
public theorem compareArea_allowance (left : Cut leftCrossing) (right : Cut rightCrossing)
    (modulus : OrdinateModulus extent first second)
    (base : Box) (horizontal : ∀ point, base.Contains point → extent.Contains point.re)
    {extra ceiling : Rational} (extraPositive : 0 < extra) (ceilingNonnegative : 0 ≤ ceiling)
    (density : Canonical → Rational) (bounded : ∀ point, base.Contains point → Fraction.abs (density point) ≤ ceiling) :
    let term (crossing : UpperCrossing extent first second) (depth : Nat) :=
      3 * modulus.ceiling * (crossing.bracket depth).interval.width ^ 2
    (left.compareArea right modulus base horizontal extraPositive ceilingNonnegative density bounded).allowance ≤
      (term leftCrossing left.depth + term rightCrossing right.depth + extra) *
        signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ceiling := by
  let cover := left.cover right modulus
  let paid := left.compareArea right modulus base horizontal extraPositive ceilingNonnegative density bounded
  let cap := signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ceiling
  have nonnegative : 0 ≤ cap := signedMaskCeiling_nonnegative _ _ ceilingNonnegative
  rw [paid.allowance_eq]
  apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ nonnegative
  refine (coverMargin_enlarged_content_le cover extraPositive).trans_eq ?_
  have coverRead : (cover.map Box.Content.boxContent).sum + extra =
      Box.Content.boxContent (modulus.enclosure leftCrossing left.depth) +
      Box.Content.boxContent (modulus.enclosure rightCrossing right.depth) + extra := by
    change Box.Content.boxContent (modulus.enclosure leftCrossing left.depth) +
      (Box.Content.boxContent (modulus.enclosure rightCrossing right.depth) + 0) + extra = _
    ring1
  rw [coverRead, modulus.enclosure_content, modulus.enclosure_content]

end Cut

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
