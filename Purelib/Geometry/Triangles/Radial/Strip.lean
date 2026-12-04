module

public import Purelib.Geometry.Triangles.Radial
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask.Signed
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original tagged readings of a radial strip -/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_add)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- The independent image test for the whole original radial square. -/
@[expose] def image (tag : Canonical) : Prop :=
  0 ≤ tag.re ∧ 0 ≤ tag.im ∧ tag.re + tag.im ≤ 1

/-- Decide the original radial image by its ordered coordinate inequalities. -/
instance (tag : Canonical) : Decidable (image tag) := by
  unfold image
  infer_instance

/-- The original regular strip owns the common cut, including points on its full diagonal image. -/
@[expose] def regularImage (cut : Rational) (tag : Canonical) : Prop :=
  image tag ∧ cut ≤ tag.re + tag.im

/-- Decide closed membership in the regular strip image. -/
instance (cut : Rational) (tag : Canonical) : Decidable (regularImage cut tag) := by
  unfold regularImage
  infer_instance

/-- The collapsed strip owns original image points strictly below the cut in radial scale. -/
@[expose] def collapsedImage (cut : Rational) (tag : Canonical) : Prop :=
  image tag ∧ tag.re + tag.im < cut

/-- Decide membership strictly below the original cut. -/
instance (cut : Rational) (tag : Canonical) : Decidable (collapsedImage cut tag) := by
  unfold collapsedImage
  infer_instance

/-- Both ordered original physical masks use the same cache and partition its whole radial image total.

Each original physical tag on the common diagonal belongs to the regular
strip. Every contribution keeps its original box content and density value.
-/
theorem image_mask_total {root : Box} {mesh : Mesh root} {density : Canonical → Rational}
    (observed : Mesh.Observation mesh density) (cut : Rational) :
    (observed.mask image).total =
      (observed.mask (regularImage cut)).total + (observed.mask (collapsedImage cut)).total := by
  have original := observed.signedMask_total image 1
  have regular := observed.signedMask_total (regularImage cut) 1
  have collapsed := observed.signedMask_total (collapsedImage cut) 1
  rw [one_mul] at original regular collapsed
  rw [original, regular, collapsed, ← sumFin_add]
  apply sumFin_congr
  intro index
  let sample := observed.samples.get index
  change (if image sample.tag.point then (1 : Rational) else 0) * sample.weighted =
    (if regularImage cut sample.tag.point then (1 : Rational) else 0) * sample.weighted +
    (if collapsedImage cut sample.tag.point then (1 : Rational) else 0) * sample.weighted
  by_cases member : image sample.tag.point
  · by_cases large : cut ≤ sample.tag.point.re + sample.tag.point.im
    · rw [ite_eq_left member, ite_eq_left (show regularImage cut sample.tag.point from ⟨member, large⟩),
        ite_eq_right (fun small : collapsedImage cut sample.tag.point => (lt_irrefl _ (small.2.trans_le large)))]
      ring1
    · rw [ite_eq_left member, ite_eq_right (fun regular : regularImage cut sample.tag.point => large regular.2),
        ite_eq_left (show collapsedImage cut sample.tag.point from ⟨member, lt_of_not_ge large⟩)]
      ring1
  · rw [ite_eq_right member, ite_eq_right (fun regular : regularImage cut sample.tag.point => member regular.1),
      ite_eq_right (fun collapsed : collapsedImage cut sample.tag.point => member collapsed.1)]
    ring1

/-- The cut-strip predicate describes the actual closed forward image of the original right child. -/
theorem regularImage_iff (cut : Rational) (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper)
    (tag : Canonical) :
    regularImage cut tag ↔ ∃ parameter, (Box.unit.verticalRight cut inside).Contains (coordinate parameter) ∧
      map.Defined parameter ∧ coordinate (map.eval parameter) = tag := by
  have scale (parameter : Point Rational) : (map.eval parameter).x + (map.eval parameter).y = parameter.x := by
    rw [eval]
    change parameter.x * (1 - parameter.y) + parameter.x * parameter.y = parameter.x
    ring1
  constructor
  · intro active
    let query : Point Rational := ⟨tag.re, tag.im⟩
    have represented := covers query ((contains_iff query).mpr active.1)
    let parameter := coordinates query
    have lower : cut ≤ parameter.x := active.2.trans_eq
      ((congrArg (fun p : Point Rational => p.x + p.y) represented.2.2.2.2).symm.trans (scale parameter))
    exact ⟨parameter, ⟨lower, represented.2.1, represented.2.2.1, represented.2.2.2.1⟩,
      defined parameter, congrArg coordinate represented.2.2.2.2⟩
  · rintro ⟨parameter, member, _, original⟩
    rw [← original]
    have whole := (Box.unit.verticalRight_refines cut inside).contains member
    refine ⟨(contains_iff _).mp (contains parameter whole.1 whole.2.1 whole.2.2.1 whole.2.2.2), ?_⟩
    change cut ≤ (map.eval parameter).x + (map.eval parameter).y
    exact (show cut ≤ parameter.x from member.1).trans_eq (scale parameter).symm

/-- A square scaled by the actual cut contains the complete physical image of the collapsed child. -/
@[expose] def collapsedCover (cut : Rational) (nonnegative : 0 ≤ cut) : Box :=
  ⟨0, cut, 0, cut, nonnegative, nonnegative⟩

/-- Every selected original physical collapsed-strip tag lies in the cut square. -/
theorem collapsedImage_in_cover {cut : Rational} (nonnegative : 0 ≤ cut) {tag : Canonical}
    (active : collapsedImage cut tag) : (collapsedCover cut nonnegative).Contains tag := by
  have first := Arithmetic.add_le_add_direct (le_refl tag.re) active.1.2.1
  have last := Arithmetic.add_le_add_direct active.1.1 (le_refl tag.im)
  rw [show tag.re + (0 : Rational) = tag.re by ring1] at first
  rw [zero_add] at last
  exact ⟨active.1.1, first.trans active.2.le, active.1.2.1, last.trans active.2.le⟩

/-- The original positive-scale cutoff limits each physical coordinate of a collapsed-child image. -/
theorem collapsedChild_in_cover (cut : Rational) (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper)
    (parameter : Point Rational) (member : (Box.unit.verticalLeft cut inside).Contains (coordinate parameter)) :
    (collapsedCover cut inside.1).Contains (coordinate (map.eval parameter)) := by
  let tag := coordinate (map.eval parameter)
  have whole := (Box.unit.verticalLeft_refines cut inside).contains member
  have image := (contains_iff _).mp (contains parameter whole.1 whole.2.1 whole.2.2.1 whole.2.2.2)
  have scale : tag.re + tag.im = parameter.x := by
    dsimp only [tag]
    rw [eval]
    change parameter.x * (1 - parameter.y) + parameter.x * parameter.y = parameter.x
    ring1
  have first := Arithmetic.add_le_add_direct (le_refl tag.re) image.2.1
  have last := Arithmetic.add_le_add_direct image.1 (le_refl tag.im)
  change tag.re + 0 ≤ tag.re + tag.im at first
  change 0 + tag.im ≤ tag.re + tag.im at last
  rw [show tag.re + (0 : Rational) = tag.re by ring1, scale] at first
  rw [zero_add, scale] at last
  exact ⟨image.1, first.trans member.2.1, image.2.1, last.trans member.2.1⟩

/-- The scaled square pays both signs of the actual physical collapsed-strip mask.

The tag predicate is tested on the original physical observation. Its
selected tag is in the cut square and in its own original leaf, so every
selected leaf is paid once by the original mesh's cover bound.
-/
theorem collapsedImage_mask_bounds {root : Box} {mesh : Mesh root} {density : Canonical → Rational}
    (observed : Mesh.Observation mesh density) (cut : Rational) (nonnegative : 0 ≤ cut)
    {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling)
    (fine : mesh.Fine (margin ^ 2))
    (bounded : ∀ entry ∈ observed.samples, -ceiling ≤ entry.value ∧ entry.value ≤ ceiling) :
    -((cut + 2 * margin) ^ 2 * ceiling) ≤ (observed.mask (collapsedImage cut)).total ∧
      (observed.mask (collapsedImage cut)).total ≤ (cut + 2 * margin) ^ 2 * ceiling := by
  let cover := collapsedCover cut nonnegative
  let active := fun _ : Fin 1 => collapsedImage cut
  let orientation : Fin 1 → Rational := fun _ => 1
  let empty := fun _ : Canonical => False
  have single (values : Fin 1 → Rational) : sumFin values = values 0 := by
    rw [sumFin_succ]
    exact add_zero _
  have indicator (tag : Canonical) :
      Mesh.signedMembership active orientation tag = if collapsedImage cut tag then 1 else 0 := single _
  have emptyTotal : (observed.mask empty).total = 0 := by
    have exactTotal := observed.signedMask_total empty 1
    rw [one_mul] at exactTotal
    exact exactTotal.trans ((sumFin_congr fun index => by
      change (0 : Rational) * (observed.samples.get index).weighted = 0
      ring1).trans (Purelib.Algebra.FiniteSum.Fin.sumFin_zero (n := observed.samples.length)))
  have paid := observed.signedMasks_reference_bounds active orientation empty [cover]
    marginNonnegative ceilingNonnegative fine
    (by
      intro entry _ clear
      rw [indicator]
      change (if collapsedImage cut entry.tag.point then (1 : Rational) else 0) = 0
      apply ite_eq_right
      intro selected
      exact (Mesh.separated_of_meetsCover_false entry.box clear
        (List.mem_cons_self : cover ∈ [cover])).points_ne entry.tag.inside
        (collapsedImage_in_cover nonnegative selected) rfl)
    (by
      intro entry saved _
      dsimp only
      rw [indicator]
      change -ceiling ≤ ((if collapsedImage cut entry.tag.point then (1 : Rational) else 0) - 0) * entry.value ∧
        ((if collapsedImage cut entry.tag.point then (1 : Rational) else 0) - 0) * entry.value ≤ ceiling
      by_cases selected : collapsedImage cut entry.tag.point
      · rw [ite_eq_left selected, show ((1 : Rational) - 0) * entry.value = entry.value by ring1]
        exact bounded entry saved
      · rw [ite_eq_right selected, show ((0 : Rational) - 0) * entry.value = 0 by ring1]
        exact ⟨(show -(0 : Rational) = 0 by ring1) ▸ Arithmetic.neg_le_neg_direct ceilingNonnegative,
          ceilingNonnegative⟩)
  have content : ([cover].map fun candidate => Box.Content.boxContent
      (candidate.enlarge margin marginNonnegative)).sum = (cut + 2 * margin) ^ 2 := by
    change Box.Content.boxContent (cover.enlarge margin marginNonnegative) + 0 = _
    rw [Mesh.enlarge_content]
    change (cut - 0) * (cut - 0) + (2 * ((cut - 0) + (cut - 0)) * margin + 4 * margin ^ 2) + 0 = _
    ring1
  have one : sumFin (fun cell => orientation cell * (observed.mask (active cell)).total) =
      (observed.mask (collapsedImage cut)).total := by
    rw [single]
    exact one_mul _
  dsimp only at paid
  rw [one, emptyTotal, content, show (observed.mask (collapsedImage cut)).total - 0 = _ by ring1] at paid
  exact paid

/-- The pullback source uses the original forward map and its stored determinant. -/
@[expose] def pullbackDensity (expressions : RationalMap.Expressions map) (density : Canonical → Rational)
    (tag : Canonical) : Rational :=
  let parameter : Point Rational := ⟨tag.re, tag.im⟩
  expressions.determinant.eval (environment parameter) * density (coordinate (map.eval parameter))

/-- The stored determinant reads the original tag scale, including on the collapsed edge. -/
theorem pullbackDensity_eq (expressions : RationalMap.Expressions map) (density : Canonical → Rational)
    (tag : Canonical) :
    pullbackDensity expressions density tag =
      tag.re * density (coordinate (map.eval ⟨tag.re, tag.im⟩)) := by
  change expressions.determinant.eval (environment ⟨tag.re, tag.im⟩) *
    density (coordinate (map.eval ⟨tag.re, tag.im⟩)) = _
  rw [determinant]

/-- An interval bound on the source propagates through the original tagged cuts with exact content. -/
private theorem reading_bounds {box : Box} (mesh : Mesh box) (density : Canonical → Rational)
    (lower upper : Rational) (bounded : ∀ tag, box.Contains tag → lower ≤ density tag ∧ density tag ≤ upper) :
    lower * Box.Content.boxContent box ≤ mesh.reading density ∧
      mesh.reading density ≤ upper * Box.Content.boxContent box := by
  induction mesh with
  | @leaf box tag =>
    have amount := Box.Content.boxContent_nonneg box
    exact ⟨Arithmetic.mul_le_mul_of_nonneg_right_direct (bounded _ tag.inside).1 amount,
      Arithmetic.mul_le_mul_of_nonneg_right_direct (bounded _ tag.inside).2 amount⟩
  | @vertical box cut valid left right leftIH rightIH =>
    have first := leftIH (fun tag member => bounded _ ((box.verticalLeft_refines cut valid).contains member))
    have last := rightIH (fun tag member => bounded _ ((box.verticalRight_refines cut valid).contains member))
    let a := Box.Content.boxContent (box.verticalLeft cut valid)
    let b := Box.Content.boxContent (box.verticalRight cut valid)
    have original : Box.Content.boxContent box = a + b := (Box.Content.vertical_content_add box cut valid).symm
    change lower * Box.Content.boxContent box ≤ left.reading density + right.reading density ∧
      left.reading density + right.reading density ≤ upper * Box.Content.boxContent box
    rw [original]
    exact ⟨(show lower * (a + b) = lower * a + lower * b by ring1).trans_le
      (Arithmetic.add_le_add_direct first.1 last.1),
      (Arithmetic.add_le_add_direct first.2 last.2).trans_eq
        (show upper * a + upper * b = upper * (a + b) by ring1)⟩
  | @horizontal box cut valid left right leftIH rightIH =>
    have first := leftIH (fun tag member => bounded _ ((box.horizontalLower_refines cut valid).contains member))
    have last := rightIH (fun tag member => bounded _ ((box.horizontalUpper_refines cut valid).contains member))
    let a := Box.Content.boxContent (box.horizontalLower cut valid)
    let b := Box.Content.boxContent (box.horizontalUpper cut valid)
    have original : Box.Content.boxContent box = a + b := (Box.Content.horizontal_content_add box cut valid).symm
    change lower * Box.Content.boxContent box ≤ left.reading density + right.reading density ∧
      left.reading density + right.reading density ≤ upper * Box.Content.boxContent box
    rw [original]
    exact ⟨(show lower * (a + b) = lower * a + lower * b by ring1).trans_le
      (Arithmetic.add_le_add_direct first.1 last.1),
      (Arithmetic.add_le_add_direct first.2 last.2).trans_eq
        (show upper * a + upper * b = upper * (a + b) by ring1)⟩

/-- The original left child contributes at most cut squared times the physical density bound.

The geometric bound uses its actual mapped image and retained radial
determinant. At a scale-zero tag the source contribution is zero without
evaluating an inverse or requiring regular chart admission.
-/
theorem collapsedChild_total_bounds (expressions : RationalMap.Expressions map)
    (density : Canonical → Rational) (cut : Rational)
    (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper)
    {mesh : Mesh (Box.unit.verticalLeft cut inside)}
    (observed : Mesh.Observation mesh (pullbackDensity expressions density))
    {ceiling : Rational} (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, (collapsedCover cut inside.1).Contains tag → -ceiling ≤ density tag ∧ density tag ≤ ceiling) :
    -(cut ^ 2 * ceiling) ≤ observed.total ∧ observed.total ≤ cut ^ 2 * ceiling := by
  have paid := reading_bounds mesh (pullbackDensity expressions density) (-(cut * ceiling)) (cut * ceiling)
    (by
      intro tag member
      let parameter : Point Rational := ⟨tag.re, tag.im⟩
      have densityBound := bounded _ (collapsedChild_in_cover cut inside parameter member)
      have nonnegative : 0 ≤ tag.re := member.1
      have atMostCut : tag.re ≤ cut := member.2.1
      rw [pullbackDensity_eq]
      have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct densityBound.2 nonnegative
      have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct densityBound.1 nonnegative
      have cap := Arithmetic.mul_le_mul_of_nonneg_right_direct atMostCut ceilingNonnegative
      constructor
      · exact ((Arithmetic.neg_le_neg_direct cap).trans_eq
          (show -(tag.re * ceiling) = tag.re * -ceiling by ring1)).trans lower
      · exact upper.trans cap)
  have content : Box.Content.boxContent (Box.unit.verticalLeft cut inside) = cut := by
    change (cut - 0) * (1 - 0) = cut
    ring1
  rw [content, ← observed.total_reading] at paid
  exact ⟨(show -(cut ^ 2 * ceiling) = -(cut * ceiling) * cut by ring1).trans_le paid.1,
    paid.2.trans_eq (by ring1)⟩

end Purelib.Geometry.Triangles.Radial

end
