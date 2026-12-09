module

public import Purelib.Geometry.Space.Sphere.Stereographic.Coverage
import Purelib.Geometry.Projective.Chordal.Affine
public import Purelib.Geometry.Projective.Chordal.Probe.Sensitivity
import Purelib.Geometry.Projective.Chordal.Equivalence
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Distance.Power
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Projective.Line.Matrix
import Purelib.Tactic.Ring

/-! Exact chordal quadrance of the rational stereographic sphere, including its north pole. -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Projective
open Line (Proj)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

private abbrev weight (p : Point Rational) := 1 + p.x * p.x + p.y * p.y

private theorem weight_ne (p : Point Rational) : weight p ≠ 0 :=
  by
    have positive := denominator_positive p
    rw [denominator_eval] at positive
    exact positive.ne'

private theorem scale_position (p : Point Rational) :
    Vector3.scale (weight p) (position p) = ⟨2 * p.x, 2 * p.y, p.x * p.x + p.y * p.y - 1⟩ := by
  rw [position_readback]
  apply Vector3.ext <;> apply (mul_comm _ _).trans <;> exact Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (weight_ne p)

private theorem unit_distance {u v : Vector3 Rational} (hu : u.quadrance = 1) (hv : v.quadrance = 1) :
    (u.sub v).quadrance = 2 - 2 * u.dot v := by
  calc
    _ = u.quadrance + v.quadrance - 2 * u.dot v := by unfold Vector3.sub Vector3.quadrance Vector3.dot; ring1
    _ = _ := by rw [hu, hv]; ring1

/-- Stereographic projection multiplies squared chordal distance by four in ambient sphere coordinates. -/
theorem position_quadrance_sub (p q : Point Rational) :
    ((position p).sub (position q)).quadrance =
      4 * Chordal.Basic.chordalSq (Proj.affine (⟨p.x, p.y⟩ : Canonical)) (Proj.affine ⟨q.x, q.y⟩) := by
  let z : Canonical := ⟨p.x, p.y⟩
  let w : Canonical := ⟨q.x, q.y⟩
  rw [unit_distance (position_unit p) (position_unit q), Chordal.Affine.chordalSq_affine]
  have den (a : Point Rational) : 1 + Gaussian.Norm.Basic.normSq (⟨a.x, a.y⟩ : Canonical) = weight a := by
    unfold Gaussian.Norm.Basic.normSq weight
    ring1
  rw [den p, den q]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (Rat.Fraction.Field.mul_ne_zero_direct (weight_ne p) (weight_ne q))
  rw [mul_assoc, Rat.Fraction.Field.div_mul_cancel_of_ne _ _
    (Rat.Fraction.Field.mul_ne_zero_direct (weight_ne p) (weight_ne q))]
  calc
    _ = 2 * (weight p * weight q) -
        2 * (Vector3.scale (weight p) (position p)).dot (Vector3.scale (weight q) (position q)) := by
      rw [Vector3.dot_scale_left, Vector3.dot_scale_right]
      ring1
    _ = 4 * Gaussian.Norm.Basic.normSq (z - w) := by
      rw [scale_position, scale_position]
      unfold Vector3.dot Gaussian.Norm.Basic.normSq
      rw [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
      dsimp only [weight, z, w]
      ring1

/-- The missing north pole is exactly the projective point at infinity in the same distance formula. -/
theorem position_quadrance_north (p : Point Rational) :
    ((position p).sub ⟨0, 0, 1⟩).quadrance =
      4 * Chordal.Basic.chordalSq (Proj.affine (⟨p.x, p.y⟩ : Canonical)) Proj.omega := by
  rw [unit_distance (position_unit p) (by decide), Chordal.Affine.chordalSq_omega, position_readback]
  have den : 1 + Gaussian.Norm.Basic.normSq (⟨p.x, p.y⟩ : Canonical) = weight p := by
    unfold Gaussian.Norm.Basic.normSq weight
    ring1
  rw [den]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (weight_ne p)
  unfold Vector3.dot
  dsimp only
  rw [mul_zero, mul_zero, zero_add, zero_add, mul_one, mul_assoc,
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (weight_ne p)]
  calc
    _ = 2 * weight p - 2 * (((p.x * p.x + p.y * p.y - 1) / weight p) * weight p) := by ring1
    _ = _ := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (weight_ne p)]; unfold weight; ring1

/-- Read a homogeneous pair on the rational unit sphere, including the north pole at denominator zero. -/
@[expose] def projectivePosition (point : Line.GaussianLine) : Vector3 Rational :=
  if point.q = 0 then ⟨0, 0, 1⟩
  else
    let z := Line.Gaussian.Proj.affineReading point
    position ⟨z.re, z.im⟩

/-- Every projective sphere reading has unit quadrance. -/
theorem projectivePosition_unit (point : Line.GaussianLine) : (projectivePosition point).quadrance = 1 := by
  unfold projectivePosition
  split
  · decide +kernel
  · exact position_unit _

/-- Affine homogeneous coordinates recover the original chart without a denominator certificate. -/
theorem projectivePosition_affine (z : Canonical) :
    projectivePosition (Proj.affine z) = position ⟨z.re, z.im⟩ := by
  unfold projectivePosition
  rw [ite_eq_right (show (Proj.affine z).q ≠ 0 from one_ne_zero)]
  rw [Line.Gaussian.Proj.affineReading_affine]

/-- The projective point at infinity reads the north pole. -/
theorem projectivePosition_omega : projectivePosition Proj.omega = ⟨0, 0, 1⟩ := by
  unfold projectivePosition
  exact ite_eq_left (show (Proj.omega : Line.GaussianLine).q = 0 from rfl)

private theorem equivalent_omega {x : Line.GaussianLine} (pole : x.q = 0) : x.Equivalent Proj.omega := by
  change x.p * 0 = 1 * x.q
  rw [pole, mul_zero, mul_zero]

/-- Ambient sphere quadrance equals four times chordal quadrance for any two valid homogeneous representatives. -/
theorem projectivePosition_quadrance {x y : Line.GaussianLine}
    (hx : Line.Gaussian.Proj.HasNonzeroCoordinate x) (hy : Line.Gaussian.Proj.HasNonzeroCoordinate y) :
    ((projectivePosition x).sub (projectivePosition y)).quadrance = 4 * Chordal.Basic.chordalSq x y := by
  let read := Line.Gaussian.Proj.affineReading
  have finite (a : Line.GaussianLine) (ha : a.q ≠ 0) :
      projectivePosition a = position ⟨(read a).re, (read a).im⟩ := ite_eq_right ha
  have pole (a : Line.GaussianLine) (ha : a.q = 0) : projectivePosition a = ⟨0, 0, 1⟩ := ite_eq_left ha
  by_cases px : x.q = 0
  · rw [pole x px, Chordal.Equivalence.chordalSq_eq_of_equivalent_left hx
      Line.Gaussian.Proj.omega_hasNonzeroCoordinate (equivalent_omega px)]
    by_cases py : y.q = 0
    · rw [pole y py, Chordal.Equivalence.chordalSq_eq_of_equivalent_right hy
        Line.Gaussian.Proj.omega_hasNonzeroCoordinate (equivalent_omega py)]
      decide +kernel
    · rw [finite y py, Chordal.Equivalence.chordalSq_eq_of_equivalent_right hy
        (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) (Line.Gaussian.Proj.equivalent_affineReading y py),
        Chordal.Basic.chordalSq_comm]
      exact (Vector3.quadrance_displacement_comm _ _).trans (position_quadrance_north _)
  · rw [finite x px, Chordal.Equivalence.chordalSq_eq_of_equivalent_left hx
      (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) (Line.Gaussian.Proj.equivalent_affineReading x px)]
    by_cases py : y.q = 0
    · rw [pole y py, Chordal.Equivalence.chordalSq_eq_of_equivalent_right hy
        Line.Gaussian.Proj.omega_hasNonzeroCoordinate (equivalent_omega py)]
      exact position_quadrance_north _
    · rw [finite y py, Chordal.Equivalence.chordalSq_eq_of_equivalent_right hy
        (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) (Line.Gaussian.Proj.equivalent_affineReading y py)]
      exact position_quadrance_sub _ _

/-- Every rational linear observable of the sphere, including each coordinate, is a squared-sensitive probe. -/
theorem projectivePosition_dot_squaredSensitive (axis : Vector3 Rational) :
    Chordal.Probe.SquaredProbeSensitive (fun x => axis.dot (projectivePosition x)) (4 * axis.quadrance) := by
  intro x y hx hy
  rw [Rat.Distance.NaturalLp.rationalSeparation_sq]
  have read : axis.dot (projectivePosition x) - axis.dot (projectivePosition y) =
      axis.dot ((projectivePosition x).sub (projectivePosition y)) := by
    unfold Vector3.dot Vector3.sub
    ring1
  rw [read]
  apply (Vector3.Rational.dot_sq_le _ _).trans_eq
  rw [projectivePosition_quadrance hx hy]
  ring1

/-- The signed gap for an affine half-plane is a linear sphere reading after clearing the positive chart weight.

The first two axis coordinates are the affine normal and the third is the threshold. The same axis therefore
has squared chordal sensitivity on the whole projective line. -/
theorem projectivePosition_dot_affine_gap (axis : Vector3 Rational) (z : Canonical) :
    (1 + Gaussian.Norm.Basic.normSq z) * (axis.dot (projectivePosition (Proj.affine z)) - axis.s) =
      2 * (axis.t * z.re + axis.r * z.im - axis.s) := by
  let p : Point Rational := ⟨z.re, z.im⟩
  have weightEq : 1 + Gaussian.Norm.Basic.normSq z = weight p := by
    unfold Gaussian.Norm.Basic.normSq weight
    dsimp only [p]
    ring1
  rw [weightEq, projectivePosition_affine, mul_sub, ← Vector3.dot_scale_right, scale_position]
  unfold Vector3.dot weight
  dsimp only [p]
  ring1

/-- A strict linear threshold on the sphere is exactly the corresponding open affine half-plane. -/
theorem projectivePosition_dot_affine_gt_iff (axis : Vector3 Rational) (z : Canonical) :
    axis.s < axis.dot (projectivePosition (Proj.affine z)) ↔ axis.s < axis.t * z.re + axis.r * z.im := by
  have positive : 0 < 1 + Gaussian.Norm.Basic.normSq z :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Gaussian.Norm.Basic.normSq_nonneg z)
  have gap := projectivePosition_dot_affine_gap axis z
  constructor
  · intro above
    have scaled := Arithmetic.mul_pos_direct positive
      (Arithmetic.sub_pos_direct above)
    rw [gap] at scaled
    exact Arithmetic.lt_of_sub_pos_direct
      (Arithmetic.pos_of_mul_pos_right_direct scaled (by decide))
  · intro above
    have scaled := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2)
      (Arithmetic.sub_pos_direct above)
    rw [← gap] at scaled
    exact Arithmetic.lt_of_sub_pos_direct
      (Arithmetic.pos_of_mul_pos_right_direct scaled positive.le)

/-- A homogeneous point strictly above the sphere threshold has a finite affine reading in the half-plane.

At a zero denominator the sphere reading equals the threshold for every axis. -/
theorem affineReading_halfPlane_of_projectivePosition_gt (axis : Vector3 Rational) (point : Line.GaussianLine)
    (above : axis.s < axis.dot (projectivePosition point)) :
    point.q ≠ 0 ∧ axis.s < axis.t * (Line.Gaussian.Proj.affineReading point).re +
      axis.r * (Line.Gaussian.Proj.affineReading point).im := by
  have finite : point.q ≠ 0 := by
    intro zero
    have pole : projectivePosition point = ⟨0, 0, 1⟩ := ite_eq_left zero
    rw [pole] at above
    have atPole : axis.dot ⟨0, 0, 1⟩ = axis.s := by unfold Vector3.dot; ring1
    exact (lt_irrefl axis.s) (above.trans_eq atPole)
  refine ⟨finite, (projectivePosition_dot_affine_gt_iff axis _).mp ?_⟩
  rw [projectivePosition_affine]
  exact (show projectivePosition point = _ from ite_eq_right finite) ▸ above

/-- A paid squared-chordal margin preserves any strict rational linear threshold on the unit sphere.
The comparison applies to every homogeneous representative, including the projective pole. -/
theorem projectivePosition_dot_gt_of_chordalSq_le (axis : Vector3 Rational) (threshold : Rational)
    {witness point : Line.GaussianLine} (witnessValid : Line.Gaussian.Proj.HasNonzeroCoordinate witness)
    (pointValid : Line.Gaussian.Proj.HasNonzeroCoordinate point) {radiusSq : Rational}
    (near : Chordal.Basic.chordalSq witness point ≤ radiusSq)
    (above : threshold < axis.dot (projectivePosition witness))
    (paid : 4 * axis.quadrance * radiusSq < (axis.dot (projectivePosition witness) - threshold) ^ 2) :
    threshold < axis.dot (projectivePosition point) := by
  let probe := fun x => axis.dot (projectivePosition x)
  have factorNN := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Vector3.Rational.quadrance_nonneg axis)
  have square := (projectivePosition_dot_squaredSensitive axis witness point witnessValid pointValid).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct near factorNN)
  have distance := Rat.Distance.rationalSeparation_lt_of_sq_lt_sq (Arithmetic.sub_pos_direct above)
    (square.trans_lt paid)
  have directed : probe witness - probe point < probe witness - threshold :=
    (Rat.Fraction.Order.Basic.le_max_left _ _).trans_lt distance
  apply Arithmetic.lt_of_not_ge_direct
  intro below
  exact directed.not_ge (Arithmetic.sub_le_sub_left_direct below (probe witness))

/-- A spherical half-plane margin greater than the chordal error certifies every point in the open affine half-plane.

The witness may use any valid homogeneous representative. Only its rational sphere reading and
a squared chordal bound are needed to exclude the pole and recover the affine inequality. -/
theorem affineReading_halfPlane_of_chordalSq_le (axis : Vector3 Rational) {witness point : Line.GaussianLine}
    (witnessValid : Line.Gaussian.Proj.HasNonzeroCoordinate witness)
    (pointValid : Line.Gaussian.Proj.HasNonzeroCoordinate point) {radiusSq : Rational}
    (near : Chordal.Basic.chordalSq witness point ≤ radiusSq)
    (above : axis.s < axis.dot (projectivePosition witness))
    (paid : 4 * axis.quadrance * radiusSq < (axis.dot (projectivePosition witness) - axis.s) ^ 2) :
    point.q ≠ 0 ∧ axis.s < axis.t * (Line.Gaussian.Proj.affineReading point).re +
      axis.r * (Line.Gaussian.Proj.affineReading point).im := by
  exact affineReading_halfPlane_of_projectivePosition_gt axis point
    (projectivePosition_dot_gt_of_chordalSq_le axis axis.s witnessValid pointValid near above paid)

/-- Encode an ambient unit sphere point in one projective line, sending its north pole to infinity. -/
@[expose] def homogeneousPoint (v : Vector3 Rational) : Line.GaussianLine :=
  if v.s = 1 then Proj.omega else Proj.affine ⟨(inverse v).x, (inverse v).y⟩

/-- The sphere encoder always supplies a valid homogeneous pair. -/
theorem homogeneousPoint_valid (v : Vector3 Rational) :
    Line.Gaussian.Proj.HasNonzeroCoordinate (homogeneousPoint v) := by
  unfold homogeneousPoint
  split
  · exact Line.Gaussian.Proj.omega_hasNonzeroCoordinate
  · exact Line.Gaussian.Proj.affine_hasNonzeroCoordinate _

/-- Decoding the homogeneous sphere coordinates gives back the same ambient unit vector, including the north pole. -/
theorem projectivePosition_homogeneousPoint (v : Vector3 Rational) (unit : v.quadrance = 1) :
    projectivePosition (homogeneousPoint v) = v := by
  unfold homogeneousPoint
  split
  next north =>
    rw [projectivePosition_omega]
    have horizontal : Gaussian.Norm.Basic.normSq (⟨v.t, v.r⟩ : Canonical) = 0 := by
      change v.t * v.t + v.r * v.r + v.s * v.s = 1 at unit
      rw [north, one_mul] at unit
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change v.t * v.t + v.r * v.r = 0
      calc
        _ = (v.t * v.t + v.r * v.r + 1) - 1 := by ring1
        _ = 0 := by rw [unit]; ring1
    have zero := Gaussian.Norm.Basic.normSq_eq_zero.mp horizontal
    exact Vector3.ext (congrArg Canonical.re zero).symm (congrArg Canonical.im zero).symm north.symm
  next domain =>
    rw [projectivePosition_affine]
    exact position_inverse v unit domain

/-- Encoding a decoded projective point recovers its homogeneous class. -/
theorem equivalent_homogeneousPoint (x : Line.GaussianLine) :
    x.Equivalent (homogeneousPoint (projectivePosition x)) := by
  by_cases pole : x.q = 0
  · rw [projectivePosition, ite_eq_left pole, homogeneousPoint, ite_eq_left rfl]
    exact equivalent_omega pole
  · rw [projectivePosition, ite_eq_right pole, homogeneousPoint, ite_eq_right (position_ne_north _),
      inverse_position]
    exact Line.Gaussian.Proj.equivalent_affineReading x pole

/-- The opposite chart's coordinates represent the reciprocal homogeneous point on their overlap. -/
theorem transition_projective (p : Point Rational) (overlap : Transition.Overlap p) :
    (Line.Matrix.act (Line.Matrix.invert 1) (Proj.affine (⟨p.x, p.y⟩ : Canonical))).Equivalent
      (Proj.affine ⟨(Transition.map.eval p).x, (Transition.map.eval p).y⟩) := by
  let z : Canonical := ⟨p.x, p.y⟩
  have nonzero : z ≠ 0 := by
    intro zero
    apply Transition.overlap_ne_zero p overlap
    exact Point.ext (congrArg Gaussian.Basic.Canonical.re zero) (congrArg Gaussian.Basic.Canonical.im zero)
  have image : (⟨(Transition.map.eval p).x, (Transition.map.eval p).y⟩ : Canonical) = z⁻¹ := by
    rw [Transition.map_eval p overlap]
    apply Gaussian.Basic.ext
    · rfl
    · change -(p.y / _) = -p.y / _
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct, neg_mul]
      rfl
  rw [image, Line.Matrix.act_invert_one]
  change (1 : Canonical) * 1 = z⁻¹ * z
  rw [one_mul, Gaussian.Basic.Canonical.inv_mul_cancel z nonzero]

/-- Valid homogeneous representatives of the same point have identical sphere readings. -/
theorem projectivePosition_eq_of_equivalent {x y : Line.GaussianLine}
    (hx : Line.Gaussian.Proj.HasNonzeroCoordinate x) (hy : Line.Gaussian.Proj.HasNonzeroCoordinate y)
    (same : x.Equivalent y) : projectivePosition x = projectivePosition y := by
  have finite {a b : Line.GaussianLine} (ha : Line.Gaussian.Proj.HasNonzeroCoordinate a)
      (hb : b.q ≠ 0) (eqv : a.Equivalent b) : projectivePosition a = projectivePosition b := by
    have e := Line.Gaussian.Proj.equivalent_trans eqv (Line.Gaussian.Proj.equivalent_affineReading b hb)
      (Or.inr hb) (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _)
    have den := Line.Gaussian.Proj.denominator_ne_zero_of_equivalent_affine ha e
    rw [projectivePosition, ite_eq_right den, Line.Gaussian.Proj.affineReading_eq_of_equivalent den e]
    exact (ite_eq_right hb).symm
  by_cases yPole : y.q = 0
  · by_cases xPole : x.q = 0
    · exact (ite_eq_left xPole).trans (ite_eq_left yPole).symm
    · exact (finite hy xPole same.symm).symm
  · exact finite hx yPole same

private theorem reciprocal_valid {x : Line.GaussianLine} (hx : Line.Gaussian.Proj.HasNonzeroCoordinate x) :
    Line.Gaussian.Proj.HasNonzeroCoordinate (Line.Matrix.act (Line.Matrix.invert 1) x) := by
  rw [Line.Matrix.act_invert_one]
  exact hx.elim Or.inr Or.inl

/-- The reciprocal affine representative decodes in the original opposite chart, including at its origin. -/
theorem projectivePosition_reciprocal_affine (p : Point Rational) :
    projectivePosition (Line.Matrix.act (Line.Matrix.invert 1) (Proj.affine (⟨p.x, p.y⟩ : Canonical))) =
      Opposite.position p := by
  by_cases zero : p = ⟨0, 0⟩
  · subst p
    rw [Line.Matrix.act_invert_one, Opposite.position_reflection, position_readback]
    exact projectivePosition_omega.trans (by decide +kernel)
  · have overlap := Transition.overlap_of_ne_zero p zero
    rw [projectivePosition_eq_of_equivalent (reciprocal_valid (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _))
      (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) (transition_projective p overlap), projectivePosition_affine]
    have agreement := Transition.position_agreement (Transition.map.eval p) (Transition.image_overlap p overlap)
    rw [Transition.map_involutive p overlap] at agreement
    exact agreement.symm

/-- Exchanging homogeneous coordinates fixes the first sphere coordinate and reverses the other two.
This holds for all valid representatives, including both poles. -/
theorem projectivePosition_reciprocal {x : Line.GaussianLine} (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x) :
    projectivePosition (Line.Matrix.act (Line.Matrix.invert 1) x) =
      ⟨(projectivePosition x).t, -(projectivePosition x).r, -(projectivePosition x).s⟩ := by
  by_cases pole : x.q = 0
  · have same := Line.Matrix.act_respects_equivalent (Line.Matrix.invert 1) (equivalent_omega pole)
    rw [projectivePosition_eq_of_equivalent (reciprocal_valid valid)
      (reciprocal_valid Line.Gaussian.Proj.omega_hasNonzeroCoordinate) same,
      Line.Matrix.act_invert_one, show projectivePosition x = ⟨0, 0, 1⟩ from ite_eq_left pole]
    change projectivePosition (Proj.affine 0) = _
    rw [projectivePosition_affine, position_readback]
    decide +kernel
  · let z := Line.Gaussian.Proj.affineReading x
    have same := Line.Matrix.act_respects_equivalent (Line.Matrix.invert 1)
      (Line.Gaussian.Proj.equivalent_affineReading x pole)
    rw [projectivePosition_eq_of_equivalent (reciprocal_valid valid)
      (reciprocal_valid (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _)) same]
    have read : projectivePosition x = position ⟨z.re, z.im⟩ := ite_eq_right pole
    rw [read]
    exact (projectivePosition_reciprocal_affine ⟨z.re, z.im⟩).trans (Opposite.position_reflection _)

namespace Coverage

/-- Encode the retained disk coordinates in their selected chart. The opposite chart swaps the homogeneous pair. -/
@[expose] def homogeneousCoordinates {v : Vector3 Rational} (coverage : Coverage v) : Line.GaussianLine :=
  match coverage with
  | .inl p => Proj.affine ⟨p.val.x, p.val.y⟩
  | .inr p => Line.Matrix.act (Line.Matrix.invert 1) (Proj.affine ⟨p.val.x, p.val.y⟩)

/-- Both choices of hemisphere chart encode a valid projective point, even at chart origin. -/
theorem homogeneousCoordinates_valid {v : Vector3 Rational} (coverage : Coverage v) :
    Line.Gaussian.Proj.HasNonzeroCoordinate coverage.homogeneousCoordinates := by
  cases coverage with
  | inl p => exact Line.Gaussian.Proj.affine_hasNonzeroCoordinate _
  | inr p => exact reciprocal_valid (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _)

/-- The original hemisphere coordinates decode to their ambient point, independently of the chart choice. -/
theorem projectivePosition_coordinates {v : Vector3 Rational} (coverage : Coverage v) :
    projectivePosition coverage.homogeneousCoordinates = v := by
  cases coverage with
  | inl p => exact (projectivePosition_affine ⟨p.val.x, p.val.y⟩).trans p.property.2.2.1
  | inr p => exact (projectivePosition_reciprocal_affine p.val).trans p.property.2.2.1

end Coverage

end Purelib.Geometry.Space.Sphere.Stereographic

end
