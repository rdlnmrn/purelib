module

public import Purelib.Geometry.Triangles.Radial.Strip.Collar
public import Purelib.Geometry.Triangles.Radial.Inverse
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The graph strip of a noncollapsed radial child -/

public section

namespace Purelib.Geometry.Triangles.Radial.Collar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment environment_zero)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {ceiling target : Rational} {current : Nat}

/-- Describe the regular child by its radial scale and second physical coordinate.

The selected original cut is the lower horizontal endpoint. The height grows
from that cut to the original outer side along the second barycentric factor.
-/
def graphStrip (collar : Collar ceiling current target) : GraphStrip :=
  ⟨⟨collar.cut, 1, collar.cut_lt_one.le⟩, .constant 0, .coordinate 0⟩

/-- The lower graph is the original scale axis. -/
private theorem lower_eq (collar : Collar ceiling current target) (scale : Rational) :
    collar.graphStrip.lowerAt scale = 0 :=
  RationalFunction.eval_constant _ _

/-- The upper graph reads the original radial scale. -/
private theorem upper_eq (collar : Collar ceiling current target) (scale : Rational) :
    collar.graphStrip.upperAt scale = scale :=
  (RationalFunction.eval_coordinate _ _).trans (environment_zero _)

/-- The selected positive cut admits the two graphs and their strict order on the entire regular child. -/
theorem graphStrip_regular (collar : Collar ceiling current target) : collar.graphStrip.Regular :=
  ⟨fun _ _ => RationalFunction.defined_constant _ _,
    fun _ _ => RationalFunction.defined_ofPolynomial _ _,
    fun scale inside => by
      rw [lower_eq, upper_eq]
      exact collar.cut_pos.trans_le inside.1⟩

/-- The graph strip retains the actual right parameter child including its original cutoff. -/
theorem graphStrip_box (collar : Collar ceiling current target) :
    collar.graphStrip.box = Box.unit.verticalRight collar.cut collar.cut_inside :=
  Box.ext rfl rfl rfl rfl

/-- In radial-scale coordinates the graph membership is the original regular physical image. -/
theorem graphStrip_contains (collar : Collar ceiling current target) (tag : Canonical) :
    collar.graphStrip.Contains ⟨tag.re + tag.im, tag.im⟩ ↔ regularImage collar.cut tag := by
  unfold GraphStrip.Contains
  rw [lower_eq, upper_eq]
  change (collar.cut ≤ tag.re + tag.im ∧ tag.re + tag.im ≤ 1) ∧ 0 ≤ tag.im ∧
      tag.im ≤ tag.re + tag.im ↔ _
  constructor
  · intro inside
    have order := (Fraction.Field.zero_add tag.im).trans_le inside.2.2
    exact ⟨⟨Arithmetic.le_of_add_le_add_right_direct order, inside.2.1, inside.1.2⟩, inside.1.1⟩
  · intro inside
    have order := Arithmetic.add_le_add_right_direct inside.1.1 tag.im
    exact ⟨⟨inside.2, inside.1.2.2⟩, inside.1.2.1, (Fraction.Field.zero_add _).symm.trans_le order⟩

/-- The affine map from radial scale and second barycentric factor to the original physical coordinates. -/
def fromScale : RationalMap := RationalMap.Affine.ofMatrix ⟨1, -1, 0, 1⟩ ⟨0, 0⟩

/-- The original radial chart is the regular graph forward map in its affine physical coordinates. -/
theorem graphStrip_forward (collar : Collar ceiling current target) (point : Point Rational)
    (inside : (Box.unit.verticalRight collar.cut collar.cut_inside).Contains (coordinate point)) :
    (fromScale.compose collar.graphStrip.forward).eval point = map.eval point := by
  rw [← collar.graphStrip_box] at inside
  have horizontal : collar.graphStrip.horizontal.Contains point.x := ⟨inside.1, inside.2.1⟩
  have inner := GraphStrip.forward_defined collar.graphStrip_regular point horizontal
  have outer : fromScale.Defined (collar.graphStrip.forward.eval point) := RationalMap.Affine.defined _ _ _
  rw [RationalMap.compose_eval _ _ point inner outer,
    GraphStrip.forward_eval collar.graphStrip_regular point horizontal, lower_eq, upper_eq, fromScale,
    RationalMap.Affine.eval, eval]
  apply Point.ext <;> simp only [Point.Affine.translationPoint, Point.Vector.transform] <;> ring1

/-- The composed graph determinant retains the original radial determinant at the same parameter. -/
theorem graphStrip_determinant (collar : Collar ceiling current target)
    (outer : RationalMap.Expressions fromScale) (inner : RationalMap.Expressions collar.graphStrip.forward)
    (composed : RationalMap.Expressions (fromScale.compose collar.graphStrip.forward))
    (original : RationalMap.Expressions map) (point : Point Rational)
    (inside : (Box.unit.verticalRight collar.cut collar.cut_inside).Contains (coordinate point)) :
    composed.determinant.eval (environment point) = original.determinant.eval (environment point) := by
  rw [← collar.graphStrip_box] at inside
  have horizontal : collar.graphStrip.horizontal.Contains point.x := ⟨inside.1, inside.2.1⟩
  have innerDefined := GraphStrip.forward_defined collar.graphStrip_regular point horizontal
  have outerDefined : fromScale.Defined (collar.graphStrip.forward.eval point) :=
    RationalMap.Affine.defined _ _ _
  rw [RationalMap.Expressions.determinant_compose outer inner composed point innerDefined outerDefined,
    RationalMap.Affine.determinant _ _ rfl outer, GraphStrip.determinant_eval collar.graphStrip_regular inner point
      horizontal, upper_eq, lower_eq, determinant original point]
  change (1 * 1 - (-1) * 0) * (point.x - 0) = point.x
  ring1

/-- The graph inverse uses the original partial rational inverse at every selected regular tag. -/
theorem graphStrip_inverse (collar : Collar ceiling current target) (tag : Canonical)
    (member : regularImage collar.cut tag) :
    collar.graphStrip.inverse.eval ⟨tag.re + tag.im, tag.im⟩ =
      inverse.eval ⟨tag.re, tag.im⟩ := by
  have inside := (collar.graphStrip_contains tag).mpr member
  rw [GraphStrip.inverse_eval collar.graphStrip_regular _ inside.1, lower_eq, upper_eq, inverse_eval]
  apply Point.ext
  · rfl
  · change (tag.im - 0) / (tag.re + tag.im - 0) = _
    rw [show tag.im - 0 = tag.im by ring1, show tag.re + tag.im - 0 = tag.re + tag.im by ring1]

/-- Compute a bounded original preimage through the graph strip's actual inverse.

The witness keeps the original right child and original forward map. In
physical coordinates it is the same result as the radial partial inverse.
-/
def regularPreimage (collar : Collar ceiling current target) (tag : Canonical)
    (member : regularImage collar.cut tag) :
    {preimage : Point Rational // (Box.unit.verticalRight collar.cut collar.cut_inside).Contains
      (coordinate preimage) ∧ coordinate (map.eval preimage) = tag} := by
  let query : Point Rational := ⟨tag.re + tag.im, tag.im⟩
  let preimage := collar.graphStrip.inverse.eval query
  have inStrip := (collar.graphStrip_contains tag).mpr member
  have original := (GraphStrip.chart collar.graphStrip_regular).coordinates_mem query inStrip
  rw [collar.graphStrip_box] at original
  refine ⟨preimage, original, ?_⟩
  have scale := collar.cut_pos.trans_le member.2
  have equals := collar.graphStrip_inverse tag member
  change coordinate (map.eval (collar.graphStrip.inverse.eval query)) = tag
  rw [equals, chart.position_coordinates ⟨tag.re, tag.im⟩ scale.ne']
  exact Canonical.ext rfl rfl

/-- The computed parameter agrees with the original radial inverse on its regular image. -/
theorem regularPreimage_original (collar : Collar ceiling current target) (tag : Canonical)
    (member : regularImage collar.cut tag) :
    (collar.regularPreimage tag member).val = inverse.eval ⟨tag.re, tag.im⟩ :=
  collar.graphStrip_inverse tag member

end Purelib.Geometry.Triangles.Radial.Collar

end
