module

public import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
public import Purelib.Geometry.Triangles.Metric
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Rational intrinsic charts of spatial faces

The two original spatial edges define a rational Gram chart with local
vertices `(0,0),(1,0),(0,1)`. Its matrix, positive determinant and metric
readbacks are derived from those same edges, without an orthonormal frame or
root operation. Chart certificates retain their source edges as indices.
-/

public section

namespace Purelib.Geometry.Space.Face

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

namespace Chart

variable {K : Type*} [ExplicitField K]

/-- Compute and retain the Gram form of the two original spatial edge vectors. -/
@[expose] def gram (first second : Vector3 K) : Gram K :=
  let a := first.quadrance
  let b := Vector3.dot first second
  let c := second.quadrance
  Gram.ofCoefficients a b c

/-- Realize local coordinates as the indicated combination of the original spatial edges. -/
@[expose] def coordinates (first second : Vector3 K) (point : Point K) : Vector3 K :=
  Vector3.add (Vector3.scale point.x first) (Vector3.scale point.y second)

/-- The local origin realizes the actual spatial zero displacement. -/
theorem coordinates_origin (first second : Vector3 K) : coordinates first second ⟨0, 0⟩ = ⟨0, 0, 0⟩ := by
  apply Vector3.ext <;> unfold coordinates Vector3.add Vector3.scale <;> ring1

/-- The first local unit vector realizes the original first spatial edge. -/
theorem coordinates_first (first second : Vector3 K) : coordinates first second ⟨1, 0⟩ = first := by
  apply Vector3.ext <;> unfold coordinates Vector3.add Vector3.scale <;> ring1

/-- The second local unit vector realizes the original second spatial edge. -/
theorem coordinates_second (first second : Vector3 K) : coordinates first second ⟨0, 1⟩ = second := by
  apply Vector3.ext <;> unfold coordinates Vector3.add Vector3.scale <;> ring1

/-- The chart determinant is the Euclidean quadrance of the original cross product. -/
theorem gram_determinant (first second : Vector3 K) :
    (gram first second).determinant = (Vector3.cross first second).quadrance := by
  have identity := Vector3.binet_cauchy first second first second
  rewrite [Vector3.dot_comm second first] at identity
  exact identity.symm

/-- Chart pairing equals the spatial dot product of the actual coordinate realizations. -/
theorem gram_pairing (first second : Vector3 K) (left right : Point K) :
    (gram first second).pairing left right =
      Vector3.dot (coordinates first second left) (coordinates first second right) := by
  unfold gram Gram.ofCoefficients Gram.ofMatrix Gram.pairing Vector3.quadrance
    coordinates Vector3.add Vector3.scale Vector3.dot
  ring1

/-- Chart quadrance is the actual spatial quadrance of the coordinate realization. -/
theorem gram_quadrance (first second : Vector3 K) (point : Point K) :
    (gram first second).quadrance point = (coordinates first second point).quadrance :=
  gram_pairing first second point point

/-- A nonzero original cross product proves positivity of the derived rational chart. -/
theorem gram_positive (first second : Vector3 Rational)
    (noncollinear : Vector3.cross first second ≠ ⟨0, 0, 0⟩) : (gram first second).Positive := by
  have firstNonzero : first ≠ ⟨0, 0, 0⟩ := by
    intro zero
    apply noncollinear
    rewrite [zero]
    apply Vector3.ext <;> unfold Vector3.cross <;> ring1
  constructor
  · exact Vector3.Rational.quadrance_pos first firstNonzero
  · rewrite [gram_determinant]
    exact Vector3.Rational.quadrance_pos _ noncollinear

end Chart

set_option genInjectivity false in
/-- A positive intrinsic chart indexed by its original rational spatial edges.

The retained form is the computed Gram form of those edges. The positivity
certificate concerns that same cache, rather than a separate comparison metric.
-/
structure Chart (first second : Vector3 Rational) where
  /-- The computed form retained for all local metric operations. -/
  form : Gram Rational
  /-- The cache uses the exact original spatial edges. -/
  form_eq : form = Chart.gram first second
  /-- The retained form is a positive metric. -/
  positive : form.Positive

constructive_injectivity Chart

namespace Chart

/-- Build a positive chart from the original edges and their nonzero cross product. -/
@[expose] def ofEdges (first second : Vector3 Rational)
    (noncollinear : Vector3.cross first second ≠ ⟨0, 0, 0⟩) : Chart first second :=
  let form := gram first second
  ⟨form, rfl, gram_positive first second noncollinear⟩

set_option genInjectivity false in
/-- Preparation of the original face yields a positive chart or proves its cross product vanishes. -/
inductive Preparation (first second : Vector3 Rational) where
  /-- The actual spatial face has its retained positive intrinsic chart. -/
  | regular (chart : Chart first second)
  /-- The original spatial edges are collinear, including zero-edge inputs. -/
  | degenerate (violation : Vector3.cross first second = ⟨0, 0, 0⟩)

constructive_injectivity Preparation

/-- Prepare a chart by computing the original cross product once and checking its three coordinates. -/
@[expose] def prepare (first second : Vector3 Rational) : Preparation first second :=
  let normal := Vector3.cross first second
  if vanishes : normal.t = 0 ∧ normal.r = 0 ∧ normal.s = 0 then
    .degenerate (Vector3.ext vanishes.1 vanishes.2.1 vanishes.2.2)
  else
    .regular (ofEdges first second (fun zero => vanishes
      ⟨congrArg Vector3.t zero, congrArg Vector3.r zero, congrArg Vector3.s zero⟩))

/-- A degenerate original spatial face has zero Gram determinant, violating positive-metric admission. -/
theorem determinant_zero_of_degenerate (first second : Vector3 Rational)
    (violation : Vector3.cross first second = ⟨0, 0, 0⟩) : (gram first second).determinant = 0 := by
  rewrite [gram_determinant, violation]
  change (0 : Rational) * 0 + 0 * 0 + 0 * 0 = 0
  rewrite [mul_zero, add_zero, add_zero]
  rfl

/-- Pairing in the retained chart equals the original spatial realization's dot product. -/
theorem pairing_readback {first second : Vector3 Rational} (chart : Chart first second) (left right : Point Rational) :
    chart.form.pairing left right =
      Vector3.dot (coordinates first second left) (coordinates first second right) := by
  rewrite [chart.form_eq]
  exact gram_pairing first second left right

/-- Quadrance in the retained chart equals the original spatial realization's quadrance. -/
theorem quadrance_readback {first second : Vector3 Rational} (chart : Chart first second) (point : Point Rational) :
    chart.form.quadrance point = (coordinates first second point).quadrance :=
  chart.pairing_readback point point

/-- Construct the actual three local metric corners and their half-turn dissection. -/
@[expose] def dissection {first second : Vector3 Rational} (chart : Chart first second) :
    Triangles.Metric.Dissection chart.form ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ :=
  Triangles.Metric.Dissection.ofVertices chart.form chart.positive _ _ _ (by
    change (0 : Rational) < (1 - 0) * (1 - 0) - (0 - 0) * (0 - 0)
    decide)

end Chart

end Purelib.Geometry.Space.Face
