module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Polynomial.Multivariate.Composition
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-! # Exact charts of trimmed rational polynomial graphs -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Read the displayed ambient vector in the original polynomial variable order. -/
@[expose] public def ambientCoordinate {Value : Type} (point : Vector3 Value) (coordinate : Fin 3) : Value :=
  if coordinate.val = 0 then point.t else if coordinate.val = 1 then point.r else point.s

/-- Place a displayed transverse pair and its normal entry in the original ambient order. -/
@[expose] public def inAmbientOrder {Value : Type} (normal : Fin 3) (graph : Vector3 Value) : Vector3 Value :=
  if normal.val = 0 then ⟨graph.s, graph.t, graph.r⟩
  else if normal.val = 1 then ⟨graph.r, graph.s, graph.t⟩
  else graph

/-- Project the position onto the selected graph's original positively ordered transverse axes. -/
@[expose] public def polynomialCoordinates (normal : Fin 3) (point : Vector3 Rational) : Point Rational :=
  let axes := graphAxes normal
  ⟨ambientCoordinate point axes.t, ambientCoordinate point axes.r⟩

/-- Lift the original transverse coordinates and the literal height into the ambient graph axes. -/
@[expose] public def polynomialPosition (height : Sparse Rational 2) (normal : Fin 3)
    (point : Point Rational) : Vector3 Rational :=
  inAmbientOrder normal ⟨point.x, point.y, height.eval point.environment⟩

/-- An actual polynomial graph position projects back to its original transverse point. -/
public theorem polynomialCoordinates_position (height : Sparse Rational 2) (normal : Fin 3)
    (point : Point Rational) : polynomialCoordinates normal (polynomialPosition height normal point) = point := by
  rcases Purelib.Data.Fin.Cases.three normal with rfl | rfl | rfl <;> rfl

/-- The normal coordinate of the lifted point is the original height evaluation. -/
private theorem position_normal (height : Sparse Rational 2) (normal : Fin 3) (point : Point Rational) :
    ambientCoordinate (polynomialPosition height normal point) normal = height.eval point.environment := by
  rcases Purelib.Data.Fin.Cases.three normal with rfl | rfl | rfl <;> rfl

/-- Embed the original height along the selected transverse axes and subtract it from the normal variable. -/
@[expose] public def polynomialEquation (height : Sparse Rational 2) (normal : Fin 3) : Sparse Rational 3 :=
  let axes := graphAxes normal
  (Sparse.atom normal).sub (height.compose (fun index =>
    Sparse.atom (if index.val = 0 then axes.t else axes.r)))

/-- The sparse graph equation reads the selected normal coordinate minus the original transverse height. -/
public theorem polynomialEquation_eval (height : Sparse Rational 2) (normal : Fin 3) (ambient : Fin 3 → Rational) :
    (polynomialEquation height normal).eval ambient =
      ambient normal - height.eval
        (⟨ambient (graphAxes normal).t, ambient (graphAxes normal).r⟩ : Point Rational).environment := by
  dsimp only [polynomialEquation]
  rw [Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_compose]
  apply congrArg (fun value => ambient normal - value)
  apply Sparse.eval_congr
  intro index
  rw [Sparse.eval_atom]
  exact Fin.cases rfl (Fin.cases rfl (fun impossible => Fin.elim0 impossible)) index

/-- Every normalized polynomial graph position is an exact zero of its original sparse equation. -/
public theorem polynomialPosition_zero (height : Sparse Rational 2) (normal : Fin 3) (point : Point Rational) :
    (polynomialEquation height normal).eval (ambientCoordinate (polynomialPosition height normal point)) = 0 := by
  rw [polynomialEquation_eval, position_normal]
  change height.eval point.environment -
    height.eval (polynomialCoordinates normal (polynomialPosition height normal point)).environment = 0
  rw [polynomialCoordinates_position]
  ring1

/-- Projection followed by lifting recovers the original physical graph point on the sparse level. -/
public theorem polynomialPosition_coordinates (height : Sparse Rational 2) (normal : Fin 3)
    (point : Vector3 Rational) (zero : (polynomialEquation height normal).eval (ambientCoordinate point) = 0) :
    polynomialPosition height normal (polynomialCoordinates normal point) = point := by
  rw [polynomialEquation_eval] at zero
  let value := height.eval (polynomialCoordinates normal point).environment
  have difference : ambientCoordinate point normal - value = 0 := zero
  have normalEq : value = ambientCoordinate point normal := by
    calc
      value = ambientCoordinate point normal - (ambientCoordinate point normal - value) := by ring1
      _ = _ := by rw [difference]; ring1
  rcases Purelib.Data.Fin.Cases.three normal with rfl | rfl | rfl
  · exact Vector3.ext normalEq rfl rfl
  · exact Vector3.ext rfl normalEq rfl
  · exact Vector3.ext rfl rfl normalEq

/-- The actual sparse graph level trimmed by the supplied original transverse domain. -/
@[expose] public def PolynomialTrimmed (height : Sparse Rational 2) (normal : Fin 3)
    (domain : Point Rational → Prop) (point : Vector3 Rational) : Prop :=
  (polynomialEquation height normal).eval (ambientCoordinate point) = 0 ∧
    domain (polynomialCoordinates normal point)

/-- The original height charts its exact sparse zero level on any admitted transverse domain. -/
public theorem polynomialChart (height : Sparse Rational 2) (normal : Fin 3) (domain : Point Rational → Prop) :
    Chart (polynomialPosition height normal) (polynomialCoordinates normal) domain
      (PolynomialTrimmed height normal domain) where
  image_mem point inside :=
    ⟨polynomialPosition_zero height normal point, (polynomialCoordinates_position height normal point).symm ▸ inside⟩
  coordinates_mem _ inside := inside.2
  coordinates_position point _ := polynomialCoordinates_position height normal point
  position_coordinates point inside := polynomialPosition_coordinates height normal point inside.1

/-- Retain a supplied equation and ambient box when they read the same polynomial graph on the trim.

The original equation is compared pointwise on its checked box. The
supplied inclusion puts every graph point of the trim inside that box.
-/
public theorem polynomialChartOfReadback (height : Sparse Rational 2) (normal : Fin 3)
    (equation : Sparse Rational 3) (box : Box) (domain : Point Rational → Prop)
    (imageInside : ∀ point, domain point → box.Contains (ambientCoordinate (polynomialPosition height normal point)))
    (readback : ∀ point, box.Contains (ambientCoordinate point) →
      equation.eval (ambientCoordinate point) = (polynomialEquation height normal).eval (ambientCoordinate point)) :
    Chart (polynomialPosition height normal) (polynomialCoordinates normal) domain
      (fun point => box.Contains (ambientCoordinate point) ∧
        equation.eval (ambientCoordinate point) = 0 ∧ domain (polynomialCoordinates normal point)) where
  image_mem point inside :=
    let admitted := imageInside point inside
    let original := (polynomialChart height normal domain).image_mem point inside
    ⟨admitted, (readback _ admitted).trans original.1, original.2⟩
  coordinates_mem _ inside := inside.2.2
  coordinates_position point _ := polynomialCoordinates_position height normal point
  position_coordinates point inside :=
    polynomialPosition_coordinates height normal point ((readback point inside.1).symm.trans inside.2.1)

/-- The two polynomial graph tangents use the actual formal height partials and original ambient axes. -/
public def polynomialTangent (height : Sparse Rational 2) (normal : Fin 3) (point : Point Rational)
    (direction : Fin 2) : Vector3 Rational :=
  let slope := polynomialSlope height point
  inAmbientOrder normal (Fin.cases (tangentX slope) (fun _ => tangentY slope) direction)

/-- Returning graph axes to ambient order preserves the original Euclidean pairing. -/
private theorem ambient_dot (normal : Fin 3) (first last : Vector3 Rational) :
    (inAmbientOrder normal first).dot (inAmbientOrder normal last) = first.dot last := by
  rcases Purelib.Data.Fin.Cases.three normal with rfl | rfl | rfl
  · change first.s * last.s + first.t * last.t + first.r * last.r = _
    dsimp only [Vector3.dot]
    ring1
  · change first.r * last.r + first.s * last.s + first.t * last.t = _
    dsimp only [Vector3.dot]
    ring1
  · rfl

/-- The retained metric field is induced by the actual tangents of the trimmed polynomial chart. -/
public theorem polynomialMetric_tangents (height : Sparse Rational 2) (normal : Fin 3)
    (point : Point Rational) :
    let first := polynomialTangent height normal point 0
    let last := polynomialTangent height normal point 1
    (polynomialMetric height).formAt point =
      Gram.ofCoefficients (first.dot first) (first.dot last) (last.dot last) := by
  rw [polynomialMetric_formAt, gram]
  dsimp only [polynomialTangent]
  rewrite [ambient_dot, ambient_dot, ambient_dot]
  rfl

end Purelib.Geometry.Surfaces.Implicit.Graph
