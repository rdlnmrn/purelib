module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Chart
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip
import Purelib.Polynomial.Multivariate.Composition
import Purelib.Data.Fin.Cases

/-! # Exact ambient polynomial trimming of an original rational graph chart -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Pull the original ambient clipping polynomial back along the actual oriented graph coordinates.

The chosen normal axis is retained in the original ambient order. The
result is a sparse polynomial on the unchanged rational parameter plane.
-/
public def ambientTrimPolynomial (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) : Sparse Rational 2 :=
  let graph : Vector3 (Sparse Rational 2) := ⟨Sparse.atom 0, Sparse.atom 1, height⟩
  ambient.compose (ambientCoordinate (inAmbientOrder normal graph))

/-- The composed sparse polynomial reads the literal ambient inequality on the original lifted point. -/
public theorem ambientTrimPolynomial_eval (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) (tag : Canonical) :
    clipValue (ambientTrimPolynomial height normal ambient) tag =
      ambient.eval (ambientCoordinate (polynomialPosition height normal ⟨tag.re, tag.im⟩)) := by
  unfold clipValue ambientTrimPolynomial
  rw [Sparse.eval_compose]
  apply Sparse.eval_congr
  intro axis
  rcases Purelib.Data.Fin.Cases.three normal with rfl | rfl | rfl <;>
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;>
    first
    | rfl
    | exact Sparse.eval_atom (⟨tag.re, tag.im⟩ : Point Rational).environment (0 : Fin 2)
    | exact Sparse.eval_atom (⟨tag.re, tag.im⟩ : Point Rational).environment (1 : Fin 2)

/-- The actual physical region keeps the selected ambient half of the original polynomial graph. -/
@[expose] public def PolynomialAmbientTrimmed (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) (root : Box) (physical : Vector3 Rational) : Prop :=
  PolynomialTrimmed height normal (fun point => root.Contains ⟨point.x, point.y⟩) physical ∧
    ambient.eval (ambientCoordinate physical) ≤ 0

/-- The exact pulled-back domain uses the original rectangle and original parameter coordinates. -/
@[expose] public def ambientTrimDomain (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) (root : Box) (point : Point Rational) : Prop :=
  let tag : Canonical := ⟨point.x, point.y⟩
  root.Contains tag ∧ clipValue (ambientTrimPolynomial height normal ambient) tag ≤ 0

/-- The original graph lift and inverse chart the actual ambient polynomial trim on their retained coordinates. -/
public theorem polynomialAmbientChart (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) (root : Box) :
    Chart (polynomialPosition height normal) (polynomialCoordinates normal)
      (ambientTrimDomain height normal ambient root) (PolynomialAmbientTrimmed height normal ambient root) where
  image_mem point inside :=
    ⟨(polynomialChart height normal (fun point => root.Contains ⟨point.x, point.y⟩)).image_mem point inside.1,
      ambientTrimPolynomial_eval height normal ambient ⟨point.x, point.y⟩ ▸ inside.2⟩
  coordinates_mem physical inside := by
    refine ⟨inside.1.2, ?_⟩
    rw [ambientTrimPolynomial_eval]
    rw [polynomialPosition_coordinates height normal physical inside.1.1]
    exact inside.2
  coordinates_position point _ := polynomialCoordinates_position height normal point
  position_coordinates point inside := polynomialPosition_coordinates height normal point inside.1.1

/-- Observe the actual ambient trim on an existing graph-area sample mesh.

The ambient polynomial is pulled back once; each original weighted
source sample retains that exact polynomial's certified leaf range.
-/
public def observeAmbientTrim (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
    (original : Observation mesh source) :
    ClipObservation original (ambientTrimPolynomial height normal ambient) :=
  original.clip (ambientTrimPolynomial height normal ambient)

/-- Return the original signed clip observation together with its finite area-budget decision.

Both result branches retain the computed leaf ranges and unresolved cells.
A paid numerical radius can coexist with unresolved boundary geometry.
-/
public def requestAmbientTrim (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
    (original : Observation mesh source) (budget : Rational) (positive : 0 < budget) :
    Σ saved : ClipObservation original (ambientTrimPolynomial height normal ambient), saved.Outcome budget :=
  let saved := observeAmbientTrim height normal ambient original
  ⟨saved, saved.request budget positive⟩

/-- The physical ambient predicate has the same original tagged reading as its polynomial pullback. -/
public theorem ambientTrim_mask_eq (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    {root : Box} {mesh : Mesh root} {source : Canonical → Rational} (original : Observation mesh source) :
    (original.mask (fun tag =>
      ambient.eval (ambientCoordinate (polynomialPosition height normal ⟨tag.re, tag.im⟩)) ≤ 0)).total =
      (original.mask (fun tag => clipValue (ambientTrimPolynomial height normal ambient) tag ≤ 0)).total := by
  rw [Observation.total_reading, Observation.total_reading]
  apply reading_congr
  intro tag _
  rw [ambientTrimPolynomial_eval]

/-- The omitted signed area bound compares directly to the literal ambient predicate at the original physical tags. -/
public theorem ambientTrim_mask_sub_interior_le (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
    (original : Observation mesh source) :
    let saved := observeAmbientTrim height normal ambient original
    let active := fun tag : Canonical =>
      ambient.eval (ambientCoordinate (polynomialPosition height normal ⟨tag.re, tag.im⟩)) ≤ 0
    Purelib.Data.Rat.Fraction.abs ((original.mask active).total - saved.interiorTotal) ≤ saved.omissionBound := by
  dsimp only
  rw [ambientTrim_mask_eq]
  exact (observeAmbientTrim height normal ambient original).originalMask_sub_interior_le

/-- Every actual original ambient level point in the rectangle appears in the retained contact support. -/
public theorem liftedTrim_zero_covered (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
    (original : Observation mesh source) {tag : Canonical} (inside : root.Contains tag)
    (zero : ambient.eval (ambientCoordinate (polynomialPosition height normal ⟨tag.re, tag.im⟩)) = 0) :
    ∃ cell ∈ (observeAmbientTrim height normal ambient original).unresolvedCells,
      cell.sample.box.Contains tag :=
  (observeAmbientTrim height normal ambient original).zero_covered inside
    ((ambientTrimPolynomial_eval height normal ambient tag).trans zero)

end Purelib.Geometry.Surfaces.Implicit.Graph
