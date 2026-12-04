module

public import Purelib.Geometry.Surfaces.Implicit.Jet
public import Purelib.Geometry.Surfaces.Implicit.Local

/-! # Retained polynomial derivatives on the original implicit patch box -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data renaming Vector → FiniteEntries
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Place the selected normal last and the two transverse axes in positive cyclic order. -/
@[expose] public def graphAxes (normal : Fin 3) : Vector3 (Fin 3) :=
  if normal.val = 0 then ⟨1, 2, normal⟩
  else if normal.val = 1 then ⟨2, 0, normal⟩
  else ⟨0, 1, normal⟩

/-- The original chart order uses each ambient axis once. -/
public theorem graphAxes_distinct : ∀ normal : Fin 3,
    let axes := graphAxes normal
    axes.t ≠ axes.r ∧ axes.t ≠ normal ∧ axes.r ≠ normal := by decide +kernel

/-- The graph order accounts for every original ambient coordinate. -/
public theorem graphAxes_complete : ∀ normal axis : Fin 3,
    let axes := graphAxes normal
    axis = axes.t ∨ axis = axes.r ∨ axis = normal := by decide +kernel

/-- The last graph axis is the actual original normal. -/
public theorem graphAxes_normal (normal : Fin 3) : (graphAxes normal).s = normal := by
  unfold graphAxes
  split
  · rfl
  · split <;> rfl

/-- Copy one vector of ambient entries in the original graph's coordinate order. -/
private def inAxes {K : Type} (axes : Vector3 (Fin 3)) (entry : Fin 3 → K) : Vector3 K :=
  ⟨entry axes.t, entry axes.r, entry axes.s⟩

/-- Reindex both slots of the same ambient matrix by the original graph's axes. -/
private def matrixInAxes {K : Type} (axes : Vector3 (Fin 3)) (entry : Fin 3 → Fin 3 → K) : Matrix3 K :=
  ⟨entry axes.t axes.t, entry axes.t axes.r, entry axes.t axes.s,
    entry axes.r axes.t, entry axes.r axes.r, entry axes.r axes.s,
    entry axes.s axes.t, entry axes.s axes.r, entry axes.s axes.s⟩

set_option genInjectivity false in
/-- The first and second derivative polynomials and their intervals on the same original patch box.

The first derivatives and intervals are the cache used by the original
regularity test. The second derivatives use those same polynomials. Both
entries of a mixed pair retain their actual ordered derivative indices.
-/
public structure PolynomialJet {equation : Sparse Rational 3} {box : Box}
    (first : DerivativeRanges equation box) where
  /-- Materialized second derivative polynomials in original ambient row and column order. -/
  seconds : FiniteEntries (FiniteEntries (Sparse Rational 3) 3) 3
  /-- Each second derivative differentiates the retained first-derivative polynomial. -/
  seconds_eq : ∀ row column, (seconds.get row).get column = (first.polynomials.get row).coordinateDerivative column
  /-- Materialized intervals for the original second derivatives, on the same patch box. -/
  secondBounds : FiniteEntries (FiniteEntries Bounds 3) 3
  /-- Each interval comes from its exact materialized polynomial. -/
  secondBounds_eq : ∀ row column, (secondBounds.get row).get column = ((seconds.get row).get column).enclose box.axis

namespace PolynomialJet

variable {equation : Sparse Rational 3} {box : Box} {first : DerivativeRanges equation box}

/-- Materialize the original ordered second derivatives and enclose each once on the accepted box. -/
public def ofRanges (first : DerivativeRanges equation box) : PolynomialJet first := by
  let entry := fun row column => (first.polynomials.get row).coordinateDerivative column
  let rows := vectorOfFn fun row => vectorOfFn (entry row)
  let interval := fun row column => ((rows.get row).get column).enclose box.axis
  let bounds := vectorOfFn fun row => vectorOfFn (interval row)
  refine ⟨rows, ?_, bounds, ?_⟩
  · intro row column
    dsimp only [rows]
    rw [vectorOfFn_apply, vectorOfFn_apply]
  · intro row column
    dsimp only [bounds]
    rw [vectorOfFn_apply, vectorOfFn_apply]

/-- Reindex the exact accepted first derivative ranges into the graph coordinates. -/
public def gradientBounds (first : DerivativeRanges equation box) (normal : Fin 3) : Vector3 Bounds :=
  inAxes (graphAxes normal) first.bounds.get

/-- The graph pivot interval is the same interval selected by the original sign inspection. -/
public theorem gradientBounds_pivot (first : DerivativeRanges equation box) (normal : Fin 3) :
    (gradientBounds first normal).s = first.bounds.get normal := by
  change first.bounds.get (graphAxes normal).s = first.bounds.get normal
  rw [graphAxes_normal]

/-- Reindex both axes of the retained ambient Hessian intervals into graph coordinates. -/
public def hessianBounds (saved : PolynomialJet first) (normal : Fin 3) : Matrix3 Bounds :=
  matrixInAxes (graphAxes normal) fun row column => (saved.secondBounds.get row).get column

/-- Evaluate the original retained first derivative polynomials in the graph's axis order. -/
public def gradient (first : DerivativeRanges equation box) (normal : Fin 3) (point : Fin 3 → Rational) :
    Vector3 Rational :=
  inAxes (graphAxes normal) fun coordinate => (first.polynomials.get coordinate).eval point

/-- Evaluate the original retained second derivative polynomials in the same graph axis order. -/
public def hessian (saved : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational) :
    Matrix3 Rational :=
  matrixInAxes (graphAxes normal) fun row column => ((saved.seconds.get row).get column).eval point

/-- A cached second range encloses the actual retained second derivative at the original point. -/
public theorem second_contains (saved : PolynomialJet first) (row column : Fin 3)
    {point : Fin 3 → Rational} (inside : box.Contains point) :
    ((saved.secondBounds.get row).get column).Contains (((saved.seconds.get row).get column).eval point) := by
  rw [saved.secondBounds_eq]
  exact ((saved.seconds.get row).get column).eval_mem_enclose box.axis point inside

/-- The same graph-ordered cached ranges enclose all three original first derivatives. -/
public theorem gradient_mem (first : DerivativeRanges equation box) (normal : Fin 3)
    {point : Fin 3 → Rational} (inside : box.Contains point) :
    let bounds := gradientBounds first normal
    let value := gradient first normal point
    bounds.t.Contains value.t ∧ bounds.r.Contains value.r ∧ bounds.s.Contains value.s :=
  let axes := graphAxes normal
  ⟨first.containsPolynomial axes.t inside, first.containsPolynomial axes.r inside,
    first.containsPolynomial axes.s inside⟩

/-- All nine graph-ordered Hessian ranges contain their original directed second derivatives. -/
public theorem hessian_mem (saved : PolynomialJet first) (normal : Fin 3)
    {point : Fin 3 → Rational} (inside : box.Contains point) :
    let bounds := saved.hessianBounds normal
    let value := saved.hessian normal point
    bounds.tt.Contains value.tt ∧ bounds.tr.Contains value.tr ∧ bounds.ts.Contains value.ts ∧
    bounds.rt.Contains value.rt ∧ bounds.rr.Contains value.rr ∧ bounds.rs.Contains value.rs ∧
    bounds.st.Contains value.st ∧ bounds.sr.Contains value.sr ∧ bounds.ss.Contains value.ss :=
  let axes := graphAxes normal
  ⟨saved.second_contains axes.t axes.t inside, saved.second_contains axes.t axes.r inside,
    saved.second_contains axes.t axes.s inside, saved.second_contains axes.r axes.t inside,
    saved.second_contains axes.r axes.r inside, saved.second_contains axes.r axes.s inside,
    saved.second_contains axes.s axes.t inside, saved.second_contains axes.s axes.r inside,
    saved.second_contains axes.s axes.s inside⟩

/-- The actual graph pivot reads the corresponding original first partial of the equation. -/
public theorem gradient_pivot (first : DerivativeRanges equation box) (normal : Fin 3) (point : Fin 3 → Rational) :
    (gradient first normal point).s = (equation.coordinateDerivative normal).eval point := by
  change (first.polynomials.get (graphAxes normal).s).eval point = _
  rw [graphAxes_normal, first.polynomials_eq]

/-- The originally accepted sign certifies the dependent partial at every point of the same box. -/
public theorem gradient_pivot_ne_zero (first : DerivativeRanges equation box) (normal : Fin 3)
    (sign : StrictSign (first.bounds.get normal)) {point : Fin 3 → Rational} (inside : box.Contains point) :
    (gradient first normal point).s ≠ 0 := by
  rw [gradient_pivot]
  exact first.derivative_ne_zero normal sign inside

/-- Every retained second derivative is the published iterated derivative of the original equation. -/
public theorem second_original (saved : PolynomialJet first) (row column : Fin 3) :
    (saved.seconds.get row).get column = (equation.coordinateDerivative row).coordinateDerivative column := by
  rw [saved.seconds_eq, first.polynomials_eq]

/-- The cached gradient has the original three differentiated values in the selected graph order. -/
public theorem gradient_original (first : DerivativeRanges equation box) (normal : Fin 3)
    (point : Fin 3 → Rational) :
    let axes := graphAxes normal
    let eval := fun axis => (equation.coordinateDerivative axis).eval point
    gradient first normal point = ⟨eval axes.t, eval axes.r, eval normal⟩ := by
  simp only [-eq_self, -iff_self, gradient, inAxes, first.polynomials_eq, graphAxes_normal]
  rfl

/-- The cached Hessian retains both original differentiation indices in the actual graph order. -/
public theorem hessian_original (saved : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational) :
    let axes := graphAxes normal
    let eval := fun row column => ((equation.coordinateDerivative row).coordinateDerivative column).eval point
    saved.hessian normal point =
      ⟨eval axes.t axes.t, eval axes.t axes.r, eval axes.t normal,
        eval axes.r axes.t, eval axes.r axes.r, eval axes.r normal,
        eval normal axes.t, eval normal axes.r, eval normal normal⟩ := by
  simp only [-eq_self, -iff_self, hessian, matrixInAxes, saved.second_original, graphAxes_normal]
  rfl

end PolynomialJet

end Purelib.Geometry.Surfaces.Implicit
