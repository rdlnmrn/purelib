module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Enclosure
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial

/-! # Curvature enclosures from accepted polynomial patch jets -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialJet

open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {box : Box} {first : DerivativeRanges equation box}

/-- Use the original regular pivot and the same materialized jet to bound Gaussian curvature and the Gram determinant.

The accepted first range remains the pivot witness after reindexing. The
original patch and its source polynomial remain indices of the jet.
-/
public def encloseCurvature (jet : PolynomialJet first) (normal : Fin 3)
    (sign : StrictSign (first.bounds.get normal)) :
    CurvatureEnclosure (gradientBounds first normal) (jet.hessianBounds normal) :=
  CurvatureEnclosure.ofSignedJet _ _
    ((congrArg StrictSign (gradientBounds_pivot first normal)).symm ▸ sign)

/-- The retained curvature enclosure reads the exact original polynomial derivatives throughout the patch box. -/
public theorem containsCurvature (jet : PolynomialJet first) (normal : Fin 3)
    (saved : CurvatureEnclosure (gradientBounds first normal) (jet.hessianBounds normal))
    {point : Fin 3 → Rational} (inside : box.Contains point) :
    let original := gradient first normal point
    saved.gaussian.Contains (gaussian original (jet.hessian normal point)) ∧
      saved.determinant.Contains (Graph.gram (Graph.slope original)).determinant :=
  saved.contains _ _ (gradient_mem first normal inside) (jet.hessian_mem normal inside)

/-- Enclose the exact original polynomial period integrand on the accepted spatial and auxiliary boxes.

The spatial coordinate inputs read from the same retained gradient and
Hessian. The auxiliary interval selects the original quarter-time values.
-/
public def periodRange (jet : PolynomialJet first) (normal : Fin 3)
    (saved : CurvatureEnclosure (gradientBounds first normal) (jet.hessianBounds normal)) (time : Bounds) :
    {range : Bounds // ∀ point, box.Contains point → ∀ tag, time.Contains tag →
      range.Contains (periodDensity (gradient first normal point) (jet.hessian normal point) tag)} :=
  let observed := saved.periodRange time
  ⟨observed.val, fun _ inside tag timeInside =>
    observed.property _ _ tag (gradient_mem first normal inside) (jet.hessian_mem normal inside) timeInside⟩

/-- Enclose the actual normalized quarter-grid reading of the same original polynomial throughout the accepted box.

The cell and auxiliary readbacks use the same materialized source ranges.
The supplied grid determines both the period sum and its normalization.
-/
public def fullTurnReadRange (jet : PolynomialJet first) (normal : Fin 3)
    (saved : CurvatureEnclosure (gradientBounds first normal) (jet.hessianBounds normal))
    (grid : QuarterPeriod.Quadrature) :
    {range : Bounds // ∀ point, box.Contains point →
      let original := gradient first normal point
      range.Contains (gaussian original (jet.hessian normal point) *
        grid.density (Graph.gram (Graph.slope original)).determinant / grid.fullTurnDenominator)} :=
  let observed := saved.fullTurnReadRange grid
  ⟨observed.val, fun _ inside =>
    observed.property _ _ (gradient_mem first normal inside) (jet.hessian_mem normal inside)⟩

end Purelib.Geometry.Surfaces.Implicit.PolynomialJet
