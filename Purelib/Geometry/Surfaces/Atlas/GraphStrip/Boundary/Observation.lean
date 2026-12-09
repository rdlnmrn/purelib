module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve

/-! Attach refinement programs to the original directed graph-strip sides. -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

open Purelib.Data
open Purelib.Data renaming Vector → VectorData
open Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Multivariate (Sparse)

variable {strip : GraphStrip} {side : Index}

/-- A signed source-box programme admits the true physical-side form on this original directed boundary curve. -/
theorem admits (saved : Side strip side) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward)
    (forms composed pulled : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm strip.forward forms composed)
    (pulledOriginal : pulled = RationalMap.pullbackForm expressions composed)
    (formDefined : ∀ physical, strip.Contains physical →
      ∀ component, (forms.get component).Defined (environment physical))
    (programme : RefinementProgram)
    (source : programme.Admits (Box.sideCoefficient strip.box pulled side)) :
    programme.Admits (RationalForm.coefficient forms saved.curve saved.differential) := by
  apply source.congr
  intro time lower upper
  let native := parameter strip side time
  have nativeInside := parameter_mem strip side time lower upper
  have inside := (GraphStrip.chart regular).image_mem native nativeInside
  exact (Box.sideCoefficient_pullback strip.box side expressions forms composed pulled composedOriginal
    pulledOriginal saved.curve saved.differential time native (velocity strip side)
    (map_defined (side := side) regular time lower upper) (formDefined _ inside)
    (parameter_eq strip side time) (velocity_eq strip side) (saved.eval regular time lower upper)
    (saved.tangent regular expressions time lower upper)).symm

/-- A restriction of the original map admits the same physical-side form using retained parent expressions. -/
theorem admitsOfMap (saved : Side strip side) (regular : strip.Regular)
    {map : RationalMap} (mapOriginal : map = strip.forward)
    (expressions : RationalMap.Expressions map)
    (forms : VectorData (RationalFunction 2) 2)
    (formDefined : ∀ physical, strip.Contains physical →
      ∀ component, (forms.get component).Defined (environment physical))
    (programme : RefinementProgram)
    (source : programme.Admits (Box.sideCoefficient strip.box
      (RationalMap.pullbackForm expressions (RationalMap.composeForm map forms)) side)) :
    programme.Admits (RationalForm.coefficient forms saved.curve saved.differential) := by
  cases mapOriginal
  exact saved.admits regular expressions forms (RationalMap.composeForm strip.forward forms)
    (RationalMap.pullbackForm expressions (RationalMap.composeForm strip.forward forms))
    (RationalMap.composeForm_original _ _) rfl formDefined programme source

/-- Adopt an exact signed polynomial side program as the same original physical form program.

The map identity allows the retained parent expression bank to belong
to the same child chart without rebuilding its polynomial pullback.
-/
theorem admitsPolynomial (saved : Side strip side) (regular : strip.Regular)
    {map : RationalMap} (mapOriginal : map = strip.forward) (unit : map.UnitDenominators)
    (expressions : RationalMap.Expressions map)
    (original : VectorData (Sparse Rational 2) 2) (forms pulled : VectorData (RationalFunction 2) 2)
    (identity : ∀ direction, (RationalFunction.ofPolynomial (original direction)).Identity (forms.get direction))
    (pullback : ∀ direction, pulled.get direction =
      RationalFunction.ofPolynomial (PolynomialForm.Pullback.coefficients expressions original direction))
    (formDefined : ∀ physical, strip.Contains physical →
      ∀ direction, (forms.get direction).Defined (environment physical))
    (program : RefinementProgram) (admitted : program.Admits (Box.sideCoefficient strip.box pulled side)) :
    program.Admits (RationalForm.coefficient forms saved.curve saved.differential) := by
  cases mapOriginal
  exact admitted.congr
    (saved.polynomialCoefficient regular unit expressions original forms pulled identity pullback formDefined)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

end
