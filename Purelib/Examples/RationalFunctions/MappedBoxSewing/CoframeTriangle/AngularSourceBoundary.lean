module
import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSource
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBottomMissing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceTopMissing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceStationary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Angular
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawBackwards
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontalAttachment

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSource
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBoundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBottom

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Geometry.Rational.Box.Polynomial.Green

import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Source.Boundary

open North.Angular.Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Every actual boundary row retains its four signed source programmes in bottom/right/top/left order. -/
public abbrev ProgramRow := VectorData RefinementProgram 4

/-- The original North program row in its retained side order. -/
public abbrev northProgramRow : ProgramRow := Boundary.programs

/-- The original North observation row on those exact programs. -/
public abbrev northObservationRow : DependentVector
    (fun side : Fin 4 => (northProgramRow.get side).Observation) := Boundary.observations

/-- Each original North program admits its retained side coefficient. -/
private theorem north_admissions :
    (northProgramRow.get 0).Admits (Box.bottomCoefficient Box.unit (North.Angular.forms.get 0)) ∧
    (northProgramRow.get 1).Admits (Box.rightCoefficient Box.unit (North.Angular.forms.get 1)) ∧
    (northProgramRow.get 2).Admits (Box.topCoefficient Box.unit (North.Angular.forms.get 0)) ∧
    (northProgramRow.get 3).Admits (Box.leftCoefficient Box.unit (North.Angular.forms.get 1)) :=
  And.intro Boundary.bottom (And.intro Boundary.right (And.intro Boundary.top Boundary.left))

/-- Adopt the complete original North programme row and select the other actual completed source parents. -/
@[expose] public def programs : VectorData ProgramRow 6 :=
  .cons (.cons Stationary.program (.cons Stationary.program
    (.cons Stationary.program (.cons (leftProgram 0) .nil))))
  (.cons (.cons Stationary.program (.cons (CornerSources.program 0)
    (.cons Stationary.program (.cons (leftProgram 1) .nil))))
  (.cons northProgramRow
  (.cons (.cons Horizontal.Attachment.program (.cons (CornerSources.program 1)
    (.cons (Top.Missing.programs.get 0) (.cons (leftProgram 3) .nil))))
  (.cons (.cons (Bottom.Missing.sources.get 0).program (.cons DiagonalSources.program
    (.cons (Top.Missing.programs.get 1) (.cons (leftProgram 4) .nil))))
  (.cons (.cons (Bottom.Missing.sources.get 1).program (.cons (CornerSources.program 2)
    (.cons Stationary.program (.cons (leftProgram 5) .nil)))) .nil)))))

/-- The complete six programme rows retain their exact original adoption factory equation. -/
private theorem programs_original : programs =
  .cons (.cons Stationary.program (.cons Stationary.program
    (.cons Stationary.program (.cons (leftProgram 0) .nil))))
  (.cons (.cons Stationary.program (.cons (CornerSources.program 0)
    (.cons Stationary.program (.cons (leftProgram 1) .nil))))
  (.cons northProgramRow
  (.cons (.cons Horizontal.Attachment.program (.cons (CornerSources.program 1)
    (.cons (Top.Missing.programs.get 0) (.cons (leftProgram 3) .nil))))
  (.cons (.cons (Bottom.Missing.sources.get 0).program (.cons DiagonalSources.program
    (.cons (Top.Missing.programs.get 1) (.cons (leftProgram 4) .nil))))
  (.cons (.cons (Bottom.Missing.sources.get 1).program (.cons (CornerSources.program 2)
    (.cons Stationary.program (.cons (leftProgram 5) .nil)))) .nil))))) := by rfl

/-- The observation-row field keeps every exact original programme index and all its completed controller fields. -/
@[expose] public def ObservationRow (index : Fin 6) :=
  DependentVector fun side : Fin 4 => ((programs.get index).get side).Observation

/-- Retain all actual complete observations, selecting the entire original North row before any absent-stage work. -/
@[expose] public def observations : DependentVector ObservationRow :=
  .cons (.cons Stationary.observation (.cons Stationary.observation
    (.cons Stationary.observation (.cons (leftObservation 0) .nil))))
  (.cons (.cons Stationary.observation (.cons (CornerSources.observation 0)
    (.cons Stationary.observation (.cons (leftObservation 1) .nil))))
  (.cons northObservationRow
  (.cons (.cons Horizontal.Attachment.observation (.cons (CornerSources.observation 1)
    (.cons (Top.Missing.observations.get 0) (.cons (leftObservation 3) .nil))))
  (.cons (.cons (Bottom.Missing.observations.get 0) (.cons DiagonalSources.observation
    (.cons (Top.Missing.observations.get 1) (.cons (leftObservation 4) .nil))))
  (.cons (.cons (Bottom.Missing.observations.get 1) (.cons (CornerSources.observation 2)
    (.cons Stationary.observation (.cons (leftObservation 5) .nil)))) .nil)))))

/-- The complete six observation rows retain their original supplied values and programme indices. -/
private theorem observations_original : observations =
  .cons (.cons Stationary.observation (.cons Stationary.observation
    (.cons Stationary.observation (.cons (leftObservation 0) .nil))))
  (.cons (.cons Stationary.observation (.cons (CornerSources.observation 0)
    (.cons Stationary.observation (.cons (leftObservation 1) .nil))))
  (.cons northObservationRow
  (.cons (.cons Horizontal.Attachment.observation (.cons (CornerSources.observation 1)
    (.cons (Top.Missing.observations.get 0) (.cons (leftObservation 3) .nil))))
  (.cons (.cons (Bottom.Missing.observations.get 0) (.cons DiagonalSources.observation
    (.cons (Top.Missing.observations.get 1) (.cons (leftObservation 4) .nil))))
  (.cons (.cons (Bottom.Missing.observations.get 1) (.cons (CornerSources.observation 2)
    (.cons Stationary.observation (.cons (leftObservation 5) .nil)))) .nil))))) := by rfl

/-- The North programme row remains the complete original bank, including distinct bottom and stationary-left owners. -/
private theorem north_programs : programs.get 2 = northProgramRow := by rfl

/-- North retains all four original complete observations without a copied field or reconstructed controller. -/
private theorem north_observations : HEq (observations.get 2) northObservationRow := by rfl

/-- Every boundary row reads its same saved complete source observation. -/
private theorem observation_original (index : Fin 6) (side : Fin 4) :
    ((observations.get index).get side).output = ((programs.get index).get side).output :=
  ((observations.get index).get side).output_original

/-- The real North bottom coefficient vanishes by its original polynomial ray jets, not by a winding readback. -/
private theorem north_bottom_zero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole 2).edges 0) ((whole 2).edges 0).derivatives 1 time = 0 := by
  have original := (edge_coefficients 2 time lower upper).1
  rewrite [north_forms] at original
  exact (congrArg Basic.re original).symm.trans
    (congrArg Basic.re (North.Angular.Source.Bottom.coefficient time lower upper))

/-- True descending incidence and original bottom jets give exactly the actual three zero top coefficients. -/
private theorem top_zero (index : Fin 6) (selected : index = 0 ∨ index = 1 ∨ index = 5)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives 1 time = 0 := by
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have original := Top.Missing.reflected_turning index time lower upper
  rcases selected with rfl | rfl | rfl
  · exact original.trans ((congrArg (fun value : Rational => -value)
      (Stationary.coefficient_zero 1 0 (Stationary.bottom_value 1) (1 - time))).trans (by ring1))
  · exact original.trans ((congrArg (fun value : Rational => -value)
      (north_bottom_zero (1 - time) after before)).trans (by ring1))
  · exact original.trans ((congrArg (fun value : Rational => -value)
      (Stationary.coefficient_zero 0 0 (Stationary.bottom_value 0) (1 - time))).trans (by ring1))

/-- The actual increasing bottom programmes admit their same original signed box-form coefficients. -/
public theorem bottom (index : Fin 6) : ((programs.get index).get 0).Admits
    (Box.bottomCoefficient Box.unit ((forms.get index).get 0)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Stationary.bottom_admitted 0).congr (fun time lower upper => (edge_coefficients 0 time lower upper).1.symm)
  · exact (Stationary.bottom_admitted 1).congr (fun time lower upper => (edge_coefficients 1 time lower upper).1.symm)
  · change (northProgramRow.get 0).Admits _
    rewrite [north_forms]
    exact north_admissions.1
  · exact Horizontal.Attachment.admitted.congr
      (fun time lower upper => (edge_coefficients 3 time lower upper).1.symm)
  · apply (Bottom.Missing.original_admitted 0).congr
    intro time lower upper
    rewrite [Bottom.Missing.edge_original]
    exact (edge_coefficients 4 time lower upper).1.symm
  · apply (Bottom.Missing.original_admitted 1).congr
    intro time lower upper
    rewrite [Bottom.Missing.edge_original]
    exact (edge_coefficients 5 time lower upper).1.symm

/-- Actual constant-phase, diagonal product and retained North jets admit all six terminal source operands. -/
public theorem right (index : Fin 6) : ((programs.get index).get 1).Admits
    (Box.rightCoefficient Box.unit ((forms.get index).get 1)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stationary.right_admitted.congr (fun time lower upper => (edge_coefficients 0 time lower upper).2.1.symm)
  · exact (CornerSources.admitted 0).congr (fun time lower upper => (edge_coefficients 1 time lower upper).2.1.symm)
  · change (northProgramRow.get 1).Admits _
    rewrite [north_forms]
    exact north_admissions.2.1
  · exact (CornerSources.admitted 1).congr (fun time lower upper => (edge_coefficients 3 time lower upper).2.1.symm)
  · exact DiagonalSources.admitted.congr (fun time lower upper => (edge_coefficients 4 time lower upper).2.1.symm)
  · exact (CornerSources.admitted 2).congr (fun time lower upper => (edge_coefficients 5 time lower upper).2.1.symm)

/-- The descending top programmes retain true negative parameter speed and adjacent bottom incidence. -/
public theorem top (index : Fin 6) : ((programs.get index).get 2).Admits
    (Box.topCoefficient Box.unit ((forms.get index).get 0)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · apply Stationary.admitted.congr
    intro time lower upper
    exact (show (0 : Canonical) = ⟨Path.turning ((whole 0).edges 2)
      ((whole 0).edges 2).derivatives 1 time, 0⟩ by
        rewrite [top_zero 0 (Or.inl rfl) time lower upper]; rfl).trans
        (edge_coefficients 0 time lower upper).2.2.1.symm
  · apply Stationary.admitted.congr
    intro time lower upper
    exact (show (0 : Canonical) = ⟨Path.turning ((whole 1).edges 2)
      ((whole 1).edges 2).derivatives 1 time, 0⟩ by
        rewrite [top_zero 1 (Or.inr (Or.inl rfl)) time lower upper]; rfl).trans
        (edge_coefficients 1 time lower upper).2.2.1.symm
  · change (northProgramRow.get 2).Admits _
    rewrite [north_forms]
    exact north_admissions.2.2.1
  · exact (Top.Missing.admitted 0).congr (fun time lower upper => (edge_coefficients 3 time lower upper).2.2.1.symm)
  · exact (Top.Missing.admitted 1).congr (fun time lower upper => (edge_coefficients 4 time lower upper).2.2.1.symm)
  · apply Stationary.admitted.congr
    intro time lower upper
    exact (show (0 : Canonical) = ⟨Path.turning ((whole 5).edges 2)
      ((whole 5).edges 2).derivatives 1 time, 0⟩ by
        rewrite [top_zero 5 (Or.inr (Or.inr rfl)) time lower upper]; rfl).trans
        (edge_coefficients 5 time lower upper).2.2.1.symm

/-- Signed left operands retain actual reversed raw sources and North's original old-left cache. -/
public theorem left (index : Fin 6) : ((programs.get index).get 3).Admits
    (Box.leftCoefficient Box.unit ((forms.get index).get 1)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact left_admitted 0
  · exact left_admitted 1
  · change (northProgramRow.get 3).Admits _
    rewrite [north_forms]
    exact north_admissions.2.2.2
  · exact left_admitted 3
  · exact left_admitted 4
  · exact left_admitted 5

end Coframe.Triangle.Angular.Source.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Source.Boundary

open North.Angular.Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Curves.Hyperelliptic.Periods

/-- Every actual signed side head is selected from its original complete retained source observation. -/
@[expose] public def heads (index : Fin 6) (side : Fin 4) : CoherentNamed :=
  ((observations.get index).get side).output

/-- Each same signed side sampler is selected from its own retained complete observation. -/
@[expose] public def views (index : Fin 6) (side : Fin 4) : GeometricApproximation :=
  ((observations.get index).get side).geometric

/-- Actual retained heads keep the original programme output certificate, including North's distinct owners. -/
public theorem head_original (index : Fin 6) (side : Fin 4) :
    heads index side = ((programs.get index).get side).output :=
  ((observations.get index).get side).output_original

/-- Actual retained samplers keep the same original programme geometric certificate. -/
private theorem view_original (index : Fin 6) (side : Fin 4) :
    views index side = ((programs.get index).get side).geometric :=
  ((observations.get index).get side).geometric_original

/-- Every box retains its original bottom/right/descending-top/descending-left source occurrence order. -/
@[expose] public def word : List (Fin 4) := [0, 1, 2, 3]

/-- Keep North's original whole productive fold and construct only the five absent source-head folds. -/
@[expose] public def outputs : VectorData CoherentNamed 6 := vectorOfFn fun index =>
  if index = 2 then Boundary.output else Sum.sumList (word.map (heads index))

/-- Keep North's original whole sampler fold and construct only the five missing same-observation sampler folds. -/
private def geometries : VectorData GeometricApproximation 6 := vectorOfFn fun index =>
  if index = 2 then Boundary.geometric else Sum.geometricList (word.map (views index))

/-- The entire retained productive bank has its exact original constructor and North-adoption equation. -/
private theorem outputs_factory : outputs = vectorOfFn (fun index =>
    if index = 2 then Boundary.output else Sum.sumList (word.map (heads index))) := by rfl

/-- The entire retained sampler bank keeps its exact same-observation constructor and North-adoption equation. -/
private theorem geometries_factory : geometries = vectorOfFn (fun index =>
    if index = 2 then Boundary.geometric else Sum.geometricList (word.map (views index))) := by rfl

/-- Scalar retained-head equations identify each completed fold with its same original ordered programme word. -/
private theorem output_original (index : Fin 6) :
    outputs.get index = RefinementProgram.outputSum (Family.sidePrograms (programs.get index)) := by
  rewrite [outputs, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    exact North.Angular.Source.Boundary.output_original
  · rewrite [ite_eq_right north]
    exact congrArg₂ CoherentNamed.add (head_original index 0) (congrArg₂ CoherentNamed.add (head_original index 1)
      (congrArg₂ CoherentNamed.add (head_original index 2) (congrArg₂ CoherentNamed.add (head_original index 3) rfl)))

/-- Scalar retained-view equations identify the whole sampler with the same original ordered programme geometry. -/
private theorem geometric_original (index : Fin 6) :
    geometries.get index = RefinementProgram.geometricSum (Family.sidePrograms (programs.get index)) := by
  rewrite [geometries, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    exact North.Angular.Source.Boundary.geometric_original
  · rewrite [ite_eq_right north]
    change Sum.geometricList [views index 0, views index 1, views index 2, views index 3] = _
    rewrite [Sum.geometricList_cons, Sum.geometricList_cons, Sum.geometricList_cons, Sum.geometricList_cons,
      Sum.geometricList_nil]
    exact congrArg₂ GeometricApproximation.add (view_original index 0)
      (congrArg₂ GeometricApproximation.add (view_original index 1)
        (congrArg₂ GeometricApproximation.add (view_original index 2)
          (congrArg₂ GeometricApproximation.add (view_original index 3) rfl)))

/-- The completed whole-controller type retains both original productive and geometric folds as indices. -/
private def WholeMeaning (index : Fin 6) := NamedEquivalent
  (outputs.get index).name (geometries.get index).toApproximation.toNamed

/-- Adopt North's original whole controller; other rows consume their four same saved controller pointers. -/
private def wholeAt (index : Fin 6) : WholeMeaning index := by
  by_cases north : index = 2
  · cases north
    exact Boundary.wholeMeaning
  · apply Sum.equivalent_geometric_ofHeadComparisons (heads index) (views index)
      (fun side => ((observations.get index).get side).comparison) word (outputs.get index) (geometries.get index)
    · rewrite [outputs, vectorOfFn_apply, ite_eq_right north]
      rfl
    · rewrite [geometries, vectorOfFn_apply, ite_eq_right north]
      rfl

/-- Retain all same-observation whole controllers once before any area/boundary payment or word consumer. -/
private def wholeMeanings : DependentVector WholeMeaning := .ofFn wholeAt

/-- The whole controller vector keeps its complete one-pass factory equation. -/
private theorem wholeMeanings_factory : wholeMeanings = DependentVector.ofFn wholeAt := by rfl

/-- Each controller getter selects the exact original completed row factor. -/
private theorem wholeMeaning_original (index : Fin 6) : wholeMeanings.get index = wholeAt index :=
  DependentVector.ofFn_get _ index

/-- Actual reciprocal residuals and all four original source allowances determine each boundary payment scale. -/
private def scale (index : Fin 6) : Rational := Family.sideComparisonScale Box.unit
  (Reciprocal.valueScale ((data.get index).get 0)) (Reciprocal.valueScale ((data.get index).get 1))
  (programs.get index)

/-- Genuine reciprocal budgets and the original four programme allowances make each computed scale nonnegative. -/
private theorem scale_nonnegative (index : Fin 6) : 0 ≤ scale index :=
  Family.sideComparisonScale_nonnegative Box.unit (Reciprocal.valueScale_nonnegative (bounds index).1)
    (Reciprocal.valueScale_nonnegative (bounds index).2) (programs.get index)

section AngularImageAdmissions

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling

/-- The five non-North bottom sources retain their actual original whole-edge coefficient admissions. -/
private theorem image_bottom (index : Fin 6) (notNorth : index ≠ 2) :
    ((programs.get index).get 0).Admits (fun time =>
      (⟨Path.turning ((whole index).edges 0) ((whole index).edges 0).derivatives 1 time, 0⟩ : Canonical)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stationary.bottom_admitted 0
  · exact Stationary.bottom_admitted 1
  · exact False.elim (notNorth rfl)
  · exact Horizontal.Attachment.admitted
  · apply (Bottom.Missing.original_admitted 0).congr
    intro time lower upper
    rewrite [Bottom.Missing.edge_original]
    rfl
  · apply (Bottom.Missing.original_admitted 1).congr
    intro time lower upper
    rewrite [Bottom.Missing.edge_original]
    rfl

/-- Same saved stationary, physical-corner and varying diagonal programmes admit their genuine terminal edge jets. -/
private theorem image_right (index : Fin 6) (notNorth : index ≠ 2) :
    ((programs.get index).get 1).Admits (fun time =>
      (⟨Path.turning ((whole index).edges 1) ((whole index).edges 1).derivatives 1 time, 0⟩ : Canonical)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stationary.right_admitted
  · exact CornerSources.admitted 0
  · exact False.elim (notNorth rfl)
  · exact CornerSources.admitted 1
  · exact DiagonalSources.admitted
  · exact CornerSources.admitted 2

/-- Descending top admissions keep the actual original reverse programmes and proved stationary polynomial jets. -/
private theorem image_top (index : Fin 6) (notNorth : index ≠ 2) :
    ((programs.get index).get 2).Admits (fun time =>
      (⟨Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives 1 time, 0⟩ : Canonical)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · apply Stationary.admitted.congr
    intro time lower upper
    rewrite [top_zero 0 (Or.inl rfl) time lower upper]
    rfl
  · apply Stationary.admitted.congr
    intro time lower upper
    rewrite [top_zero 1 (Or.inr (Or.inl rfl)) time lower upper]
    rfl
  · exact False.elim (notNorth rfl)
  · exact Top.Missing.admitted 0
  · exact Top.Missing.admitted 1
  · apply Stationary.admitted.congr
    intro time lower upper
    rewrite [top_zero 5 (Or.inr (Or.inr rfl)) time lower upper]
    rfl

/-- The five original left programmes retain actual signed substitution of their same forward raw polynomial jets. -/
private theorem image_left (index : Fin 6) (notNorth : index ≠ 2) :
    ((programs.get index).get 3).Admits (fun time =>
      (⟨-Path.turning ((whole index).edges 3) ((whole index).edges 3).derivatives 1 (1 - time), 0⟩ : Canonical)) := by
  rcases (by decide : ∀ index : Fin 6,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Raw.Backwards.admitted 0).congr (fun _ _ _ => rfl)
  · exact (Raw.Backwards.admitted 1).congr (fun _ _ _ => rfl)
  · exact False.elim (notNorth rfl)
  · exact (Raw.Backwards.admitted 3).congr (fun _ _ _ => rfl)
  · exact (Raw.Backwards.admitted 4).congr (fun _ _ _ => rfl)
  · exact (Raw.Backwards.admitted 5).congr (fun _ _ _ => rfl)

/-- The general whole-image constructor derives all signed form admissions while adopting the original North row.

Every actual programme, polynomial edge, complete observation and norm floor
remains its original cache. The North branch returns its four retained
admissions. Other branches apply the intrinsic image/form constructor to
the same whole-side coordinates and genuinely admitted polynomial jets.
-/
private theorem admitted_of_images (index : Fin 6) :
    ((programs.get index).get 0).Admits (Box.bottomCoefficient Box.unit ((forms.get index).get 0)) ∧
    ((programs.get index).get 1).Admits (Box.rightCoefficient Box.unit ((forms.get index).get 1)) ∧
    ((programs.get index).get 2).Admits (Box.topCoefficient Box.unit ((forms.get index).get 0)) ∧
    ((programs.get index).get 3).Admits (Box.leftCoefficient Box.unit ((forms.get index).get 1)) := by
  by_cases north : index = 2
  · cases north
    exact ⟨bottom 2, right 2, top 2, left 2⟩
  · exact Grid.WholeSides.angular_admissions (whole index) (images.get index) (image_original index)
      (firsts.get index) (first_equations index) (norms.get index) (forms.get index) (form_original index)
      1 (by decide) (fun point _ => norm_defined index ⟨point.re, point.im⟩)
      (norm_nonzero index) (fun point _ => (norm_value index ⟨point.re, point.im⟩).trans
        (by dsimp only [Pair.norm]; ring1)) (programs.get index)
      (image_bottom index north) (image_right index north) (image_top index north) (image_left index north)

/-- Original finite Green models and actual signed admissions pay the discrepancy of the same two retained samplers. -/
private theorem sample_le (index : Fin 6) (stage : Nat) :
    Norm.Basic.normSq ((Source.geometries.get index).sample stage - (geometries.get index).sample stage) ≤
      quarterRadius (scale index) stage := by
  have admitted := admitted_of_images index
  have actual := Family.reciprocal_side_sample_error_le (family index) (bounds index) (models index)
    (programs.get index) admitted.1 admitted.2.1 admitted.2.2.1 admitted.2.2.2 stage
  have first : (Source.geometries.get index).sample stage = (family index stage).integral :=
    (congrArg (fun view : GeometricApproximation => view.sample stage) (Source.geometry_original index)).trans
      ((Source.integrates index).sample stage)
  have last := congrArg (fun view : GeometricApproximation => view.sample stage) (geometric_original index)
  exact (congrArg₂ (fun before after : Canonical => Norm.Basic.normSq (before - after)) first last).trans_le actual

end AngularImageAdmissions

/-- The same original cached area head is its own geometric programme name, with no new observer factor. -/
private theorem area_name (index : Fin 6) :
    (Source.outputs.get index).name = (geometricNamed (Source.geometries.get index)).name := by
  rewrite [Source.output_original, Source.geometry_original]
  rfl

/-- Each source-comparison entry retains its actual original area programme and four signed boundary programmes. -/
@[expose]
public def Compared (index : Fin 6) := Family.SourceComparison (Source.programs.get index) (programs.get index)

/-- Adopt the old complete North payment and construct only five missing actual finite Green source comparisons. -/
public def compareAt (index : Fin 6) : Compared index := by
  by_cases north : index = 2
  · cases north
    exact Boundary.compared
  · let area : NamedEquivalent (Source.outputs.get index).name
        (geometricNamed (Source.geometries.get index)).name :=
      Eq.ndrec (motive := fun endpoint => NamedEquivalent (Source.outputs.get index).name endpoint)
        (NamedEquivalent.refl (Source.outputs.get index).name) (area_name index)
    exact Family.source_comparison_ofComparisons
      (program := Source.programs.get index) (family index) (forms.get index)
      (Reciprocal.valueScale ((data.get index).get 0)) (Reciprocal.valueScale ((data.get index).get 1))
      (Reciprocal.valueScale_nonnegative (bounds index).1) (Reciprocal.valueScale_nonnegative (bounds index).2)
      (fun stage point inside => Reciprocal.box_value_error_le (bounds index).1 (models index).1
        stage ⟨point.re, point.im⟩ inside)
      (fun stage point inside => Reciprocal.box_value_error_le (bounds index).2 (models index).2
        stage ⟨point.re, point.im⟩ inside)
      (Source.integrates index) (programs.get index) (bottom index) (right index) (top index) (left index)
      (vectorOfFn (heads index)) (fun side => (vectorOfFn_apply _ side).trans (head_original index side))
      (Source.outputs.get index) (outputs.get index) (Source.output_original index) (output_original index)
      (Source.geometries.get index) (geometries.get index) (Source.geometry_original index) (geometric_original index)
      area (wholeMeanings.get index)

/-- Retain all completed source comparisons once, including the identical original North payment. -/
@[expose] public def comparisons : DependentVector Compared := .ofFn compareAt

/-- The source comparison bank retains its complete original one-pass factory equation. -/
private theorem comparisons_factory : comparisons = DependentVector.ofFn compareAt := by rfl

/-- Each source comparison getter returns the actual cached same-owner paid relation. -/
private theorem comparison_original (index : Fin 6) : comparisons.get index = compareAt index :=
  DependentVector.ofFn_get _ index

/-- The comparison's retained area cache is exactly the supplied original area head. -/
public theorem comparison_area_original (index : Fin 6) : (comparisons.get index).area = Source.outputs.get index :=
  (comparisons.get index).area_eq.trans (Source.output_original index).symm

/-- The comparison's retained side cache is exactly the supplied original signed boundary fold. -/
private theorem comparison_sides_original (index : Fin 6) : (comparisons.get index).sides = outputs.get index :=
  (comparisons.get index).sides_eq.trans (output_original index).symm

/-- The zero-boundary factor type retains each original completed boundary head as its source owner. -/
@[expose] public def ZeroMeaning (index : Fin 6) :=
  NamedEquivalent (outputs.get index).name (CoherentNamed.Coherence.exact 0).name

/-- Only genuine source comparison and saved zero-curl payment derive each missing signed boundary-zero factor. -/
public def zeroAt (index : Fin 6) : ZeroMeaning index := by
  by_cases north : index = 2
  · cases north
    exact Boundary.zeroMeaning
  · have actual := (comparisons.get index).comparison.symm
    have endpoints := congrArg₂ (fun before after : CoherentNamed => NamedEquivalent before.name after.name)
      (comparison_sides_original index) (comparison_area_original index)
    exact (Eq.mp endpoints actual).trans (Source.zeroMeanings.get index)

/-- Keep North's original zero-boundary factor and retain the other five paid source factors once. -/
@[expose] public def zeroMeanings : DependentVector ZeroMeaning := .ofFn zeroAt

/-- The completed boundary-zero controller bank keeps its exact original one-pass factory. -/
private theorem zeroMeanings_factory : zeroMeanings = DependentVector.ofFn zeroAt := by rfl

/-- Later consumers read each same retained zero-boundary payment without rebuilding it. -/
private theorem zeroMeaning_original (index : Fin 6) : zeroMeanings.get index = zeroAt index :=
  DependentVector.ofFn_get _ index

/-- The complete original North folds and all its controller factors remain the same supplied values. -/
private theorem north_original : outputs.get 2 = Boundary.output ∧
    geometries.get 2 = Boundary.geometric ∧
    HEq (wholeMeanings.get 2) Boundary.wholeMeaning ∧
    HEq (comparisons.get 2) Boundary.compared ∧
    HEq (zeroMeanings.get 2) Boundary.zeroMeaning := by
  constructor
  · rewrite [outputs, vectorOfFn_apply, ite_eq_left rfl]; rfl
  constructor
  · rewrite [geometries, vectorOfFn_apply, ite_eq_left rfl]; rfl
  constructor
  · have retained : wholeAt 2 = (show WholeMeaning 2 from Boundary.wholeMeaning) := by
      dsimp only [wholeAt]
      exact dite_eq_left rfl
    exact heq_of_eq ((wholeMeaning_original 2).trans retained)
  constructor
  · have retained : compareAt 2 = (show Compared 2 from Boundary.compared) := by
      dsimp only [compareAt]
      exact dite_eq_left rfl
    exact heq_of_eq ((comparison_original 2).trans retained)
  · have retained : zeroAt 2 = (show ZeroMeaning 2 from Boundary.zeroMeaning) := by
      dsimp only [zeroAt]
      exact dite_eq_left rfl
    exact heq_of_eq ((zeroMeaning_original 2).trans retained)

end Coframe.Triangle.Angular.Source.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
