module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Field
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Retained frame realizations of boundary points

The original root family determines the complete saved frame. Its sample
programs and comparisons are read from the supplied caches.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Vector (DependentVector)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- The original higher realization or the complete supplied linear q-fibre cache and named readings.

The linear branch stores the existing budget and whole FibreAt, including
its original realization and all prepared rows. No frame, track, input or
root preparation is called by this view or by its projections.
-/
@[expose] def Realization {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots) : Type 2 :=
  PSum.casesOn (motive := fun roots => (inputs : Inputs (point := point) roots) → Type 2) roots
    (fun linear inputs =>
      (lowerBound : Rational) × (ceiling : Rational) ×
        (budget : ParameterBudget lowerBound ceiling linear.2.val) ×
          PSigma fun paid : lowerBound ≤ normSq point.val⁻¹ =>
            (fibre : ParameterBudget.FibreAt budget point.val⁻¹ paid) ×
              OuterRadius.ReciprocalInputs.FrameEntries inputs.down fibre)
    (fun original _inputs => OuterRadius.ParameterRoots.Realization original)
    inputs

namespace Realization

/-- Read the original frame from its actual retained branch without preparing another owner. -/
@[expose] def actual {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) :
    Frame.Realization point.val⁻¹ roots.degree.val :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → Realization (point := point) roots inputs →
        Frame.Realization point.val⁻¹ (Roots.degree roots).val) roots
    (fun _linear _inputs realized => ParameterBudget.FibreAt.original realized.2.2.2.2.1)
    (fun original _inputs realized => OuterRadius.ParameterRoots.Realization.actual (roots := original) realized)
    inputs realized

/-- The exact original occurrence entry over the same saved branch realization.

Its coherent name is the original occurrence value, and the comparison's
source is the actual retained parameter program. This is the existing
FrameEntries/ParameterRoots.Entry pair, with no added data or new bank.
-/
@[expose] def Entry {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) (index : Fin roots.degree.val.value) :=
  (value : {original : CoherentNamed // original =
    ((actual realized).2.val.owners index).value (actual realized).1}) ×
      NamedEquivalent (CoherentNamed.ofApproximation (Inputs.parameter inputs index).toApproximation).name
        value.val.name

/-- Read the same stored linear or higher occurrence entry without preparing a name again. -/
@[expose] def get {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) (index : Fin roots.degree.val.value) :
    Entry realized index :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) →
        (realized : Realization (point := point) roots inputs) →
          (index : Fin (Roots.degree roots).val.value) → Entry realized index) roots
    (fun _linear _inputs realized index => DependentVector.get realized.2.2.2.2.2 index)
    (fun original _inputs realized index =>
      OuterRadius.ParameterRoots.Realization.get (roots := original) realized index)
    inputs realized index

/-- Read the actual coherent occurrence value retained in the original entry. -/
@[expose] def value {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) (index : Fin roots.degree.val.value) : CoherentNamed :=
  (get realized index).1.val

/-- The retained coherent value belongs to that same original frame occurrence. -/
theorem value_eq {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) (index : Fin roots.degree.val.value) :
    value realized index = ((actual realized).2.val.owners index).value (actual realized).1 :=
  (get realized index).1.property

/-- Read the original comparison from the actual saved parameter to the retained occurrence name. -/
def equivalent {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) (index : Fin roots.degree.val.value) :
    NamedEquivalent (CoherentNamed.ofApproximation (Inputs.parameter inputs index).toApproximation).name
      (value realized index).name := (get realized index).2

/-- Compare the saved parameter with the exact original frame occurrence's name.

Only the original entry's scalar value readback transports the stored
comparison endpoint. Independent request schedules and the actual cached
reciprocal/higher programs stay unchanged.
-/
def original_equivalent {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (realized : Realization (point := point) roots inputs) (index : Fin roots.degree.val.value) :
    NamedEquivalent (CoherentNamed.ofApproximation (Inputs.parameter inputs index).toApproximation).name
      (((actual realized).2.val.owners index).value (actual realized).1).name :=
  (equivalent realized index).transport rfl
    (congrArg (fun original : CoherentNamed => original.name) (value_eq realized index))

end Realization

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
