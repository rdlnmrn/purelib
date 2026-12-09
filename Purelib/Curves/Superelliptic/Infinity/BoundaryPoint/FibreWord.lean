module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.Data.List.DependentProduct
import Purelib.Data.Nat.Positive

/-!
# Original paired point and fibre words

The original point product and prepared-fibre vector retain the same
actual entries with their structural original-frame agreement.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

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

/-- Original-frame ownership for the same actual Point and q-fibre spines.

Only equations of the supplied whole fibres and each Point's original
realization are retained. Structural recursion follows the original list,
point product and dependent-vector tails without another preparation.
-/
@[expose] def QFibresOriginal
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    : (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (targets : List Subdivision.Endpoint) →
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets →
    ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower targets → Prop
  | current, entry, fibre, [], _entries, .nil =>
      fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt current.parameter) (parameter_eq current.parameter)
  | current, entry, fibre, next :: remaining, entries, .cons nextFibre fibres =>
      fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt current.parameter) (parameter_eq current.parameter) ∧
      QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq parameterLower
        next entries.1 nextFibre remaining entries.2 fibres

/-- The existing Point product and prepared-fibre vector with their structural ownership readback.

The source fibre is supplied separately at its actual source Point. Every
retained target pair extends that same ownership through the original list
and dependent-vector spines, without selecting entries by scalar values.
-/
@[expose] def QEntries
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint) : Type _ :=
  {pair : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets ×
      ParameterBudget.Trace.TargetFibres budget parameterAt (parameter_lower parameterAt parameter_eq) targets //
    ∀ (current : Subdivision.Endpoint)
      (entry : ComponentPoint saved payment source coordinates sheet requested current)
      (fibre : ParameterBudget.Fibre budget parameterAt (parameter_lower parameterAt parameter_eq) current),
      fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt current.parameter) (parameter_eq current.parameter) →
      QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq
        (parameter_lower parameterAt parameter_eq) current entry fibre targets pair.1 pair.2}

/-- Materialize each Point and its transport-budget q fibre once in their same original target order.

The actual pair producer is fully applied to the current target before
the tail is evaluated. Both original containers retain those same values.
Their ownership proof follows these structural constructors and uses the
pair's complete original-frame readback, without another preparation.
-/
def prepareQEntries
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹) :
    (targets : List Subdivision.Endpoint) →
    (make : ∀ endpoint, QEntry (saved := saved) (payment := payment) (source := source)
                          (coordinates := coordinates) (sheet := sheet) (requested := requested)
                          degree budget parameterAt parameter_eq endpoint) →
      QEntries anchor degree degree_eq budget parameterAt parameter_eq targets
  | [], _make => ⟨⟨PUnit.unit, .nil⟩, fun _current _entry _fibre original => original⟩
  | next :: remaining, make =>
      let made := make next
      let tail := prepareQEntries anchor degree degree_eq budget parameterAt parameter_eq remaining make
      let points : WordEntries (saved := saved) (payment := payment) (source := source)
          (coordinates := coordinates) (sheet := sheet) (requested := requested) (next :: remaining) :=
        ⟨made.1, tail.val.1⟩
      let fibres : ParameterBudget.Trace.TargetFibres budget parameterAt
          (parameter_lower parameterAt parameter_eq) (next :: remaining) :=
        .cons made.2.val tail.val.2
      ⟨⟨points, fibres⟩, by
        intro current entry fibre original
        rcases made.2.property with ⟨_same, owned⟩
        exact ⟨original, tail.property next made.1 made.2.val owned⟩⟩

/-- The joint cache's Point spine is the original entriesOfFn value at every retained target occurrence.

The scalar projection of the same pair producer supplies that original
operation. Structural induction compares the head and unchanged tail;
it neither identifies whole producer functions nor runs another producer.
-/
theorem prepareQEntries_points
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹) :
    ∀ (targets : List Subdivision.Endpoint)
      (make : ∀ endpoint, QEntry (saved := saved) (payment := payment) (source := source)
                            (coordinates := coordinates) (sheet := sheet) (requested := requested)
                            degree budget parameterAt parameter_eq endpoint),
      (prepareQEntries anchor degree degree_eq budget parameterAt parameter_eq targets make).val.1 =
        entriesOfFn targets (fun endpoint => (make endpoint).1) := by
  intro targets
  induction targets with
  | nil => intro _make; rfl
  | cons next remaining inductionHypothesis =>
      intro make
      exact congrArg (fun tail : WordEntries (saved := saved) (payment := payment) (source := source)
        (coordinates := coordinates) (sheet := sheet) (requested := requested) remaining => ((make next).1, tail))
          (inductionHypothesis make)

end ComponentPoint

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
