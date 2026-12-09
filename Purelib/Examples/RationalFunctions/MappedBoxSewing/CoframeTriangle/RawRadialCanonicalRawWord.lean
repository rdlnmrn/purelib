module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw

import Purelib.Data.List.Permutation
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence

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

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Radial.Canonical.RawWord

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.List

/-- Read the same three completed original forward raw programme heads at their actual corner indices. -/
@[expose] public def head (position : Fin 3) : CoherentNamed := (Corners.observations.get position).output

/-- Read each same original raw programme's retained finite geometric view. -/
@[expose] public def view (position : Fin 3) : GeometricApproximation := (Corners.observations.get position).geometric

/-- The actual forward raw word retains its original cyclic corner occurrence order. -/
@[expose] public def forward : List (Fin 3) := [0, 1, 2]

/-- The opposite occurrence order retains the same original forward programmes and coefficients. -/
@[expose] public def reverseOrder : List (Fin 3) := forward.reverse

/-- Cache only the missing forward whole folds and their comparison from the original saved per-head controllers. -/
@[expose] public def forwardFolds : Sum.ObservedFold head view forward :=
  let output := Sum.sumList (forward.map head)
  let geometric := Sum.geometricList (forward.map view)
  ⟨output, geometric, Sum.equivalent_geometric_ofHeadComparisons head view
    (fun position => (Corners.observations.get position).comparison) forward output geometric rfl rfl, rfl, rfl⟩

/-- Cache the genuinely missing reverse-order arithmetic folds using the same original observation controllers. -/
@[expose] public def reverseFolds : Sum.ObservedFold head view reverseOrder :=
  let output := Sum.sumList (reverseOrder.map head)
  let geometric := Sum.geometricList (reverseOrder.map view)
  ⟨output, geometric, Sum.equivalent_geometric_ofHeadComparisons head view
    (fun position => (Corners.observations.get position).comparison) reverseOrder output geometric rfl rfl, rfl, rfl⟩

/-- Both actual whole output folds are related solely through finite permutation and their same saved comparisons. -/
private def reordered : NamedEquivalent forwardFolds.value.name reverseFolds.value.name :=
  Sum.reordering_ofComparisons head view (Permutation.reverse forward)
    forwardFolds.value reverseFolds.value forwardFolds.geometric reverseFolds.geometric
    forwardFolds.value_eq reverseFolds.value_eq
    forwardFolds.geometric_eq reverseFolds.geometric_eq
    forwardFolds.relation reverseFolds.relation

/-- The complete actual reorder operation preserves both saved whole-factor pointers and their original order. -/
private theorem reordered_original : reordered =
    Sum.reordering_ofComparisons head view (Permutation.reverse forward)
      forwardFolds.value reverseFolds.value forwardFolds.geometric reverseFolds.geometric
      forwardFolds.value_eq reverseFolds.value_eq
      forwardFolds.geometric_eq reverseFolds.geometric_eq
      forwardFolds.relation reverseFolds.relation := by rfl

/-- The actual producer keeps every original raw programme and complete observation as its head/view parent. -/
private theorem original_head (position : Fin 3) : head position =
    (Corners.sources.get position).program.output ∧ view position = (Corners.sources.get position).program.geometric :=
  ⟨(Corners.observations.get position).output_original, (Corners.observations.get position).geometric_original⟩

end Coframe.Triangle.Raw.Radial.Canonical.RawWord

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
