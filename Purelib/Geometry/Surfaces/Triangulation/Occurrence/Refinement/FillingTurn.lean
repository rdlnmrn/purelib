module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.FillingTransport
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.MidpointDefect
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.CenterDefect

/-! # Lifted turns of occurrence-refinement corrections

The correction fillings retain the actual midpoint and center scans of the
original subdivision. Their lifted turns vanish by the corresponding geometric
sector-sum laws.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence LinkOrder OccurrenceIncidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (center midpoint centerOrder interiorMidpointOrder orderVector orderVector_apply orders_center orders_interior)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
  (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
  (links : ∀ index, incidence.VertexLink index (orders index))
  (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
  (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
  (factorPositive : ∀ index, 0 < (maps.get index).factor)

/-- The actual center scan has zero lifted turn. -/
theorem centerFilling_turn (face : Fin (remaining + 1)) (base : Direction parameter) :
    (centerFilling incidence orders links original saved positive maps factorPositive face base).turn =
      Lifted.zero positive := by
  change (Filling.star _ _ _).turn = _
  rw (config := {transparency := .default}) [Filling.star_turn]
  have result := vertexContribution_center incidence orders links original saved positive maps factorPositive face
  rw [orderVector_apply, orders_center] at result
  exact result

/-- The actual interior midpoint scan has zero lifted turn. -/
theorem midpointFilling_turn (cell : Fin owner.internalEdges.length) (base : Direction parameter) :
    (midpointFilling incidence orders links original saved positive maps factorPositive cell base).turn =
      Lifted.zero positive := by
  change (Filling.star _ _ _).turn = _
  rw (config := {transparency := .default}) [Filling.star_turn]
  have result := vertexContribution_interiorMidpoint incidence orders links original saved positive maps
    factorPositive cell
  rw [orderVector_apply, orders_interior] at result
  exact result

/-- Every connector correction has zero lifted turn, including the center scan at position zero.

The other two original positions are filled by retrace homotopies. -/
theorem connectorFilling_turn (face : Fin (remaining + 1)) (position : Fin 3) (base : Direction parameter) :
    (connectorFilling incidence orders links original saved positive maps factorPositive face position base).turn =
      Lifted.zero positive := by
  have choices : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
  rcases choices with zero | one | two
  · subst position
    change (centerFilling incidence orders links original saved positive maps factorPositive face base).turn = _
    exact centerFilling_turn incidence orders links original saved positive maps factorPositive face base
  · subst position
    rfl
  · subst position
    rfl

/-- The forward half exchange has zero lifted turn using its actual ordered stars.

Its target and source connector contributions surround the original cell's
interior midpoint scan, each with its retained link and metric data. -/
theorem forwardFilling_turn (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :
    (forwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase).turn = Lifted.zero positive := by
  change Lifted.compose
    (connectorFilling incidence orders links original saved positive maps factorPositive
      (incidence.corner (.interior cell true)).face
      (incidence.corner (.interior cell true)).position targetBase).turn
    (Lifted.compose
      (midpointFilling incidence orders links original saved positive maps factorPositive cell midpointBase).turn
      (connectorFilling incidence orders links original saved positive maps factorPositive
        (incidence.corner (.interior cell false)).face
        (incidence.corner (.interior cell false)).position sourceBase).turn) = _
  rw [connectorFilling_turn, midpointFilling_turn, connectorFilling_turn, Lifted.zero_compose, Lifted.zero_compose]

/-- The opposite half exchange reverses the same zero lifted turn. -/
theorem backwardFilling_turn (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :
    (backwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase).turn = Lifted.zero positive := by
  change (forwardFilling incidence orders links original saved positive maps factorPositive
    cell targetBase midpointBase sourceBase).turn.inverse = _
  rw [forwardFilling_turn, Lifted.inverse_zero]

/-- Either signed occurrence-selected half correction has zero lifted turn.

The forward occurrence is a retrace; the opposite occurrence reverses the
actual backward exchange filling. -/
theorem orientedHalfFilling_turn (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (targetBase midpointBase sourceBase : Direction parameter) :
    (orientedHalfFilling incidence orders links original saved positive maps factorPositive
      cell reversed targetBase midpointBase sourceBase).turn = Lifted.zero positive := by
  cases reversed with
  | false => rfl
  | true =>
    change (backwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase).turn.inverse = _
    rw [backwardFilling_turn, Lifted.inverse_zero]

/-- An original crossing's correction has zero lifted turn in its actual orientation. -/
theorem crossingCorrection_turn (targetBase midpointBase sourceBase : Direction parameter)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    (crossingCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase crossing).turn = Lifted.zero positive := by
  rw [Filling.turn_eq, crossingCorrection_starReadings, ← Filling.turn_eq]
  exact orientedHalfFilling_turn incidence orders links original saved positive maps factorPositive
    crossing.cell crossing.reversed targetBase midpointBase sourceBase

/-- The ordered correction of every actual original path has zero lifted turn.

Each original crossing contributes its actual signed half correction, and
the proof composes those contributions in path order. -/
theorem pathCorrection_turn (targetBase midpointBase sourceBase : Direction parameter)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase path).turn = Lifted.zero positive := by
  induction path with
  | nil corner =>
    rw [Filling.turn_eq, pathCorrection_nil_starReadings]
    rfl
  | cons crossing tail retained =>
    rw [Filling.turn_eq, pathCorrection_cons_starReadings, Lifted.sum_append,
      ← Filling.turn_eq, ← Filling.turn_eq, crossingCorrection_turn, retained, Lifted.zero_compose]

/-- The same zero turn belongs to the filling with the actual refined-path boundary. -/
theorem refinedPathCorrection_turn (targetBase midpointBase sourceBase : Direction parameter)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (refinedPathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase path).turn = Lifted.zero positive := by
  rw [Filling.turn_eq, refinedPathCorrection_starReadings, ← Filling.turn_eq]
  exact pathCorrection_turn incidence orders links original saved positive maps factorPositive
    targetBase midpointBase sourceBase path

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
