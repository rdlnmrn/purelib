module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Simplex.Regularity
import Purelib.Geometry.Surfaces.Implicit.ValueRange

/-!
# Simplex refinement of an original tetrahedron inspection

The face signs share one exact coefficient partition for the original
tetrahedron. Vertex readings and directional enclosures are reused from
the supplied inspection.
-/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate
open Sparse.CoefficientPartition (Checked)
open FaceValueRange.Simplex (GroupInspection Preparation Tables inspectGroups)

namespace Inspection

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}

set_option genInjectivity false in
/-- An optional simplex refinement at the supplied capacity.

An already resolved tetrahedron or an exact grid zero needs no expansion.
An unresolved mixed tetrahedron can also check a sign-separated Bernstein
clock once it has strict face signs and an accepted coefficient table.
-/
public inductive Simplex (original : Inspection equation box index) (budget : Nat) where
  /-- The supplied inspection already resolves the original tetrahedron. -/
  | resolved (ready : original.Resolved)
  /-- The original tetrahedron has an exact zero at an original vertex. -/
  | gridZero (vertex : Fin 4) (zero : original.readings.value vertex = 0)
  /-- The exact coefficient attempt is retained with its original state. -/
  | prepared (unresolved : ¬ original.Resolved) (attempt : Preparation equation box index budget)
  /-- The two strict face ranges and exact group result use the same accepted coefficient table. -/
  | grouped (unresolved : ¬ original.Resolved) (attempt : MixedAttempt original.readings)
      (negative : attempt.firstRange.range.upper < 0) (positive : 0 < attempt.lastRange.range.lower)
      (tables : Tables equation box index) (saved : Checked tables.polynomial tables.basis)
      (groups : GroupInspection tables saved original.readings.label)
      (groups_eq : groups = inspectGroups tables saved original.readings.label)

namespace Simplex

/-- Refine an unsigned face with the accepted original coefficient partition and retained seed value. -/
private def refineFace (tables : Tables equation box index) (saved : Checked tables.polynomial tables.basis)
    (readings : VertexReadings equation box index) {side : Bool}
    {seed : { vertex : Fin 4 // readings.label vertex = side }}
    (original : FaceValueRange.Attempt equation box index side seed) :
    FaceValueRange.Attempt equation box index side seed :=
  match StrictSign.check original.range with
  | .signed _ => original
  | .possible _ =>
    { original with
      fallback := some (FaceValueRange.Simplex.faceRange tables saved readings.label side (readings.value seed.val)) }

/-- Apply an accepted partition to the original inspection's required faces. -/
private def applyChecked (original : Inspection equation box index)
    (tables : Tables equation box index) (saved : Checked tables.polynomial tables.basis) :
    Inspection equation box index :=
  match original with
  | .gridZero _ _ _ => original
  | .oneSide readings side nonzero all range =>
    .oneSide readings side nonzero all (refineFace tables saved readings range)
  | .mixed readings attempt =>
    .mixed readings { attempt with
      firstRange := refineFace tables saved readings attempt.firstRange
      lastRange := refineFace tables saved readings attempt.lastRange }

/-- Check the grouped clock only when the direct clock fails and the refined original faces are strict. -/
private def ofPreparation (original : Inspection equation box index) {budget : Nat}
    (unresolved : ¬ original.Resolved) (preparation : Preparation equation box index budget) :
    Simplex original budget :=
  match original, preparation with
  | .mixed readings base, .expanded tables (.accepted saved) =>
    if 0 < base.clockFloor then .prepared unresolved preparation
    else
      let refined := { base with
        firstRange := refineFace tables saved readings base.firstRange
        lastRange := refineFace tables saved readings base.lastRange }
      if signs : refined.firstRange.range.upper < 0 ∧ 0 < refined.lastRange.range.lower then
        .grouped unresolved refined signs.1 signs.2 tables saved (inspectGroups tables saved readings.label) rfl
      else .prepared unresolved preparation
  | _, _ => .prepared unresolved preparation

end Simplex

/-- Refine unresolved original tetrahedra with one shared finite coefficient calculation. -/
public def refineWithSimplex (original : Inspection equation box index) (budget : Nat) :
    Simplex original budget :=
  match original with
  | .gridZero _ vertex zero => .gridZero vertex zero
  | .oneSide _ _ _ _ range =>
    if ready : 0 < range.range.lower ∨ range.range.upper < 0 then .resolved ready
    else .prepared ready (FaceValueRange.Simplex.prepare equation box index budget)
  | .mixed _ attempt =>
    match attempt.verify with
    | .admitted ready => .resolved ready
    | .inconclusive unresolved =>
      Simplex.ofPreparation _ unresolved (FaceValueRange.Simplex.prepare equation box index budget)

namespace Simplex

/-- Select the certificate-preserving result of refinement.

An accepted reconstruction can replace the unsigned face intervals. The
exact typed failure or capacity limit remains available in the attempt.
-/
public def result {original : Inspection equation box index} {budget : Nat} :
    Simplex original budget → Inspection equation box index
  | .prepared _ (.expanded tables (.accepted saved)) => applyChecked original tables saved
  | .grouped _ attempt negative positive tables saved groups _ =>
    match groups with
    | .accepted pivot _ signed =>
      let crossing : MixedAttempt.BernsteinCrossing attempt := ⟨tables, saved, pivot, signed, negative, positive⟩
      .mixed original.readings { attempt with regularity := some crossing.regularity }
    | _ => .mixed original.readings attempt
  | _ => original

/-- The refinement kept sufficient capacity for any coefficient calculation it reached. -/
public def WithinCapacity {original : Inspection equation box index} {budget : Nat} :
    Simplex original budget → Prop
  | .prepared _ (.limited _) => False
  | _ => True

/-- The full contribution allowance pays every coefficient preflight that the original refinement reaches.

This leaves the checked coefficient and geometric outcomes available in
the original refinement. Their hypotheses are independent of capacity.
-/
public theorem withinCapacity {original : Inspection equation box index} {budget : Nat}
    (refinement : Simplex original budget) (enough : FaceValueRange.Simplex.contributionCount equation ≤ budget) :
    refinement.WithinCapacity := by
  cases refinement with
  | resolved _ => exact True.intro
  | gridZero _ _ => exact True.intro
  | grouped _ _ _ _ _ _ _ _ => exact True.intro
  | prepared _ preparation =>
    cases preparation with
    | limited failure => exact Nat.not_lt_of_ge enough failure.exceedsCapacity
    | expanded _ _ => exact True.intro

/-- A resolved ordinary inspection survives the optional coefficient refinement exactly. -/
public theorem result_eq_of_resolved {original : Inspection equation box index} {budget : Nat}
    (refinement : Simplex original budget) (ready : original.Resolved) : refinement.result = original := by
  cases refinement with
  | resolved _ => rfl
  | gridZero _ _ => rfl
  | prepared unresolved _ => exact (unresolved ready).elim
  | grouped unresolved _ _ _ _ _ _ _ => exact (unresolved ready).elim

/-- The selected result uses exactly the original four vertex readings. -/
public theorem result_readings {original : Inspection equation box index} {budget : Nat}
    (refinement : Simplex original budget) : refinement.result.readings = original.readings := by
  cases refinement with
  | resolved _ => rfl
  | gridZero _ _ => rfl
  | grouped _ _ _ _ _ _ groups _ => cases groups <;> rfl
  | prepared _ preparation =>
    cases preparation with
    | limited _ => rfl
    | expanded tables outcome =>
      cases outcome with
      | accepted saved => cases original <;> rfl
      | nonpositive _ _ => rfl
      | reconstruction _ _ => rfl

end Simplex
end Inspection
end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection
