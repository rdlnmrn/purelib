module

public import Purelib.Curves.Superelliptic.Charts.Infinity.CollarExterior
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Tactic.QuotientFreeOmega

/-!
# Radial connectors from a selected cap ray to the infinity rim

An existing exterior selection supplies the directed rim side and clock.
The rational connector and both affine outputs use the same collar strip
and its original inverse bank.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets} {boundary : Boundary curve sheet}

/-- Each outer face lies in the strip of the same retained exterior side. -/
private theorem outerFace_strip (side : Fin 4) : Box.Square.Collar.faceStrip (outerFace side) = side := by
  by_cases bottom : side.val = 0
  · have same : side = 0 := Fin.ext bottom
    subst side
    rfl
  by_cases right : side.val = 1
  · have same : side = 1 := Fin.ext right
    subst side
    rfl
  by_cases top : side.val = 2
  · have same : side = 2 := Fin.ext top
    subst side
    rfl
  have same : side = 3 := Fin.ext (by have bounded := side.isLt; omega0)
  subst side
  rfl

/-- The original rational segment from an exterior observation to its selected rim point. -/
@[expose] public def exteriorRadialInput (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point) (time : Rational) : GeometricApproximation :=
  let last := collar.geometry.edgePoint (collar.outerEdge selected.1) selected.2.val.2
  GeometricApproximation.exact (Affine.line point (last - point) time)

/-- The rational connector starts at its original observed point. -/
public theorem exteriorRadialInput_start (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point) :
    collar.exteriorRadialInput selected 0 = GeometricApproximation.exact point :=
  congrArg GeometricApproximation.exact (Affine.line_zero point _)

/-- The rational connector finishes at the original selected rim input and edge clock. -/
public theorem exteriorRadialInput_finish (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point) :
    collar.exteriorRadialInput selected 1 = collar.outerEdgeInput selected.1 selected.2.val.2 :=
  congrArg GeometricApproximation.exact (Affine.line_one point _)

/-- The whole connector lies in the same strip as its selected rim side.

The observation's saved cap ray supplies its signed normal bound. The
selected rim point belongs to the original outer face, and closed box
convexity retains this strip over the full unit interval.
-/
public theorem exteriorRadial_inside (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point)
    (outer : collar.outerBoundary.box.Contains point) {time : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    (collar.box selected.1).Contains ((collar.exteriorRadialInput selected time).sample stage) := by
  let last := collar.geometry.edgePoint (collar.outerEdge selected.1) selected.2.val.2
  have first := selected.collar_inside collar.geometry collar.property.1
    (Eq.mp (congrArg (fun box => box.Contains point) collar.outer_box) outer)
  have lastIn : (collar.box selected.1).Contains last :=
    Eq.mp (congrArg (fun strip => (collar.box strip).Contains last) (outerFace_strip selected.1))
      (collar.geometry.faceEdge_point_inside (outerFace selected.1) 0
        ⟨selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩)
  change (collar.box selected.1).Contains (Affine.line point (last - point) time)
  exact Box.contains_line first lastIn unit

/-- Every unit clock of the connector is strictly inside the original source with the strip's quadrance floor. -/
public theorem exteriorRadial_bounds (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point)
    (outer : collar.outerBoundary.box.Contains point) {time : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    let sample := (collar.exteriorRadialInput selected time).sample stage
    (curve.infinityInverseCoordinates sheet).box.StrictContains sample ∧
      collar.geometry.neck ^ 2 ≤ normSq sample := by
  have inside := collar.exteriorRadial_inside selected outer unit stage
  exact ⟨collar.source_strict selected.1 inside, collar.parameter_lower selected.1 inside⟩

/-- The existing collar preparation on the selected strip and exact radial input. -/
public abbrev ExteriorRadialPreparation (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point)
    (outer : collar.outerBoundary.box.Contains point) (time : Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) :=
  Prepared collar selected.1 (collar.exteriorRadialInput selected time)
    (collar.exteriorRadial_inside selected outer unit)

/-- Prepare the connector's two affine programs in the original collar bank. -/
public def prepareExteriorRadial (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point)
    (outer : collar.outerBoundary.box.Contains point) (time : Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) : ExteriorRadialPreparation collar selected outer time unit :=
  collar.prepare selected.1 (collar.exteriorRadialInput selected time)
    (collar.exteriorRadial_inside selected outer unit)

/-- Compare both supplied image channels at the connector's actual rim endpoint. -/
public def exteriorRadialImages_finish (collar : Collar boundary) {point : Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point)
    (outer : collar.outerBoundary.box.Contains point)
    (radial : ExteriorRadialPreparation collar selected outer 1 (by constructor <;> decide))
    (edge : OuterEdgePreparation collar selected.1 selected.2.val.2
      ⟨selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩) :
    NamedEquivalent radial.base.name edge.base.name × NamedEquivalent radial.value.name edge.value.name := by
  let input := collar.exteriorRadialInput selected 1
  have same := collar.exteriorRadialInput_finish selected
  let target := collar.outerEdgeInput selected.1 selected.2.val.2
  have agreement : Equivalent input.toApproximation target.toApproximation :=
    Eq.mp (congrArg (fun other : GeometricApproximation => Equivalent input.toApproximation other.toApproximation)
      same) (Equivalent.refl _)
  exact radial.respects edge agreement

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
