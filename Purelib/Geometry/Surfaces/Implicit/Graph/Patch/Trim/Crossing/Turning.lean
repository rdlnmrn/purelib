module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Read
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Frame

/-! # Turning on the original retained implicit trim slice readings -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {fiber : Fiber box}

/-- Select the graph coordinate that serves as the directed boundary clock.

The original slice varies the other transverse coordinate to find a trim
crossing. Its fixed coordinate is therefore the clock of the boundary.
-/
@[expose] public def boundaryClock (_slice : Slice patch trim fiber) : Bool :=
  fiber.direction ≠ (graphAxes normal).t

/-- The clock complementary to the selected boundary clock is the original trim solve coordinate. -/
public theorem solvingAxis_eq (slice : Slice patch trim fiber) :
    solvingAxis normal slice.boundaryClock = fiber.direction := by
  rcases graphAxes_complete normal fiber.direction with first | second | dependent
  · unfold boundaryClock
    rw [first, decide_eq_false (fun different => different rfl)]
    unfold solvingAxis clockAxis
    rfl
  · unfold boundaryClock
    rw [second, decide_eq_true (graphAxes_distinct normal).1.symm]
    unfold solvingAxis clockAxis
    rfl
  · exact (slice.transverse dependent).elim

/-- The original strict trim slope on the solve coordinate determines the positive boundary orientation. -/
public def boundaryForward (slice : Slice patch trim fiber) : Bool :=
  Differential.boundaryForward slice.boundaryClock (slice.solvingAxis_eq.symm ▸ slice.orientation)

/-- The strict solve sign directs the boundary clock independently of its axis-index transport. -/
public theorem boundaryForward_eq (slice : Slice patch trim fiber) :
    slice.boundaryForward = Differential.boundaryForward slice.boundaryClock slice.orientation := by
  unfold boundaryForward
  have transport {source target : Fin 3} (same : source = target)
      (sign : StrictSign (patch.trimSlopeRange slice.ranges source)) :
      Differential.boundaryForward slice.boundaryClock
        (same ▸ sign : StrictSign (patch.trimSlopeRange slice.ranges target)) =
        Differential.boundaryForward slice.boundaryClock sign := by
    cases same
    rfl
  exact transport slice.solvingAxis_eq.symm slice.orientation

namespace Reading

variable {slice : Slice patch trim fiber} {time : Rational}

/-- Read both original ambient jets and their directed boundary differential at the retained joint tag.

The original equations, physical point, graph height axis and strict
transverse sign all come from the slice reading. The two derivative
banks may be reused over every reading of this slice.
-/
public def differential (saved : slice.Reading time) {first : DerivativeRanges equation box}
    {last : DerivativeRanges trim box} (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) :
    Differential (PolynomialJet.gradient first normal saved.point) (PolynomialJet.gradient last normal saved.point)
      (firstJet.hessian normal saved.point) (lastJet.hessian normal saved.point) slice.boundaryClock :=
  differentialAt patch slice.ranges firstJet lastJet slice.boundaryClock
    (slice.solvingAxis_eq.symm ▸ slice.orientation) saved.point saved.point_inside

/-- The retained sample evaluates the original differential on its exact point and slice. -/
public theorem differential_read (saved : slice.Reading time) {first : DerivativeRanges equation box}
    {last : DerivativeRanges trim box} (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) :
    saved.differential firstJet lastJet =
      differentialAt patch slice.ranges firstJet lastJet slice.boundaryClock
        (slice.solvingAxis_eq.symm ▸ slice.orientation) saved.point saved.point_inside :=
  (rfl)

/-- The original normal partial stays nonzero at the actual retained joint tag. -/
public theorem normalPartial_ne_zero (saved : slice.Reading time) (first : DerivativeRanges equation box) :
    (PolynomialJet.gradient first normal saved.point).s ≠ 0 := by
  rw [PolynomialJet.gradient_pivot]
  apply patch.orientation.ne_zero
  rw [(patch.tests.secants normal).range_eq]
  exact equation.derivative_mem_encloseSecant box.axis normal saved.point saved.point_inside

/-- The actual retained point reads the original fixed boundary clock of this slice. -/
public theorem point_boundaryClock (saved : slice.Reading time) :
    saved.point (clockAxis normal slice.boundaryClock) = fiber.base (clockAxis normal slice.boundaryClock) := by
  apply saved.point_other
  · rw [← slice.solvingAxis_eq]
    cases slice.boundaryClock
    · exact (graphAxes_distinct normal).1.symm
    · exact (graphAxes_distinct normal).1
  · exact clockAxis_ne_normal normal slice.boundaryClock

/-- The retained joint tag splits exactly into directed frame angular and connection readings.

All three terms use the same actual two polynomial jets and the same
rational full-turn normalization at the original determinant.
-/
public theorem periodGeodesic_eq (saved : slice.Reading time) {first : DerivativeRanges equation box}
    {last : DerivativeRanges trim box} (firstJet : PolynomialJet first) (lastJet : PolynomialJet last)
    (grid : Quadrature) :
    let motion := saved.differential firstJet lastJet
    motion.periodGeodesic grid slice.boundaryForward =
      motion.periodAngular grid slice.boundaryForward + motion.periodConnection grid slice.boundaryForward :=
  (saved.differential firstJet lastJet).periodGeodesic_eq (saved.normalPartial_ne_zero first) grid slice.boundaryForward

end Reading

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice
