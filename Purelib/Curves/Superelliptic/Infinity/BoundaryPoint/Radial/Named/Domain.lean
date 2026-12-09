module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Ray
import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Scale
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The original primitive Model domain of a signed rim and named radial parameter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Read the common paid square of the actual retained reciprocal or higher parameter program. -/
private theorem parameter_commonBox {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (index : Fin roots.degree.val.value) (stage : Nat) :
    payment.box.Contains ((Inputs.parameter inputs index).sample stage) :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (index : Fin (Roots.degree roots).val.value) →
        payment.box.Contains ((Inputs.parameter inputs index).sample stage)) roots
    (fun _linear inputs _index => OuterRadius.ReciprocalInputs.sample_box inputs.down stage)
    (fun original _inputs index => OuterRadius.ParameterRoots.sample_box original index stage)
    inputs index

/-- The signed rim reads inside the common paid square at every stage of its original selected parameter. -/
public theorem boundaryParameter_commonBox
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    payment.box.Contains (entry.boundaryParameter.sample stage) :=
  let position := Matching.position entry.matched entry.label
  parameter_commonBox entry.inputs (Roots.nativeIndex entry.roots position.1 position.2) stage

/-- The retained signed rim lies in the selected component's exact primitive Model domain. -/
public theorem boundaryParameter_in_model
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    (retained.seed entry.component).domain.Contains (entry.boundaryParameter.sample stage) :=
  (payment.inside_seed entry.component (boundaryParameter_commonBox entry stage)).contains

/-- The named radial point stays in the same Model domain used at its original signed rim.

Each sampled clock lies in the unit interval. The native radial reading
therefore joins zero to the same rim sample in the paid square, which
lies strictly inside the actual selected component's Model domain.
-/
public theorem namedRadialParameter_in_model {factor : Rational}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : entry.RadialClock factor) (stage : Nat) :
    (retained.seed entry.component).domain.Contains ((entry.namedRadialParameter clock).sample stage) := by
  let time := (clock.val.geometric.sample stage).re
  let rim := entry.boundaryParameter.sample stage
  have unit : 0 ≤ time ∧ time ≤ 1 :=
    ⟨clock.val.lower_pos.le.trans (clock.val.sample_lower stage), clock.property stage⟩
  have segment := Box.contains_line payment.zero_inside (boundaryParameter_commonBox entry stage) unit
  have scale : Affine.line 0 (rim - 0) time = Scale.scale time rim := by
    change (0 : Canonical) + (⟨time, 0⟩ : Canonical) * (rim - 0) = _
    rw [Basic.sub_zero, Basic.zero_add]
    exact Scale.scalar_mul_eq_scale time rim
  have reading : (entry.namedRadialParameter clock).sample stage = Scale.scale time rim :=
    (entry.namedRadialParameter_sample clock stage).trans (entry.radialParameter_scale_sample time stage)
  have inside := Eq.mp (congrArg payment.box.Contains (scale.trans reading.symm)) segment
  exact (payment.inside_seed entry.component inside).contains

/-- The actual saved ray parameter reads inside the selected primitive Model at every original stage. -/
public theorem NamedRayBase.sample_in_model
    {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query) (stage : Nat) :
    (retained.seed entry.component).domain.Contains (base.parameter.val.sample stage) :=
  Eq.mpr (congrArg (fun stream : GeometricApproximation =>
    (retained.seed entry.component).domain.Contains (stream.sample stage)) base.parameter.property)
    (entry.namedRadialParameter_in_model base.clock stage)

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
