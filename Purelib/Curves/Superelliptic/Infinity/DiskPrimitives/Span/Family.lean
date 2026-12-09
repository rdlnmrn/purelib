module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Span
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Geometry.Rational.Affine.Segment.Directions
public import Purelib.Topology.Surface.DiskClosure
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Vector.Dependent

/-! # The common fixed span of the original installed infinity disk family -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates products}

/-- One fixed span pays the original installed disk family using the retained initial models. -/
public def diskFamilySpanCeiling (retained : ReciprocalPreparation charts rows start)
    {diskCount : Nat} (chart : Fin diskCount → Fin products.components.components.length)
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0)) : Rational :=
  maximum (fun row => retained.diskSpanCeiling (chart row) (initial.get row))

/-- The fixed disk-family ceiling is nonnegative, including for an empty family. -/
public theorem diskFamilySpanCeiling_nonnegative (retained : ReciprocalPreparation charts rows start)
    {diskCount : Nat} (chart : Fin diskCount → Fin products.components.components.length)
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0)) :
    0 ≤ retained.diskFamilySpanCeiling chart initial := maximum_nonnegative _

set_option cleanup.letToHave false in
/-- The common disk bound pays the actual corner table at every original attached face and stage. -/
public theorem diskFamily_corner_span_le (retained : ReciprocalPreparation charts rows start)
    {original sourceCount diskCount : Nat} {source : Triangulation original sourceCount}
    {words : Fin diskCount → List (OrientedEdge original)} (closed : DiskClosure source words)
    (chart : Fin diskCount → Fin products.components.components.length)
    {rim : (row : Fin diskCount) → Fin (words row).length → ChartParameter retained (chart row)}
    {observationStage modelStage : Nat}
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0))
    (saved : DependentVector (fun row =>
      retained.DiskRimPreparation (chart row) (closed.1.get row) (rim row) observationStage modelStage))
    (row : Fin diskCount) (face : Fin (closed.1.get row).1.length) (first last : Fin 3) :
    let values := (saved.get row).2.2.2.val face
    coordinateLength (values last - values first) ≤ retained.diskFamilySpanCeiling chart initial := by
  intro values
  have read := (saved.get row).corner_span_le (initial.get row) face first last
  exact read.trans (le_maximum (fun row => retained.diskSpanCeiling (chart row) (initial.get row)) row)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
