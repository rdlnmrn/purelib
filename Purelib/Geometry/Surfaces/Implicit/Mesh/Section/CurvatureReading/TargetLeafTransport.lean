module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafClipEnclosure
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafRetag
import Purelib.Geometry.Rational.Box.Content

/-! # Check signed forward-to-census transport on one actual original leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}
  {samples : AtlasVertices original vertexDepth}

set_option genInjectivity false in
/-- One leaf's retained source tag and signed-area comparison against its actual inverse count.

The diagnostic retains the contributing original rows and any offending
tag. The signed residual compares an exact clipped-area reading with the
unweighted area of the same target rectangle times its exact census.
-/
public structure LeafTransport (bank : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target)
    (axis : Fin 3) (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) where
  /-- The exact tag hull from the same cached contributing rows. -/
  hull : TagEnclosure bank axis j leaf
  /-- A bounded hull or the actual offending contributing or target tag. -/
  tags : hull.Inspection
  /-- The signed difference of the exact original clipped and census-weighted areas. -/
  areaResidual : Rational
  /-- The residual keeps the exact original clipping and census occurrences. -/
  areaResidual_eq : areaResidual = bank.signedLeafMass axis j leaf -
    (inverse.leafCount axis j leaf : Rational) * boxContent ((cells (depth + 1) target).get j)
  /-- The final full-turn allowance for this same leaf. -/
  allowance : Rational
  /-- The allowance bounds the actual signed difference from the inverse count. -/
  paid : Fraction.abs (bank.fullTurnLeafAtom axis j leaf - inverse.leafCountWeight axis j leaf quarter) ≤ allowance

/-- Compute the actual leaf allowance from cached data and retain its enclosure check.

When all tags lie in the projective square, pay their measured variation
and the actual signed-area residual. Otherwise pay the full original
clipped magnitude and inverse count at this same leaf.
-/
public def LeafTransport.inspect (bank : AtlasClipping rows target depth) (samples : AtlasVertices original vertexDepth)
    (inverse : InverseAtlas samples depth target) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    LeafTransport bank (samples := samples) inverse axis j leaf := by
  let hull := bank.encloseTags axis j leaf
  let tags := hull.inspect
  let box := (cells (depth + 1) target).get j
  let count : Rational := inverse.leafCount axis j leaf
  let residual := bank.signedLeafMass axis j leaf - count * boxContent box
  let fallback := bank.unresolvedLeafAllowance samples inverse axis j leaf
  let fallbackPaid := bank.abs_fullTurnLeafAtom_sub_countWeight_le_unresolved samples inverse axis j leaf
  match tags with
  | .bounded inside =>
    let rate := bank.countRetagAllowance axis j leaf hull.box hull.lower count (Fraction.abs residual)
    exact ⟨hull, tags, residual, rfl, rate,
      bank.abs_fullTurnLeafAtom_sub_countWeight_le samples inverse axis j leaf hull.box hull.lower hull.lower_inside
        hull.slot_inside (hull.boundedCoordinates inside) (Fraction.abs residual)
        hull.lowerTag_inside hull.upperTag_inside (Basic.le_refl _)⟩
  | .lower _ | .upper _ | .source _ _ _ => exact ⟨hull, tags, residual, rfl, fallback, fallbackPaid⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping
