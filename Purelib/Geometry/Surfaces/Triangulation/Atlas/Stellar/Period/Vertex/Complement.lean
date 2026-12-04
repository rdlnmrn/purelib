module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Reading
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Corner
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The original measured sectors and their native complements on a mesh link -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}

/-- The metric of an original corner is its face's selected metric at the actual triangle vertex. -/
public abbrev vertexForm (corner : Corner mesh.owner) :=
  (charts.observed (mesh.source corner.face)).formAt ((mesh.triangles corner.face).vertex corner.position)

/-- The exact original interior sector of one prepared face, indexed by its original occurrence. -/
public def vertexSector (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (corner : Corner mesh.owner) : Metric.Sector (vertexForm (mesh := mesh) corner) :=
  let pack := prepared.sources corner.face (ready corner.face)
  (mesh.triangles corner.face).vertexSector pack.1 pack.2 corner.position

/-- The original sector starts at the actual parameter vertex of the mesh triangle. -/
public theorem vertexSector_base (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (corner : Corner mesh.owner) :
    (prepared.vertexSector ready corner).base = (mesh.triangles corner.face).vertex corner.position :=
  let pack := prepared.sources corner.face (ready corner.face)
  (Triangle.vertexSector_original (mesh.triangles corner.face) pack.1 pack.2 corner.position).1

/-- A row of the cached vertex link, in its actual traversal order. -/
public abbrev linkCorner (mesh : Mesh original charts vertices faces) (vertex : Fin vertices)
    (index : Fin (mesh.orders vertex).corners.length) : Corner mesh.owner :=
  (mesh.orders vertex).corners[index.val]'index.isLt

/-- A positive whole-link allowance assigns an equal strictly positive amount to each retained row. -/
private def rowAllowance (length : Nat) (allowance : Rational) : Rational :=
  allowance / ((length : Rational) + 1)

/-- The denominator of the row allowance is strictly positive even for an empty link. -/
private theorem allowanceDenominator_pos (length : Nat) : (0 : Rational) < (length : Rational) + 1 :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le length)) (by decide +kernel)

/-- Folding the row allowance over a whole link stays within the original allowance. -/
private theorem rowAllowance_paid (length : Nat) (allowance : Rational) (positive : 0 < allowance) :
    (length : Rational) * rowAllowance length allowance ≤ allowance := by
  let count : Rational := length
  let denominator := count + 1
  have denomPositive := allowanceDenominator_pos length
  have rowNonnegative := (Field.div_pos_direct positive denomPositive).le
  have counts : count ≤ denominator :=
    (show count = count + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl count) (by decide +kernel))
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct counts rowNonnegative
  refine scaled.trans_eq ?_
  change denominator * (allowance / denominator) = allowance
  rw [show denominator * (allowance / denominator) = (allowance / denominator) * denominator by ring1]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ denomPositive.ne'

/-- The common period grid depth sufficient for every original native complement of one vertex. -/
@[noinline] public def vertexComplementPeriodDepth (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (vertex : Fin vertices)
    (canonical : Source 1) (domain : Interval.Bounds) (allowance : Rational) : Nat :=
  let originalRows := (mesh.orders vertex).corners
  let radius := rowAllowance originalRows.length allowance
  let choose := fun index =>
    let corner := linkCorner mesh vertex index
    let pack := prepared.sources corner.face (ready corner.face)
    (mesh.triangles corner.face).vertexSectorPeriodDepth pack.1 pack.2 corner.position canonical domain radius
  (DependentVector.ofFn choose).maximum fun _ entry => entry

/-- Pay the difference between the original measured sectors and the native affine sectors at one link.

The same prepared face banks, actual boundary readings, and shared grids
occur in the bound. Each native cutoff is selected once for its original
finite link row before taking their maximum.
-/
@[noinline] public def vertexComplementClockCutoff (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (vertex : Fin vertices)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1)
    (covered : ∀ index, domain.Contains (vertexForm (linkCorner mesh vertex index)).determinant)
    (allowance : Rational) (positive : 0 < allowance) (grid : Quadrature)
    (fine : prepared.vertexComplementPeriodDepth ready vertex canonical domain allowance ≤ grid.depth) :
    {depth : Nat // ∀ (clock : Quadrature) (reading : Reading prepared ready grid clock), depth ≤ clock.depth →
      Fraction.abs (((mesh.orders vertex).corners.map reading.samples.sector).sum -
        ((mesh.orders vertex).corners.map fun corner =>
          (prepared.vertexSector ready corner).affineReading grid clock).sum) ≤ allowance} := by
  let word := (mesh.orders vertex).corners
  let radius := rowAllowance word.length allowance
  have radiusPositive : 0 < radius := Field.div_pos_direct positive (allowanceDenominator_pos word.length)
  let choose := fun index =>
    let corner := linkCorner mesh vertex index
    let pack := prepared.sources corner.face (ready corner.face)
    (mesh.triangles corner.face).vertexSectorPeriodDepth pack.1 pack.2 corner.position canonical domain radius
  let periodRows := DependentVector.ofFn choose
  let cutoffs := DependentVector.ofFn fun index =>
    let corner := linkCorner mesh vertex index
    let pack := prepared.sources corner.face (ready corner.face)
    let needed := (DependentVector.get_le_maximum (fun _ entry => entry) periodRows index).trans fine
    (mesh.triangles corner.face).vertexSectorClockCutoff pack.1 pack.2 corner.position
      canonical domain domainPositive unit (covered index) radius radiusPositive grid
      ((DependentVector.ofFn_get choose index).symm.trans_le needed)
  refine ⟨cutoffs.maximum fun _ entry => entry.val, ?_⟩
  intro clock reading enough
  let first := reading.samples.sector
  let last := fun corner => (prepared.vertexSector ready corner).affineReading grid clock
  have paid : ∀ index, Fraction.abs (first (linkCorner mesh vertex index) -
      last (linkCorner mesh vertex index)) ≤ radius := by
    intro index
    let corner := linkCorner mesh vertex index
    let observed := reading.observations.get corner.face
    have gridOriginal : observed.grid = grid := by
      dsimp only [observed]
      rw [reading.observationsOriginal, prepared.observe_original]
      rfl
    have clockOriginal : observed.clock = clock := by
      dsimp only [observed]
      rw [reading.observationsOriginal, prepared.observe_original]
      rfl
    have deep := (DependentVector.get_le_maximum (fun _ entry => entry.val) cutoffs index).trans enough
    have localPaid := (cutoffs.get index).property observed gridOriginal
      (deep.trans_eq observed.nativeDepth_eq.symm)
    change Fraction.abs ((1 / 2 - (reading.boundary.get corner.face).corner corner.position) -
      last corner) ≤ radius
    rw [reading.boundaryOriginal]
    rw [clockOriginal] at localPaid
    exact localPaid
  refine (Rat.sum_sub_le first last (fun _ => radius) word ?_).trans ?_
  · intro corner member
    obtain ⟨index, bound, originalRow⟩ := Membership.getElem_of_mem member
    exact (congrArg (fun row => Fraction.abs (first row - last row)) originalRow) ▸ paid ⟨index, bound⟩
  · exact (Rat.sum_map_le_length_mul_of_bounded word (fun _ => radius) radius
      (fun _ _ => Basic.le_refl radius)).trans (rowAllowance_paid word.length allowance positive)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation
