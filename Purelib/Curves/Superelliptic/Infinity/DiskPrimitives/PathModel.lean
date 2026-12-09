module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Integration.Polynomial.Gaussian.Path.Basic
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Tactic.Ring

/-! # The original directed polynomial cells of the installed reciprocal disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical sub_self)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Integration.Polynomial.Gaussian.Cell.Spatial (Coordinate Pullback)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Fraction.Field (mul_zero_direct)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- Read the original chart center or paid rim coordinate of one directed face corner. -/
public def cornerPoint (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (slot : Fin 3) : Canonical :=
  disk.cornerAtCount disk.1.length disk.word_length charts.site.val.center
    (fun index => (saved.2.1.val (Fin.cast disk.word_length.symm index)).val) face slot

/-- A disk corner reads the exact original decoder on its saved center and rim coordinates. -/
public theorem cornerPoint_decode (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (slot : Fin 3) :
    saved.cornerPoint face slot = disk.cornerAtCount disk.1.length disk.word_length charts.site.val.center
      (fun index => (saved.2.1.val (Fin.cast disk.word_length.symm index)).val) face slot := by
  unfold cornerPoint
  rfl

/-- The cached corner is the same primitive evaluated at that original coordinate and centered at the chart origin. -/
public theorem cornerPoint_value (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (slot : Fin 3) :
    let polynomial := saved.2.2.1.1.val.primitive.value
    saved.2.2.2.val face slot = polynomial.eval (saved.cornerPoint face slot) -
      polynomial.eval charts.site.val.center := by
  intro polynomial
  let center := charts.site.val.center
  let point := fun index : Fin word.length => (saved.2.1.val (Fin.cast disk.word_length.symm index)).val
  let original := fun index : Fin word.length => saved.2.2.1.2.val (Fin.cast disk.word_length.symm index)
  let evaluate := fun point : Canonical => polynomial.eval point - polynomial.eval center
  have table : saved.2.2.2.val face = disk.cornerValuesAtCount disk.1.length disk.word_length original face :=
    saved.2.2.2.property face
  have readings := disk.cornerValuesAtCount_congr disk.1.length disk.word_length
    (first := original) (last := fun index => evaluate (point index))
    (fun index => saved.2.2.1.2.property (Fin.cast disk.word_length.symm index)) face
  have decode := disk.cornerAtCount_map disk.1.length disk.word_length center point evaluate face slot
  change evaluate (saved.cornerPoint face slot) =
    disk.cornerAtCount disk.1.length disk.word_length (polynomial.eval center - polynomial.eval center)
      (fun index => evaluate (point index)) face slot at decode
  rw [sub_self] at decode
  exact (congrArg (fun values : PrimitiveValues 3 => values slot) (table.trans readings)).trans
    ((disk.cornerValuesAtCount_get disk.1.length disk.word_length _ face slot).trans decode.symm)

/-- Both ordered disk corners lie in the original reciprocal component domain. -/
public theorem cornerPoint_inside (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (slot : Fin 3) :
    (retained.seed chart).domain.Contains (saved.cornerPoint face slot) := by
  let center : {point : Canonical // (retained.seed chart).domain.Contains point} :=
    ⟨charts.site.val.center, (retained.seed chart).center_inside⟩
  let rimPoint := fun index : Fin word.length => saved.2.1.val (Fin.cast disk.word_length.symm index)
  let source := disk.cornerAtCount disk.1.length disk.word_length center rimPoint face slot
  have read : source.val = saved.cornerPoint face slot :=
    disk.cornerAtCount_map disk.1.length disk.word_length center rimPoint Subtype.val face slot
  exact read ▸ source.property

/-- Build the directed affine disk side from the same paid corner coordinates with the supplied mixed model.

The two endpoints use the installed disk's original signed decoder. The
same geometry admits further stages of its own reciprocal polynomial.
-/
public def pathModelOfMixed (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) {index : Nat} (mixed : retained.Mixed chart index) : PathModel :=
  let coordinate := Coordinate.build
    (saved.cornerPoint edge.source edge.first) (saved.cornerPoint edge.source edge.last)
  let cell := Pullback.build coordinate mixed.polynomial 0 (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  ⟨[cell.model]⟩

/-- The original fixed side has the exact primitive increment of the supplied model. -/
public theorem pathModelOfMixed_integral
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) {index : Nat} (mixed : retained.Mixed chart index) :
    (saved.pathModelOfMixed edge mixed).integralSample =
      mixed.primitive.value.eval (saved.cornerPoint edge.source edge.last) -
        mixed.primitive.value.eval (saved.cornerPoint edge.source edge.first) := by
  let first := saved.cornerPoint edge.source edge.first
  let last := saved.cornerPoint edge.source edge.last
  let cell := Pullback.build (Coordinate.build first last) mixed.polynomial 0
    (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  exact (PathModel.singleton_integralSample cell.model).trans
    (cell.integralSample_primitive mixed.primitive.value mixed.primitive.derivative_eq)

/-- The finite polynomial cell is exact in its own retained coordinate. -/
public theorem pathModelOfMixed_allowance
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) {index : Nat} (mixed : retained.Mixed chart index) :
    (saved.pathModelOfMixed edge mixed).aggregateAllowance = 0 := by
  let first := saved.cornerPoint edge.source edge.first
  let last := saved.cornerPoint edge.source edge.last
  let cell := Pullback.build (Coordinate.build first last) mixed.polynomial 0
    (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  exact (PathModel.singleton_aggregateAllowance cell.model).trans
    (cell.weightedAllowance_eq.trans (mul_zero_direct _))

/-- Build the original directed disk side on the installed paid model and observation. -/
public def sourcePathModel (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) : PathModel :=
  saved.pathModelOfMixed edge saved.2.2.1.1.val

/-- The original disk side uses the existing paid mixed polynomial. -/
public theorem sourcePathModel_eq (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) :
    saved.sourcePathModel edge = saved.pathModelOfMixed edge saved.2.2.1.1.val := (rfl)

/-- The modeled side integrates the actual cached oriented source increment at the same observation. -/
public theorem sourcePathModel_integral (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) :
    (saved.sourcePathModel edge).integralSample = edge.increment saved.2.2.2.val := by
  let mixed := saved.2.2.1.1.val
  let primitive := mixed.primitive
  let first := saved.cornerPoint edge.source edge.first
  let last := saved.cornerPoint edge.source edge.last
  have startRead := saved.cornerPoint_value edge.source edge.first
  have finishRead := saved.cornerPoint_value edge.source edge.last
  change (saved.pathModelOfMixed edge mixed).integralSample = saved.2.2.2.val edge.source edge.last -
    saved.2.2.2.val edge.source edge.first
  have cancel : primitive.value.eval last - primitive.value.eval first =
    (primitive.value.eval last - primitive.value.eval charts.site.val.center) -
      (primitive.value.eval first - primitive.value.eval charts.site.val.center) := by ring1
  exact (saved.pathModelOfMixed_integral edge mixed).trans
    (cancel.trans (congrArg₂ (· - ·) finishRead startRead).symm)

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
