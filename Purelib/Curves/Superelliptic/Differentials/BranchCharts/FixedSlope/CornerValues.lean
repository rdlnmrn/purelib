module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Primitive
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # A shared finite branch primitive at one table of retained points -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {source : Cap original index} {higher : 1 < curve.polynomial.natDegree}
  {coefficients : GaussianVector curve.differentialDimension} {count : Nat}

set_option genInjectivity false in
/-- A centered corner table sharing one actual finite primitive and its zero reading.

The supplied parameter table fixes the original corner order. The fixed
support and one depth determine the same primitive for all those points.
-/
public structure CornerValues (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (parameters : Data.Vector (PrimitiveValues 3) count)
    (depth : Nat) where
  /-- The actual finite primitive for this original support and depth. -/
  primitive : DensePrimitive
    (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth) support.cap.box
  /-- The same primitive's one stored evaluation at zero. -/
  zeroValue : {value : Canonical // value = primitive.value.eval 0}
  /-- The original centered values in their supplied face and corner order. -/
  values : Data.Vector (PrimitiveValues 3) count
  /-- Every saved value reads its original parameter and the same zero cache. -/
  value_eq : ∀ face corner, values.get face corner =
    primitive.value.eval (parameters.get face corner) - zeroValue.val

/-- The one finite primitive and its zero cache on a fixed support at a given depth.

Both the primitive model and its evaluation at zero can be retained
while choosing the observation stage of the original corner table.
-/
@[expose] public def CornerPrimitive (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (depth : Nat) : Type :=
  (primitive : DensePrimitive
    (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth) support.cap.box) ×
      {zeroValue : Canonical // zeroValue = primitive.value.eval 0}

/-- Prepare the finite primitive and its evaluation at zero once. -/
public def prepareCornerPrimitive (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (depth : Nat) : support.CornerPrimitive rows depth :=
  let density := rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth
  let primitive := DensePrimitive.ofPolynomial density support.cap.box
  ⟨primitive, ⟨primitive.value.eval 0, rfl⟩⟩

/-- The prepared corner primitive holds the literal dense primitive of the fixed density. -/
public theorem prepareCornerPrimitive_primitive (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (depth : Nat) :
    (support.prepareCornerPrimitive rows depth).1 =
      DensePrimitive.ofPolynomial
        (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth)
        support.cap.box := by
  rfl

/-- Evaluate the supplied corners with the saved primitive and the same zero cache.

The table retains the original parameter ordering and a readback of
the primitive used to fill it.
-/
public def CornerPrimitive.fill (support : FixedSlopeSupport source higher)
    {rows : curve.RowPolynomials coefficients} {depth : Nat}
    (saved : support.CornerPrimitive rows depth) (parameters : Data.Vector (PrimitiveValues 3) count) :
    {table : support.CornerValues rows parameters depth // table.primitive = saved.1} := by
  let read (face : Fin count) (corner : Fin 3) :=
    saved.1.value.eval (parameters.get face corner) - saved.2.val
  let valueAt (face : Fin count) : PrimitiveValues 3 := vectorOfFn (read face)
  exact ⟨⟨saved.1, saved.2, vectorOfFn valueAt, fun face corner =>
    (congrArg (fun values : PrimitiveValues 3 => values corner) (vectorOfFn_apply valueAt face)).trans
      (vectorOfFn_apply (read face) corner)⟩, rfl⟩

/-- Build the shared primitive once and read each cached corner parameter at that depth. -/
public def prepareCornerValues (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (parameters : Data.Vector (PrimitiveValues 3) count)
    (depth : Nat) : support.CornerValues rows parameters depth :=
  (CornerPrimitive.fill support (support.prepareCornerPrimitive rows depth) parameters).val

/-- A cached corner reads the same stage as the coherent primitive at that same original point. -/
public theorem prepareCornerValues_point_sample (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (parameters : Data.Vector (PrimitiveValues 3) count)
    (depth : Nat) (face : Fin count) (corner : Fin 3)
    (inside : support.cap.box.Contains (parameters.get face corner)) :
    (support.prepareCornerValues rows parameters depth).values.get face corner =
      ((support.preparePrimitiveProgram rows (parameters.get face corner) inside).stage depth).sample := by
  let table := support.prepareCornerValues rows parameters depth
  let point := parameters.get face corner
  let program := support.preparePrimitiveProgram rows point inside
  let model := support.preparePointPrimitive rows point depth
  have same : model.1 = table.primitive :=
    support.preparePointPrimitive_primitive rows point depth
  have read := (program.stage depth).sample_eq.trans
    (congrArg (support.primitiveOperations rows point).sample (support.primitiveProgram_model rows point inside depth))
  change (program.stage depth).sample = model.increment at read
  have center : table.values.get face corner = table.primitive.value.eval point - table.primitive.value.eval 0 :=
    (table.value_eq face corner).trans (congrArg (fun base => table.primitive.value.eval point - base)
      table.zeroValue.property)
  exact center.trans ((congrArg (fun primitive => primitive.value.eval point - primitive.value.eval 0) same.symm).trans
    (model.increment_eq.symm.trans read.symm))

/-- Subtract the two original corner values using the same saved primitive at both parameters. -/
public theorem CornerValues.increment_eq {support : FixedSlopeSupport source higher}
    {rows : curve.RowPolynomials coefficients} {parameters : Data.Vector (PrimitiveValues 3) count} {depth : Nat}
    (table : CornerValues support rows parameters depth) (face : Fin count) (first last : Fin 3) :
    table.values.get face last - table.values.get face first =
      table.primitive.value.eval (parameters.get face last) -
        table.primitive.value.eval (parameters.get face first) := by
  rw [table.value_eq face last, table.value_eq face first]
  ring1

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
