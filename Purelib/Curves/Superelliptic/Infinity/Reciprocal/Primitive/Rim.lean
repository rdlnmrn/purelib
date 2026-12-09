module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Mixed
import Purelib.Data.Vector.Basic

/-! # One retained mixed primitive for all native corners of the same infinity disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {component : Fin prepared.components.components.length} {stage : Nat} {rimCount : Nat}

/-- The retained common reciprocal model and centered values on the original rim position bank.

Every point belongs to the same component's actual model domain. The
readback keeps the selected model, its original origin, and every
supplied finite rim observation.
-/
@[expose] public def DiskRimPrimitives (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (stage : Nat)
    (points : Data.Vector {point : Canonical // (retained.seed component).domain.Contains point} rimCount) :
    Type :=
  (model : {value : retained.Mixed component stage // value = retained.prepareMixed component stage}) ×
    {values : Data.Vector Canonical rimCount // ∀ position,
      values position = model.val.primitive.value.eval (points position).val -
        model.val.primitive.value.eval charts.site.val.center}

/-- Prepare the original mixed model once and evaluate its primitive at each retained rim reading.

The chart origin is evaluated once. Every disk face can reuse the same
centered values at its adjacent rim positions and zero at its center.
-/
public def prepareDiskRimPrimitives (actual : ComponentCoordinates prepared)
    (retained : ReciprocalPreparation actual rows start)
    (component : Fin prepared.components.components.length) (stage : Nat)
    (points : Data.Vector {point : Canonical // (retained.seed component).domain.Contains point} rimCount) :
    retained.DiskRimPrimitives component stage points :=
  let model := retained.prepareMixed component stage
  let polynomial := model.primitive.value
  let origin := polynomial.eval actual.site.val.center
  let read : Fin rimCount → Canonical := fun position => polynomial.eval (points position).val - origin
  ⟨⟨model, rfl⟩, ⟨vectorOfFn read, vectorOfFn_apply read⟩⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
