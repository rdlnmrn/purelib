module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map.SourceInput

/-! # The actual collar cache viewed in its original infinity source -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar.Prepared

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets} {boundary : Boundary curve sheet}
  {collar : Collar boundary} {index : Fin 4} {input : GeometricApproximation}
  {inside : ∀ stage, (collar.box index).Contains (input.sample stage)}

/-- Read the supplied collar cache in its original source, preserving its actual division preparation. -/
@[expose] public def sourceInput (saved : Prepared collar index input inside) :
    SourceInput curve sheet input (fun stage => collar.source_inside index (inside stage)) :=
  ⟨saved.coordinate, saved.apart⟩

/-- The source view reads both original affine outputs of the supplied collar cache. -/
public theorem sourceInput_images (saved : Prepared collar index input inside) :
    saved.sourceInput.images = ⟨saved.base, saved.value⟩ := rfl

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar.Prepared
