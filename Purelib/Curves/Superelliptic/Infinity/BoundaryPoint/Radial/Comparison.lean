module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.AffineEntries
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Comparing original rim parameter programs in their common infinity chart -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- The original inverse output and apartness of a parameter with its stored paired image. -/
private abbrev ChartImageData (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (parameter : GeometricApproximation)
    (images : CoherentNamed × CoherentNamed) :=
  PSigma fun inside : ∀ n, (charts.coordinates component).box.Contains (parameter.sample n) =>
    (output : (charts.coordinates component).Progressive parameter inside) ×
      {apart : PossibleApart (CoherentNamed.ofApproximation parameter.toApproximation).name.process //
        images = charts.image component parameter output apart}

/-- Read the saved chart inputs of the actual selected rim parameter.

Transport uses the scalar equality of the original matching position and
the recorded component. Both paired image channels keep the same payload.
-/
private def chartImageData
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {component : Fin prepared.components.components.length} (chartRead : entry.component = component) :
    ChartImageData charts component entry.boundaryParameter entry.image := by
  let position := entry.position.val
  let index := Roots.nativeIndex entry.roots position.1 position.2
  let parameter := Inputs.parameter entry.inputs index
  have image := entry.selected_image_eq
  have paramRead : entry.boundaryParameter = parameter :=
    congrArg (fun pos : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots pos.1 pos.2)) entry.selected_position
  have chart : position.1 = component := entry.position_component.trans chartRead
  let data : ChartImageData charts position.1 parameter entry.image :=
    ⟨Inputs.inside entry.inputs index position.1,
      Inputs.get entry.inputs position.1 position.2, ⟨Inputs.apart entry.inputs index, image⟩⟩
  let moved := Eq.ndrec (motive := fun key => ChartImageData charts key parameter entry.image) data chart
  exact Eq.ndrec (motive := fun value => ChartImageData charts component value entry.image) moved paramRead.symm

/-- Use two literal affine-image comparisons to compare the original saved rim parameter programs.

Each point keeps its own retained input, inverse output and apartness.
The supplied scalar keys select the same chart before its original paired
image injectivity supplies the comparison at independent native stages.
-/
public def boundaryParametersEquivalent
    {lastSource : Fin saved.sources.positions.length}
    {lastCoordinates : Occurrence.Coordinates (saved.occurrences.get lastSource)} {lastSheet : Fin sheets}
    {lastEndpoint : Subdivision.Endpoint}
    (first : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (last : ComponentPoint saved payment lastSource lastCoordinates lastSheet requested lastEndpoint)
    {component : Fin prepared.components.components.length}
    (firstChart : first.component = component) (lastChart : last.component = component)
    (base : NamedEquivalent first.image.1.name last.image.1.name)
    (value : NamedEquivalent first.image.2.name last.image.2.name) :
    Equivalent first.boundaryParameter.toApproximation last.boundaryParameter.toApproximation :=
  let left := chartImageData first firstChart
  let right := chartImageData last lastChart
  charts.parameters_equivalent component first.boundaryParameter last.boundaryParameter
    left.2.1 right.2.1 left.2.2.val right.2.2.val
    (base.transport (congrArg (fun values => values.1.name) left.2.2.property)
      (congrArg (fun values => values.1.name) right.2.2.property))
    (value.transport (congrArg (fun values => values.2.name) left.2.2.property)
      (congrArg (fun values => values.2.name) right.2.2.property))

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
