module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Increment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Payment.Request
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Algebra.FiniteSum.Fin.Rational

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Primitive spans of the original ordinary source corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Curve.RowPolynomials (BoundaryPrimitive)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveFaces (corner)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

namespace CellDerivativeBounds

set_option cleanup.letToHave false in
/-- Bound the primitive span paid by the saved leaf box and the original inverse estimate. -/
public def primitiveSpanCeiling (rows : curve.RowPolynomials coefficients)
    {cell : Fin faces.regulars.length} (bounds : CellDerivativeBounds models cell)
    (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) : Rational :=
  let retained := (((models.get cell).get leaf).get sheet).2.val
  let inverse := (bounds.get leaf).get sheet
  1 + 2 * (2 * BoundaryPrimitive.valueCeiling rows retained.aligned.domain.2.val inverse.inverseUpper *
    retained.aligned.domain.2.val.diagonalSq)

/-- Read a common primitive span from the retained original derivative banks.

The nested maximum follows the original cell, leaf and sheet split. It uses
the fixed aligned boxes and inverse bounds, before choosing a primitive stage.
-/
public def spanCeiling (rows : curve.RowPolynomials coefficients)
    (bounds : (cell : Fin faces.regulars.length) → CellDerivativeBounds models cell) : Rational :=
  maximum fun cell => maximum fun leaf => maximum fun sheet => (bounds cell).primitiveSpanCeiling rows leaf sheet

/-- The retained original span ceiling is nonnegative, including for an empty cell family. -/
public theorem spanCeiling_nonnegative (rows : curve.RowPolynomials coefficients)
    (bounds : (cell : Fin faces.regulars.length) → CellDerivativeBounds models cell) :
    0 ≤ spanCeiling rows bounds := maximum_nonnegative _

/-- The common ceiling pays the original leaf and sheet at its decoded cell. -/
public theorem primitiveSpanCeiling_le (rows : curve.RowPolynomials coefficients)
    (bounds : (cell : Fin faces.regulars.length) → CellDerivativeBounds models cell)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    (bounds cell).primitiveSpanCeiling rows leaf sheet ≤ spanCeiling rows bounds := by
  let reading (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    (bounds cell).primitiveSpanCeiling rows leaf sheet
  exact (le_maximum (reading cell leaf) sheet).trans ((le_maximum (fun leaf => maximum (reading cell leaf)) leaf).trans
    (le_maximum (fun cell => maximum (fun leaf => maximum (reading cell leaf))) cell))

end CellDerivativeBounds

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- Bound the span between two original corners by their aligned chart data.

The source face chooses its saved cell, leaf and sheet. The same fixed box
and inverse bound pay both corners of the original sampled primitive for
every stage, preserving the original signed order.
-/
public theorem native_cornerValues_span_le (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length)
    (bounds : CellDerivativeBounds models cell) (first last : Fin 3) :
    let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) index
    let values := primitives.cornerValues assembly (assembly.encode cell index)
    coordinateLength (values last - values first) ≤ bounds.primitiveSpanCeiling rows position.1 position.2.1 := by
  intro position values
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  have read := congrArg₂ (fun b a : Canonical => coordinateLength (b - a))
    (primitives.cornerValues_encode_at assembly cell index last)
    (primitives.cornerValues_encode_at assembly cell index first)
  exact read.trans_le (mixed.increment_length_le ((bounds.get position.1).get position.2.1)
    (models.native_corner_inside ordered cell index first) (models.native_corner_inside ordered cell index last))

set_option cleanup.letToHave false in
/-- The same fixed ceiling bounds every pair of original ordinary face samples.

The original decoder recovers the native face and then re-embeds it. Its
retained leaf and sheet select the same inverse certificate at each stage.
-/
public theorem cornerValues_span_le (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (bounds : (cell : Fin faces.regulars.length) → CellDerivativeBounds models cell)
    (face : Fin assembly.count) (first last : Fin 3) :
    coordinateLength (primitives.cornerValues assembly face last - primitives.cornerValues assembly face first) ≤
      CellDerivativeBounds.spanCeiling rows bounds := by
  let cell := (assembly.decode face).1
  let index := assembly.localIndex face
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) index
  let length (face : Fin assembly.count) :=
    coordinateLength (primitives.cornerValues assembly face last - primitives.cornerValues assembly face first)
  have read := congrArg length (Refinement.Coordinates.recover_source refined assembly face)
  have nativeBound := primitives.native_cornerValues_span_le assembly ordered cell index (bounds cell) first last
  have ceilingBound := CellDerivativeBounds.primitiveSpanCeiling_le rows bounds cell position.1 position.2.1
  exact read.symm.trans_le (nativeBound.trans ceilingBound)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
