module

import Purelib.Curves.Superelliptic.Differentials.Polynomial.Probes.Matrix
public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes
import Purelib.RootIsolation.Power.Mesh
import Purelib.Data.Vector.Basic

/-! # Evaluate the original differential rows on the saved ordinary probe queries -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates (ProbeQueries)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}

/-- Use each early original sheet index without renumbering its physical occurrence. -/
private def sheetIndex (index : Fin (degree.value - 1)) : Fin degree.value :=
  Fin.castLE (Nat.sub_le _ _) index

/-- Read one stage of the retained original probe queries into the fixed rectangular observation matrix.

Each base/sheet sample in the matrix is evaluated once and saved before
forming the columns. The original probe, sheet and differential orders
remain unchanged.
-/
public def ordinaryProbeMatrix (queries : ProbeQueries mesh coordinates curve.differentialDimension) (stage : Nat) :
    Rectangular Canonical (Family.total curve.differentialDimension (fun _ => degree.value - 1))
      curve.differentialDimension :=
  let nodes := vectorOfFn fun probe : Fin curve.differentialDimension =>
    vectorOfFn fun sheet : Fin (degree.value - 1) => (queries.get probe (sheetIndex sheet)).geometric.sample stage
  curve.probeMatrix (Coordinates.probeOrigin mesh coordinates) (Coordinates.probeDirection mesh coordinates)
    (fun probe sheet => nodes probe sheet)

/-- The matrix acts by the cached cleared polynomial on the same original base and sheet programs. -/
public theorem RowPolynomials.ordinaryProbeMatrix_apply (rows : curve.RowPolynomials coefficients)
    (queries : ProbeQueries mesh coordinates curve.differentialDimension) (stage : Nat)
    (probe : Fin curve.differentialDimension) (sheet : Fin (degree.value - 1)) :
    let query := queries.get probe (Fin.castLE (Nat.sub_le _ _) sheet)
    (ordinaryProbeMatrix queries stage).apply coefficients
      (Family.encode curve.differentialDimension (fun _ => degree.value - 1) ⟨probe, sheet⟩) =
      (curve.clearedPolynomial coefficients rows (query.input.sample stage)).eval
        (query.geometric.sample stage) := by
  dsimp only
  unfold ordinaryProbeMatrix
  rw [rows.probeMatrix_apply, queries.input_sample, vectorOfFn_apply, vectorOfFn_apply, sheetIndex]

/-- Every original stage matrix of the same retained queries has trivial kernel for all coefficient vectors. -/
public theorem RowPolynomials.ordinaryProbeMatrix_kernel_trivial
    (queries : ProbeQueries mesh coordinates curve.differentialDimension) (stage : Nat)
    (rows : curve.RowPolynomials coefficients)
    (kernel : ∀ index, (ordinaryProbeMatrix queries stage).apply coefficients index = 0)
    (index : Fin curve.differentialDimension) : coefficients index = 0 := by
  let nodes := vectorOfFn fun probe : Fin curve.differentialDimension =>
    vectorOfFn fun sheet : Fin (degree.value - 1) => (queries.get probe (sheetIndex sheet)).geometric.sample stage
  apply rows.probeMatrix_kernel_trivial _ _ (Coordinates.probeDirection_nonzero mesh coordinates)
    (fun probe sheet => nodes probe sheet) _ kernel index
  intro probe first last same
  have read (sheet : Fin (degree.value - 1)) :
      nodes probe sheet = (queries.get probe (sheetIndex sheet)).geometric.sample stage := by
    unfold nodes
    rw [vectorOfFn_apply, vectorOfFn_apply]
  have original := queries.sheet_injective probe stage ((read first).symm.trans (same.trans (read last)))
  exact Fin.ext (congrArg (fun source : Fin degree.value => source.val) original)

end Purelib.Curves.Superelliptic.Curve
