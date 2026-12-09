module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.VerticesReciprocal.Table
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.Curves.Superelliptic.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Cache
import Purelib.Data.Vector.Dependent

open Purelib.Geometry

/-!
# Reciprocal stored vertex-table values

Each original reciprocal component selects a comparison with the same saved physical vertex fibre.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.RootContinuation
open RootOwnerFrames (NameSelection)
open Residual.Global.Assignment.Preparation (RootSelection)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets}
  {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance curve.rootDegree}

namespace OuterRadius

section MatchedVertices

variable {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

namespace VertexTable

variable {matched : FibreMatchingAt inputs} {vertices : Vertices budget}
  {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}

/-- Read the same supplied ordinary fibre and its complete original image matching. -/
@[expose] def original (table : VertexTable matched vertices values member) : FibreMatchingAt inputs :=
  table.ownerSaved.val

/-- The retained ordinary matching is exactly the supplied original value. -/
theorem original_eq (table : VertexTable matched vertices values member) : table.original = matched :=
  table.ownerSaved.property

/-- Read the same supplied physical vertex bank, including its original prepared fibres. -/
@[expose] def physical (table : VertexTable matched vertices values member) : Vertices budget := table.physicalSaved.val

/-- The retained physical vertex bank is exactly the supplied original bank. -/
theorem physical_eq (table : VertexTable matched vertices values member) : table.physical = vertices :=
  table.physicalSaved.property

/-- Read the same supplied vector of original physical root programs. -/
@[expose] def rootValues (table : VertexTable matched vertices values member) : Vertices.Values vertices :=
  table.programsSaved.val

/-- The retained physical root-program vector is exactly the supplied original vector. -/
theorem rootValues_eq (table : VertexTable matched vertices values member) : table.rootValues = values :=
  table.programsSaved.property

/-- Read the stored comparison spine in its original component/native label order. -/
@[expose] def comparisons (table : VertexTable matched vertices values member) :
    DependentVector (fun label : Fin prepared.components.components.length =>
      AffineSelection.VertexComparison (matched.matching.get label) vertices values member) := table.entries

/-- Read one original comparison without repeating ordinary-to-physical classification. -/
@[expose] def get (table : VertexTable matched vertices values member)
    (label : Fin prepared.components.components.length) :
    AffineSelection.VertexComparison (matched.matching.get label) vertices values member :=
  table.comparisons.get label

/-- Read the original finite completion used by the two saved numerical vectors. -/
@[expose] def completed (table : VertexTable matched vertices values member) :
    Bijection prepared.components.components.length sheets :=
  table.completedBijection

/-- Read both stored numerical directions with their pointwise completion readbacks. -/
@[expose] def numeric (table : VertexTable matched vertices values member) : Bijection.Values table.completed :=
  table.numericValues.val

/-- Read the physical matching whose two maps consume only the saved numerical vectors. -/
@[expose] def bijection (table : VertexTable matched vertices values member) :
    Bijection prepared.components.components.length sheets :=
  table.numeric.toBijection table.completed

end VertexTable

end ReciprocalInputs.FibreMatchingAt

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
