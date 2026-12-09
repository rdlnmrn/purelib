module

public import Purelib.Curves.Superelliptic.Infinity.Boundary.Fibres

import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Infinity fibres at the retained outer-frame endpoints

One automatic infinity payment chooses the actual ordinary grid radius
before any mesh is materialized. Its original frame sources retain their
signed occurrences. One matching is saved at each native vertex position;
its two incident source occurrences project that same matching into their
actual physical face tables.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}

namespace OuterRadius

variable {extra : Option (List Rat.Fraction.Rational)}

namespace FibreAt

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
  {baseAmbient : Geometry.Rational.Box}
  {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : RootIsolation.Power.Frame.Preparation.Region.Budget cell clearance curve.rootDegree}

/-- The original all-sheet physical table of a supplied retained ordinary matching at its same point. -/
@[expose] def Table (fibre : FibreAt payment point outside requested)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates) : Type _ :=
  match fibre with
  | ⟨PSum.inl ⟨_one, _inputs⟩, matched⟩ =>
    ReciprocalInputs.FibreMatchingAt.VertexTable matched vertices values member
  | ⟨PSum.inr ⟨_two, _roots, _inputs⟩, matched⟩ =>
    ParameterRoots.FibreMatchingAt.VertexTable matched vertices values member

/-- Project the supplied matching to a same-point physical frame without preparing another input or ordinary bank.

Branch elimination retains the actual original matching value. Only the
existing physical-table constructor runs, on the supplied frame and its
same saved root-program vector at the retained matching's actual point.
-/
private def prepareTable (prepared : RootProducts curve)
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Rat.Fraction.Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (fibre : FibreAt payment point outside requested)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates) :
    Table fibre vertices values member := by
  cases fibre with
  | mk parameters matched =>
    cases parameters with
    | inl parameter =>
      rcases parameter with ⟨one, inputs⟩
      exact ReciprocalInputs.FibreMatchingAt.prepareVertexTable prepared (inputs := inputs)
        matched vertices values member
    | inr parameter =>
      rcases parameter with ⟨two, roots, inputs⟩
      exact ParameterRoots.FibreMatchingAt.prepareVertexTable (roots := roots) (inputs := inputs)
        matched vertices values member

end FibreAt

end OuterRadius

namespace BoundaryGrid

variable {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {movementStart : Nat}

namespace EndpointTables

/-- The original endpoint-table tuple with only its physical occurrence index displayed separately.

Both native rows, physical root-value vectors, endpoint membership proofs
and complete matching tables are exactly the original fields. Varying
only the source index permits transport of the whole dependent tuple.
-/
@[expose] def AtSource {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {requested : Nat} (fibres : Fibres saved requested)
    (index : Fin saved.sources.keys.length) (source : Fin saved.sources.positions.length) : Type _ :=
  (members :
    PLift ((fibres.get index).1.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates) ×
    PLift ((fibres.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index)).1.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates)) ×
  OuterRadius.FibreAt.Table (fibres.get index).2
    (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
    (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) members.1.down ×
  OuterRadius.FibreAt.Table
    (fibres.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index)).2
    (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
    (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) members.2.down

namespace AtSource

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {requested : Nat} {fibres : Fibres saved requested}
  {index : Fin saved.sources.keys.length} {source : Fin saved.sources.positions.length}

/-- Membership of the source native vertex in the physical occurrence's mesh coordinates. -/
theorem firstMember (tables : AtSource fibres index source) :
    (fibres.get index).1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates :=
  tables.1.1.down

/-- Membership of the cyclic-successor native vertex in the physical occurrence's mesh coordinates. -/
theorem lastMember (tables : AtSource fibres index source) :
    (fibres.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index)).1.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates :=
  tables.1.2.down

/-- Complete physical table for the source native matching. -/
@[expose] def firstTable (tables : AtSource fibres index source) :
    OuterRadius.FibreAt.Table (fibres.get index).2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) tables.firstMember :=
  tables.2.1

/-- Complete physical table for the cyclic-successor native matching. -/
@[expose] def lastTable (tables : AtSource fibres index source) :
    OuterRadius.FibreAt.Table
      (fibres.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index)).2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) tables.lastMember :=
  tables.2.2

end AtSource

end EndpointTables

/-- Both original per-face physical tables use the same cached native source and successor matchings.

The memberships are erased scalar transports of the actual signed entry's
endpoint witnesses. Both physical frames and complete saved root-value
vectors remain the original face's values, while the target's infinity
matching is literally the next source's retained matching value.
-/
@[expose] def EndpointTables (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {requested : Nat} (fibres : Fibres saved requested) (index : Fin saved.sources.keys.length) : Type _ :=
  EndpointTables.AtSource fibres index (Fin.cast saved.sources.positions_length.symm index)

/-- The original matching bank and both full physical endpoint tables in the saved native source order. -/
@[expose] def Endpoints (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {requested : Nat} (fibres : Fibres saved requested) : Type _ :=
  {original : Fibres saved requested // original = fibres} ×
    DependentVector (fun index : Fin saved.sources.keys.length => EndpointTables saved fibres index)

/-- Prepare both complete physical-sheet tables for every same retained signed source occurrence.

Only saved matching entries are consumed. The source uses its own native
position and the target uses its actual cyclic successor. Original signed
entry memberships identify the two physical endpoints by scalar transport;
all physical selections, both image channels and both numerical inverse
maps are retained by the existing original table constructors.
-/
def prepareEndpoints (prepared : RootProducts curve)
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    (saved : BoundaryGrid retained neighborhoods higher movementStart) {requested : Nat}
    (fibres : Fibres saved requested) : Endpoints saved fibres := by
  let count := saved.sources.keys.length
  let occurrences := saved.occurrences
  let table := DependentVector.ofFn (size := count) fun index =>
    let source := Fin.cast saved.sources.positions_length.symm index
    let actual := occurrences.get source
    let mesh := saved.meshes.refined.mesh actual.face
    let values := saved.realized.vertices.2.2.get actual.face
    let next := @Fin.Cyclic.Successor.cyclicSuccessor count saved.sources.keys_positive index
    have firstMember : (fibres.get index).1.val ∈ mesh.vertices.coordinates :=
      Eq.mpr (congrArg (fun value => value ∈ mesh.vertices.coordinates) (fibres.start_point index))
        (actual.entry.1.signedFirstMember actual.entry.2)
    have lastMember : (fibres.get next).1.val ∈ mesh.vertices.coordinates :=
      Eq.mpr (congrArg (fun value => value ∈ mesh.vertices.coordinates) (fibres.finish_point index))
        (actual.entry.1.signedLastMember actual.entry.2)
    let first := OuterRadius.FibreAt.prepareTable prepared (fibres.get index).2
      mesh.vertices values firstMember
    let last := OuterRadius.FibreAt.prepareTable prepared (fibres.get next).2
      mesh.vertices values lastMember
    (⟨⟨PLift.up firstMember, PLift.up lastMember⟩, first, last⟩ : EndpointTables saved fibres index)
  exact ⟨⟨fibres, rfl⟩, table⟩

namespace Endpoints

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}
  {fibres : Fibres saved requested}

/-- Read the same actual matching bank whose entries supply both physical endpoint tables. -/
@[expose] def original (endpoints : Endpoints saved fibres) : Fibres saved requested := endpoints.1.val

/-- The retained matching bank is exactly the supplied original native-position cache. -/
theorem original_eq (endpoints : Endpoints saved fibres) : endpoints.original = fibres := endpoints.1.property

/-- Read the complete physical start and target tables of the same bounded native signed occurrence. -/
@[expose] def get (endpoints : Endpoints saved fibres) (index : Fin saved.sources.keys.length) :
    EndpointTables saved fibres index := endpoints.2.get index

end Endpoints

end BoundaryGrid

/-- Construct frame fibres and physical endpoints using a retained paid radius.

The supplied radius is used for the actual grid and all its ordinary geometry.
Each native frame vertex has one matching, and each signed source retains both
physical endpoint projections of that same bank.
-/
def prepareFrameFibresWithRadius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (movementStart requested : Nat)
    (radius : ParameterRadius retained movementStart) :
    (saved : BoundaryGrid retained neighborhoods higher movementStart) ×
      (fibres : saved.Fibres requested) × saved.Endpoints fibres := by
  let saved := prepareBoundaryGridWithRadius curve prepared charts rows start retained neighborhoods higher
    movementStart radius
  let fibres := BoundaryGrid.prepareFibres curve prepared charts rows retained saved requested
  let endpoints := BoundaryGrid.prepareEndpoints prepared saved fibres
  exact ⟨saved, fibres, endpoints⟩

/-- The constructed frame-fibre bank retains the supplied paid radius. -/
theorem prepareFrameFibresWithRadius_radius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (movementStart requested : Nat)
    (radius : ParameterRadius retained movementStart) :
    (prepareFrameFibresWithRadius curve prepared charts rows start retained neighborhoods higher
      movementStart requested radius).1.radius = radius :=
  prepareBoundaryGridWithRadius_radius curve prepared charts rows start retained neighborhoods higher
    movementStart radius

/-- Construct the compatible paid grid, infinity matching bank and physical endpoint tables.

The parameter radius is chosen internally once and passed to the same frame
and fibre construction, preserving the original ordinary geometry.
-/
def prepareFrameFibres (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (movementStart requested : Nat) :
    (saved : BoundaryGrid retained neighborhoods higher movementStart) ×
      (fibres : saved.Fibres requested) × saved.Endpoints fibres :=
  prepareFrameFibresWithRadius curve prepared charts rows start retained neighborhoods higher movementStart requested
    (prepareParameterRadius curve prepared charts rows start retained movementStart)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
