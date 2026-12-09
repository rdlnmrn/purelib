module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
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
import Purelib.Curves.Superelliptic.Branches.MeshBoundary
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The ordinary outer grid at the retained infinity radius

One automatic infinity payment fixes the actual grid radius before framing
and ordinary mesh assembly. The frame source word and its full array of
signed source occurrences remain stored on the same original grid.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Polynomial
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}

namespace BoundaryGrid

variable {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {movementStart : Nat}

/-- The original automatic arithmetic branch retained before the grid. -/
@[expose] def Radius (retained : ReciprocalPreparation charts rows start) (movementStart : Nat) :=
  ParameterRadius retained movementStart

/-- The original numerical payment indexed by that same saved radius branch. -/
@[expose] def Payment (radius : Radius retained movementStart) :=
  OuterRadius retained radius.extraWidths

/-- The numerical payment is exactly the one selected by the retained branch. -/
@[expose] def PaymentEq (radius : Radius retained movementStart) (payment : Payment radius) : Prop :=
  payment = radius.payment

/-- The original source grid at the supplied curve neighborhoods. -/
@[expose] def Source (neighborhoods : Branches.Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :=
  BranchGrid neighborhoods higher

/-- A framed refinement of the same retained source grid. -/
@[expose] def Framing (source : Source neighborhoods higher) := Framed source

/-- The framed grid radius is exactly the retained numerical infinity radius. -/
@[expose] def RadiusEq {radius : Radius retained movementStart} (payment : Payment radius)
    {source : Source neighborhoods higher} (framed : Framing source) : Prop :=
  framed.bank.radius = payment.radius.val

/-- The original ordinary face meshes over the same framed bank. -/
@[expose] def Meshes {source : Source neighborhoods higher} (framed : Framing source) :=
  LiftedMeshes framed.bank curve.rootDegree

/-- The original materialized vertices and mapped cells of the retained meshes. -/
@[expose] def Realized {source : Source neighborhoods higher} {framed : Framing source}
    (meshes : Meshes framed) := meshes.VertexPreparation

/-- The original neighbor and signed-side data on those same realized cells. -/
@[expose] def Sides {source : Source neighborhoods higher} {framed : Framing source}
    {meshes : Meshes framed} (realized : Realized meshes) := realized.SidePreparation

/-- The incidence assembly of the same retained mapped ordinary meshes. -/
@[expose] def Assembly {source : Source neighborhoods higher} {framed : Framing source}
    {meshes : Meshes framed} (realized : Realized meshes) := Incidence realized.meshes

/-- The original boundary preparation with its same side and origin caches. -/
@[expose] def Boundary {source : Source neighborhoods higher} {framed : Framing source}
    {meshes : Meshes framed} {realized : Realized meshes} (sides : Sides realized)
    (assembly : Assembly realized) := assembly.BoundaryPreparation sides.sides

/-- The original signed source word on the same retained framed boundary. -/
@[expose] def Sources {source : Source neighborhoods higher} (framed : Framing source)
    {meshes : Meshes framed} {realized : Realized meshes} {sides : Sides realized}
    {assembly : Assembly realized} (boundary : Boundary sides assembly) :=
  boundary.FrameSources framed.frame framed.exterior

/-- The materialized complete source occurrences of that same saved word. -/
@[expose] def Occurrences {source : Source neighborhoods higher} {framed : Framing source}
    {meshes : Meshes framed} {realized : Realized meshes} {sides : Sides realized}
    {assembly : Assembly realized} {boundary : Boundary sides assembly} (sources : Sources framed boundary) :=
  sources.SourceOccurrences

end BoundaryGrid

section BoundaryMetadata

attribute [local irreducible] BoundaryGrid.Radius BoundaryGrid.Payment BoundaryGrid.PaymentEq
  BoundaryGrid.Source BoundaryGrid.Framing BoundaryGrid.RadiusEq BoundaryGrid.Meshes BoundaryGrid.Realized
  BoundaryGrid.Sides BoundaryGrid.Assembly BoundaryGrid.Boundary BoundaryGrid.Sources BoundaryGrid.Occurrences

set_option genInjectivity false in
/-- The retained side classifications, incidence assembly, boundary preparation and signed frame sources.

All five caches share the same framed bank and materialized ordinary meshes.
Each field projection reads that identical saved value without recomputing
any boundary or occurrence bank.
-/
structure BoundaryGrid.BoundarySources
    {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {source : BoundaryGrid.Source neighborhoods higher} (framed : BoundaryGrid.Framing source)
    {meshes : BoundaryGrid.Meshes framed} (realized : BoundaryGrid.Realized meshes) : Type 2 where
  /-- The original neighbor bank and signed side classifications. -/
  sides : BoundaryGrid.Sides realized
  /-- The actual incidence assembly of those same mapped meshes. -/
  assembly : BoundaryGrid.Assembly realized
  /-- The same original boundary and origin preparation. -/
  boundary : BoundaryGrid.Boundary sides assembly
  /-- The retained signed source word and residual positions. -/
  sources : BoundaryGrid.Sources framed boundary
  /-- The actual complete source occurrences in native order. -/
  occurrences : BoundaryGrid.Occurrences sources

set_option genInjectivity false in
/-- The actual paid radius, chosen grid and all original outer-frame source caches.

One retained cache owns the original arithmetic branch, its same numerical
payment and radius equality, followed by the actual source grid, framed
refinement, ordinary meshes, vertex values, sides, boundary and ordered
source occurrences. Each field projection reads that identical saved value.
-/
structure BoundaryGrid (retained : ReciprocalPreparation charts rows start)
    (neighborhoods : Branches.Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (movementStart : Nat) : Type 2 where
  /-- The same automatic arithmetic radius branch. -/
  radius : BoundaryGrid.Radius retained movementStart
  /-- The same numerical outer-radius payment. -/
  payment : BoundaryGrid.Payment radius
  /-- The payment is the one chosen by this retained arithmetic branch. -/
  payment_eq : BoundaryGrid.PaymentEq radius payment
  /-- The original source grid chosen before framing. -/
  source : BoundaryGrid.Source neighborhoods higher
  /-- The same original framed refinement of that source grid. -/
  framed : BoundaryGrid.Framing source
  /-- The framed bank has the same paid infinity radius. -/
  radius_eq : BoundaryGrid.RadiusEq payment framed
  /-- The original ordinary face meshes and transport banks. -/
  meshes : BoundaryGrid.Meshes framed
  /-- The same materialized vertex values and mapped cell caches. -/
  realized : BoundaryGrid.Realized meshes
  /-- The retained side classifications, incidence assembly, boundary preparation and signed sources. -/
  boundarySources : BoundaryGrid.BoundarySources (neighborhoods := neighborhoods) (higher := higher)
    (source := source) framed (meshes := meshes) realized

constructive_injectivity BoundaryGrid

end BoundaryMetadata

namespace BoundaryGrid

/-- Read the original neighbor bank and signed side classifications. -/
@[expose] def sides {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    BoundaryGrid.Sides saved.realized :=
  saved.boundarySources.sides

/-- Read the actual incidence assembly of those same mapped meshes. -/
@[expose] def assembly {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    BoundaryGrid.Assembly saved.realized :=
  saved.boundarySources.assembly

/-- Read the same original boundary and origin preparation. -/
@[expose] def boundary {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    BoundaryGrid.Boundary saved.sides saved.assembly :=
  saved.boundarySources.boundary

/-- Read the retained signed source word and residual positions. -/
@[expose] def sources {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    BoundaryGrid.Sources saved.framed saved.boundary :=
  saved.boundarySources.sources

/-- Read the actual complete source occurrences in native order. -/
@[expose] def occurrences {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    BoundaryGrid.Occurrences saved.sources :=
  saved.boundarySources.occurrences

/-- Materialize the signed outer-frame sources from the supplied framed grid.

The same numerical radius payment and original source are retained with
the supplied framing. The framing's interior certificate selects the
actual residual sources of the ordinary mesh constructed from its bank.
-/
def ofFraming {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (radius : ParameterRadius retained movementStart)
    (source : Source neighborhoods higher) (framed : Framing source)
    (sameRadius : framed.bank.radius = radius.payment.radius.val) :
    BoundaryGrid retained neighborhoods higher movementStart := by
  let payment := radius.payment
  let bank := framed.bank
  let ambient := bank.ambient
  let meshes := LiftedMeshes.ofBank bank ambient rfl curve.rootDegree rfl curve.sheetsAtLeastTwo
  let realized := meshes.prepareVertices
  let sides := realized.prepareSides framed.frame
  let assembly := realized.incidence
  let boundary := assembly.prepareBoundary sides.sides
  let sources := boundary.prepareFrameSources framed.frame framed.exterior rfl framed.puncture_interior
  let occurrences := sources.prepareOccurrences
  exact
    { radius := radius
      payment := payment
      payment_eq := rfl
      source := source
      framed := framed
      radius_eq := sameRadius
      meshes := meshes
      realized := realized
      boundarySources :=
        { sides := sides
          assembly := assembly
          boundary := boundary
          sources := sources
          occurrences := occurrences } }

/-- The constructed frame retains the supplied paid radius. -/
theorem ofFraming_radius {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (radius : ParameterRadius retained movementStart)
    (source : Source neighborhoods higher) (framed : Framing source)
    (sameRadius : framed.bank.radius = radius.payment.radius.val) :
    (ofFraming radius source framed sameRadius).radius = radius := (rfl)

/-- The constructed grid retains the supplied source and its entire dependent framing. -/
theorem ofFraming_owners {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat} (radius : ParameterRadius retained movementStart)
    (source : Source neighborhoods higher) (framed : Framing source)
    (sameRadius : framed.bank.radius = radius.payment.radius.val) :
    let saved := ofFraming radius source framed sameRadius
    (⟨saved.source, saved.framed⟩ : (base : Source neighborhoods higher) × Framing base) =
      ⟨source, framed⟩ := (rfl)

end BoundaryGrid

/-- Materialize the original signed outer-frame sources at a retained paid radius.

The supplied parameter radius retains its original coefficient bound. The
radius-selected grid, framing, mesh, incidence and ordered sources all use
that same paid value and the resulting bank.
-/
def prepareBoundaryGridWithRadius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (movementStart : Nat)
    (radius : ParameterRadius retained movementStart) :
    BoundaryGrid retained neighborhoods higher movementStart := by
  let payment := radius.payment
  let source := BranchGrid.ofRadius curve neighborhoods higher payment.radius.val payment.radius.property.2.1
  let framed := Framed.ofBank source
  have sameRadius : framed.bank.radius = payment.radius.val :=
    framed.radius_eq.trans (BranchGrid.ofRadius_radius curve neighborhoods higher
      payment.radius.val payment.radius.property.2.1)
  exact BoundaryGrid.ofFraming radius source framed sameRadius

/-- The constructed frame retains the supplied paid radius. -/
theorem prepareBoundaryGridWithRadius_radius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (movementStart : Nat)
    (radius : ParameterRadius retained movementStart) :
    (prepareBoundaryGridWithRadius curve prepared charts rows start retained neighborhoods higher
      movementStart radius).radius = radius := (rfl)

/-- Choose the paid grid and materialize its original signed outer-frame sources.

The parameter radius is prepared once, then supplied to the same grid, mesh
and source construction.
-/
def prepareBoundaryGrid (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (movementStart : Nat) :
    BoundaryGrid retained neighborhoods higher movementStart :=
  prepareBoundaryGridWithRadius curve prepared charts rows start retained neighborhoods higher movementStart
    (prepareParameterRadius curve prepared charts rows start retained movementStart)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
