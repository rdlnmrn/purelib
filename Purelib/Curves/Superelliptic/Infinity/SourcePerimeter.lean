module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Data.Vector.Dependent
public import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.Boundary

/-!
# Retained payments and walk caches of the original signed perimeter

The two global payments precede the original ordered source and sheet
rows. Endpoint tables, physical words and incoming actions retain their
original positions and numerical owners.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

set_option genInjectivity false in
/-- Retained regular-face selections, native and coarse word prefixes, incoming actions and sheet words. -/
public structure PerimeterWords
    (saved : BoundaryGrid retained neighborhoods higher movementStart) where
  /-- The same original regular-face selection shared by words and coarse actions. -/
  regulars : DependentVector (fun row : Fin saved.sources.entries.length =>
    {face : Fin saved.meshes.faces.regulars.length //
      (saved.meshes.faces.regularAt face).cell = (saved.sources.entries[row.val]'row.isLt).1})
  /-- Every retained native word on that same regular-face table. -/
  words : DependentVector (fun row : Fin saved.sources.entries.length =>
    saved.sources.Word (2 ^ saved.meshes.refined.depth) rfl row (regulars.get row))
  /-- The retained original coarse side action list. -/
  actions : saved.sources.Actions regulars
  /-- The original coarse prefixes, return and decomposition prepared from those same actions. -/
  coarse : FrameSources.Prefixes actions
  /-- The original corner and native-entry prefixes of the same stored words. -/
  native : DependentVector (fun row => (words.get row).Prefixes)
  /-- The retained actual incoming action at every original signed source position. -/
  incoming : FrameSources.Incoming words coarse native
  /-- The materialized original physical word of every initial sheet at those same incoming actions. -/
  sheetWords : FrameSources.SheetWords saved.occurrences incoming.values

set_option genInjectivity false in
/-- All original source payments and their same retained physical perimeter caches.

The common branch and infinity bank precede every signed callback. The
original endpoint tables, selected ordinary faces, native words, coarse
and native prefixes, incoming actions and all-sheet words are retained
for endpoint sewing, the actual perimeter return and its orbit consumer.
Each remains indexed by its same preceding numerical owner.
-/
public structure SourcePayments.{u}
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat) where
  /-- The identical source-independent component payments retained before every signed callback. -/
  branch : BranchPayments retained saved.radius
  /-- The same original native-position matching vector, common degree and q budget. -/
  bank : Fibres.ParameterBank saved requested
  /-- The per-source retained coordinate banks and local-sheet vertex payments. -/
  sources : DependentVector (fun source : Fin saved.sources.positions.length =>
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) ×
      DependentVector (fun sheet : Fin sheets =>
        SourceVertexPayments.{u} saved branch source coordinates sheet initial requested bank))
  /-- Both retained physical endpoint tables on the same global native-position bank. -/
  endpoints : BoundaryGrid.Endpoints saved bank.original
  /-- The retained regular-face selections, words, prefixes, incoming actions and sheet words. -/
  perimeterWords : PerimeterWords saved

namespace SourcePayments

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- The same original regular-face selection shared by words and coarse actions. -/
public abbrev regulars (payments : SourcePayments saved initial requested) :
    DependentVector (fun row : Fin saved.sources.entries.length =>
      {face : Fin saved.meshes.faces.regulars.length //
        (saved.meshes.faces.regularAt face).cell = (saved.sources.entries[row.val]'row.isLt).1}) :=
  payments.perimeterWords.regulars

/-- Every retained native word on that same regular-face table. -/
public abbrev words (payments : SourcePayments saved initial requested) :
    DependentVector (fun row : Fin saved.sources.entries.length =>
      saved.sources.Word (2 ^ saved.meshes.refined.depth) rfl row (payments.regulars.get row)) :=
  payments.perimeterWords.words

/-- The retained original coarse side action list. -/
public abbrev actions (payments : SourcePayments saved initial requested) :
    saved.sources.Actions payments.regulars :=
  payments.perimeterWords.actions

/-- The original coarse prefixes, return and decomposition prepared from those same actions. -/
public abbrev coarse (payments : SourcePayments saved initial requested) :
    FrameSources.Prefixes payments.actions :=
  payments.perimeterWords.coarse

/-- The original corner and native-entry prefixes of the same stored words. -/
public abbrev native (payments : SourcePayments saved initial requested) :
    DependentVector (fun row => (payments.words.get row).Prefixes) :=
  payments.perimeterWords.native

/-- The retained actual incoming action at every original signed source position. -/
public abbrev incoming (payments : SourcePayments saved initial requested) :
    FrameSources.Incoming payments.words payments.coarse payments.native :=
  payments.perimeterWords.incoming

/-- The materialized original physical word of every initial sheet at those same incoming actions. -/
public abbrev sheetWords (payments : SourcePayments saved initial requested) :
    FrameSources.SheetWords saved.occurrences payments.incoming.values :=
  payments.perimeterWords.sheetWords

/-- Read one original source's retained coordinate bank and every original local-sheet payment.

The bounded source position is not recovered by coordinate equality.
The returned dependent vector remains indexed by the original sheet labels;
lookup does not rerun a point, coordinate or transport producer.
-/
@[expose] public def get (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) :
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) ×
      DependentVector (fun sheet : Fin sheets =>
        SourceVertexPayments saved payments.branch source coordinates sheet initial requested payments.bank) :=
  payments.sources.get source

end SourcePayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
