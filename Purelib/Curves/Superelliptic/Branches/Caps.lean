module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-!
# Saved cap rows at one common ordinary refinement

The original saved collar family and its actual finer realization remain
the parents of every row. One inner-count table and one finer hole-boundary
bank precede all cap callbacks. Each callback completes the original cap
operation once, retaining its own analytic and combinatorial caches.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

/-- Store an original dependent family at an actual retained scalar dimension.

Only the complete materializer's dimension is transported. Its supplied
entries and their original bounded indices remain unchanged.
-/
private def materializeCaps {originalCount : Nat} (count : Nat) (same : count = originalCount)
    {family : Fin originalCount → Type 3} (entries : (index : Fin originalCount) → family index) :
    DependentVector family :=
  let collect : (family : Fin count → Type 3) →
      ((index : Fin count) → family index) → DependentVector family :=
    fun _ reading => DependentVector.ofFn reading
  (Eq.ndrec (motive := fun size => (family : Fin size → Type 3) →
    ((index : Fin size) → family index) → DependentVector family) collect same) family entries

public section

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}

/-- The original prepared cap at its exact saved hole and global inner block.

The saved collar determines all original analytic parents. Its actual
finer ordinary realization supplies the common vertices, while the same
retained count table determines the exact global label block.
-/
@[expose] def CapRow (saved : realized.Collars start requested squareAt) (fine : saved.Refinement)
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (counts : InnerCounts saved) (hole : Fin prepared.faces.holes.length) : Type 3 :=
  let row := saved.2.2.get hole
  Collar.SeparatedBalancedPreparation.PreparedCap row.geometry fine.1 fine.2.val
    fineRealized.sewn.1 fineRealized.vertices fineRealized.identified
    counts.count counts.sizes counts.total counts.total_eq
    (Fin.cast counts.count_eq.symm hole) (counts.size_eq hole).symm

/-- One count preparation, finer boundary bank and materialized original cap family.

Every stored cap remains indexed by the original bounded hole. Its block
uses the same retained count table and total, and all rows share the exact
supplied ordinary refinement, vertex bank and identified mesh owners.
-/
@[expose] def Caps (saved : realized.Collars start requested squareAt) (fine : saved.Refinement)
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩) : Type 4 :=
  (counts : InnerCounts saved) ×
  (_boundaries : fineRealized.sewn.1.HoleBoundaries saved.1) ×
    DependentVector (CapRow saved fine fineRealized counts)

namespace Caps

variable {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- Read the same saved inner-count table and its one family total. -/
@[expose] def counts (caps : Caps saved fine fineRealized) : InnerCounts saved := caps.1

/-- Read the actual finer hole words retained on the original saved neighbor bank. -/
@[expose] def boundaries (caps : Caps saved fine fineRealized) :
    fineRealized.sewn.1.HoleBoundaries saved.1 := caps.2.1

/-- Read the same fully prepared cap row without rebuilding a row or its labels. -/
@[expose] def get (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length) :
    CapRow saved fine fineRealized caps.counts hole := caps.2.2.get hole

end Caps

/-- Prepare every saved original collar cap on the same actual finer ordinary realization.

The count table and total, finer hole-boundary bank, and original common
mesh values are retained before the dependent callback. Each callback
calls the original cap constructor once at its own stored depth bound,
without rebuilding a collar, path, ordinary mesh or alternate label bank.
-/
def prepareCaps (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (fine : saved.Refinement)
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (atLeastTwo : 2 ≤ sheets) : Caps saved fine fineRealized :=
  let counts := prepareInnerCounts prepared saved
  let common := fine.1
  let ordinary := fine.2.val
  let exteriors := fineRealized.sewn.1
  let vertices := fineRealized.vertices
  let identified := fineRealized.identified
  let boundaries := Exteriors.HoleBoundaries.ofNeighbors exteriors saved.1
  let count := counts.count
  let sizes := counts.sizes
  let total := counts.total
  let entries := fun hole : Fin prepared.faces.holes.length =>
    let row := saved.2.2.get hole
    row.geometry.prepareCap atLeastTwo common (fine.2.property.2.2 hole)
      ordinary exteriors vertices identified fine.2.property.1 fine.2.property.2.1
      count sizes total counts.total_eq (Fin.cast counts.count_eq.symm hole)
      (counts.size_eq hole).symm
  let rows := materializeCaps count counts.count_eq entries
  ⟨counts, boundaries, rows⟩

end LiftedMeshes.VertexPreparation.Collars

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
