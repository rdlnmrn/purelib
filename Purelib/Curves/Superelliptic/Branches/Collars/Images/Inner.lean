module

public import Purelib.Curves.Superelliptic.Branches.Caps
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Points
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Approximation.Gaussian.Name.Coherent

/-!
# Read the retained original inner cap images

The retained family and local count identities select one original label
from the saved cap. Its point cache supplies the two stored images.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

/-- Scalar equality transports one bounded entry of an actual dependent reader.

The reader remains an opaque value during the index transport. Equal
finite values then identify the same original entry without transporting
any larger owner or reconstructing a dependent container.
-/
private theorem read_cast_index {count : Nat} {Value : Type u}
    (sizes : Fin count → Nat) (read : (index : Fin count) → Fin (sizes index) → Value)
    {first last : Fin count} (same : first = last)
    (left : Fin (sizes first)) (right : Fin (sizes last)) (values : left.val = right.val) :
    read first left = read last right := by
  cases same
  exact congrArg (read first) (Fin.ext values)

public section

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace InnerCounts

/-- A bounded stored family size reads the same original collar at its exact original hole. -/
private theorem size_at {saved : realized.Collars start requested} (counts : InnerCounts saved)
    (family : Fin counts.count) :
    counts.sizes family.val = innerCount saved (Fin.cast counts.count_eq family) := by
  let hole := Fin.cast counts.count_eq family
  have restored : Fin.cast counts.count_eq.symm hole = family := Fin.ext rfl
  exact (congrArg (fun original : Fin counts.count => counts.sizes original.val) restored).symm.trans
    (counts.size_eq hole)

end InnerCounts

namespace Caps

variable {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Read one original saved inner Cap.Point image at its original collar label. -/
private def originalInnerImage
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    (index : Fin (innerCount saved hole)) : CoherentNamed × CoherentNamed :=
  let collar := (saved.2.2.get hole).geometry.collar
  (PreparedCapAt.vertexPoints
    (path := (saved.2.2.get hole).geometry.retainedPath)
    (polygon := (saved.2.2.get hole).geometry.polygon)
    (collar := (saved.2.2.get hole).geometry.collar)
    (caps.get hole)).innerImage (Fin.cast collar.count_eq index)

/-- Read the same saved inner image after only the original family and local bound casts.

The original bounded hole selects its already stored cap. No point,
coordinate or image is prepared while reading this entry.
-/
def innerImage
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count)
    (index : Fin (caps.counts.sizes family.val)) : CoherentNamed × CoherentNamed :=
  let counts := caps.counts
  let hole := Fin.cast counts.count_eq family
  originalInnerImage fineRealized caps hole (Fin.cast (counts.size_at family) index)

/-- The family reader keeps the exact original saved inner image through inverse count casts. -/
theorem innerImage_original
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    (index : Fin (innerCount saved hole)) :
    innerImage fineRealized caps (Fin.cast caps.counts.count_eq.symm hole)
        (Fin.cast (caps.counts.size_eq hole).symm index) =
      (PreparedCapAt.vertexPoints
    (path := (saved.2.2.get hole).geometry.retainedPath)
    (polygon := (saved.2.2.get hole).geometry.polygon)
    (collar := (saved.2.2.get hole).geometry.collar)
    (caps.get hole)).innerImage
        (Fin.cast (saved.2.2.get hole).geometry.collar.count_eq index) := by
  let counts := caps.counts
  let family := Fin.cast counts.count_eq.symm hole
  let bounded := Fin.cast (counts.size_at family) (Fin.cast (counts.size_eq hole).symm index)
  have same : Fin.cast counts.count_eq family = hole := Fin.ext rfl
  exact read_cast_index (innerCount saved) (originalInnerImage fineRealized caps) same bounded index rfl

end Caps

end LiftedMeshes.VertexPreparation.Collars

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
