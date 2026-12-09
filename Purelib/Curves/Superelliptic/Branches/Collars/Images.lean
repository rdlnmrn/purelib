module

import Purelib.Curves.Superelliptic.Branches.Collars.Images.Inner
public import Purelib.Curves.Superelliptic.Branches.Caps
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Images
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Points
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin.Family.Prefix

/-!
# Original paired images for the common cap vertex labels

The same finer ordinary vertex bank supplies every shared program. Each
inner block reads its already retained original Cap.Point image. The
global function uses the existing bounded family dispatch and constructs
no coordinates, root programs, images, label vectors or cap rows.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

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

public section

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

variable {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Extend the same finer ordinary image programs by all already saved cap inner images.

The actual fine vertex bank, retained original count lookup and total,
and exact saved inner reader are supplied to the original extension
operation once. Its shared branch reads the same coordinate and root
program; its inner branch decodes one label and reads one saved image.
-/
def images
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) :
    Fin (fineRealized.vertices.count + caps.counts.total) → CoherentNamed × CoherentNamed :=
  let ordinary := fine.2.val
  let vertices := fineRealized.vertices
  let counts := caps.counts
  let count := counts.count
  let sizes := counts.sizes
  let total := counts.total
  let readInner := fun family index => innerImage fineRealized caps family index
  VertexBank.extendImages ordinary vertices count sizes total counts.total_eq readInner

/-- A shared label returns the identical finer coordinate name and original cached root program. -/
theorem images_shared
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (index : Fin fineRealized.vertices.count) :
    images fineRealized caps (Fin.castAdd caps.counts.total index) =
      (CoherentNamed.Coherence.exact (fineRealized.vertices.coordinate index),
        fineRealized.vertices.value index) :=
  VertexBank.extendImages_shared fine.2.val fineRealized.vertices caps.counts.count caps.counts.sizes
    caps.counts.total caps.counts.total_eq (fun family index => innerImage fineRealized caps family index)
    index

/-- Each cap's exact lifted shared label retains the same fine endpoint programs. -/
theorem images_lift_shared
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    (index : Fin fineRealized.vertices.count) :
    images fineRealized caps
        (Fin.cast (congrArg (Nat.add fineRealized.vertices.count) caps.counts.total_eq.symm)
          (Fin.Family.lift fineRealized.vertices.count caps.counts.count caps.counts.sizes
            (Fin.cast caps.counts.count_eq.symm hole)
            (Fin.cast (congrArg (Nat.add fineRealized.vertices.count) (caps.counts.size_eq hole).symm)
              (Fin.castAdd (innerCount saved hole) index)))) =
      (CoherentNamed.Coherence.exact (fineRealized.vertices.coordinate index),
        fineRealized.vertices.value index) :=
  VertexBank.extendImages_lift_shared fine.2.val fineRealized.vertices caps.counts.count caps.counts.sizes
    caps.counts.total caps.counts.total_eq (fun family index => innerImage fineRealized caps family index)
    (Fin.cast caps.counts.count_eq.symm hole) (innerCount saved hole) (caps.counts.size_eq hole).symm index

/-- Each cap's exact lifted inner label retains the same original saved Cap.Point image. -/
theorem images_lift_inner
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    (index : Fin (innerCount saved hole)) :
    images fineRealized caps
        (Fin.cast (congrArg (Nat.add fineRealized.vertices.count) caps.counts.total_eq.symm)
          (Fin.Family.lift fineRealized.vertices.count caps.counts.count caps.counts.sizes
            (Fin.cast caps.counts.count_eq.symm hole)
            (Fin.cast (congrArg (Nat.add fineRealized.vertices.count) (caps.counts.size_eq hole).symm)
              (Fin.natAdd fineRealized.vertices.count index)))) =
      (PreparedCapAt.vertexPoints
    (path := (saved.2.2.get hole).geometry.retainedPath)
    (polygon := (saved.2.2.get hole).geometry.polygon)
    (collar := (saved.2.2.get hole).geometry.collar)
    (caps.get hole)).innerImage
        (Fin.cast (saved.2.2.get hole).geometry.collar.count_eq index) :=
  (VertexBank.extendImages_lift_inner fine.2.val fineRealized.vertices caps.counts.count caps.counts.sizes
    caps.counts.total caps.counts.total_eq (fun family index => innerImage fineRealized caps family index)
    (Fin.cast caps.counts.count_eq.symm hole) (innerCount saved hole) (caps.counts.size_eq hole).symm
    index).trans
      (innerImage_original fineRealized caps hole index)

end Caps

end LiftedMeshes.VertexPreparation.Collars

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
