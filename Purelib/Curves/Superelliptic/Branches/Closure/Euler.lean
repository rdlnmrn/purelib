module

public import Purelib.Curves.Superelliptic.Branches.Closure
import Purelib.Topology.Surface.Triangulation.Euler.Cells
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Surface.Boundary.BoundaryCaps
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rational.Box.Basic

/-! # Euler counts for the original infinity disk attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Equal local row lengths give equal flattened lengths in the same family order. -/
private theorem blockLength {Alpha Beta : Type} : ∀ {count : Nat}
    (first : Fin count → List Alpha) (second : Fin count → List Beta),
    (∀ index, (first index).length = (second index).length) →
      (List.ofFn first).flatten.length = (List.ofFn second).flatten.length
  | 0, _, _, _ => rfl
  | _ + 1, first, second, lengths => by
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.flatten_cons, List.flatten_cons,
        Append.length_append, Append.length_append]
      exact congrArg₂ Nat.add (lengths 0)
        (blockLength (fun index => first index.succ) (fun index => second index.succ)
          (fun index => lengths index.succ))

/-- The opposite fan retains one face for every supplied rim position. -/
private theorem disk_length {vertices count : Nat} {component : Fin count} {word : List (OrientedEdge vertices)}
    (disk : BoundaryCaps.Disk component word) : disk.1.length = word.length := by
  let inclusion := Fin.castAdd (n := vertices) count
  let edgeMap := VertexSewing.OrientedEdge.map inclusion
  let faces (edge : OrientedEdge (vertices + count)) : OrientedTriangle (vertices + count) :=
    ⟨Fin.natAdd vertices component, edge.finish, edge.start⟩
  exact (congrArg List.length disk.2.property.2).trans
    ((Map.length_map faces (word.map edgeMap)).trans (Map.length_map edgeMap word))

/-- The added faces correspond one-for-one with the original signed boundary occurrences. -/
public theorem closure_newFaces_length {perimeter : attached.Perimeter} (closed : perimeter.Closure) :
    closed.2.val.attachment.caps.length = attached.1.val.family.attachment.indexed.triangulation.boundary.length := by
  let disks := closed.1
  let family := closed.2.val
  let count := perimeter.decomposition.components.length
  have each (index : Fin count) : (disks.get index).1.length = (perimeter.componentWordAt index).length :=
    disk_length (disks.get index)
  exact (congrArg List.length family.caps_eq).trans
    ((blockLength (fun index => (disks.get index).1) perimeter.componentWordAt each).trans
      perimeter.componentWordAt_reordering.length_eq.symm)

/-- The retained Euler numerators cancel the same consumed rim and added face count. -/
private theorem closureEulerFromCounts (before after : Int) (vertices added faces rim complete residual : Nat)
    (oldRead : 2 * before = 2 * (vertices : Int) - (rim : Int) - (faces : Int))
    (newRead : 2 * after = 2 * ((vertices + added : Nat) : Int) - (residual : Int) - (complete : Int))
    (empty : residual = 0) (faceRead : complete = faces + rim) : after = before + (added : Int) := by
  omega0

/-- Closing the capped frame adds one to its index-bank Euler count for every actual infinity disk. -/
public theorem closure_eulerCharacteristic_eq {perimeter : attached.Perimeter} (closed : perimeter.Closure) :
    closed.2.val.attachment.indexed.triangulation.eulerCharacteristic =
      attached.1.val.family.attachment.indexed.triangulation.eulerCharacteristic +
        (perimeter.decomposition.components.length : Int) := by
  let old := attached.1.val.family.attachment
  let complete := closed.2.val.attachment
  let count := perimeter.decomposition.components.length
  have faces := (congrArg List.length complete.triangles_eq).trans
    ((Append.length_append _ complete.caps).trans
      (congrArg₂ Nat.add ((Map.length_map _ _).trans OfFn.Basic.length_ofFn) (closure_newFaces_length closed)))
  have empty : complete.indexed.triangulation.boundary.length = 0 :=
    congrArg List.length (closure_boundary closed)
  have oldEuler := old.indexed.triangulation.twice_eulerCharacteristic
  have newEuler := complete.indexed.triangulation.twice_eulerCharacteristic
  exact closureEulerFromCounts old.indexed.triangulation.eulerCharacteristic
    complete.indexed.triangulation.eulerCharacteristic _ count _ _ _ _ oldEuler newEuler empty faces

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
