module

public import Purelib.Examples.Geometry.Sphere.ShellMesh
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior.Occurrences
import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.System.IO

namespace TestPurelib.Geometry.ImplicitSphereExterior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.Sphere.ShellMesh (activeRefinedInput input)
open Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh)
open Purelib.System.IO (println)

/-- Report the first exact source-side positioning, joining or coverage failure. -/
private def accept {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : SectionInput.Prepared source equation} {proposal : MeshProposal prepared.flat.source}
    {extra : Nat} {mesh : SectionMesh proposal} {leaves : List Nat}
    {entries : Fin (extra + 1) → Occurrence mesh} {anchors : Fin (extra + 2) → Fin 4}
    (checked : WordCheck mesh leaves entries anchors) : IO (PLift (Word mesh leaves entries anchors)) :=
  match checked with
  | .position edge _ => throw (IO.userError s!"Original exterior placement failed at index {edge.val}.")
  | .join gap _ => throw (IO.userError s!"The original exterior boundary word did not join at {gap.val}.")
  | .omitted index _ => throw (IO.userError s!"The displayed word omitted original paired cell {index.val}.")
  | .checked word => pure ⟨word⟩

/-- Compare the actual one-edge and three-edge exterior paths using the same ordered polynomial anchors. -/
public def check {original : SectionInput.Prepared input equation}
    {refined : SectionInput.Prepared activeRefinedInput equation}
    {coarseProposal : MeshProposal original.flat.source} {refinedProposal : MeshProposal refined.flat.source}
    (coarse : SectionMesh coarseProposal) (last : SectionMesh refinedProposal) : IO Unit := do
  if bounds : 61 < coarse.owner.internalEdges.length ∧ 122 < last.owner.internalEdges.length ∧
      120 < last.owner.internalEdges.length ∧ 117 < last.owner.internalEdges.length then
    let firstSite : Fin 1 → Occurrence coarse := fun _ => (⟨61, bounds.1⟩, true)
    let nextSites : Fin 3 → Occurrence last := Fin.cases (⟨122, bounds.2.1⟩, true)
      (Fin.cases (⟨120, bounds.2.2.1⟩, true) (fun _ => (⟨117, bounds.2.2.2⟩, true)))
    let first ← accept (checkWord coarse [7] firstSite outerAnchors)
    let refinedWord ← accept (checkWord last [14, 15] nextSites id)
    let saved : CommonWord coarse last firstSite nextSites := ⟨first.down, refinedWord.down⟩
    let leftFace := fun segment : Fin 3 => (corner coarse (saved.sources segment).1).face.val
    let rightFace := fun segment : Fin 3 => (corner last (saved.sources segment).2).face.val
    unless leftFace 0 = 41 ∧ rightFace 0 = 89 ∧ leftFace 1 = 41 ∧ rightFace 1 = 87 ∧
        leftFace 2 = 41 ∧ rightFace 2 = 81 do
      throw (IO.userError "A common sphere boundary interval lost its original incident face index.")
    let leftEnd := (corner coarse (firstSite 0)).edge.finish
    let rightEnd := (corner last (nextSites 2)).edge.finish
    let leftPosition := (coarseProposal.keys leftEnd).position original.ambient.proposal.positions
    let rightPosition := (refinedProposal.keys rightEnd).position refined.ambient.proposal.positions
    unless leftPosition.t = (-4 / 7 : Rational) ∧ rightPosition.t = (-19 / 29 : Rational) do
      throw (IO.userError "The two original interpolant endpoint positions changed.")
    let subdivision := saved.refineCoarse
    let children := fun segment : Fin 3 => (subdivision.edges segment).val
    unless children 0 = 4 ∧ children 1 = 1 ∧ children 2 = 0 ∧
        subdivision.target.eulerCharacteristic = coarse.euler do
      throw (IO.userError "The exterior subdivision lost its ordered cells or preserved Euler count.")
    println (s!"Coarse edge 61 subdivides to {children 0}, {children 1} and {children 2} " ++
      "along the same polynomial intervals as refined edges 122, 120 and 117.")
  else throw (IO.userError "An original paired exterior cell is missing.")

end TestPurelib.Geometry.ImplicitSphereExterior
