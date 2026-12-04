module

import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Examples.Geometry.Torus.Cartesian
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
import Purelib.Geometry.Space.Torus.Implicit
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Request
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.System.IO
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Surface.Triangulation.DualConnection
import TestPurelib.Geometry.ImplicitGaussPreimages

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.Torus.Cartesian (domain radii partition boundary)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Torus (equation)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.System.IO (println)
open TetrahedronInspection (Inspection)

/-- The original finite Cartesian proposal with the checked exterior face depth. -/
private def input : SectionInput domain := SectionInput.ofPartition partition (boundary 6)

/-- The original torus section check uses a finite allowance for the exact quartic contribution table. -/
private def simplexBudget : Nat := 4096

/-- Describe the exact stopped sign or regularity condition at an original tetrahedron. -/
private def tetrahedronFailure {box : Box} {index : Fin 6}
    (original : Inspection (equation radii) box index) : String :=
  match original with
  | .gridZero _ vertex _ => s!"zero at its original vertex {vertex.val}"
  | .oneSide _ side _ _ range =>
    s!"the {side} face did not exclude zero in [{range.range.lower.num}/{range.range.lower.den}, " ++
      s!"{range.range.upper.num}/{range.range.upper.den}]"
  | .mixed _ attempt =>
    if 0 ≤ attempt.firstRange.range.upper then "the negative face did not exclude zero"
    else if attempt.lastRange.range.lower ≤ 0 then "the positive face did not exclude zero"
    else "the original fiber clock bound was not established"

/-- Report the exact original leaf and bounded local tetrahedron of the failed section check. -/
private def sectionFailure (sections : SectionVolume (equation radii) input.partition)
    (leaf : Fin input.partition.leaves.length) (unresolved : ¬ sections.LeafResolved leaf) : String :=
  match sections.verifyLeaf leaf with
  | .valid ready => False.elim (unresolved ready)
  | .invalid index _ =>
    let reason := tetrahedronFailure ((sections.get leaf).get index)
    s!"Leaf {leaf.val}, tetrahedron {index.val}: {reason}."

/-- Accept the actual automatically checked section and preserve every stopped preparation's indices. -/
private def withPrepared (run : SectionInput.Prepared input (equation radii) → IO Unit) : IO Unit :=
  match input.prepareWithSimplex (equation radii) simplexBudget with
  | .degenerate axis _ => throw (IO.userError s!"Ambient axis {axis.val} has zero width.")
  | .duplicate first last _ => throw (IO.userError s!"Ambient indices {first.val} and {last.val} coincide.")
  | .unmatched cell vertex _ =>
    throw (IO.userError s!"Ambient corner {vertex.val} does not match tetrahedron {cell.val}.")
  | .boundary _ axis upper leaf _ =>
    throw (IO.userError s!"Boundary axis {axis.val}, upper={upper}, leaf {leaf.val} did not exclude zero.")
  | .unresolvedSection sections leaf unresolved =>
    throw (IO.userError (sectionFailure sections leaf unresolved))
  | .unresolvedSimplex inspection _ leaf unresolved =>
    throw (IO.userError s!"Simplex budget {simplexBudget}. {sectionFailure inspection.sections leaf unresolved}")
  | .pair _ pair _ | .pairWithSimplex _ _ _ _ pair _ =>
    throw (IO.userError s!"Submitted tetrahedron pair {pair.val} failed its intersection check.")
  | .automaticPair _ first last pair _ | .automaticPairWithSimplex _ _ _ _ first last pair _ =>
    let left := divNat (leftSize := 6) (rightSize := 6) pair
    let right := modNat (leftSize := 6) (rightSize := 6) pair
    throw (IO.userError (s!"Intersection failed at original tetrahedra ({first.val},{left.val}) " ++
      s!"and ({last.val},{right.val})."))
  | .prepared saved => run saved

/-- Check the original generated face owner, including directed incidences and each vertex link. -/
private def withMesh (saved : SectionInput.Prepared input (equation radii))
    (run : SectionMesh (MeshProposal.ofSource saved.flat.source) → IO Unit) : IO Unit :=
  match saved.triangulate with
  | .duplicate first last _ =>
    throw (IO.userError s!"Mesh vertices {first.val} and {last.val} share one original edge key.")
  | .corner face position _ =>
    throw (IO.userError s!"Mesh face {face.val}, corner {position.val} does not read its original edge key.")
  | .boundary owner _ _ => throw (IO.userError s!"The mesh has {owner.boundary.length} unpaired edges.")
  | .repeatedFace _ _ face _ => throw (IO.userError s!"Mesh face {face.val} repeats a vertex.")
  | .topology _ _ _ _ (.incidence (.repeatedFace face _) _) _ =>
    throw (IO.userError s!"The incidence certificate repeats a vertex at face {face.val}.")
  | .topology _ _ _ _ (.incidence (.cornerInverse index _) _) _ =>
    throw (IO.userError s!"The mesh gluing fails inversion at corner occurrence {index.val}.")
  | .topology _ _ _ _ (.incidence (.slotInverse index _) _) _ =>
    throw (IO.userError s!"The mesh gluing fails inversion at edge slot {index.val}.")
  | .topology _ _ _ _ (.incidence (.endpoints index _) _) _ =>
    throw (IO.userError s!"The mesh gluing has wrong directed endpoints at corner {index.val}.")
  | .topology _ _ _ _ (.incidence (.incidence _) rejected) _ => False.elim rejected
  | .topology _ _ _ _ (.link _ vertex _ _) _ =>
    throw (IO.userError s!"The mesh checker rejected the link of original vertex {vertex.val}.")
  | .topology _ _ _ _ (.surface _) rejected => False.elim (rejected True.intro)
  | .ready mesh => run mesh

/-- An exact torus seed at the selected horizontal coordinate on the first spatial axis. -/
private def axialPoint (radial : Rational) (axis : Fin 3) : Rational := if axis = 0 then radial else 0

/-- Read the signed rational period density of the same original face lift as the exact seed. -/
private def checkDensity (saved : SectionInput.Prepared input (equation radii))
    (name : String) (radial : Rational) (positive : Bool) : IO Unit := do
  let point := axialPoint radial
  match saved.observeFace point with
  | .outside axis _ => throw (IO.userError s!"The {name} seed fell outside original axis {axis.val}.")
  | .unresolved value _ _ =>
    throw (IO.userError s!"The {name} seed residual {value.num}/{value.den} missed the clearance.")
  | .located value _ _ _ original _ =>
    unless value = 0 do
      throw (IO.userError s!"The {name} seed was observed with residual {value.num}/{value.den}.")
    let lifted := original.lift
    let first := DerivativeRanges.ofEquation (equation radii) (input.partition.leaves.get (divNat lifted.cell))
    let depth := lifted.interiorDepth
    let sample := lifted.crossingSample depth
    let density := sample.preparePeriodDensity (PolynomialJet.ofRanges first) (Nat.le_refl depth)
    let reading := density.val (1 / 2)
    unless (if positive then 0 < reading else reading < 0) do
      let direction := if positive then "positive" else "negative"
      throw (IO.userError s!"The {name} curvature density at face {original.index.val} was not {direction}.")

/-- Compare a whole signed curvature observation against the same mesh's checked Euler count.

The coarsest spatial and quarter-period grids retain every original face
and share the request's positive unit squared-error allowance.
-/
private def checkWhole (saved : SectionInput.Prepared input (equation radii))
    (mesh : SectionMesh (MeshProposal.ofSource saved.flat.source)) : IO Unit :=
  let reading := saved.readCurvatureParallelWith mesh 0 0 (QuarterPeriod.Quadrature.build 0) 60
  let request := Request.ofPositive 1 (by decide +kernel)
  match reading.checkEuler request with
  | .paid _ _ =>
    println "The original whole signed torus reading paid the unit squared-error Euler request."
  | .inconclusive _ _ =>
    throw (IO.userError "The whole signed torus reading left the unit squared-error Euler request unpaid.")

/-- Certify the original torus mesh and curvature, with an optional whole signed request. -/
public def main (args : List String) : IO Unit := do
  let whole ← match args with
    | [] => pure false
    | ["--whole-curvature"] => pure true
    | _ => throw (IO.userError "Expected no arguments or --whole-curvature.")
  TestPurelib.Geometry.ImplicitGaussPreimages.check
  unless input.partition.leaves.length = 800 do
    throw (IO.userError "The original Cartesian torus subdivision changed.")
  withPrepared fun saved => do
    println s!"Prepared the original torus sections in {input.partition.leaves.length} leaves."
    withMesh saved fun mesh => do
      let count := mesh.euler
      let faces := saved.flat.faceCount
      unless count = 0 ∧ faces = 2848 do
        throw (IO.userError s!"The closed torus mesh has Euler characteristic {count} and {faces} faces.")
      println s!"Certified {faces} closed torus faces with Euler characteristic {count}."
      if positive : 0 < saved.flat.faceCount then
        let root : Fin saved.flat.faceCount := ⟨0, positive⟩
        match mesh.manifold.incidence.prepareConnection root with
        | .connected connection _ =>
          let all := List.ofFn (fun face : Fin saved.flat.faceCount => face)
          unless all.all (fun face =>
            match (connection.paths face).faceIndices.getLast? with
            | some last => Nat.beq last.val face.val
            | none => false) do
            throw (IO.userError "A retained torus dual walk read back the wrong original endpoint.")
          println s!"Certified root-to-face walks for all {faces} original torus faces."
        | .unresolved attempt first _ =>
          throw (IO.userError (s!"Torus face {first.val} was unreached, with {attempt.unreached.length} " ++
            s!"remaining original targets and {attempt.remaining} remaining search steps."))
      else
        throw (IO.userError "The certified torus mesh was empty.")
      checkDensity saved "outer" (21 / 8) true
      checkDensity saved "inner" (5 / 8) false
      println "The original torus lifts certified positive outer and negative inner period densities."
      if whole then checkWhole saved mesh
