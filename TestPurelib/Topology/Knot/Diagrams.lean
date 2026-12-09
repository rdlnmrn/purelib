module

import Purelib.Topology.Knot.Braid.Artin
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Topology.Knot.Diagram.Reidemeister
import Purelib.Topology.Knot.Torus.Basic

/-!
# Regression checks for planar link diagrams and Reidemeister moves

Exercises braid-to-diagram conversion (`ofBraidClosure`), diagram writhe,
component counts, mirroring, disjoint union, and Reidemeister moves I, II, III.
-/

namespace TestPurelib.Topology.Knot.Diagrams

open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Torus.Basic

private def trefoilBraid : Closure :=
  (⟨2, 3, by decide, by decide⟩ : PowerSingularity).closure

private def hopfBraid : Closure :=
  (⟨2, 2, by decide, by decide⟩ : PowerSingularity).closure

private def figureEightBraid : Closure :=
  ⟨3, [Generator.lower 0 .positive, Generator.upper 0 .negative,
       Generator.lower 0 .positive, Generator.upper 0 .negative]⟩

private def braid3R3Left : Closure :=
  ⟨3, [Generator.lower 0 .positive, Generator.upper 0 .positive, Generator.lower 0 .positive]⟩

private def trefoilDiagram : LinkDiagram := ofBraidClosure trefoilBraid
private def hopfDiagram : LinkDiagram := ofBraidClosure hopfBraid
private def figureEightDiagram : LinkDiagram := ofBraidClosure figureEightBraid
private def r3LeftDiagram : LinkDiagram := ofBraidClosure braid3R3Left

/-- The trefoil braid converts to a 3-crossing diagram of writhe `+3` and 1 component. -/
private theorem trefoil_diagram_invariants :
    trefoilDiagram.crossings = 3 ∧ trefoilDiagram.writhe = 3 ∧ trefoilDiagram.componentCount = 1 :=
  ⟨rfl, by decide, by decide⟩

/-- Mirroring the trefoil diagram negates writhe to `-3` and preserves `componentCount = 1`. -/
private theorem trefoil_mirror_invariants :
    trefoilDiagram.mirror.writhe = -3 ∧ trefoilDiagram.mirror.componentCount = 1 := by
  refine ⟨?_, ?_⟩
  · rw [LinkDiagram.mirror_writhe]; decide
  · rw [LinkDiagram.mirror_componentCount]; decide

/-- The Hopf link braid converts to a 2-crossing diagram of writhe `+2` and 2 components. -/
private theorem hopf_diagram_invariants :
    hopfDiagram.crossings = 2 ∧ hopfDiagram.writhe = 2 ∧ hopfDiagram.componentCount = 2 :=
  ⟨rfl, by decide, by decide⟩

/-- The figure-eight braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` converts to a 4-crossing knot diagram of writhe `0`. -/
private theorem figureEight_diagram_invariants :
    figureEightDiagram.crossings = 4 ∧
      figureEightDiagram.writhe = 0 ∧ figureEightDiagram.componentCount = 1 :=
  ⟨rfl, by decide, by decide⟩

/-- Reidemeister I on the unknot yields a 1-crossing positive curl Reidemeister-equivalent to the unknot. -/
private theorem r1_unknot_equiv :
    let curl := addCurlOnCircle LinkDiagram.unknot (by decide) .positive
    Equivalent LinkDiagram.unknot curl ∧ curl.writhe = 1 ∧ curl.componentCount = 1 := by
  let curl := addCurlOnCircle LinkDiagram.unknot (by decide) .positive
  have hEq : Equivalent LinkDiagram.unknot curl :=
    Equivalent.step (Move.r1Circle LinkDiagram.unknot (by decide) .positive)
  exact ⟨hEq, addCurlOnCircle_writhe LinkDiagram.unknot (by decide) .positive,
    hEq.componentCount_eq.symm.trans LinkDiagram.unknot_componentCount⟩

/-- Reidemeister II on the 2-component unlink yields a 2-crossing bigon preserving writhe `0` and 2 components. -/
private theorem r2_unlink_equiv :
    let bigon := addBigonTwoCircles (LinkDiagram.unlink 2) (by decide) .positive
    Equivalent (LinkDiagram.unlink 2) bigon ∧ bigon.writhe = 0 ∧ bigon.componentCount = 2 := by
  let bigon := addBigonTwoCircles (LinkDiagram.unlink 2) (by decide) .positive
  have hEq : Equivalent (LinkDiagram.unlink 2) bigon :=
    Equivalent.step (Move.r2Circles (LinkDiagram.unlink 2) (by decide) .positive)
  exact ⟨hEq, addBigonTwoCircles_writhe (LinkDiagram.unlink 2) (by decide) .positive,
    hEq.componentCount_eq.symm.trans (LinkDiagram.unlink_componentCount 2)⟩

/-- Reidemeister II on two edges of the trefoil preserves writhe `3` and single-component knothood. -/
private theorem r2_trefoil_equiv :
    let e0 : Fin (2 * trefoilDiagram.crossings) := ⟨0, by decide⟩
    let e1 : Fin (2 * trefoilDiagram.crossings) := ⟨1, by decide⟩
    let shifted := addBigon trefoilDiagram e0 e1 (by decide) .positive true
    Equivalent trefoilDiagram shifted ∧ shifted.writhe = 3 ∧ shifted.IsKnot := by
  let e0 : Fin (2 * trefoilDiagram.crossings) := ⟨0, by decide⟩
  let e1 : Fin (2 * trefoilDiagram.crossings) := ⟨1, by decide⟩
  let shifted := addBigon trefoilDiagram e0 e1 (by decide) .positive true
  have hEq : Equivalent trefoilDiagram shifted :=
    Equivalent.step (Move.r2Edges trefoilDiagram e0 e1 (by decide) .positive true)
  exact ⟨hEq, (addBigon_writhe trefoilDiagram e0 e1 (by decide) .positive true).trans (by decide),
    hEq.isKnot_iff.mp (show trefoilDiagram.componentCount = 1 by decide)⟩

/-- Certified Reidemeister III triangle configuration on the 3-strand braid `σ₀ σ₁ σ₀`. -/
private def r3LeftConfig : R3Config r3LeftDiagram where
  a := ⟨0, by decide⟩
  b := ⟨1, by decide⟩
  c := ⟨2, by decide⟩
  sign := .positive
  laws :=
    { hab := by decide
      hac := by decide
      hbc := by decide
      signA := by decide
      signB := by decide
      signC := by decide
      edgeAB := by decide
      edgeAC := by decide
      edgeBC := by decide }

/-- Reidemeister III slides the 3-strand half-twist `σ₀ σ₁ σ₀` preserving writhe `3` and component count `2`. -/
private theorem r3_slide_equiv :
    let slid := slideR3 r3LeftDiagram r3LeftConfig
    Equivalent r3LeftDiagram slid ∧ slid.writhe = 3 ∧ slid.componentCount = 2 := by
  let slid := slideR3 r3LeftDiagram r3LeftConfig
  have hEq : Equivalent r3LeftDiagram slid :=
    Equivalent.step (Move.r3 r3LeftDiagram r3LeftConfig)
  exact ⟨hEq, (slideR3_writhe r3LeftDiagram r3LeftConfig).trans (by decide),
    hEq.componentCount_eq.symm.trans (by decide)⟩

end TestPurelib.Topology.Knot.Diagrams
