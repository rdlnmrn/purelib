module

import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Geometry.Surfaces.Implicit.GaussMap.SourceCell.Target

/-! # The nonlinear original sphere normal on two actual lifted source cells -/

namespace TestPurelib.Geometry.ImplicitSphereNormalCell

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry
open Purelib.Geometry.Space
open Surfaces.Implicit
open Graph (Patch)
open GaussMap

/-- The original northern sphere box covers both transverse cells and a strict height bracket. -/
private def ambient : Space.Box :=
  ⟨fun axis => if axis.val = 2 then ⟨3 / 4, 5 / 4, by decide +kernel⟩ else ⟨0, 1 / 4, by decide +kernel⟩⟩

/-- The original transverse cell whose normal image lies inside the right target atom. -/
private def interiorSource : Rational.Box :=
  ⟨3 / 16, 49 / 256, 1 / 8, 33 / 256, by decide +kernel, by decide +kernel⟩

/-- The original transverse cell whose normal enclosure straddles the shared target side. -/
private def boundarySource : Rational.Box :=
  ⟨1 / 8, 33 / 256, 1 / 8, 33 / 256, by decide +kernel, by decide +kernel⟩

/-- The two displayed target atoms retain the common side at first ratio one eighth. -/
private def targets (index : Fin 2) : Rational.Box :=
  if index.val = 0 then ⟨0, 1 / 8, 0, 1 / 2, by decide +kernel, by decide +kernel⟩
  else ⟨1 / 8, 1 / 2, 0, 1 / 2, by decide +kernel, by decide +kernel⟩

/-- The original interior source cell lies within the selected sphere graph domain. -/
private theorem interiorRefines (patch : Patch Sphere.equation ambient 2) :
    interiorSource.Refines patch.parameterBox := by
  change (0 : Rational) ≤ 3 / 16 ∧ 49 / 256 ≤ 1 / 4 ∧ 0 ≤ 1 / 8 ∧ 33 / 256 ≤ 1 / 4
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The original side-crossing source cell lies within the selected sphere graph domain. -/
private theorem boundaryRefines (patch : Patch Sphere.equation ambient 2) :
    boundarySource.Refines patch.parameterBox := by
  change (0 : Rational) ≤ 1 / 8 ∧ 33 / 256 ≤ 1 / 4 ∧ 0 ≤ 1 / 8 ∧ 33 / 256 ≤ 1 / 4
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The same fixed half-width is used at the shared target side. -/
private def stripWidth : Rational := 1 / 32

/-- The original strip half-width is nonnegative. -/
private theorem stripWidth_nonneg : 0 ≤ stripWidth := by decide +kernel

/-- Require the exact interior constructor for the original right atom. -/
private def resolvedInterior {patch : Patch Sphere.equation ambient 2}
    {first : DerivativeRanges Sphere.equation ambient} (source : SourceCell.Attempt patch first interiorSource) :
    Bool :=
  let result := source.locate 2 true targets (1 : Fin 2) stripWidth stripWidth_nonneg
  match result with
  | .interior .. => true
  | .boundary .. | .chartMismatch .. | .pivotUnresolved .. | .unresolved .. => false

/-- Require the original left side of the right atom. -/
private def resolvedBoundary {patch : Patch Sphere.equation ambient 2}
    {first : DerivativeRanges Sphere.equation ambient} (source : SourceCell.Attempt patch first boundarySource) :
    Bool :=
  let result := source.locate 2 true targets (1 : Fin 2) stripWidth stripWidth_nonneg
  match result with
  | .boundary _ _ side _ => side.val == 0
  | .interior .. | .chartMismatch .. | .pivotUnresolved .. | .unresolved .. => false

/-- Require the retained boundary source cell to stay unresolved with no side allowance. -/
private def unresolvedBoundary {patch : Patch Sphere.equation ambient 2}
    {first : DerivativeRanges Sphere.equation ambient} (source : SourceCell.Attempt patch first boundarySource) :
    Bool :=
  let result := source.locate 2 true targets (1 : Fin 2) 0 (by decide +kernel)
  match result with
  | .unresolved .. => true
  | .interior .. | .boundary .. | .chartMismatch .. | .pivotUnresolved .. => false

/-- Share one original derivative bank across both source cells and all their target tests. -/
private def checkPatch (patch : Patch Sphere.equation ambient 2) : IO Unit := do
  let first := DerivativeRanges.ofEquation Sphere.equation ambient
  let secants := NormalSecants.prepare first
  let interior := SourceCell.Attempt.measure patch secants interiorSource (interiorRefines patch) 8 0
  let boundary := SourceCell.Attempt.measure patch secants boundarySource (boundaryRefines patch) 8 0
  unless resolvedInterior interior do
    throw (IO.userError "The interior sphere cell did not fit its original target atom.")
  unless resolvedBoundary boundary do
    throw (IO.userError "The boundary sphere cell did not fit its original shared side band.")
  unless unresolvedBoundary boundary do
    throw (IO.userError "A zero band should leave the original sphere cell unresolved.")

/-- Check an interior, boundary and unresolved original sphere normal cell with the same target grid. -/
public def check : IO Unit :=
  match Patch.inspect Sphere.equation ambient 2 with
  | .certified patch _ => checkPatch patch
  | .unresolvedSecant _ => throw (IO.userError "The original sphere normal was unresolved.")
  | .unresolvedFaces _ _ _ _ => throw (IO.userError "The original sphere face signs were unresolved.")

end TestPurelib.Geometry.ImplicitSphereNormalCell
