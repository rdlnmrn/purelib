module

import Purelib.RootIsolation.Progressive.Power.LoopTraversal.TerminalProduct

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.ChordSource
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.Localized

/-! # The carried root and its original first reversed chord terminal column -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment
open BoundaryGrid.SourcePayments.Radial (bottomRightIndex lowerSuffixEdges)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- The original first reversed chord follows the two original stationary connectors. -/
public def firstChordOrdinal
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart) :
    Fin (lowerSuffixEdges clocked.lower clocked.cache).length := by
  let lower := clocked.lower
  let suffix := clocked.cache
  have lengths : (lowerSuffixEdges lower suffix).length = 3 * suffix.chain.sourceVertices.length :=
    suffix.chain.liftParameterEdges_length.trans (congrArg (3 * ·) suffix.chain.originalParameterEdges_length)
  have nonempty : 3 ≤ 3 * suffix.chain.sourceVertices.length :=
    Nat.mul_le_mul_left 3 (lower.toEnd_lower_moves_positive suffix)
  exact ⟨2, (show 2 < 3 by decide).trans_le (nonempty.trans_eq lengths.symm)⟩

/-- The first reverse chord's bounded ordinal is exactly two. -/
public theorem firstChordOrdinal_val
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart) :
    clocked.firstChordOrdinal.val = 2 := (rfl)

/-- The retained reverse ordinal two decodes to the original moving phase of the final forward move. -/
public theorem firstChord_phase
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart) :
    (clocked.cache.chain.liftParameterEdgePhase clocked.firstChordOrdinal.rev).2 = (0 : Fin 3) := by
  let count := (lowerSuffixEdges clocked.lower clocked.cache).length
  let ordinal := clocked.firstChordOrdinal
  have within : 3 ≤ count := Eq.mp
    (congrArg (fun value => value + 1 ≤ count) clocked.firstChordOrdinal_val) (Nat.succ_le_of_lt ordinal.isLt)
  have last : ordinal.rev.val + 3 = count :=
    (congrArg (fun value => count - (value + 1) + 3) clocked.firstChordOrdinal_val).trans (Nat.sub_add_cancel within)
  exact clocked.cache.chain.liftParameterEdgePhase_final_chord ordinal.rev last

/-- Prepare and localize the actual carried reference product on the first reverse chord's terminal column.

The existing normalized traversal and signed selected row supply the
original source-program power equation. The prepared name selection and
the returned complete column share the same retained canonical fibre.
-/
public def prepareFirstChordTerminal
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree)
    {depth : Nat} (word : ClockWord depth)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    let row := clocked.selection.row.val
    let ordinal := clocked.firstChordOrdinal
    (product : {value : CoherentNamed // value =
      (clocked.chordEndProduct reference coprime ordinal clocked.firstChord_phase requests traversal).1}) ×
      reference.LocalizedSuffixColumn row ordinal word product.val := by
  let row := clocked.selection.row.val
  let ordinal := clocked.firstChordOrdinal
  let selected := clocked.chordEndProduct reference coprime ordinal clocked.firstChord_phase requests traversal
  have degreeRead : payments.bank.degree.val.value = curve.rootDegree.value :=
    payments.bank.degree.property.trans (CoprimeCurve.infinityBasePower_eq ⟨curve, coprime⟩)
  have two : 2 ≤ payments.bank.degree.val.value :=
    Eq.mpr (congrArg (fun amount : Nat => 2 ≤ amount) degreeRead) curve.sheetsAtLeastTwo
  let terminal := reference.prepareSuffixLocalizedColumn row ordinal word two selected.1 selected.2
  exact ⟨⟨selected.1, rfl⟩, terminal⟩

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
