module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.Product
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove
public import Purelib.RootIsolation.Progressive.Power.Traversal.Move.InitialProduct
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.Name

/-! # The original reversed product in the saved fine terminal fibre -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- Read the selected terminal name of a retained row as the actual first reverse-chord product.

The cached row, its bounded label and the existing name comparison remain
the inputs. The original move/source agreement identifies the compared
name with the exact retained reverse endpoint program.
-/
public def firstChordTrace_terminalName
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests)
    (product : {value : CoherentNamed // value =
      (clocked.chordEndProduct reference coprime clocked.firstChordOrdinal clocked.firstChord_phase
        requests traversal).1})
    {floor ceiling : Rational} {degree : RootDegree} {budget : ParameterBudget floor ceiling degree}
    {depth : Nat} {parameters : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
    {first : Column budget depth (parameters Subdivision.Endpoint.first)}
    {last : Column budget depth (parameters Subdivision.Endpoint.last)}
    {grid : FibreGrid budget depth parameters first last} {moves : FibreGrid.Moves grid}
    {mix : Fin moves.original.word.val.length} {program : Rational → Canonical}
    (actual : FibreGrid.Moves.RowTrace moves mix program) (label : Fin degree.value)
    (selected : actual.TerminalName label product.val.name) :
    let carried := clocked.readFirstChordMove requests traversal
      EdgeEntries.PointTraversal.MoveReader.reversedTerminalProduct
    actual.TerminalName label carried.name :=
  let identifies := (clocked.firstChord_reversedTerminalProduct reference coprime requests traversal).trans
    product.property.symm
  NamedEquivalent.transport (congrArg CoherentNamed.name identifies).symm rfl selected

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
