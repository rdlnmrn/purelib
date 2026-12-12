module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.Named
public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.PaidHandles
public import Purelib.Approximation.Budget.VanishingSamples
public import Purelib.Approximation.Matrix.Operational.SampleBounds
public import Purelib.Topology.Surface.Sewing.NamedPairing
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Finite zero readings of the paired cut's original named period residual -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Approximation.Matrix.Operational

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Budget.VanishingSamples (ZeroSample)
open Purelib.Topology.Surface.Boundary.WeightedRowBudgets (CoefficientRows)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_symm normSq_sub_lt_of_quarter_bounds)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Field (lt_div_iff_pos half_lt_self)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryContactErrors (BoundaryContactRequest)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Boundary.HandleAreaBudgets (HandleAreaBudget)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyBoundary (namedMatrixComparisonScale)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing

/-- Pay a named residual from the actual cut boundary and its doubled handle reading. -/
private theorem residual_small (boundary handles residual : Canonical) {target : Rational}
    (positive : 0 < target)
    (boundarySmall : normSq boundary < target / 4)
    (wordPaid : normSq (boundary - 2 * handles) < target / 4)
    (namedPaid : normSq (handles - residual) ≤ (target / 4) / 2) :
    normSq residual < target := by
  have doubled := normSq_sub_lt_of_quarter_bounds (first := 2 * handles) (middle := boundary) (last := 0)
    ((normSq_sub_symm (2 * handles) boundary).trans_lt wordPaid)
    ((congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero boundary)).trans_lt boundarySmall)
  have doubledRead : normSq (2 * handles - 0) = 4 * normSq handles :=
    (congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero (2 * handles))).trans
      ((normSq_mul _ _).trans (congrArg (fun value => value * normSq handles) (by decide)))
  have handlesSmall : normSq handles < target / 4 :=
    (lt_div_iff_pos (by decide : (0 : Rational) < 4)).2
      ((Purelib.Data.Rat.Fraction.Field.mul_comm _ _).trans_lt (doubledRead.symm.trans_lt doubled))
  have namedSmall := namedPaid.trans_lt (half_lt_self (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive))
  have final := normSq_sub_lt_of_quarter_bounds (first := residual) (middle := handles) (last := 0)
    ((normSq_sub_symm residual handles).trans_lt namedSmall)
    ((congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero handles)).trans_lt handlesSmall)
  exact (congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero residual)).symm.trans_lt final

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- Retain one paid zero reading of the synchronized residual of the original cut periods.

The boundary, signed handle increments and both matrices use the same
sewn basis and the same original pivot order. The selected stage pays
comparison with both cached names and stays above the original floor.
-/
public def namedPairingZeroSample (surfaces : EnergySurfaces patch localValues)
    (first last : Fin dimension) (sample : Samples (surfaces.get first) (surfaces.get last))
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    {reading : prepared.2.2.PrimitiveSample sample.values} (rows : prepared.2.2.IncrementRows reading)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (names : { value : NamedMatrix dimension × NamedMatrix dimension //
      value = prepared.namedMatrices count weights models })
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (bounds : NamedMatrix.SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    {floor stage : Nat} {target : Rational} (positive : 0 < target)
    (selection : Search.Selection (namedMatrixComparisonScale prepared weights models rates) floor
      (pairingEntryTarget dimension bounds.magnitude ((target / 4) / 2)))
    (later : selection.stage ≤ stage)
    (paid : ∀ basis chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := (surfaces.get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (rates basis chord) stage)
    (boundarySmall : normSq sample.boundaryArea < target / 4)
    (wordPaid : normSq (sample.boundaryArea - 2 * rows.area prepared.2.1) < target / 4) :
    ZeroSample (NamedMatrix.synchronizedPairingResidual names.val.1 names.val.2 first last) target floor := by
  let residual := NamedMatrix.synchronizedPairingResidual names.val.1 names.val.2 first last
  let discrepancy (pair : NamedMatrix dimension × NamedMatrix dimension) :=
    normSq (rows.area prepared.2.1 -
      (NamedMatrix.synchronizedPairingResidual pair.1 pair.2 first last).sample stage)
  have quarterPositive := Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive
  have errorPositive : 0 < (target / 4) / 2 :=
    Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct quarterPositive (by decide)
  have namedPaid := namedPairing_area_accuracy surfaces first last sample prepared count rows weights models
    rates bounds errorPositive selection later paid
  exact ⟨stage, selection.lower.trans later, residual.sample stage, rfl,
    residual_small sample.boundaryArea (rows.area prepared.2.1) (residual.sample stage)
      positive boundarySmall wordPaid ((congrArg discrepancy names.property).trans_le namedPaid)⟩

/-- One set of original internal and exposed contact payments yields a zero residual reading.

The source-wedge request and the signed handle request both read the same
paired sample. The measured chord accuracy compares those same basis
samples with the original named matrices at the chosen stage.
-/
public def namedPairingZeroSample_of_contactTotals
    {forest : SewingForest faces} (polygon : SewingConnected.SewingForest.SinglePolygon forest)
    (surfaces : EnergySurfaces polygon.patch localValues)
    (first last : Fin dimension) (sample : Samples (surfaces.get first) (surfaces.get last))
    (prepared : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    (reading : prepared.2.2.PrimitiveSample sample.values) (rows : prepared.2.2.IncrementRows reading)
    (profile : CoefficientRows prepared.2.2.2.val)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (names : { value : NamedMatrix dimension × NamedMatrix dimension //
      value = prepared.namedMatrices count weights models })
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (bounds : NamedMatrix.SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    {floor stage : Nat} {magnitude target : Rational} (positive : 0 < target)
    (selection : Search.Selection (namedMatrixComparisonScale prepared weights models rates) floor
      (pairingEntryTarget dimension bounds.magnitude ((target / 4) / 2)))
    (later : selection.stage ≤ stage)
    (paid : ∀ basis chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := (surfaces.get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (rates basis chord) stage)
    (budget : HandleAreaBudget magnitude prepared.2.1.2.pivots.length (target / 4))
    (sewing : Requests.AreaRequest polygon.patch magnitude ((target / 4) / 4))
    (word : BoundaryContactRequest polygon.patch.assembly (handlePairTarget prepared profile budget))
    (bank : SewnPrimitiveContacts.ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut prepared.1.pairing)
    (leftPaid : bank.totalMismatch (localValues first) ≤ min sewing.tolerance word.tolerance)
    (rightPaid : bank.totalMismatch (localValues last) ≤ min sewing.tolerance word.tolerance)
    (leftMatched : ∀ index, (contacts.entries.get index).contact.mismatch (localValues first) ≤ word.tolerance)
    (rightMatched : ∀ index, (contacts.entries.get index).contact.mismatch (localValues last) ≤ word.tolerance)
    (sourceBounded : ∀ face (corner : Fin 3), PrimitivePoint.Bounded
      ⟨localValues first face corner - localValues first face 0,
        localValues last face corner - localValues last face 0⟩ magnitude)
    (relativeBounded : ∀ vertex, PrimitivePoint.Bounded
      ((sample.values vertex).sub (sample.values polygon.patch.cut.anchor)) magnitude)
    (handleBounded : ∀ row, PrimitivePoint.Bounded (reading.normalArea.points row) magnitude)
    (sourceSmall : normSq (sumFin (fun face => triangleWedgeArea
      ⟨localValues first face 0, localValues last face 0⟩
      ⟨localValues first face 1, localValues last face 1⟩
      ⟨localValues first face 2, localValues last face 2⟩)) < (target / 4) / 4) :
    ZeroSample (NamedMatrix.synchronizedPairingResidual names.val.1 names.val.2 first last) target floor := by
  have boundary := boundaryArea_small_of_contactTotals polygon sample bank sewing
    (leftPaid.trans (Basic.min_le_left _ _)) (rightPaid.trans (Basic.min_le_left _ _)) sourceBounded sourceSmall
  have signed := sample.boundary_signed_handles_accurate prepared reading rows profile budget contacts bank word
    (leftPaid.trans (Basic.min_le_right _ _)) (rightPaid.trans (Basic.min_le_right _ _))
    leftMatched rightMatched relativeBounded handleBounded
  exact namedPairingZeroSample surfaces first last sample prepared count rows weights models names rates bounds
    positive selection later paid boundary signed

end Purelib.Topology.Surface.Sewing.Bilinear.Samples

namespace Purelib.Approximation.Matrix.Operational.Named.NamedMatrix

open Purelib.Approximation.Budget.VanishingSamples (ZeroSample equivalentZero)
open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_of_sub_zero)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (geometricZero_equivalent_exact)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Data.Rat.Fraction (Rational)

/-- Paid finite residual readings give the first bilinear relation of the two original named matrices.

Each comparison executes a zero request for the same synchronized stream.
The existing operational comparison then transfers the zero reading to
the two signed named matrix products.
-/
public def periodRelation_of_pairingZeroSamples {size : Nat} (a b : NamedMatrix size)
    (request : ∀ row column (target : Rational), 0 < target → ∀ floor,
      ZeroSample (synchronizedPairingResidual a b row column) target floor) :
    MatrixEquivalent (matrixMul a (transpose b)) (matrixMul b (transpose a)) := by
  intro row column
  have synchronized := (approximationEquivalent_toNamed
    (equivalentZero (synchronizedPairingResidual a b row column) (request row column))).trans
      geometricZero_equivalent_exact
  exact equivalent_of_sub_zero (matrixMul a (transpose b) row column) (matrixMul b (transpose a) row column)
    ((pairingResidual_equivalent_synchronized a b row column).trans synchronized)

end Purelib.Approximation.Matrix.Operational.Named.NamedMatrix
