module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyBlocks
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideChartRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideConnections
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergyRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyEndReadback
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyEndReadback.ChartReplacements

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-!
# Shifted energy potentials across the actual exterior parent joins

The original join requests consume the same retained endpoint readings.
Their radial estimates and the cached chart offsets control every signed
potential jump at the common fan depth.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyBoundaryJoins

open Purelib.Data.Gaussian.Basic.Canonical

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap}
  {sourceTarget reciprocalTarget coefficientTarget totalTarget areaTarget target energyTarget joining :
    InverseRootPolynomial.Coordinate}
  {minimum index depth readingIndex energyFloor energyDepth joinFloor : Nat} {box : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box}

namespace EnergyData

/-- The actual retained potential-jump list has exactly the original parent count. -/
theorem joinErrors_length {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)}
  {covers : UniformReciprocalCover.ParentCovers parents}
    {prepared : ParentJoins.SideBank regular covers} {requests :
      SideRequests.SideBank.Requests sourceTarget reciprocalTarget
      coefficientTarget totalTarget areaTarget minimum prepared}
    (evaluated : SideRequests.SideBank.Evaluations sample depth readingIndex
      requests) (charts : SideChartRequests.ChartReplacements target evaluated)
    (energies : SideEnergyRequests.EnergyData energyTarget energyFloor energyDepth
      evaluated charts) (previous previousPotential : InverseRootPolynomial.Gaussian) :
    (EnergyData.joinErrors evaluated charts
      energies previous previousPotential).length = parents.length := by
  induction evaluated generalizing previous previousPotential with
  | nil => cases charts; rfl
  | cons first rest ih =>
      cases charts with
      | cons _ head tail => exact congrArg Nat.succ (ih tail energies.2 _ _)

/-- The sum of actual joined boundary terms is the terminal-minus-initial potential minus every retained join error. -/
theorem boundary_identity {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)}
  {covers : UniformReciprocalCover.ParentCovers parents}
    {prepared : ParentJoins.SideBank regular covers} {requests :
      SideRequests.SideBank.Requests sourceTarget reciprocalTarget
      coefficientTarget totalTarget areaTarget minimum prepared}
    (evaluated : SideRequests.SideBank.Evaluations sample depth readingIndex
      requests) (charts : SideChartRequests.ChartReplacements target evaluated)
    (energies : SideEnergyRequests.EnergyData energyTarget energyFloor energyDepth
      evaluated charts) (previous previousPotential : InverseRootPolynomial.Gaussian) :
    Gaussian.Norm.Sum.Basic.gaussianSum (SideEnergy.EnergyData.boundaryTerms
      evaluated charts energies previous) =
      EnergyData.lastPotential evaluated charts
      energies previousPotential - previousPotential -
      Gaussian.Norm.Sum.Basic.gaussianSum
        (EnergyData.joinErrors evaluated charts
        energies previous previousPotential) := open Purelib.Integration in by
  induction evaluated generalizing previous previousPotential with
  | nil =>
    cases charts; change (0 : InverseRootPolynomial.Gaussian) = previousPotential - previousPotential - 0;
      ring1
  | cons first rest ih =>
      cases charts with
      | cons _ head tail =>
          change (RestoredEnergyBlocks.RestoredEnergyBlock.terminalPotential
            energies.1.val.blocks energies.1.val.firstPotential - energies.1.val.firstPotential +
            Path.BoundaryRibbon.area previous first.cap.firstValue) +
              Gaussian.Norm.Sum.Basic.gaussianSum
                (SideEnergy.EnergyData.boundaryTerms rest tail energies.2
                first.cap.joined.lastValue) =
            EnergyData.lastPotential rest tail
              energies.2
              (RestoredEnergyBlocks.RestoredEnergyBlock.terminalPotential
              energies.1.val.blocks energies.1.val.firstPotential) - previousPotential -
              ((energies.1.val.firstPotential - previousPotential - Path.BoundaryRibbon.area previous
                first.cap.firstValue) + Gaussian.Norm.Sum.Basic.gaussianSum _)
          rw [ih tail energies.2 first.cap.joined.lastValue
            (RestoredEnergyBlocks.RestoredEnergyBlock.terminalPotential
            energies.1.val.blocks energies.1.val.firstPotential)]
          ring1

/-- Existing connected-path clients use the same retained endpoint-bank checker. -/
theorem joins_bounded (branch : HyperellipticReciprocal.originOrder curve = 1)
  (joinSmall : joining ≤ 1)
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)} {covers :
      UniformReciprocalCover.ParentCovers parents}
    {prepared : ParentJoins.SideBank regular covers} {requests :
      SideRequests.SideBank.Requests sourceTarget reciprocalTarget
      coefficientTarget totalTarget areaTarget minimum prepared}
    (evaluated : SideRequests.SideBank.Evaluations sample depth readingIndex
      requests) (charts : SideChartRequests.ChartReplacements target evaluated)
    (energies : SideEnergyRequests.EnergyData energyTarget energyFloor energyDepth
      evaluated charts) {links : ParentJoins.SideBank.Links prepared}
    (junctions : SideConnections.JunctionRequests joining joinFloor prepared links)
      (later : junctions.maximum ≤ readingIndex)
    (previous previousPotential : InverseRootPolynomial.Gaussian)
    (small : EnergyData.FirstJoinBound
      evaluated charts energies previous previousPotential (80 * target + 2 * joining)) :
    ∀ error ∈ EnergyData.joinErrors evaluated
      charts energies previous previousPotential, Gaussian.Norm.Basic.normSq error ≤ 80 * target + 2 * joining
      := by
  have first := (EnergyData.endBank_firstBound
    evaluated charts energies branch previous previousPotential _).mpr small
  have bound := (EnergyData.endBank branch
    evaluated charts energies).errors_bounded branch joinSmall junctions later previous previousPotential first
  rw [EnergyData.endBank_errors evaluated
    charts energies branch previous previousPotential] at bound
  exact bound

end EnergyData
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyBoundaryJoins
