module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.RationalFunctions.Path.Polynomial

/-!
# Regression checks for original unit-circle quarter certificates

The subject example owns the original preparations, independent scanners,
reductions and signed turn. These checks keep the same unresolved coarse
attempts and verify the original raw normalization from those retained caches.
-/

namespace TestPurelib.RationalFunctions

section CircleQuarterTurning

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Path.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Examples.RationalFunctions.CircleQuarterTurning

/-- The first original half-quarter retains its actual endpoint bounds. -/
private def lower : Interval.Bounds := ⟨0, 1 / 2, by decide⟩

/-- The second original half-quarter retains its actual endpoint bounds. -/
private def upper : Interval.Bounds := ⟨1 / 2, 1, by decide⟩

/-- Retain both actual original whole-cell scanner attempts, including their possible unresolved result. -/
private def attempts (edge : PolynomialEdge) :=
  (Prepare.cauchyEventResolution? edge.realPart edge.imagPart lower,
    Prepare.cauchyEventResolution? edge.realPart edge.imagPart upper)

/-- The original axis-quarter 0 has these actual checked polynomial coordinate tables. -/
private theorem edge0 : prepared0.edge =
    (⟨⟨[-1, 0, 0, 0, 1]⟩, ⟨[2, 0, 2, 0]⟩, 0, 1⟩ : PolynomialEdge) := by
  rw [prepared0.edge_eq]
  dsimp only [quotientEdge, quotientPathReal, quotientPathImag, Components.pathReal, Components.pathImag]
  decide

/-- Cache the two actual original axis-quarter 0 scanner outcomes. -/
private def attempts0 := attempts prepared0.edge

/-- Both coarse axis-quarter 0 attempts are inconclusive and supply no nonvanishing claim. -/
private theorem inconclusive0 : attempts0.1.isSome = false ∧ attempts0.2.isSome = false := by
  dsimp only [attempts0, attempts]
  rw [edge0]
  constructor <;> decide

/-- The original axis-quarter 1 has these actual checked polynomial coordinate tables. -/
private theorem edge1 : prepared1.edge =
    (⟨⟨[-2, 0, -2, 0]⟩, ⟨[-1, 0, 0, 0, 1]⟩, 0, 1⟩ : PolynomialEdge) := by
  rw [prepared1.edge_eq]
  dsimp only [quotientEdge, quotientPathReal, quotientPathImag, Components.pathReal, Components.pathImag]
  decide

/-- Cache the two actual original axis-quarter 1 scanner outcomes. -/
private def attempts1 := attempts prepared1.edge

/-- Both coarse axis-quarter 1 attempts are inconclusive and supply no nonvanishing claim. -/
private theorem inconclusive1 : attempts1.1.isSome = false ∧ attempts1.2.isSome = false := by
  dsimp only [attempts1, attempts]
  rw [edge1]
  constructor <;> decide

/-- The original axis-quarter 2 has these actual checked polynomial coordinate tables. -/
private theorem edge2 : prepared2.edge =
    (⟨⟨[1, 0, 0, 0, -1]⟩, ⟨[-2, 0, -2, 0]⟩, 0, 1⟩ : PolynomialEdge) := by
  rw [prepared2.edge_eq]
  dsimp only [quotientEdge, quotientPathReal, quotientPathImag, Components.pathReal, Components.pathImag]
  decide

/-- Cache the two actual original axis-quarter 2 scanner outcomes. -/
private def attempts2 := attempts prepared2.edge

/-- Both coarse axis-quarter 2 attempts are inconclusive and supply no nonvanishing claim. -/
private theorem inconclusive2 : attempts2.1.isSome = false ∧ attempts2.2.isSome = false := by
  dsimp only [attempts2, attempts]
  rw [edge2]
  constructor <;> decide

/-- The original axis-quarter 3 has these actual checked polynomial coordinate tables. -/
private theorem edge3 : prepared3.edge =
    (⟨⟨[2, 0, 2, 0]⟩, ⟨[1, 0, 0, 0, -1]⟩, 0, 1⟩ : PolynomialEdge) := by
  rw [prepared3.edge_eq]
  dsimp only [quotientEdge, quotientPathReal, quotientPathImag, Components.pathReal, Components.pathImag]
  decide

/-- Cache the two actual original axis-quarter 3 scanner outcomes. -/
private def attempts3 := attempts prepared3.edge

/-- Both coarse axis-quarter 3 attempts are inconclusive and supply no nonvanishing claim. -/
private theorem inconclusive3 : attempts3.1.isSome = false ∧ attempts3.2.isSome = false := by
  dsimp only [attempts3, attempts]
  rw [edge3]
  constructor <;> decide

/-- All eight retained coarse attempts are inconclusive, independently of the subsequent clearance-backed comparison. -/
theorem original_coarse_inconclusive :
    (attempts0.1.isSome = false ∧ attempts0.2.isSome = false) ∧
    (attempts1.1.isSome = false ∧ attempts1.2.isSome = false) ∧
    (attempts2.1.isSome = false ∧ attempts2.2.isSome = false) ∧
    (attempts3.1.isSome = false ∧ attempts3.2.isSome = false) :=
  ⟨inconclusive0, inconclusive1, inconclusive2, inconclusive3⟩

/-- The four original raw Cauchy programs have the authoritative full-circle reading four. -/
theorem original_raw : (prepared0.edge.doubledWinding + prepared1.edge.doubledWinding) +
    (prepared2.edge.doubledWinding + prepared3.edge.doubledWinding) = 4 := by
  have raw := Circle.unitTurn_raw_eq reduction0 reduction1 reduction2 reduction3
  change _ = 4 * turning.winding at raw
  rw [original_full_turn] at raw
  exact raw

/-- The original public quarter reductions retain their complete dependent return types. -/
private abbrev wholeReduction0 := @reduction0
private abbrev wholeReduction1 := @reduction1
private abbrev wholeReduction2 := @reduction2
private abbrev wholeReduction3 := @reduction3

/-- The original public turn and correction laws retain their complete proof-indexed types. -/
private abbrev wholeTurn := @turning
private abbrev wholeCorrection := @correction
private abbrev wholeFullTurn := @original_full_turn
private abbrev wholeReturn := @original_return_integer

end CircleQuarterTurning

end TestPurelib.RationalFunctions
