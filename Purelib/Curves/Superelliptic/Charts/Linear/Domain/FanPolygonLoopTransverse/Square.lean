module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanPolygonLoop.Transverse
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Tactic.Ring

/-!
# The four directed sides of the admitted reciprocal square

Conjugating the original square corners gives an actual nonzero
reciprocal circuit through all four original fan sectors. Each vertex
lies on the two incident radial contacts. The native construction uses
those whole affine edges and their original clockwise order.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The actual admitted reciprocal square traverses its conjugated original corners in order. -/
def reciprocalSquare (saved : LinearCharts curve degree) : Polygon 3 :=
  let radius := reciprocalDomainRadius saved.radius
  ⟨fun index => (corner radius index).conj, id⟩

/-- Every original square-side occurrence starts at its original indexed corner. -/
private theorem edge_starts : ∀ side : Fin 4, (Box.Square.edge side).start = side := by decide

/-- Every original square-side occurrence finishes at the actual next indexed corner. -/
private theorem edge_finishes : ∀ side : Fin 4, (Box.Square.edge side).finish = Polygon.next side := by decide

/-- The path keeps every original affine square side at the unchanged unit time, reflected to the reciprocal domain. -/
theorem reciprocalSquare_source (saved : LinearCharts curve degree) (index : Fin 4) (time : UnitParameter) :
    (reciprocalSquare saved).source index time =
      (edgePoint (reciprocalDomainRadius saved.radius) index time.val).conj := by
  unfold reciprocalSquare Polygon.source edgePoint
  rw [edge_starts, edge_finishes]
  unfold Affine.line
  rw [Canonical.conj_add, Canonical.conj_mul, Canonical.conj_sub]
  rfl

/-- The four corners pay the exact prescribed original sectors and native nonzero junction checks. -/
theorem reciprocalSquare_admitted (saved : LinearCharts curve degree) (index : Fin 4) :
    (reciprocalSquare saved).Admitted saved index := by
  let radius := reciprocalDomainRadius saved.radius
  let original := corner radius index
  let reflected := original.conj
  have radiusPositive := reciprocalDomainRadius_positive saved.radius_positive
  have start : edgePoint radius index 0 = original :=
    (edgePoint_zero radius index).trans (congrArg (corner radius) (edge_starts index))
  have finish : edgePoint radius (Polygon.previous index) 1 = original :=
    (edgePoint_one radius (Polygon.previous index)).trans
      (congrArg (corner radius) ((edge_finishes _).trans (Polygon.next_previous index)))
  have inside : (domain saved).Contains original :=
    corner_inside radius radiusPositive.le index
  have upperImag : original.im ≤ radius := inside.2.2.2
  have lowerImag : -radius ≤ original.im := inside.2.2.1
  have upperReal : original.re ≤ radius := inside.2.1
  have lowerReal : -radius ≤ original.re := inside.1
  have reflectedInside : (domain saved).Contains reflected := by
    change -radius ≤ original.re ∧ original.re ≤ radius ∧ -radius ≤ -original.im ∧ -original.im ≤ radius
    exact ⟨lowerReal, upperReal, neg_le_neg_direct upperImag, (neg_le_neg_direct lowerImag).trans_eq (by ring1)⟩
  have bounds : Bounds original radius :=
    ⟨(neg_le_neg_direct lowerImag).trans_eq (by ring1), upperReal, upperImag,
      (neg_le_neg_direct lowerReal).trans_eq (by ring1)⟩
  have originalRead : reflected.conj = original := Canonical.conj_conj original
  have outgoingWeight : sideWeight reflected.conj index = radius :=
    (congrArg (fun point => sideWeight point index) (originalRead.trans start.symm)).trans
      (edgePoint_weights radius index 0).1
  have incomingWeight : sideWeight reflected.conj (Polygon.previous index) = radius :=
    (congrArg (fun point => sideWeight point (Polygon.previous index)) (originalRead.trans finish.symm)).trans
      (edgePoint_weights radius (Polygon.previous index) 1).1
  have incomingSector : ReciprocalSector (Polygon.previous index) reflected := by
    change Bounds reflected.conj (sideWeight reflected.conj (Polygon.previous index))
    rewrite [incomingWeight, originalRead]
    exact bounds
  have outgoingSector : ReciprocalSector index reflected := by
    change Bounds reflected.conj (sideWeight reflected.conj index)
    rewrite [outgoingWeight, originalRead]
    exact bounds
  have zeroWeights : ∀ side : Fin 4, sideWeight (0 : Canonical) side = 0 := by decide
  have nonzero : reflected ≠ 0 := fun zero =>
    radiusPositive.ne' (outgoingWeight.symm.trans
      ((congrArg (fun point : Canonical => sideWeight point.conj index) zero).trans (zeroWeights index)))
  have distinct : ∀ side : Fin 4, Polygon.previous side ≠ side := by decide
  exact ⟨reflectedInside, nonzero, incomingSector, outgoingSector, distinct index⟩

/-- Retain the four actual original edge programs, their paid cyclic contacts, and the resulting closed native path. -/
def prepareReciprocalSquare (saved : LinearCharts curve degree) :
    (prepared : (reciprocalSquare saved).Prepared saved) × Polygon.Cycle prepared :=
  let polygon := reciprocalSquare saved
  let prepared := polygon.prepareAdmitted saved (reciprocalSquare_admitted saved)
  ⟨prepared, polygon.nativeCycle saved prepared⟩

/-- Fill the signed native word of the same supplied retained four-sector reciprocal square. -/
def fillReciprocalSquare (saved : LinearCharts curve degree)
    (square : (prepared : (reciprocalSquare saved).Prepared saved) × Polygon.Cycle prepared) :
    WordRoute saved.face [] (ChartPath.word saved square.2.val) :=
  Polygon.fillCycle saved square.2

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse
