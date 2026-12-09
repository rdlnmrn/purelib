module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.MixedSpan
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.MixedSpan
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant.Total
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Clocks
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Inner
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Energy
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Lipschitz
import Purelib.Integration.Energy.AffineTriangle.StarSubdivision
import Purelib.Tactic.Ring

/-! # Annular cap signed energy lower bound for any uniform Lipschitz slope -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib Purelib.Algebra.FiniteSum.Fin Purelib.Algebra.FiniteSum.Rational.Order
  Purelib.Data Purelib.Data.Rat.Fraction.Order Purelib.Geometry.Rational Purelib.Integration.Energy
  Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Grid (FrameBank EdgeBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces.CellMeshes
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery AnnularQuery)

/-- Scalar regrouping of a fan face's short-side charge. -/
private theorem fan_budget_regroup (slope short long gap : Rational) :
    -((slope * short * long) * gap) = -(slope * (short * gap) * long) := by ring1

/-- Scalar helper `-(a + b) = -a + -b` factored outside heavy telescopes. -/
private theorem neg_add_split (a b : Rational) : -(a + b) = -a + -b := by ring1

/-- Scalar helper `-(b * g) = (-b) * g` factored outside heavy telescopes. -/
private theorem neg_mul_left_eq (b g : Rational) : -(b * g) = (-b) * g := by ring1

/-- Scalar helper `x + 0 = x` factored outside heavy telescopes. -/
private theorem add_zero_eq (x : Rational) : x + (0 : Rational) = x := by ring1

/-- Scalar helper `a * (b + 1) + a * c = a * (b + 1 + c)` factored outside heavy telescopes. -/
private theorem factor_short_allowance (a b c : Rational) : a * (b + 1) + a * c = a * (b + 1 + c) := by ring1

set_option cleanup.letToHave false in
/-- Closed statement for the second strip triangle signed energy lower bound under a uniform Lipschitz slope. -/
private def second_corner_energy_lower_of_lipschitzStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : BranchGrid.PuncturedFaces domains.val.bank}
    {frames : FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells} {exteriors : Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : Refinement cells (cells.depth + common)}
    {fineExteriors : Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : Refinement.VertexBank fine} {cycle : lifted.Cycle base}
    {start : Nat} {requested : Rational} {square : Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Data.Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : SeparatedBalancedPreparation.PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (poly : CoefficientPolynomial) {box : Box},
    overlaps.cap.box.StrictInterior box →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box box →
    ∀ {slope : Rational},
      0 ≤ slope →
      (∀ {a b : Canonical}, box.Contains a → box.Contains b →
        normSq (poly.eval a - poly.eval b) ≤ slope * normSq (a - b)) →
      ∀ (sampleStage : Nat),
        G.retainedPath.sampling.stage ≤ sampleStage →
        let native := cap.annularIndex index (Fin.last (cap.interior + 1))
        show Prop from -(slope * G.innerSecantScale * G.mixedSecantScale) ≤
          FaceQuery.CornerBank.polynomialCornerEnergy G cap bank poly sampleStage native

set_option cleanup.letToHave false in
/-- Second strip triangle signed energy lower bound for any nonnegative Lipschitz slope on the cap support. -/
private theorem second_corner_energy_lower_of_lipschitz :
    second_corner_energy_lower_of_lipschitzStatement := by
  intro _sheets _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined _exteriors
    _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index poly box strict supportGap
    _slope slopeNonneg lipschitz sampleStage stagePaid native
  let polygon := G.polygon
  let collar := G.collar
  let position := Fin.cast collar.count_eq index
  let final := Fin.last (cap.interior + 1)
  let pt (c : Fin 3) := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank native c) sampleStage
  let zeroU : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1 := by decide
  let oneU : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1 := by decide
  let q1 := SeparatedBalancedPreparation.prepareAnnular G cap ⟨index, final⟩ 1 0 oneU zeroU
  let q2 := SeparatedBalancedPreparation.prepareAnnular G cap ⟨index, final⟩ 1 1 oneU oneU
  have firstRead : pt 1 = Collar.innerPoint polygon collar position 0 :=
    (FaceQuery.CornerBank.chartParameter_annular G cap bank index final 1 sampleStage).trans
      (AnnularQuery.second_inner_sample G cap index 0 oneU zeroU q1 sampleStage)
  have lastRead : pt 2 = Collar.innerPoint polygon collar position 1 :=
    (FaceQuery.CornerBank.chartParameter_annular G cap bank index final 2 sampleStage).trans
      (AnnularQuery.second_inner_sample G cap index 1 oneU oneU q2 sampleStage)
  have shortSpan : normSq (pt 2 - pt 1) ≤ G.innerSecantScale ^ 2 :=
    (congrArg₂ (fun target source => normSq (target - source)) lastRead firstRead).trans_le
      (G.innerSecant_normSq position)
  have longSpan := FaceQuery.CornerBank.second_corner_mixed_normSq G cap bank index sampleStage stagePaid
  have ptIn (c : Fin 3) : box.Contains (pt c) :=
    FaceQuery.chartParameter_inside_support G cap
      (FaceQuery.CornerBank.queries G cap bank native c) strict supportGap sampleStage
  have est := AffineTriangle.energy_lower_of_squared_spans_of_lipschitz poly.eval box slopeNonneg lipschitz
    (ptIn 1) (ptIn 2) (ptIn 0) G.innerSecantScale_nonnegative G.mixedSecantScale_nonnegative shortSpan longSpan
  exact est.trans_eq (AffineTriangle.primitiveTriangleEnergy_rotate _ _ _)

set_option cleanup.letToHave false in
/-- Closed statement for the fan strip signed energy lower bound under a uniform Lipschitz slope. -/
private def annular_fan_energy_lower_of_lipschitzStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : BranchGrid.PuncturedFaces domains.val.bank}
    {frames : FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells} {exteriors : Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : Refinement cells (cells.depth + common)}
    {fineExteriors : Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : Refinement.VertexBank fine} {cycle : lifted.Cycle base}
    {start : Nat} {requested : Rational} {square : Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Data.Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : SeparatedBalancedPreparation.PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (poly : CoefficientPolynomial) {box : Box},
    overlaps.cap.box.StrictInterior box →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box box →
    ∀ {slope : Rational},
      0 ≤ slope →
      (∀ {a b : Canonical}, box.Contains a → box.Contains b →
        normSq (poly.eval a - poly.eval b) ≤ slope * normSq (a - b)) →
      ∀ (requests : (fan : Fin (cap.interior + 1)) → AnnularQuery.FanSecantRequest G cap index fan)
        (sampleStage : Nat),
        (∀ fan, (requests fan).stage ≤ sampleStage) →
        let position := Fin.cast G.collar.count_eq index
        let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
        show Prop from -(slope * short * G.mixedSecantScale) ≤
          sumFin (fun fan : Fin (cap.interior + 1) =>
            FaceQuery.CornerBank.polynomialCornerEnergy G cap bank poly sampleStage
              (cap.annularIndex index fan.castSucc))

set_option cleanup.letToHave false in
/-- Fan strip signed energy lower bound for any nonnegative Lipschitz slope on the cap support. -/
private theorem annular_fan_energy_lower_of_lipschitz :
    annular_fan_energy_lower_of_lipschitzStatement := by
  intro _sheets _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined _exteriors
    _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index poly box strict supportGap
    slope slopeNonneg lipschitz requests sampleStage later position short
  let long := G.mixedSecantScale
  let budget := slope * short * long
  let first : Fin (cap.interior + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have stagePaid : G.retainedPath.sampling.stage ≤ sampleStage :=
    (requests first).lower.trans (later first)
  let gap (fan : Fin (cap.interior + 1)) :=
    (AnnularQuery.fanEntry G cap index fan).right - (AnnularQuery.fanEntry G cap index fan).left
  have gaps : sumFin gap = 1 :=
    let polygon := G.polygon
    let collar := G.collar
    let subdivision := cap.subdivisionTail
    BoundaryCurve.OuterSubdivision.reversed_gaps_sum polygon collar.count collar.count_eq cap.interior
      cap.stages.interior.property subdivision.indexed.val subdivision.indexed.property index
  have fanPointwise (fan : Fin (cap.interior + 1)) :
      -(budget * gap fan) ≤
        FaceQuery.CornerBank.polynomialCornerEnergy G cap bank poly sampleStage
          (cap.annularIndex index fan.castSucc) := by
    let native := cap.annularIndex index fan.castSucc
    let pt (c : Fin 3) := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank native c)
      sampleStage
    have ptIn (c : Fin 3) : box.Contains (pt c) :=
      FaceQuery.chartParameter_inside_support G cap
        (FaceQuery.CornerBank.queries G cap bank native c) strict supportGap sampleStage
    have gapNonneg : 0 ≤ gap fan :=
      Arithmetic.sub_nonneg_direct (AnnularQuery.fanEntry G cap index fan).bounds.2.2.1.le
    have shortNonneg : 0 ≤ short * gap fan :=
      Arithmetic.mul_nonneg_direct
        (BoundaryCurve.Preparation.StripCoordinate.outerSecantScale_positive G position).le gapNonneg
    have shortSpan := FaceQuery.CornerBank.fan_corner_secant_normSq G cap bank index fan (requests fan)
      sampleStage (later fan)
    have longSpan := FaceQuery.CornerBank.fan_corner_mixed_normSq G cap bank index fan sampleStage stagePaid
    have est := AffineTriangle.energy_lower_of_squared_spans_of_lipschitz poly.eval box slopeNonneg lipschitz
      (ptIn 0) (ptIn 1) (ptIn 2) shortNonneg G.mixedSecantScale_nonnegative shortSpan longSpan
    exact (fan_budget_regroup slope short long (gap fan)).trans_le est
  have fanWeighted : sumFin (fun fan => -(budget * gap fan)) = -budget := by
    calc
      _ = sumFin (fun fan => (-budget) * gap fan) := sumFin_congr (fun fan => neg_mul_left_eq budget (gap fan))
      _ = (-budget) * sumFin gap := sumFin_mul_left _ _
      _ = -budget := (congrArg (fun total => (-budget) * total) gaps).trans (Rat.Fraction.Field.mul_one_direct _)
  exact fanWeighted.symm.trans_le (IndexedBudget.sumFin_le fanPointwise)

set_option cleanup.letToHave false in
/-- Closed statement for the annular strip signed energy lower bound under a uniform Lipschitz slope. -/
@[expose] public def annular_energy_lower_of_lipschitzStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : BranchGrid.PuncturedFaces domains.val.bank}
    {frames : FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells} {exteriors : Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : Refinement cells (cells.depth + common)}
    {fineExteriors : Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : Refinement.VertexBank fine} {cycle : lifted.Cycle base}
    {start : Nat} {requested : Rational} {square : Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Data.Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : SeparatedBalancedPreparation.PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : FaceQuery.CornerBank G cap)
    (poly : CoefficientPolynomial) {box : Box},
    overlaps.cap.box.StrictInterior box →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box box →
    ∀ {slope : Rational},
      0 ≤ slope →
      (∀ {a b : Canonical}, box.Contains a → box.Contains b →
        normSq (poly.eval a - poly.eval b) ≤ slope * normSq (a - b)) →
      ∀ (requests : (row : Fin G.collar.count) → (fan : Fin (cap.interior + 1)) →
          AnnularQuery.FanSecantRequest G cap row fan)
        (sampleStage : Nat),
        (∀ row fan, (requests row fan).stage ≤ sampleStage) →
        let coeff := G.localPreparation.balanced.1.val
        let count := (cycle.edges.length : Rational)
        let shortAllowance := count * (coeff + 1 + G.innerSecantCoefficient)
        let outerRow (index : Fin G.collar.count) :=
          sumFin (fun slot : Fin (cap.interior + 2) =>
            FaceQuery.CornerBank.polynomialCornerEnergy G cap bank poly sampleStage (cap.annularIndex index slot))
        show Prop from -(slope * G.mixedSecantScale * shortAllowance) ≤ sumFin outerRow

set_option cleanup.letToHave false in
/-- Annular strip signed energy lower bound for any nonnegative Lipschitz slope on the cap support. -/
public theorem annular_energy_lower_of_lipschitz :
    annular_energy_lower_of_lipschitzStatement := by
  intro _sheets _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined _exteriors
    _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank poly _box strict supportGap
    slope slopeNonneg lipschitz requests sampleStage later coeff count shortAllowance outerRow
  let polyEnergy (face : Fin cap.triangles.length) :=
    FaceQuery.CornerBank.polynomialCornerEnergy G cap bank poly sampleStage face
  let long := G.mixedSecantScale
  have longNonneg : 0 ≤ long := G.mixedSecantScale_nonnegative
  let collar := G.collar
  let charge (index : Fin collar.count) :=
    -(slope * BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G (Fin.cast collar.count_eq index) * long +
      slope * G.innerSecantScale * long)
  have rowPaid (index : Fin collar.count) : charge index ≤ outerRow index := by
    let position := Fin.cast collar.count_eq index
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
    let budget := slope * short * long
    let first : Fin (cap.interior + 1) := ⟨0, Nat.zero_lt_succ _⟩
    have stagePaid : G.retainedPath.sampling.stage ≤ sampleStage :=
      (requests index first).lower.trans (later index first)
    have fanLoss : -budget ≤ sumFin (fun fan : Fin (cap.interior + 1) =>
        polyEnergy (cap.annularIndex index fan.castSucc)) :=
      annular_fan_energy_lower_of_lipschitz G cap bank index poly strict supportGap slopeNonneg lipschitz
        (requests index) sampleStage (later index)
    let final := Fin.last (cap.interior + 1)
    have secondLoss : -(slope * G.innerSecantScale * long) ≤ polyEnergy (cap.annularIndex index final) :=
      second_corner_energy_lower_of_lipschitz G cap bank index poly strict supportGap slopeNonneg lipschitz
        sampleStage stagePaid
    have split : outerRow index =
        sumFin (fun fan : Fin (cap.interior + 1) => polyEnergy (cap.annularIndex index fan.castSucc)) +
          polyEnergy (cap.annularIndex index final) := by
      have partition := sumFin_split (left := cap.interior + 1) (right := 1)
        (fun slot : Fin (cap.interior + 2) => polyEnergy (cap.annularIndex index slot))
      have lastVal : sumFin (fun slot : Fin 1 =>
          polyEnergy (cap.annularIndex index (Fin.natAdd (cap.interior + 1) slot))) =
          polyEnergy (cap.annularIndex index final) := by
        rw [sumFin_succ]
        exact add_zero_eq _
      exact partition.trans (congrArg₂ (· + ·) (sumFin_congr fun _ => rfl) lastVal)
    exact (neg_add_split budget (slope * G.innerSecantScale * long)).trans_le
      ((Arithmetic.add_le_add_direct fanLoss secondLoss).trans_eq split.symm)
  have outerLe : sumFin (BoundaryCurve.Preparation.StripCoordinate.outerPacketScale cycle) +
      count * G.innerSecantCoefficient ≤ shortAllowance :=
    (Arithmetic.add_le_add_right_direct G.outerPacketScale_sum_le_coefficient _).trans_eq
      (factor_short_allowance count coeff G.innerSecantCoefficient)
  have mixedNonneg : 0 ≤ slope * long := Arithmetic.mul_nonneg_direct slopeNonneg longNonneg
  have hCharges := SeparatedBalancedPreparation.sum_annular_edge_charges G slope long
  have hRows : sumFin charge ≤ sumFin outerRow := IndexedBudget.sumFin_le rowPaid
  exact (Arithmetic.neg_le_neg_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct outerLe mixedNonneg)).trans
    (hCharges.symm.trans_le hRows)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
