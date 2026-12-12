module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Append

public import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Constant
public import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionAutomaticModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Tactic.Ring

/-! Uniform differential and wedge certificates for retained prepared clear paths. -/

open Purelib.Roots
open Purelib.Polynomial
open Purelib.Roots.SquareRoot.Continuation
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Geometry
open Purelib.Curves.Hyperelliptic

@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Curves.AlgebraicDifferentials
open Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts

/-- A polynomial cell model with retained endpoints, observations and local allowance. -/
abbrev CellModel := Integration.Polynomial.Gaussian.Cell.Basic.CellModel
open Purelib in
open Purelib.Curves.Hyperelliptic.Differentials in
/-- A coherent wedge-coefficient family certified equivalent to zero at each bounded parameter. -/
abbrev WedgeChart {genus : Nat} (curve : Basic.HyperellipticCurve genus)
    (leftDifferential rightDifferential : Basic.Differential genus) :=
  Integration.PreparedSubdivisionModelCore.WedgeChart curve leftDifferential
    rightDifferential

namespace CompleteSegment

section
open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Integration in
/-- Read the original subdivision's edges with their exact canonical center states. -/
def centeredEdges {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    List
      (PreparedSubdivisionModelCore.CenteredEdge curve differential) :=
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet prepared.subdivision
  PreparedSubdivisionModelCore.centeredEdges curve differential sheet
    prepared.subdivision centers

section
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Integration
/-- The sum of retained geometric lower estimates for the integral sample's real coordinate. -/
def integralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    Fraction.Rational :=
  PreparedSubdivisionModelCore.preparedSubdivisionIntegralRealLower
    curve differential sheet prepared.subdivision

/-- The sum of retained geometric lower estimates for the integral sample's negated real coordinate. -/
def negatedIntegralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    Fraction.Rational :=
  PreparedSubdivisionModelCore.preparedSubdivisionNegatedIntegralRealLower
    curve differential sheet prepared.subdivision

/-- The sum of retained geometric lower estimates for the integral sample's scalar projection onto the supplied Gaussian
direction. -/
def directionalIntegralLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (direction : Gaussian)
    (prepared : CompleteSegment segment within owner) :
    Fraction.Rational :=
  PreparedSubdivisionModelCore.preparedSubdivisionDirectionalIntegralLower
    curve differential sheet direction prepared.subdivision

end

open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Integration
/-- The canonical centered edge list has the original subdivision's step count. -/
@[simp] theorem centeredEdges_length {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    (prepared.centeredEdges curve differential sheet).length =
      prepared.subdivision.stepCount := by
  unfold centeredEdges
  exact PreparedSubdivisionModelCore.centeredEdges_length
    curve differential sheet prepared.subdivision _

/-- The centered edges retain the exact original subdivision parameter-edge list. -/
theorem centeredEdges_parameterEdges {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    (prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.parameterEdge =
      prepared.subdivision.parameterEdges := by
  unfold centeredEdges
  exact PreparedSubdivisionModelCore.centeredEdges_parameterEdges
    curve differential sheet prepared.subdivision _

/-- The centered edges retain the exact original cached prepared-box list. -/
theorem centeredEdges_preparedBoxes {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    (prepared.centeredEdges curve differential sheet).map
        (fun centered =>
          centered.edge.cached.preparedOwner.track.initial.box) =
      prepared.subdivision.preparedBoxes := by
  unfold centeredEdges
  exact PreparedSubdivisionModelCore.centeredEdges_preparedBoxes
    curve differential sheet prepared.subdivision _

/-- The canonical centered edge models are exactly the canonical centered subdivision's certified cells. -/
theorem centeredEdges_models {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {segment : ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : CompleteSegment segment within owner) :
    (prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.model =
      (PreparedSubdivisionAutomaticModels.certifyCenteredSubdivision curve
        differential sheet prepared.subdivision
          (PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
            differential sheet prepared.subdivision)).cells := by
  unfold centeredEdges
  exact PreparedSubdivisionAutomaticModels.centeredEdges_models curve
    differential sheet prepared.subdivision _

end

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Integration
/-- The mesh-safe complete subdivision has canonical centered edges with exactly the requested dyadic parameter edges.
-/
theorem ofSafeDyadic_centeredEdges_parameterEdges {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    (segment : ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat)
    (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (safe : PreparedSheetContinuation.Subdivision.DyadicMeshSafe
      segment zeroEndpoint oneEndpoint (ownerAtStart segment owner) depth
        rootDiameter rootDiameterPositive) :
    ((ofSafeDyadic segment within owner depth rootDiameter rootDiameterPositive
      safe).centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.parameterEdge =
      ClearSheetContinuation.Subdivision.dyadicEdges depth
        zeroEndpoint oneEndpoint := by
  rw [centeredEdges_parameterEdges, ofSafeDyadic_parameterEdges]

/-- The actual successful complete subdivision has canonical centered edges with exactly the requested dyadic parameter
edges. -/
theorem ofTryDyadic_centeredEdges_parameterEdges {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    (segment : ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat)
    (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision : PreparedSubdivision segment within zeroEndpoint
      (ownerAtStart segment owner)}
    (success : PreparedSheetContinuation.Subdivision.tryDyadic
      segment within zeroEndpoint oneEndpoint (ownerAtStart segment owner)
        depth rootDiameter rootDiameterPositive = some subdivision) :
    ((ofTryDyadic segment within owner depth rootDiameter rootDiameterPositive
      success).centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.parameterEdge =
      ClearSheetContinuation.Subdivision.dyadicEdges depth
        zeroEndpoint oneEndpoint := by
  rw [centeredEdges_parameterEdges,
    ofTryDyadic_parameterEdges segment within owner depth rootDiameter
      rootDiameterPositive success]

end CompleteSegment

namespace PreparedPath

section
open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Polynomial
/-- The sum of retained geometric lower estimates for the integral sample's real coordinate. -/
def integralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) (sheet : Fin 2)
    {ambient : Box} :
    {start finish : Gaussian} ->
      {path : Geometry.ClearPath curve.polynomial ambient start finish} ->
      {owner : Owner (curve.polynomial.eval start)} ->
        PreparedPath path owner -> Fraction.Rational
  | _, _, _, _, .nil _point _owner => 0
  | _, _, _, _, .cons _head _tail _owner _headWithin preparedHead
      preparedTail =>
      preparedHead.integralRealLower curve differential sheet +
        integralRealLower curve differential sheet preparedTail

/-- The sum of retained geometric lower estimates for the integral sample's negated real coordinate. -/
def negatedIntegralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) (sheet : Fin 2)
    {ambient : Box} :
    {start finish : Gaussian} ->
      {path : Geometry.ClearPath curve.polynomial ambient start finish} ->
      {owner : Owner (curve.polynomial.eval start)} ->
        PreparedPath path owner -> Fraction.Rational
  | _, _, _, _, .nil _point _owner => 0
  | _, _, _, _, .cons _head _tail _owner _headWithin preparedHead
      preparedTail =>
      preparedHead.negatedIntegralRealLower curve differential sheet +
        negatedIntegralRealLower curve differential sheet preparedTail

/-- The sum of retained geometric lower estimates for the integral sample's scalar projection onto the supplied Gaussian
direction. -/
def directionalIntegralLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) (sheet : Fin 2)
    (direction : Gaussian)
    {ambient : Box} :
    {start finish : Gaussian} ->
      {path : Geometry.ClearPath curve.polynomial ambient start finish} ->
      {owner : Owner (curve.polynomial.eval start)} ->
        PreparedPath path owner -> Fraction.Rational
  | _, _, _, _, .nil _point _owner => 0
  | _, _, _, _, .cons _head _tail _owner _headWithin preparedHead
      preparedTail =>
      preparedHead.directionalIntegralLower curve differential sheet direction +
        directionalIntegralLower curve differential sheet direction preparedTail

end

section
open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Integration
/-- Read all original prepared differential edges in path and subdivision order. -/
def preparedEdges {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) :
    PreparedPath path owner ->
      List (PreparedSubdivisionModelCore.PreparedEdge curve
        differential)
  | .nil _ _ => []
  | .cons _ _ _ _ preparedHead preparedTail =>
      PreparedSubdivisionModelCore.preparedEdges curve differential
          sheet preparedHead.subdivision ++
        preparedEdges curve differential sheet preparedTail

/-- Read the zero wedge-coefficient charts of the original prepared segments in order. -/
def wedgeCharts {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (leftDifferential rightDifferential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) :
    (prepared : PreparedPath path owner) ->
      List (WedgeChart curve leftDifferential rightDifferential)
  | .nil _ _ => []
  | .cons _ _ _ _ preparedHead preparedTail =>
      PreparedSubdivisionModelCore.wedgeCharts curve
          leftDifferential rightDifferential sheet preparedHead.subdivision ++
        wedgeCharts curve leftDifferential rightDifferential sheet preparedTail

open Purelib.Data in
/-- The wedge-chart list has exactly the total prepared subdivision step count.

The original retained segment and tail certificates supply the displayed finite geometry. Their exact endpoints, dyadic
depth and source owners are preserved in this scalar readback. -/
@[simp] theorem wedgeCharts_length {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (leftDifferential rightDifferential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : PreparedPath path owner) :
    (wedgeCharts curve leftDifferential rightDifferential sheet
      prepared).length = prepared.stepCount := by
  induction prepared with
  | nil => rfl
  | cons head tail owner headWithin preparedHead preparedTail
      inductionHypothesis =>
      dsimp only [wedgeCharts, stepCount]
      rewrite [List.Append.length_append,
        PreparedSubdivisionModelCore.wedgeCharts_length, inductionHypothesis]
      exact Eq.refl _

end

open Purelib in
open Purelib.Curves.Hyperelliptic.Differentials in
open Purelib.Polynomial in
/-- Ordered cell models uniformly certified along the original prepared path's selected sheet lift.

The certificate keeps the exact prepared clear path and the supplied differential as indices of every cell's algebraic
certificate. -/
structure Certified {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : PreparedPath path owner) where
  /-- The original ordered model cells along the selected prepared-path sheet lift. -/ cells : List CellModel
  /-- Uniform algebraic certificates for these exact cells on the original lifted prepared path. -/ certificates :
    Integration.Algebraic.Path.Basis.UniformPathCertificates curve differential cells
    (ClearPath.liftOnSheet sheet prepared.toClearPath)

constructive_injectivity Certified

open Purelib in
open Purelib.Curves.Hyperelliptic.Differentials in
open Purelib.Polynomial in
/-- Two uniformly certified differential models with their retained zero wedge charts and matching cell counts.

Both models use the same original prepared path and sheet; the chart list carries a zero coefficient certificate at
every query. -/
structure HolomorphicCertificate {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (leftDifferential rightDifferential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : PreparedPath path owner) where
  /-- The uniformly certified model for the first differential on the original path and sheet. -/ leftModel : Certified
    curve leftDifferential sheet prepared
  /-- The uniformly certified model for the second differential on the same original path and sheet. -/ rightModel :
    Certified curve rightDifferential sheet prepared
  /-- The retained zero wedge-coefficient charts for the two differentials. -/ charts : List (WedgeChart curve
    leftDifferential rightDifferential)
  /-- There is exactly one retained wedge chart per cell of the first differential model. -/ charts_match_left :
    charts.length = leftModel.cells.length
  /-- There is exactly one retained wedge chart per cell of the second differential model. -/ charts_match_right :
    charts.length = rightModel.cells.length

constructive_injectivity HolomorphicCertificate

section
open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Geometry.Path.Gaussian in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Integration in
/-- Build uniformly certified constant cells along the exact prepared path and selected sheet.

Each complete segment uses its automatically aligned centers. Endpoint transports and ordered concatenation preserve the
original lifted geometry and link the actual cell certificates. -/
def certify {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) :
    (prepared : PreparedPath path owner) ->
      Certified curve differential sheet prepared
  | .nil point owner =>
      { cells := []
        certificates := .nil _ }
  | .cons head tail owner headWithin preparedHead preparedTail => by
      let headCertified :=
        PreparedSubdivisionAutomaticModels.certifyAutomaticallyAlignedSubdivision
          curve differential sheet preparedHead.subdivision
      let tailCertified := certify curve differential sheet preparedTail
      let headCertificates : Integration.Algebraic.Path.Basis.UniformPathCertificates curve
        differential
          headCertified.cells
          (ClearPath.liftOnSheet sheet preparedHead.clearPath) := by
        let startEqual := congrArg (fun coordinate : Gaussian =>
          ({ coordinate := coordinate, sheet := sheet } : Lifted.Basic.LiftedPoint 2))
            preparedHead.start_eq
        let finishEqual := congrArg (fun coordinate : Gaussian =>
          ({ coordinate := coordinate, sheet := sheet } : Lifted.Basic.LiftedPoint 2))
            preparedHead.finish_eq
        let castStart := Integration.Algebraic.Path.Basis.UniformPathCertificates.castStart
          startEqual
          headCertified.certificates
        let castFinish := Integration.Algebraic.Path.Basis.UniformPathCertificates.castFinish
          finishEqual
          castStart
        simpa only [CompleteSegment.clearPath,
          ClearPath.liftOnSheet_castStart,
          ClearPath.liftOnSheet_castFinish] using castFinish
      exact
        { cells := headCertified.cells ++ tailCertified.cells
          certificates := by
            rw [toClearPath, ClearPath.liftOnSheet_append]
            exact Integration.Algebraic.Path.Basis.UniformPathCertificates.append _
              headCertificates
              tailCertified.certificates }

section
open Purelib.Data.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Path
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Integration
/-- For exponent zero, the retained geometric estimate is below the certified integral sample's real coordinate.

The estimate follows the original ordered segments and the exact automatically aligned cell models used by
certification. -/
theorem integralRealLower_le_certify {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (exponentZero : differential.exponent = 0) :
    forall prepared : PreparedPath path owner,
      prepared.integralRealLower curve differential sheet <=
        (Basic.PathModel.mk
          (certify curve differential sheet prepared).cells).integralSample.re
  | .nil _point _owner => by
      rfl
  | .cons _head _tail _owner _headWithin preparedHead preparedTail => by
      let centers :=
        PreparedSubdivisionAutomaticModels.automaticAlignedCenterStates
          curve differential sheet preparedHead.subdivision
      let headCertified :=
        PreparedSubdivisionAutomaticModels.certifyAutomaticallyAlignedSubdivision
          curve differential sheet preparedHead.subdivision
      let tailCertified := certify curve differential sheet preparedTail
      have headLower :
          preparedHead.integralRealLower curve differential sheet <=
            (Basic.PathModel.mk
              headCertified.cells).integralSample.re := by
        change
          PreparedSubdivisionModelCore.preparedSubdivisionIntegralRealLower
              curve differential sheet preparedHead.subdivision <= _
        have lower :=
          PreparedSubdivisionModelCore.preparedSubdivisionIntegralRealLower_le
            curve differential sheet preparedHead.subdivision centers
              exponentZero
        rw [PreparedSubdivisionAutomaticModels.centeredEdges_models
          curve differential sheet preparedHead.subdivision centers] at lower
        exact lower
      have tailLower :
          preparedTail.integralRealLower curve differential sheet <=
            (Basic.PathModel.mk
              tailCertified.cells).integralSample.re :=
        integralRealLower_le_certify curve differential sheet exponentZero
          preparedTail
      change
        preparedHead.integralRealLower curve differential sheet +
            preparedTail.integralRealLower curve differential sheet <=
          (Basic.PathModel.mk
            (headCertified.cells ++ tailCertified.cells)).integralSample.re
      rw [show Basic.PathModel.mk
          (headCertified.cells ++ tailCertified.cells) =
            (Basic.PathModel.mk
              headCertified.cells).concat
                (Basic.PathModel.mk
                  tailCertified.cells) from rfl,
        Basic.PathModel.integralSample_concat,
        Basic.add_re]
      exact add_le_add headLower tailLower

/-- For exponent zero, the retained geometric estimate is below the certified integral sample's negated real coordinate.

The estimate follows the original ordered segments and the exact automatically aligned cell models used by
certification. -/
theorem negatedIntegralRealLower_le_certify {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (exponentZero : differential.exponent = 0) :
    forall prepared : PreparedPath path owner,
      prepared.negatedIntegralRealLower curve differential sheet <=
        -(Basic.PathModel.mk
          (certify curve differential sheet prepared).cells).integralSample.re
  | .nil _point _owner => by
      rfl
  | .cons _head _tail _owner _headWithin preparedHead preparedTail => by
      let centers :=
        PreparedSubdivisionAutomaticModels.automaticAlignedCenterStates
          curve differential sheet preparedHead.subdivision
      let headCertified :=
        PreparedSubdivisionAutomaticModels.certifyAutomaticallyAlignedSubdivision
          curve differential sheet preparedHead.subdivision
      let tailCertified := certify curve differential sheet preparedTail
      have headLower :
          preparedHead.negatedIntegralRealLower curve differential sheet <=
            -(Basic.PathModel.mk
              headCertified.cells).integralSample.re := by
        change
          PreparedSubdivisionModelCore.preparedSubdivisionNegatedIntegralRealLower
              curve differential sheet preparedHead.subdivision <= _
        have lower :=
          PreparedSubdivisionModelCore.preparedSubdivisionNegatedIntegralRealLower_le
            curve differential sheet preparedHead.subdivision centers
              exponentZero
        rw [PreparedSubdivisionAutomaticModels.centeredEdges_models
          curve differential sheet preparedHead.subdivision centers] at lower
        exact lower
      have tailLower :
          preparedTail.negatedIntegralRealLower curve differential sheet <=
            -(Basic.PathModel.mk
              tailCertified.cells).integralSample.re :=
        negatedIntegralRealLower_le_certify curve differential sheet
          exponentZero preparedTail
      change
        preparedHead.negatedIntegralRealLower curve differential sheet +
            preparedTail.negatedIntegralRealLower curve differential sheet <=
          -(Basic.PathModel.mk
            (headCertified.cells ++ tailCertified.cells)).integralSample.re
      rw [show Basic.PathModel.mk
          (headCertified.cells ++ tailCertified.cells) =
            (Basic.PathModel.mk
              headCertified.cells).concat
                (Basic.PathModel.mk
                  tailCertified.cells) from rfl,
        Basic.PathModel.integralSample_concat,
        Basic.add_re]
      exact (add_le_add headLower tailLower).trans_eq (by ring1)

end

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Integration in
/-- For exponent zero, the retained geometric estimate is below the certified integral sample's scalar projection onto
the supplied Gaussian direction.

The estimate follows the original ordered segments and the exact automatically aligned cell models used by
certification. -/
theorem directionalIntegralLower_le_certify {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (direction : Gaussian)
    (exponentZero : differential.exponent = 0) :
    forall prepared : PreparedPath path owner,
      prepared.directionalIntegralLower curve differential sheet direction <=
        direction.re *
            (Basic.PathModel.mk
              (certify curve differential sheet prepared).cells).integralSample.re +
          direction.im *
            (Basic.PathModel.mk
              (certify curve differential sheet prepared).cells).integralSample.im
  | .nil _point _owner => by
      change (0 : Fraction.Rational) <= direction.re * 0 + direction.im * 0
      rw [Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct, Fraction.Field.zero_add]
  | .cons _head _tail _owner _headWithin preparedHead preparedTail => by
      let centers :=
        PreparedSubdivisionAutomaticModels.automaticAlignedCenterStates
          curve differential sheet preparedHead.subdivision
      let headCertified :=
        PreparedSubdivisionAutomaticModels.certifyAutomaticallyAlignedSubdivision
          curve differential sheet preparedHead.subdivision
      let tailCertified := certify curve differential sheet preparedTail
      have headLower :
          preparedHead.directionalIntegralLower curve differential sheet
              direction <=
            direction.re *
                (Basic.PathModel.mk
                  headCertified.cells).integralSample.re +
              direction.im *
                (Basic.PathModel.mk
                  headCertified.cells).integralSample.im := by
        change
          PreparedSubdivisionModelCore.preparedSubdivisionDirectionalIntegralLower
              curve differential sheet direction preparedHead.subdivision <= _
        have lower :=
          PreparedSubdivisionModelCore.preparedSubdivisionDirectionalIntegralLower_le
            curve differential sheet direction preparedHead.subdivision centers
              exponentZero
        rw [PreparedSubdivisionAutomaticModels.centeredEdges_models
          curve differential sheet preparedHead.subdivision centers] at lower
        exact lower
      have tailLower :
          preparedTail.directionalIntegralLower curve differential sheet
              direction <=
            direction.re *
                (Basic.PathModel.mk
                  tailCertified.cells).integralSample.re +
              direction.im *
                (Basic.PathModel.mk
                  tailCertified.cells).integralSample.im :=
        directionalIntegralLower_le_certify curve differential sheet direction
          exponentZero preparedTail
      change
        preparedHead.directionalIntegralLower curve differential sheet direction +
            preparedTail.directionalIntegralLower curve differential sheet direction <=
          direction.re *
              (Basic.PathModel.mk
                (headCertified.cells ++ tailCertified.cells)).integralSample.re +
            direction.im *
              (Basic.PathModel.mk
                (headCertified.cells ++ tailCertified.cells)).integralSample.im
      rw [show Basic.PathModel.mk
          (headCertified.cells ++ tailCertified.cells) =
            (Basic.PathModel.mk
              headCertified.cells).concat
                (Basic.PathModel.mk
                  tailCertified.cells) from rfl,
        Basic.PathModel.integralSample_concat,
        Basic.add_re,
        Basic.add_im]
      exact (add_le_add headLower tailLower).trans_eq (by ring1)

open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Integration in
/-- Retain the exact constant coefficient certificate of every automatically aligned model cell. -/
def certify_constantCells {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) :
    (prepared : PreparedPath path owner) ->
      Basic.PathModel.ConstantCells
        (certify curve differential sheet prepared).cells
  | .nil _ _ => .nil
  | .cons _head _tail _owner _headWithin preparedHead preparedTail =>
      Constant.PathModel.ConstantCells.append
        (PreparedSubdivisionAutomaticModels.certifyAutomaticallyAlignedSubdivision_constantCells
          curve differential sheet preparedHead.subdivision)
          (certify_constantCells curve differential sheet preparedTail)

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Data in
/-- Uniform model certification preserves the actual prepared path's total step count.

The original retained segment and tail certificates supply the displayed finite geometry. Their exact endpoints, dyadic
depth and source owners are preserved in this scalar readback. -/
@[simp] theorem certify_cellCount {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : PreparedPath path owner) :
    (certify curve differential sheet prepared).cells.length =
      prepared.stepCount := by
  induction prepared with
  | nil => rfl
  | cons head tail owner headWithin preparedHead preparedTail
      inductionHypothesis =>
      dsimp only [certify, stepCount]
      rewrite [List.Append.length_append,
        PreparedSubdivisionAutomaticModels.certifyAutomaticallyAlignedSubdivision_cellCount,
        inductionHypothesis]
      exact Eq.refl _

open Purelib.Polynomial in
/-- Certify both differentials and retain the zero wedge charts on the same original prepared path.

The two cell lists and chart list have the same original step count, and each model retains its own differential and
uniform certificates. -/
def certifyHolomorphic {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (leftDifferential rightDifferential : Basic.Differential genus)
    {ambient : Box} {start finish : Gaussian}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2) (prepared : PreparedPath path owner) :
    HolomorphicCertificate curve leftDifferential rightDifferential sheet
      prepared where
  leftModel := certify curve leftDifferential sheet prepared
  rightModel := certify curve rightDifferential sheet prepared
  charts := wedgeCharts curve leftDifferential rightDifferential sheet prepared
  charts_match_left := by
    rw [wedgeCharts_length, certify_cellCount]
  charts_match_right := by
    rw [wedgeCharts_length, certify_cellCount]

end

namespace DyadicBank

section
open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Polynomial
/-- The sum of retained geometric lower estimates for the integral sample's real coordinate. -/
def integralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2)
    {ambient : Box} {start finish : Gaussian}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (bank : DyadicBank depth rootDiameter rootDiameterPositive path owner) :
    Fraction.Rational :=
  bank.prepared.integralRealLower curve differential sheet

/-- The sum of retained geometric lower estimates for the integral sample's negated real coordinate. -/
def negatedIntegralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2)
    {ambient : Box} {start finish : Gaussian}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (bank : DyadicBank depth rootDiameter rootDiameterPositive path owner) :
    Fraction.Rational :=
  bank.prepared.negatedIntegralRealLower curve differential sheet

end

end DyadicBank

end PreparedPath

end Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
