module

import Purelib.Polynomial.Dense.Rational.Roots.Affine
import Purelib.Polynomial.Dense.Rational.Roots.Addition
import Purelib.Polynomial.Dense.Rational.Roots.Composition
import Purelib.Polynomial.Dense.Rational.Roots.Derivative
import Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot
import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower
import Purelib.Polynomial.Dense.Bivariate.Resultant.Inverse
import Purelib.LinearAlgebra.Symplectic.CrossingForm
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic
import Purelib.LinearAlgebra.Symplectic.GraphPath
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.MultiplicityBound
import Purelib.LinearAlgebra.SpectralFlow.Branches.SpectralCuts
import Purelib.LinearAlgebra.SpectralFlow.Branches.EigenvalueOrder
import Purelib.LinearAlgebra.SpectralFlow.Branches.Weyl
import Purelib.LinearAlgebra.SpectralFlow.Branches.Interlacing
import Purelib.LinearAlgebra.SpectralFlow.Branches.CourantFischer
import Purelib.LinearAlgebra.SpectralFlow.Jacobi
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Chain
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Join
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.LinearAlgebra.SpectralFlow.Scalar.BoundaryAlgebraic
import Purelib.LinearAlgebra.SpectralFlow.Scalar.AlgebraicChain
import Purelib.LinearAlgebra.SpectralFlow.Clusters.JoinRoots
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets.RationalRoots
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Variation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.ExactCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape

/-!
# Compile-time import isolation for exact linear algebra and spectral boxes

Asserts at elaboration time that exact matrix inversion (`PivotedScaledInverse`,
`ExactPivotInverse`), action/Schur/scalar lower bounds (`ActionPivot`, `SchurActionLower`,
`InverseScalarLower`), and bivariate resultant inversion (`Bivariate.Resultant.Inverse`)
and the spectral inventory and boundary guards carry zero
`Purelib.Approximation`, `Purelib.Integration`, or `Purelib.CCL` transitive imports.
-/

namespace TestPurelib.LinearAlgebra.ImportIsolation

meta section

private def isForbiddenImport (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.startsWith "Purelib.Approximation" ||
    s.startsWith "Purelib.Integration" ||
    s.startsWith "Purelib.CCL" ||
    s.startsWith "Purelib.Data.CCL" ||
    s.startsWith "Purelib.LinearAlgebra.SpectralFlow.Cayley" ||
    s.startsWith "Purelib.Calculus" ||
    s.startsWith "Purelib.Riemann.RootContinuation.CoherentRoot"

run_cmd do
  let env ← Lean.getEnv
  let forbidden := env.allImportedModuleNames.filter isForbiddenImport
  unless forbidden.isEmpty do
    throwError "Decoupled LinearAlgebra/Resultant modules imported forbidden analytic modules: {forbidden}"

end

open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.LinearAlgebra.SpectralFlow.Clusters Purelib.LinearAlgebra.SpectralFlow.Scalar
  Purelib.LinearAlgebra.SpectralFlow.Algebraic Purelib.LinearAlgebra.SpectralFlow.Branches
  Purelib.LinearAlgebra.SpectralFlow.Maslov Purelib.Polynomial.Dense.Rational.Roots.FactorAt in
private theorem anchors_used : True := by
  let _ := @Purelib.LinearAlgebra.Symplectic.GraphPath.connect
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot.exists_first_row_pivot
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse.invert
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower.scalarNormLower_positive
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse.completeScaledInverse_left_identity
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower.schur_action_lower
  let _ := @Purelib.Polynomial.Dense.Bivariate.Resultant.inverseOfNonzero
  let _ := @discrete_morse_maslov_eq_negative_inertia
  let _ := @sturmLiouvillePath_stop
  let _ := @atlasMaslovTotal
  let _ := @Purelib.LinearAlgebra.Symplectic.LagrangianFrame.commonGraphChart
  let _ := @kashiwaraIndex_cocycle
  let _ := @maslovChainInventoryRel
  let _ := @maslovAlgebraicTotal_lowerShear
  let _ := @maslovPieceInventory
  let _ := @maslovAlgebraicEventCount
  let _ := @maslovAlgebraicTotal_with_endpoints_eq
  let _ := @maslovAlgebraicTotal_eq_inertia_diff
  let _ := @vertical_actionGap_of_sturm_clear
  let _ := @spectralCuts.negative_eq
  let _ := @spectralCuts.zero_eq
  let _ := @spectralCuts.positive_eq
  let _ := @detPoly
  let _ := @inertia_eq_of_det_count_zero
  let _ := @matrixInventory
  let _ := @MatrixEvent.abs_jump_le_detOrder
  let _ := @MatrixEvent.detOrder_ge_two_of_jump_zero
  let _ := @MatrixEvent.jump_parity
  let _ := @MatrixInventory.events_empty_iff
  let _ := @MatrixInventory.abs_total_le_sum_detOrders
  let _ := @MatrixJoin.jump_of_regular
  let _ := @chainMatrixTotal_cons
  let _ := @chain_matrix_algebraic_flow_eq
  let _ := @joined_flow_eq
  let _ := @flow_eq_of_constant_sign
  let _ := @chain_flow_eq_of_constant_sign
  let _ := @chain_flow_eq
  let _ := @algebraicInventory
  let _ := @fullAlgebraicInventory
  let _ := @FullAlgebraicInventory.eventJump_eq_zero_iff
  let _ := @FullAlgebraicInventory.even_orders_zero_flow
  let _ := @FullAlgebraicInventory.total_with_endpoints_eq
  let _ := @joined_algebraic_flow_eq
  let _ := @chainAlgebraicTotal_cons
  let _ := @chain_algebraic_flow_with_endpoints_eq
  let _ := @chain_algebraic_flow_eq
  let _ := @AlgebraicEvent.lowerSign_eq
  let _ := @AlgebraicEvent.jump_eq_zero_iff
  let _ := @AlgebraicEvent.jump_eq_rational
  let _ := @AlgebraicEvent.bisect
  let _ := @AlgebraicInventory.even_orders_zero_flow
  let _ := @complete_iff
  let _ := @order_add
  let _ := @order_sub
  let _ := @crossing_scale
  let _ := @crossing_neg
  let _ := @jump_mul_symm
  let _ := @order_jump_compose
  let _ := @jump_simple
  let _ := @jump_odd_derivative
  let _ := @jump_affine
  let _ := @jump_power_odd
  let _ := @characteristicWinding_eq_on_cell
  let _ := @rectangleInventory
  let _ := @PieceJoinAttempt.incidence
  let _ := @EventBrackets.prepare
  let _ := @EventBrackets.rationalRoots_separated
  let _ := @countBoxSpectrum
  let _ := @characteristic_outer_monic
  let _ := @eigenvalueCuts
  let _ := @weyl_monotonicity
  let _ := @weyl_sum_ge
  let _ := @cauchy_interlacing
  let _ := @courantFischer_lt_iff
  let _ := @Purelib.LinearAlgebra.SpectralFlow.Jacobi.discrete_morse_maslov_at_energy
  let _ := @Purelib.LinearAlgebra.SpectralFlow.Jacobi.jacobi_strict_interlacing
  let _ := @Purelib.LinearAlgebra.SpectralFlow.Jacobi.sturm_oscillation_theorem
  let _ := @Purelib.LinearAlgebra.SpectralFlow.Jacobi.robin_eigenvalue_mono
  let _ := @Purelib.LinearAlgebra.SpectralFlow.Jacobi.BlockJacobi.blockJacobi_cauchy_interlacing
  trivial

end TestPurelib.LinearAlgebra.ImportIsolation
