module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Fibre
public import Purelib.LinearAlgebra.SpectralFlow.Branches.SpectralCuts
public import Purelib.LinearAlgebra.SpectralFlow.Branches.EigenvalueOrder
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Weyl
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Interlacing
public import Purelib.LinearAlgebra.SpectralFlow.Branches.CourantFischer
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Refinement
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Projection
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Subspace
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Continuation
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Loop
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Rellich
public import Purelib.LinearAlgebra.SpectralFlow.Branches.SpectralFlowBridge

/-!
# Constructive finite Rellich–Kato eigenvalue-branch and spectral-projection theory

Public facade re-exporting pointwise Hermitian eigenvalue fibres and budget
refinements (`Purelib.Data.Relation.{Fibre,Refinement,Loop,Selection}`
client), exact and approximate Riesz spectral projections with Frobenius
Davis–Kahan enclosures, simple eigenpair extraction and phase alignment,
parameter-path continuation and Weyl Lipschitz bounds, collision-free loop
monodromy, constructive finite Rellich splitting at isolated collisions, and
the branch-level spectral flow decomposition theorem.
-/
