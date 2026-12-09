module

public import Purelib.LinearAlgebra.SpectralFlow.Jacobi.Energy
public import Purelib.LinearAlgebra.SpectralFlow.Jacobi.Oscillation
public import Purelib.LinearAlgebra.SpectralFlow.Jacobi.BoundaryConditions
public import Purelib.LinearAlgebra.SpectralFlow.Jacobi.BlockJacobi

/-!
# Constructive discrete Sturm–Liouville and Jacobi spectral & oscillation theory

Public facade re-exporting general-energy Jacobi Maslov index and strict Cauchy
interlacing (`Energy`), the discrete Sturm oscillation theorem equating
eigenvector sign-change counts, eigenvalue indices, and spatial Maslov indices
(`Oscillation`), arbitrary separated Robin/Neumann and coupled
periodic/antiperiodic/Floquet boundary conditions (`BoundaryConditions`), and
matrix (block) Jacobi operators with `Sp(2d)` transfer, block interlacing, and
multiplicity bounds (`BlockJacobi`).
-/
