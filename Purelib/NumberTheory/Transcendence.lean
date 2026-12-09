module

public import Purelib.Approximation.Gaussian.Trigonometric.Euler
public import Purelib.Data.CCL.Name.Boxed.Apart.Division
public import Purelib.NumberTheory.Transcendence.ElementaryCorollaries
public import Purelib.NumberTheory.Transcendence.IrrationalityE
public import Purelib.NumberTheory.Transcendence.IrrationalityPi
public import Purelib.NumberTheory.Transcendence.LindemannPi
public import Purelib.NumberTheory.Transcendence.LindemannWeierstrass
public import Purelib.NumberTheory.Transcendence.Preparation
public import Purelib.NumberTheory.Transcendence.TranscendenceE

/-!
# Constructive quantitative irrationality and transcendence

Public facade re-exporting certified Euler identities (`exp(i · π) = -1`),
quantitative irrationality of `e` and `π`, quantitative transcendence of `e`
and `π`, the quantitative Lindemann-Weierstrass theorem for `e^α`, and
transcendence corollaries for `cos(α)`, `sin(α)`, and `log(α)` directly on
the repository's executable CCL channels. For a boxed presentation of one of these
channels, `Boxed.Apart.ofDivisionPrepared` uses the same preparation to certify
a squared-norm floor on all boxes refining the returned state.
-/
