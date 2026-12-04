module

public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
public import Purelib.Curves.Elliptic.Associativity
public import Purelib.Curves.Elliptic.Isomorphism
public import Purelib.Curves.Elliptic.DivisionPoly
public import Purelib.Curves.Elliptic.CayleyHankel

/-!
# Smooth 3-parameter Weierstrass elliptic curves

Public facade re-exporting smooth 3-parameter Weierstrass curves `Y² = X³ + b₂ X² + b₄ X + b₆`,
chord-and-tangent group operations, constructive associativity, scaling and field-embedding
homomorphisms, unconditional elliptic division polynomials, and finite `mod t^{2n}` Hensel
square-root polynomials with Cayley's Hankel determinant criterion.
-/
