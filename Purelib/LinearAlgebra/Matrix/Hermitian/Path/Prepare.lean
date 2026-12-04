module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Endpoint
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Location
meta import Purelib.Elab.ConstructiveInjectivity

/-! Preparing original polynomial matrix paths and their endpoint caches. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

set_option genInjectivity false in
/-- Path preparation retains the actual validation outcome and endpoint attempt. -/
inductive Preparation {n : Nat} : (pieces : List (RawPiece n)) → Type where
  /-- The original piece list failed validation with its retained witness. -/
  | invalid {pieces} (failure : ChainFailure pieces)
      (checked : checkChain pieces = .error failure) : Preparation pieces
  /-- The original nonempty piece list has checked joins and prepared endpoints. -/
  | endpoints {piece tail} (chain : Chain (piece :: tail))
      (checked : checkChain (piece :: tail) = .ok chain)
      (endpoint : EndpointPreparation chain)
      (prepared : endpoint = prepareChainEndpoints chain) : Preparation (piece :: tail)

constructive_injectivity Preparation

/-- Validate the original list and prepare both endpoint matrices of a successful chain. -/
@[expose] def preparePath {n : Nat} : (pieces : List (RawPiece n)) → Preparation pieces
  | [] => .invalid .empty rfl
  | piece :: tail =>
    match checked : checkChain (piece :: tail) with
    | .error failure => .invalid failure checked
    | .ok chain => .endpoints chain checked (prepareChainEndpoints chain) rfl

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
