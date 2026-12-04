module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
meta import Purelib.Elab.ConstructiveInjectivity

/-! Cached endpoint checks for an original checked polynomial matrix chain. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

/-- The preparation type of the original initial matrix evaluation. -/
abbrev StartPreparation {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :=
  Diagonalization.EndpointPreparation (piece.eval piece.start)
    (piece.eval_hermitian chain.headHermitian piece.start)

/-- The preparation type of the original final matrix evaluation. -/
abbrev EndPreparation {n : Nat} {pieces : List (RawPiece n)} (chain : Chain pieces) :=
  Diagonalization.EndpointPreparation (chain.lastPiece.eval chain.lastPiece.stop)
    (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)

set_option genInjectivity false in
/-- Both original endpoint preparations, retained with their construction equations. -/
structure Endpoints {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) where
  /-- The computed initial matrix preparation. -/
  start : StartPreparation chain
  /-- The computed final matrix preparation. -/
  finish : EndPreparation chain
  /-- The initial cache is the chain's original endpoint preparation. -/
  start_eq : start = chain.prepareStart
  /-- The final cache is the chain's original endpoint preparation. -/
  finish_eq : finish = chain.prepareEnd

constructive_injectivity Endpoints

/-- Prepare both endpoint matrices of the original chain once. -/
@[expose] def prepareEndpoints {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) : Endpoints chain :=
  ⟨chain.prepareStart, chain.prepareEnd, rfl, rfl⟩

set_option genInjectivity false in
/-- Endpoint classification retains the exact computed inverse or singular coordinate. -/
inductive EndpointCheck {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (endpoints : Endpoints chain) where
  /-- The original initial matrix has a retained singular coordinate. -/
  | startSingular (index : Fin n)
      (zero : endpoints.start.diagonalization.diagonal index index = 0)
      (outcome : endpoints.start.outcome = .singular index zero)
  /-- The original initial matrix is clear and the final matrix is singular. -/
  | endSingular (start : Diagonalization.EndpointClear endpoints.start.diagonalization)
      (startOutcome : endpoints.start.outcome = .clear start) (index : Fin n)
      (zero : endpoints.finish.diagonalization.diagonal index index = 0)
      (outcome : endpoints.finish.outcome = .singular index zero)
  /-- Both original endpoint matrices retain their computed gap data. -/
  | clear (start : Diagonalization.EndpointClear endpoints.start.diagonalization)
      (startOutcome : endpoints.start.outcome = .clear start)
      (finish : Diagonalization.EndpointClear endpoints.finish.diagonalization)
      (finishOutcome : endpoints.finish.outcome = .clear finish)

constructive_injectivity EndpointCheck

/-- Classify the retained endpoint preparations by their actual computed outcomes. -/
@[expose] def classifyEndpoints {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (endpoints : Endpoints chain) : EndpointCheck endpoints :=
  match startOutcome : endpoints.start.outcome with
  | .singular index zero => .startSingular index zero startOutcome
  | .clear start =>
    match finishOutcome : endpoints.finish.outcome with
    | .singular index zero => .endSingular start startOutcome index zero finishOutcome
    | .clear finish => .clear start startOutcome finish finishOutcome

set_option genInjectivity false in
/-- A checked chain retains its endpoint caches and their computed classification. -/
structure EndpointPreparation {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) where
  /-- Both original endpoint caches. -/
  endpoints : Endpoints chain
  /-- This is the result of preparing the original chain. -/
  endpoints_eq : endpoints = prepareEndpoints chain
  /-- The classification of those exact caches. -/
  result : EndpointCheck endpoints
  /-- The classification was computed from the retained outcomes. -/
  result_eq : result = classifyEndpoints endpoints

constructive_injectivity EndpointPreparation

/-- Prepare and classify both original endpoint matrices of a checked chain. -/
@[expose] def prepareChainEndpoints {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) : EndpointPreparation chain :=
  let endpoints := prepareEndpoints chain
  ⟨endpoints, rfl, classifyEndpoints endpoints, rfl⟩

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
