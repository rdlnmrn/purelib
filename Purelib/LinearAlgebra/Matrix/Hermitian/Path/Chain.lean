module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Join
meta import Purelib.Elab.ConstructiveInjectivity

/-! Validation of finite chains of original polynomial matrix pieces. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

set_option genInjectivity false in
/-- A nonempty chain retains every original piece, its checks, and each exact join. -/
inductive Chain {n : Nat} : List (RawPiece n) → Type where
  /-- One checked piece forms a chain. -/
  | single {piece} (ordered : piece.start < piece.stop)
      (hermitian : CoefficientHermitian piece) : Chain [piece]
  /-- Attach one checked piece to the original nonempty checked tail. -/
  | cons {piece next tail} (ordered : piece.start < piece.stop)
      (hermitian : CoefficientHermitian piece) (bounds : piece.stop = next.start)
      (entries : ∀ row column, piece.eval piece.stop row column = next.eval next.start row column)
      (rest : Chain (next :: tail)) : Chain (piece :: next :: tail)

constructive_injectivity Chain

set_option genInjectivity false in
/-- A chain failure retains the actual suffix and the failed original condition. -/
inductive ChainFailure {n : Nat} : List (RawPiece n) → Type where
  /-- An empty list does not define a nonempty parameter domain. -/
  | empty : ChainFailure []
  /-- The first remaining original piece has unordered bounds. -/
  | unordered {piece tail} (failure : ¬ piece.start < piece.stop) :
      ChainFailure (piece :: tail)
  /-- The first remaining original piece has unequal conjugate coefficient tables. -/
  | nonHermitian {piece tail} (row column : Fin n)
      (failure : (piece.entries row column).normalize ≠
        (Purelib.Polynomial.Dense.Gaussian.Conjugate.polynomial (piece.entries column row)).normalize) :
      ChainFailure (piece :: tail)
  /-- Consecutive original piece bounds do not meet. -/
  | boundsMismatch {piece next tail} (failure : piece.stop ≠ next.start) :
      ChainFailure (piece :: next :: tail)
  /-- Consecutive original matrix values differ at the retained entry. -/
  | entryMismatch {piece next tail} (row column : Fin n)
      (failure : piece.eval piece.stop row column ≠ next.eval next.start row column) :
      ChainFailure (piece :: next :: tail)
  /-- A later original suffix contains the displayed failure. -/
  | tail {piece next tail} (failure : ChainFailure (next :: tail)) :
      ChainFailure (piece :: next :: tail)

constructive_injectivity ChainFailure

/-- Validate every original piece and every join in list order. -/
@[expose] def checkChain {n : Nat} : (pieces : List (RawPiece n)) →
    Except (ChainFailure pieces) (Chain pieces)
  | [] => .error .empty
  | piece :: tail =>
    match checkPiece piece with
    | .unordered failure => .error (.unordered failure)
    | .nonHermitian row column failure => .error (.nonHermitian row column failure)
    | .valid ordered hermitian =>
      match tail with
      | [] => .ok (.single ordered hermitian)
      | next :: rest =>
        match checkJoin piece next with
        | .boundsMismatch failure => .error (.boundsMismatch failure)
        | .entryMismatch row column failure => .error (.entryMismatch row column failure)
        | .valid bounds entries =>
          match checkChain (next :: rest) with
          | .error failure => .error (.tail failure)
          | .ok checked => .ok (.cons ordered hermitian bounds entries checked)

/-- Recover the first piece's Hermitian proof from the same checked chain. -/
theorem Chain.headHermitian {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)} :
    Chain (piece :: tail) → CoefficientHermitian piece
  | .single _ hermitian => hermitian
  | .cons _ hermitian _ _ _ => hermitian

/-- Select the final original piece of a nonempty checked chain. -/
@[expose] def Chain.lastPiece {n : Nat} : {pieces : List (RawPiece n)} → Chain pieces → RawPiece n
  | _, .single (piece := piece) _ _ => piece
  | _, .cons _ _ _ _ rest => rest.lastPiece

/-- The selected final piece retains its original checked Hermitian proof. -/
theorem Chain.lastHermitian {n : Nat} : {pieces : List (RawPiece n)} →
    (chain : Chain pieces) → CoefficientHermitian chain.lastPiece
  | _, .single _ hermitian => hermitian
  | _, .cons _ _ _ _ rest => rest.lastHermitian

/-- Prepare the original first endpoint using the checked head's actual evaluation. -/
@[expose] def Chain.prepareStart {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :=
  piece.prepareAt chain.headHermitian piece.start

/-- Prepare the original last endpoint using the checked last piece's actual evaluation. -/
@[expose] def Chain.prepareEnd {n : Nat} {pieces : List (RawPiece n)} (chain : Chain pieces) :=
  chain.lastPiece.prepareAt chain.lastHermitian chain.lastPiece.stop

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
