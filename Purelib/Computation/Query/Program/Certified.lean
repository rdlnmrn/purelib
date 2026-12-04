module

public import Purelib.Computation.Query.Computation

/-! Certified execution with the original indexed receipt payloads. -/

public section

namespace Purelib.Computation.Query.Program.Certified

variable {Model Receipt Value : Type}

set_option genInjectivity false in
/-- An indexed source and the certified original model retained by each receipt. -/
structure Source (Model Receipt : Type) where
  /-- The original indexed model source. -/ stage : Nat → Model
  /-- The original index reported by a receipt. -/ index : Receipt → Nat
  /-- The actual model readback retained by that receipt. -/ model : Receipt → Model
  /-- Every receipt's model belongs to its reported original index. -/ model_eq :
    ∀ receipt, model receipt = stage (index receipt)

/-- Project the actual ordered receipt execution to its original model readbacks. -/
@[expose] def project (source : Source Model Receipt) (execution : Basic.Execution Nat Receipt Value) :
    Basic.Execution Nat Model Value :=
  ⟨execution.value, execution.trace.map fun exchange => ⟨exchange.query, source.model exchange.reply⟩⟩

/-- Actual receipt execution whose model projection is the original indexed-source execution. -/
abbrev Execution (source : Source Model Receipt) (original : Protocol Nat Model Value) :=
  {execution : Basic.Execution Nat Receipt Value //
    project source execution = original.run source.stage ∧
      ∀ exchange ∈ execution.trace, source.index exchange.reply = exchange.query}

end Purelib.Computation.Query.Program.Certified

end
