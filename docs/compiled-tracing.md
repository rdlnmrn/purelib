# Compiled declaration tracing

`scripts/trace-axiom.sh [--axiom AXIOM] MODULE DECLARATION ...` reports closure
axioms, target-bearing immediate and type dependencies, and one shortest path.
`--use TARGET MODULE DECLARATION ...` reports every direct application in the
compiled type and body, including partial applications and repeated occurrences.
Arguments use serialized Expr Repr previews bounded at 600 Unicode characters.

The shell entry point launches Clojure (`scripts/run-clojure.sh --cores auto`,
`purelib.artifacts.trace` → `purelib.artifacts.cli`). It validates serialized
Lean names before SDK selection, reuses verified `.lake/checked-build.json`
observations when current, captures one checked Lake environment, and loads only
the requested module's transitive closure in one JVM with the compiled byte
reader, closure engine, and renderer. Shared closure answers
are reused across declarations; import decoder state is released before
inspecting proof bodies, and shortest-path traversal retains parents instead of
copying every partial path.

It checks the pinned compiled private, server, public and IR import inventory.
It retains imported precomputed axiom-extension entries, kernel constant kinds,
nominal names, dependency ordering and breadth-first path selection. It does not
execute module initialization, compiler callbacks or elaboration. Missing bodies,
unknown declarations, invalid artifacts and missing IR are explicit failures.

Types are labeled `type (serialized Expr Repr; preview)` and rendered from their
compiled Expr with a 6000-character limit. An ellipsis marks an elided suffix.
The limit applies during formatting, before shared subterms expand into a large
string. Names, binders, metadata and levels remain explicit in the displayed
prefix. Dependency collection and breadth-first traversal remain complete.
Messages have no temporary Lean source position prelude. Declaration/target/body
errors retain their message, order, stdout stream and nonzero exit, with an
`error:` prefix; metadata-file errors are explicit host-reader failures.

Tracing is an observation tool. The checked Lake build performs authoritative EMPTY
acceptance through the axiom backend (`verifyAxioms`), including compiled private
bodies and canonical controls, and independent modular proof checking through
`verifyModular` (`con-leche` + `con-ron`). Trace output and stored extension
entries alone do not establish EMPTY acceptance or independent proof checking.

`verifyAxioms` logs one shortest retained dependency path inline for unexpected
axiom closures (for the top reported declarations) alongside the full
`.closures.jsonl` dirty subgraph. Use `scripts/trace-axiom.sh` for deeper
investigation: inspecting all retained project-to-external edges (since one
shortest path can hide independent causes), separating type vs. proof
dependencies, ad-hoc single-module queries, or `--use TARGET` to locate exact
direct application sites and compiled `Expr` arguments. Keep expression previews
bounded during formatting while retaining complete dependency analysis and
kernel records.

## Choosing a comparison contract

Ordinary maintenance requires affected-consumer compilation and applicable
proof audits. A task that promises unchanged elaboration or executable operation
selection needs a comparison of those retained operations. A task that promises
literal compiled-record preservation needs the stronger procedure below. Choose
the comparison for the stated guarantee; do not require a literal record audit
for every source edit.

For literal preservation, retain expression metadata and complete `ConstantInfo`
fields. A compact expression comparison alone does not establish literal
equality. If source-position relocations are permitted, report them separately:
bind both sources and check token spans, including empty syntax spans, surrounding
whitespace and anchors. Require every other expression node and record field to
agree. A kernel type-equivalence check establishes its own narrower contract;
it does not establish literal record preservation or identical execution.

To compare selected declarations across two independently built environments,
provide the module roots and ordered search paths for both artifact sets.

```sh
scripts/project-module-data.sh compare-contracts \
  --left-module My.Module --left-search-path /baseline/lib/lean \
  --right-module My.Module --right-search-path /candidate/lib/lean My.Module.result
```

Repeat each side's search-path option for its dependency packages and pinned
Core artifacts. The comparison follows the union of retained references from
both sides, including private bindings and atomic declaration groups. The JSON
report retains per-side input hashes and each binding's module and artifact
route. An owner or raw field difference yields exit 1. A missing binding or a
cache-only difference yields exit 2 and retains any known field difference.
Exact agreement yields exit 0. Producer provenance and proof checking remain
separate requirements.
