#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/../../.." && pwd)
if [[ $# != 2 ]]; then
  echo "usage: modular-check.sh CHECKED_LEAN CHECKED_SUPERVISOR" >&2
  exit 2
fi
lean=$(readlink -f -- "$1")
supervisor=$(readlink -f -- "$2")
temporary=$(mktemp -d)
trap 'rm -rf "$temporary"' EXIT
cd "$temporary"
mkdir -p .lake .external lib/ModularFixture
touch .lake/BUILD.lock
ln -s "$root/.external/modular-checkers" .external/modular-checkers
unset CCL_BUILD_LOCK_FD

cat > lib/ModularFixture/Leaf.lean <<'EOF'
module

prelude

private theorem leafProof (P : Prop) (p : P) : P := p

public theorem leaf (P : Prop) (p : P) : P := leafProof P p
EOF

cat > lib/ModularFixture/Left.lean <<'EOF'
module

prelude
import all ModularFixture.Leaf

private theorem localProof (P : Prop) (p : P) : P := leaf P p

public theorem main (P : Prop) (p : P) : P := localProof P p
EOF

cat > lib/ModularFixture/Right.lean <<'EOF'
module

prelude
import all ModularFixture.Leaf

public theorem main (P : Prop) (p : P) : P := p
EOF

compile() {
  local module=$1
  (
    cd lib
    export LEAN_PATH=$PWD
    "$supervisor" --timeout 120 -- "$lean" -o "ModularFixture/$module.olean" \
      -i "ModularFixture/$module.ilean" -c "ModularFixture/$module.c" "ModularFixture/$module.lean"
  )
}

check() {
  local receipt=$1
  shift
  "$root/scripts/check-modular.sh" --supervisor "$supervisor" --search-dir lib \
    --jobs 2 --receipt "$receipt" "$@" -- ModularFixture.Left ModularFixture.Leaf ModularFixture.Right
}

compile Leaf
compile Left & pid_left=$!
compile Right & pid_right=$!
wait "$pid_left" "$pid_right"
if check cold-reuse.json --reuse-only > cold-reuse.log 2>&1; then
  echo "modular checking ran a cold check with --reuse-only" >&2
  exit 1
fi
rg -q 'missing modular graph pass' cold-reuse.log
test ! -e cold-reuse.json
check first.json | rg 'Verified 3 modules.*Reused 0 of 6 module checks'
for proof_receipt in .lake/verification/modular/passes/*.json; do
  rg -Fq '["MIMALLOC_EAGER_COMMIT","0"]' "$proof_receipt"
  rg -Fq '["MIMALLOC_ARENA_EAGER_COMMIT","0"]' "$proof_receipt"
done
rg -q '"graph-roots":\["ModularFixture.Left","ModularFixture.Right"\]' first.json
check warm.json --reuse-only | rg 'Verified 3 modules.*Reused 6 of 6 module checks'
cmp first.json warm.json
mkdir -p unused/UnrelatedPackage
check expanded.json --reuse-only --search-dir unused |
  rg 'Verified 3 modules.*Reused 6 of 6 module checks'
mkdir unused/ModularFixture
if check ambiguous.json --reuse-only --search-dir unused > ambiguous.log 2>&1; then
  echo "modular checking accepted ambiguous package ownership" >&2
  exit 1
fi
rg -q 'expected one search directory for ModularFixture' ambiguous.log
test ! -e ambiguous.json

cp lib/ModularFixture/Left.olean public-part
sed -i 's/:= leaf P p/:= (fun proof : P => proof) (leaf P p)/' lib/ModularFixture/Left.lean
compile Left
cmp public-part lib/ModularFixture/Left.olean
check edited.json | rg 'Verified 3 modules.*Reused 4 of 6 module checks'
test "$(rg -l '"kind":"graph"' .lake/verification/modular/passes | wc -l)" = 2

mapfile -t module_receipts < <(rg -l '"--","ModularFixture.Right"' .lake/verification/modular/passes)
test "${#module_receipts[@]}" = 2
printf '%s\n' 'damaged receipt' > "${module_receipts[0]}"
check repaired.json | rg 'Verified 3 modules.*Reused 5 of 6 module checks'

mv lib/ModularFixture/Leaf.olean.private leaf-part
if check incomplete.json > incomplete.log 2>&1; then
  echo "modular checking accepted a missing private part" >&2
  exit 1
fi
rg -q 'missing compiled module or additional parts' incomplete.log
test ! -e incomplete.json
mv leaf-part lib/ModularFixture/Leaf.olean.private
check recovered.json | rg 'Verified 3 modules.*Reused 6 of 6 module checks'

rm -rf .lake/verification/modular/passes
if check bad-shard.json --shard 0/2 > bad-shard.log 2>&1; then
  echo "modular checking accepted invalid shard 0/2" >&2
  exit 1
fi
if check bad-combo.json --shard 1/2 --reuse-only > bad-combo.log 2>&1; then
  echo "modular checking accepted --shard with --reuse-only" >&2
  exit 1
fi
check graph.json --graph-only | rg 'Verified import graph.*Reused 0 of 2 graph checks'
check shard1.json --shard 1/2 > shard1.log & pid_s1=$!
check shard2.json --shard 2/2 > shard2.log & pid_s2=$!
wait "$pid_s1" "$pid_s2"
rg 'Modular shard 1/2: verified 3 of 6 module checks \(0 reused\)' shard1.log
rg 'Modular shard 2/2: verified 3 of 6 module checks \(0 reused\)' shard2.log
check sharded.json --reuse-only | rg 'Verified 3 modules.*Reused 6 of 6 module checks'
check sharded-warm.json --reuse-only | rg 'Verified 3 modules.*Reused 6 of 6 module checks'
cmp sharded.json sharded-warm.json
test "$(jq -c '{schema,roots,graph_roots:."graph-roots",closure,graph_inputs:."graph-inputs",modules,import_edges:."import-edges"}' recovered.json)" = \
  "$(jq -c '{schema,roots,graph_roots:."graph-roots",closure,graph_inputs:."graph-inputs",modules,import_edges:."import-edges"}' sharded.json)"

rm -rf .lake/verification/modular/passes
check bulk.json --mode modular | rg 'Verified 3 modules.*Reused 0 of 6 module checks'
test "$(rg -l '"mode":"modular"' .lake/verification/modular/passes | wc -l)" = 6
check bulk-warm.json --reuse-only | rg 'Verified 3 modules.*Reused 6 of 6 module checks'
cmp bulk.json bulk-warm.json
mapfile -t bulk_right < <(rg -l '"module":"ModularFixture.Right"' .lake/verification/modular/passes)
test "${#bulk_right[@]}" = 2
printf '%s\n' 'damaged receipt' > "${bulk_right[0]}"
check bulk-repaired.json --mode auto | rg 'Verified 3 modules.*Reused 5 of 6 module checks'
printf '%s\n' 'damaged receipt' > "${bulk_right[1]}"
check bulk-filtered.json --mode modular | rg 'Verified 3 modules.*Reused 5 of 6 module checks'
rg -Fq '"only-modules":1' "${bulk_right[1]}"
test "$(jq -c '{schema,roots,graph_roots:."graph-roots",closure,graph_inputs:."graph-inputs",modules,import_edges:."import-edges"}' sharded.json)" = \
  "$(jq -c '{schema,roots,graph_roots:."graph-roots",closure,graph_inputs:."graph-inputs",modules,import_edges:."import-edges"}' bulk.json)"

rm -rf .lake/verification/modular/passes
if check bad-nograph.json --no-graph > bad-nograph.log 2>&1; then
  echo "modular checking allowed --no-graph with --receipt" >&2
  exit 1
fi
"$root/scripts/check-modular.sh" --supervisor "$supervisor" --search-dir lib \
  --jobs 2 --no-graph --mode modular -- ModularFixture.Left ModularFixture.Leaf |
  rg 'Verified 2 modules.*Reused 0 of 4 module checks'
check after-wave.json --mode auto | rg 'Verified 3 modules.*Reused 4 of 6 module checks'

rm -rf .lake/verification/modular/passes
if check bad-checker.json --checker unknown > bad-checker.log 2>&1; then
  echo "modular checking accepted unknown --checker" >&2
  exit 1
fi
rg -q 'unknown --checker' bad-checker.log
check only-leche.json --checker con-leche --mode modular | rg 'Verified 3 modules with con-leche\. Reused 0 of 3 module checks'
check only-ron.json --checker con-ron --mode modular | rg 'Verified 3 modules with con-ron\. Reused 0 of 3 module checks'
check combined-from-checkers.json --reuse-only | rg 'Verified 3 modules with con-leche and con-ron\. Reused 6 of 6 module checks'

# Make a single three-module closure so each CI checker gets a pair and a trailing singleton.
cat > lib/ModularFixture/Right.lean <<'EOF'
module

prelude
import ModularFixture.Left

public theorem right (P : Prop) (p : P) : P := main P p
EOF
compile Right
for checker in con-ron con-leche; do
  bb --classpath "$root/scripts/bb:$root/scripts/clojure/src" -e '
    (require (quote [purelib.build.modular :as modular]))
    (with-redefs [modular/modular-per-job-cap 2]
      (apply modular/-main *command-line-args*))' \
    --tool-root "$root" --supervisor "$supervisor" --search-dir lib --cache chunked-passes \
    --jobs 1 --receipt "chunked-$checker.json" --checker "$checker" --mode modular -- \
    ModularFixture.Left ModularFixture.Leaf ModularFixture.Right |
    rg -F "Verified 3 modules with $checker. Reused 0 of 3 module checks"
done
test "$(rg -l '"only-modules":2' chunked-passes/passes | wc -l)" = 4
test "$(rg -l '"only-modules":1' chunked-passes/passes | wc -l)" = 2
check chunked-warm.json --cache chunked-passes --reuse-only |
  rg 'Verified 3 modules with con-leche and con-ron\. Reused 6 of 6 module checks'

# Verify small-host byte-weight chunking balances heavy modules without splitting large hosts.
bb --classpath "$root/scripts/bb:$root/scripts/clojure/src" -e '
  (require (quote [purelib.build.modular :as m]))
  (let [chunk-count @(resolve (quote purelib.build.modular/modular-chunk-count))
        balanced @(resolve (quote purelib.build.modular/balanced-chunks))
        weight @(resolve (quote purelib.build.modular/module-work-weight))
        mk (fn [ws] (into {} (map-indexed (fn [i w] [(str "M" i) {:observations [nil nil [nil [nil [nil nil w]]]]}]) ws)))
        heavy (mk (concat [(* 28 1024 1024) (* 24 1024 1024) (* 20 1024 1024)] (repeat 1797 (* 700 1024))))
        k (chunk-count heavy (vec (keys heavy)) 4)
        chunks (balanced heavy (vec (keys heavy)) k)
        cweights (mapv #(reduce + (map (partial weight heavy) %)) chunks)]
    (assert (= 7 k) (str "expected 7 chunks, got " k))
    (assert (= (set (keys heavy)) (set (apply concat chunks))))
    (assert (< (- (apply max cweights) (apply min cweights)) (* 2 1024 1024)))
    (assert (= 1 (chunk-count (mk (repeat 15000 (* 700 1024))) (vec (keys (mk (repeat 15000 (* 700 1024))))) 36))))'
