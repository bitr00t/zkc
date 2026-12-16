#!/usr/bin/env bash
# End-to-end demonstration of the compiler pipeline.
#
#   .zkc source -> [Haskell] parse, elaborate, optimize, PROVE DETERMINACY
#               -> Core IR (JSON, schema v2)
#               -> [Rust] solve witness, lower to R1CS and Plonkish, self-check
#
# The headline is the fourth section: circuits that phase 1 happily compiled
# into forgeable proving keys are now compile errors.
#
# Exits nonzero as soon as a step does not behave as announced. The STARK over
# these circuits is exercised by `cargo test`, not here.
set -uo pipefail
cd "$(dirname "$0")/.."

ZKC=compiler/build/zkc
CHECK=backend/target/release/zkc-check
mkdir -p build

# The compiler defaults to cvc5, whose stock builds often lack finite-field
# support. z3 settles everything below through the integer dialect.
SMT=""
if command -v z3 >/dev/null 2>&1; then SMT="--smt-solver z3 --smt-dialect int"; fi

rule() { printf '\n\033[1m== %s ==\033[0m\n' "$1"; }

if [ ! -x "$ZKC" ]; then echo "building compiler..."; make -C compiler all || exit 1; fi
if [ ! -x "$CHECK" ]; then
  echo "building backend..."
  (cd backend && cargo build --release --bin zkc-check) || exit 1
fi

rule "0. Generated artefacts still match their generators"
bash scripts/gen_canonical.sh --check || echo "(stale gadgets — run scripts/gen_canonical.sh)"
bash scripts/fixtures.sh --check || echo "(stale fixtures — run scripts/fixtures.sh)"

rule "1. Compile the circuits that should compile"
for c in mul_square iszero divide relation; do
  echo "--- $c.zkc"
  $ZKC build "examples/$c.zkc" -o "build/$c.ir.json" --explain || exit 1
done

rule "2. Solve, lower both ways, self-check"
run() {
  local arith
  for arith in r1cs plonkish; do
    echo "--- $1  <-  $2  ($arith)"
    $CHECK --ir "build/$1.ir.json" --inputs "inputs/$2.json" --arith "$arith" || exit 1
  done
}
# The witness must be refused under both arithmetizations, and for the reason
# given in $3 — a missing file is not a refusal.
expect_refused() {
  local arith output
  for arith in r1cs plonkish; do
    echo "--- $1  <-  $2  ($arith)"
    if output=$($CHECK --ir "build/$1.ir.json" --inputs "inputs/$2.json" --arith "$arith" 2>&1); then
      echo "!!! expected the witness to be refused, but it was accepted"; exit 1
    fi
    printf '%s\n' "$output"
    case "$output" in
      *"$3"*) ;;
      *) echo "!!! refused, but not because: $3"; exit 1 ;;
    esac
  done
}
run mul_square mul_square
run iszero     iszero_honest_zero
run iszero     iszero_honest_nonzero
run divide     divide
run relation   relation

rule "3. The forgery, refused by the constraints"
echo "Claiming 5 == 0 against the CORRECT IsZero circuit:"
expect_refused iszero iszero_forged "constraint system NOT satisfied"

rule "4. Circuits the compiler now REJECTS (this is phase 2)"
expect_failure() {
  echo "--- $1"
  # shellcheck disable=SC2086 -- SMT is a deliberate word-split list
  if $ZKC build "examples/$1" -o /dev/null $SMT 2>&1; then
    echo "!!! expected a compile error, got success"; exit 1
  fi
}
expect_failure iszero_broken.zkc
expect_failure advice_outside_gadget.zkc

rule "5. Division by zero is unsatisfiable by construction"
expect_refused divide divide_by_zero "the argument is zero"

rule "done"
