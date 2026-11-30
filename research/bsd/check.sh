#!/bin/sh
# Run with the upstream desk checkout and its pinned Formal Conjectures checkout.
# Both must be on disk. The dependencies are the unmodified merged Lean files.
set -eu
desk=$(cd "${1:?pass the Left To Solve repository path}" && pwd)
fc=$(cd "${2:?pass the pinned Formal Conjectures repository path}" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
echo "Building the BSD proof modules in $build"
cd "$fc"
lake build FormalConjectures.Millennium.BSD
LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
lean_bin=$(lake env which lean)
cd "$build"
mkdir -p OMAReductions OMAProofs research/bsd
compile() {
  cp "$1" "$2.lean"
  "$lean_bin" -o "$2.olean" "$2.lean"
}
compile "$src/TrivialZeros.lean" research/bsd/TrivialZeros
id=WeierstrassCurve.Affine.Rat.weakBSD
for step in R1 R1.H3.R1 R1.H3.R1.H2.R2; do
  mod=$(echo "$id.$step" | tr . _)
  compile "$desk/reductions/$id.$step.lean" "OMAReductions/R_$mod"
done
compile "$desk/proofs/$id.R1.H3.R1.H1.lean" OMAProofs/P_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H1
compile "$src/RationalTrivialZeros.lean" research/bsd/RationalTrivialZeros
