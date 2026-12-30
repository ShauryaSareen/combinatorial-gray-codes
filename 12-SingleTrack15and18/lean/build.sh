#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.26.0,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp *.lean "$work/"
cd "$work"
export LEAN_PATH="$work"
mods=(Wave Net Sound Bounds Cert15 Result15 Cert18 Result18 Multiplier Active GenericActive Slice
      MixedBase MixedAvg Mixed Uniform Pair PairsMode Projection ProjExtra ProjGroups Core
      Shape Steps Room NoOpp Lift Partition ModeBase Dichotomy Anti HalfCase
      OrbitAux Tiny CrossBase Cross FullCase Exclusion Small Dense General More Examples TrackModel RegularCert15 RegularCert18 Regular Coset Ternary Descent)
for i in "${mods[@]}"; do
 echo "Building $i"
 lean -j1 -t 0 -DwarningAsError=true -o "$i.olean" "$i.lean"
done
echo "All source modules built, starting replay above Init."
lean -j1 --run Replay.lean More Examples Coset Descent
