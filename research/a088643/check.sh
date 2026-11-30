#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "Usage: bash check.sh PATH_TO_PINNED_LAKE_PROJECT PATH_TO_PROGRESS_LEAN" >&2
  exit 2
fi
modules=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
progress=$(cd "$(dirname "$2")" && pwd)
out=$(mktemp -d)
cd "$project"
lake env bash -s -- "$progress" "$modules" "$out" <<'LEAN_BUILD'
set -euo pipefail
research=$1
modules=$2
out=$3
export LEAN_PATH="$out:$LEAN_PATH"
lean -R "$research" -o "$out/Progress.olean" "$research/Progress.lean"
for name in WindowSplice EndpointMatching ReversedDetour FourGap Meeting397072 FirstCut NeighborBudget ReflectedHoles RankedHoles ResidueHoles FiniteRows FastRows CertifiedRows Certified4095 StablePairs PairRepair OnePair PairCertificates TwoPairs Vacancies SmallVacancy Crossing VacancyPath LeastPartner IntervalVacancies BandProjection PrimeSupply RecordBudget RecordGaps DescentObstruction LogSupply UpperTail ReflectedOmission PrimeRectangles GreedyDensity LinearCoverage ParitySources TopNeighbors HeightEnergy PrefixInversions LocalCharges RestartDescent CrossingBounds CrossingGate SingleOutlier HallCuts; do
  lean -R "$modules" -o "$out/$name.olean" "$modules/$name.lean"
done
LEAN_BUILD
echo "Compiled Lean modules in $out"
