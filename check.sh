#!/bin/sh
set -eu
cd "$(dirname "$0")"
for file in Mobile/*.lean; do
  module=$(basename "$file" .lean)
  if ! grep -Fxq "public import Mobile.$module" Mobile.lean; then
    echo "$file is missing from Mobile.lean" >&2
    exit 1
  fi
done
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Smoke.lean
lake env lean -DwarningAsError=true GeneratorCheck.lean
