#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp main.tex refs.bib "$build/"
(
  cd "$build"
  export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1797870008}
  latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex || {
    tail -60 main.log
    exit 1
  }
  if grep -E '^!|^Overfull|^LaTeX Warning:|^Package .* Warning:|^Warning--' main.log main.blg; then
    echo "Resolve the typesetting or bibliography warnings before publishing." >&2
    exit 1
  fi
)
cp "$build/main.pdf" mobile-constraint-logic.pdf
