#!/usr/bin/env bash
# Typeset one module (scripts/tex.sh ID) or all of them (scripts/tex.sh) into scratch/tex/.
# Fails on a LaTeX error. Each call uses its own output directory, so agents do not collide.
set -euo pipefail
cd "$(dirname "$0")/../tex"
id="${1:-all}"; out="../scratch/tex/$id"; mkdir -p "$out"
if [ "$id" = all ]; then
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory "$out" modules.tex > "$out/run.txt" || { tail -30 "$out/run.txt"; exit 1; }
else
  printf '%s\n' '\documentclass[10pt]{article}' '\input{preamble}' '\begin{document}' "\\modulefile{$id}" '\end{document}' > "$out/one.tex"
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory "$out" "$out/one.tex" > "$out/run.txt" || { tail -30 "$out/run.txt"; exit 1; }
fi
echo "ok: scratch/tex/$id"
